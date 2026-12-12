#!/bin/sh
# Release build of xaihorn into build-release/, for CSCS Alps (Eiger) and other
# Linux machines whose default GCC is too old for Z3.
#
# Z3 needs C++20 <format>, i.e. GCC >= 13 (libstdc++ 13). The first of these
# that provides it is used:
#   1. $CXX (and $CC), if set;
#   2. g++, g++-15, g++-14, g++-13, c++ on PATH;
#   3. the uenv $CSCS_UENV (default prgenv-gnu/24.11:v1, GCC 13): the script
#      pulls it and reruns itself inside it. Not available inside a container;
#      CSCS_UENV= skips this step;
#   4. GCC $CONDA_GCC (default 13) from conda-forge, installed once with
#      micromamba into toolchain-cscs/ (needs internet, ~1 GB).
#
# Same flags as build_release.sh (CMake Release: -O3 -DNDEBUG). libstdc++ and
# libgcc are linked statically and OpenMP is disabled (as on macOS, and no code
# uses it), so the binary runs without the uenv or toolchain-cscs/.
#
# To keep build-release/ small (~300 MB, ~18k files instead of ~2.5 GB, ~125k
# files, which matters on Lustre), only xaihorn is built, only Boost's headers
# are unpacked, and the Z3/GMP sources and objects are deleted once their
# libraries are installed. KEEP_DEP_SOURCES=1 keeps them.
#
# A build-release/ configured with another compiler is deleted and rebuilt.
# BUILD_JOBS sets the parallel compile jobs (default: the CPUs of the Slurm
# allocation, otherwise 3).
set -e
cd "$(dirname "$0")"
SELF="$PWD/$(basename "$0")"

BUILD=build-release
JOBS=${BUILD_JOBS:-${SLURM_CPUS_ON_NODE:-3}}
CSCS_UENV=${CSCS_UENV-prgenv-gnu/24.11:v1}
CONDA_GCC=${CONDA_GCC:-13}
TOOLCHAIN="$PWD/toolchain-cscs"

PROBE_DIR=$(mktemp -d)
trap 'rm -rf "$PROBE_DIR"' EXIT
printf '%s\n' '#include <format>' '#include <string>' \
  'int main() { return std::format("{}", 42) == "42" ? 0 : 1; }' \
  > "$PROBE_DIR/probe.cpp"

# Succeeds if $1 compiles, links and runs a std::format program.
supports_format() {
  command -v "$1" >/dev/null 2>&1 &&
    "$1" -std=c++20 -static-libstdc++ -static-libgcc "$PROBE_DIR/probe.cpp" \
      -o "$PROBE_DIR/probe" >/dev/null 2>&1 &&
    "$PROBE_DIR/probe"
}

# The C compiler that belongs to the C++ compiler $1 (g++-13 -> gcc-13).
c_compiler_for() {
  case "$1" in
    *clang++*) echo "${1%clang++*}clang${1##*clang++}" ;;
    *g++*)     echo "${1%g++*}gcc${1##*g++}" ;;
    *)         echo "$(dirname "$1")/cc" ;;
  esac
}

pick_compiler() {
  if [ -n "$CXX" ]; then
    supports_format "$CXX" || return 1
    CXX=$(command -v "$CXX")
    CC=$(command -v "${CC:-$(c_compiler_for "$CXX")}")
    return 0
  fi
  for c in g++ g++-15 g++-14 g++-13 c++; do
    if supports_format "$c"; then
      CXX=$(command -v "$c")
      CC=$(c_compiler_for "$CXX")
      return 0
    fi
  done
  return 1
}

# Downloads $1 to $2 with whichever of curl, wget and python3 exists.
download() {
  if command -v curl >/dev/null 2>&1; then
    curl -fsSL -o "$2" "$1"
  elif command -v wget >/dev/null 2>&1; then
    wget -q -O "$2" "$1"
  elif command -v python3 >/dev/null 2>&1; then
    python3 -c 'import sys, urllib.request
urllib.request.urlretrieve(sys.argv[1], sys.argv[2])' "$1" "$2"
  else
    echo "need curl, wget or python3 to download $1" >&2
    return 1
  fi
}

sha256() {
  if command -v sha256sum >/dev/null 2>&1; then
    sha256sum "$1" | cut -d' ' -f1
  elif command -v shasum >/dev/null 2>&1; then
    shasum -a 256 "$1" | cut -d' ' -f1
  else
    python3 -c 'import hashlib, sys
print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())' "$1"
  fi
}

# Unpacks only boost/ of the Boost release named in CMakeLists.txt into
# $BUILD/deps/include, where CMakeLists.txt finds it and then skips unpacking
# the whole source tree. If anything fails, CMake fetches Boost as usual.
fetch_boost_headers() {
  dest="$BUILD/deps/include/boost"
  [ -f "$dest/version.hpp" ] && return 0
  version=$(sed -n 's/^set(BOOST_VERSION "\([^"]*\)")/\1/p' CMakeLists.txt)
  sum=$(awk '/^set\(BOOST_SHA256/ { getline; gsub(/[ \t")]/, ""); print; exit }' CMakeLists.txt)
  [ -n "$version" ] && [ -n "$sum" ] || return 1
  name="boost_$(echo "$version" | tr . _)"
  tmp="$BUILD/boost-download"
  rm -rf "$tmp"
  mkdir -p "$tmp" "$BUILD/deps/include"
  echo "downloading Boost $version headers"
  download "https://archives.boost.io/release/$version/source/$name.tar.gz" \
    "$tmp/$name.tar.gz" || return 1
  [ "$(sha256 "$tmp/$name.tar.gz")" = "$sum" ] ||
    { echo "Boost archive checksum mismatch" >&2; return 1; }
  tar -xzf "$tmp/$name.tar.gz" -C "$tmp" "$name/boost" || return 1
  mv "$tmp/$name/boost" "$dest" || return 1
  rm -rf "$tmp"
}

# Succeeds if the generated build system has a target named $1.
has_target() {
  cmake --build "$BUILD" --target help 2>/dev/null |
    grep -Eq "^(\.\.\. )?$1(:| |\$)"
}

install_conda_gcc() {
  case "$(uname -m)" in
    x86_64)  platform=linux-64 ;;
    aarch64) platform=linux-aarch64 ;;
    *) echo "no conda-forge GCC for $(uname -m)" >&2; return 1 ;;
  esac
  mm="$TOOLCHAIN/micromamba"
  env="$TOOLCHAIN/gcc-$CONDA_GCC"
  if [ ! -x "$env/bin/g++" ]; then
    mkdir -p "$TOOLCHAIN"
    if [ ! -x "$mm" ]; then
      url="https://github.com/mamba-org/micromamba-releases/releases/latest/download/micromamba-$platform"
      echo "downloading $url"
      download "$url" "$mm.part" || { echo "download of $url failed" >&2; return 1; }
      chmod +x "$mm.part" && mv "$mm.part" "$mm" || return 1
    fi
    # cmake, make, m4 and python too, so this path needs nothing from the host.
    MAMBA_ROOT_PREFIX="$TOOLCHAIN/root" "$mm" create -y -p "$env" \
      -c conda-forge --override-channels \
      "gcc=$CONDA_GCC" "gxx=$CONDA_GCC" cmake make m4 python || return 1
  fi
  PATH="$env/bin:$PATH"
  export PATH
  CXX="$env/bin/g++"
  CC="$env/bin/gcc"
  supports_format "$CXX"
}

if ! pick_compiler; then
  [ -n "$CXX" ] && { echo "$CXX does not provide C++20 <format>" >&2; exit 1; }
  if [ -z "$FREQHORN_IN_UENV" ] && [ -n "$CSCS_UENV" ] &&
     command -v uenv >/dev/null 2>&1; then
    echo "no GCC >= 13 on PATH; rerunning inside uenv $CSCS_UENV"
    if uenv image pull "$CSCS_UENV"; then
      FREQHORN_IN_UENV=1 exec uenv run --view=default "$CSCS_UENV" -- \
        "$SELF" "$@"
    fi
    echo "could not pull $CSCS_UENV (list them with: uenv image find prgenv-gnu)" >&2
  fi
  echo "no GCC >= 13 found; installing GCC $CONDA_GCC from conda-forge into $TOOLCHAIN"
  install_conda_gcc || { echo "no compiler with C++20 <format> available" >&2; exit 1; }
fi
export CC CXX
echo "using CXX=$CXX ($("$CXX" --version | head -n 1))"

# CMake keeps the compiler of the first configure, and the bundled GMP/Z3 bake
# it into their own build files, so a build made with another one is dropped.
if [ -f "$BUILD/CMakeCache.txt" ]; then
  old=$(sed -n 's/^CMAKE_CXX_COMPILER:[A-Z]*=//p' "$BUILD/CMakeCache.txt")
  if [ "$old" != "$CXX" ]; then
    echo "$BUILD was configured with ${old:-another compiler}; removing it"
    rm -rf "$BUILD"
  fi
fi

fetch_boost_headers ||
  { echo "could not prefetch Boost headers; CMake will fetch Boost"; rm -rf "$BUILD/boost-download"; }

# CMake unpacks GMP with fresh timestamps (CMP0135), so make may think its
# manual is outdated and call makeinfo, which Eiger lacks. This stand-in just
# creates the (empty) output file. GMP's configure reads MAKEINFO from the
# environment.
mkdir -p "$BUILD"
MAKEINFO="$PWD/$BUILD/makeinfo-stub"
printf '%s\n' '#!/bin/sh' \
  'while [ $# -gt 0 ]; do [ "$1" = -o ] && { : > "$2"; exit 0; }; shift; done' \
  > "$MAKEINFO"
chmod +x "$MAKEINFO"
export MAKEINFO
# GMP builds in a minute, so restart an unfinished one from scratch (before
# configuring: CMake regenerates the scripts in gmp-prefix).
[ -f "$BUILD/deps/lib/libgmp.a" ] || rm -rf "$BUILD/gmp-prefix"

cmake -S . -B "$BUILD" -DCMAKE_BUILD_TYPE=Release \
  -DFREQHORN_DEPENDENCY_JOBS="$JOBS" \
  -DCMAKE_C_COMPILER="$CC" -DCMAKE_CXX_COMPILER="$CXX" \
  -DCMAKE_EXE_LINKER_FLAGS="-static-libstdc++ -static-libgcc -pthread" \
  -DCMAKE_DISABLE_FIND_PACKAGE_OpenMP=ON
# Dependencies first: not every CMakeLists.txt version makes xaihorn wait for them.
for dep in boost gmp z3; do
  if has_target $dep; then
    cmake --build "$BUILD" --target $dep -j"$JOBS"
  fi
done
cmake --build "$BUILD" --target xaihorn -j"$JOBS"

if [ -z "$KEEP_DEP_SOURCES" ]; then
  [ -f "$BUILD/deps/include/boost/version.hpp" ] && rm -rf "$BUILD/boost-prefix"
  [ -f "$BUILD/deps/lib/libgmp.a" ] && rm -rf "$BUILD/gmp-prefix"
  [ -f "$BUILD/run/lib/libz3.a" ] && rm -rf "$BUILD/z3-prefix" "$BUILD/z3-pycache"
  # Reconfigure: CMake now finds the installed libraries and drops the
  # gmp/z3 targets, which would otherwise download everything again.
  cmake -S . -B "$BUILD" > /dev/null
fi

BIN="$BUILD/tools/xai/xaihorn"
ls -l "$BIN"
if command -v ldd >/dev/null 2>&1; then
  ldd "$BIN"
  if ldd "$BIN" | grep -Eq 'libstdc\+\+|libgcc_s|libgomp|libgmp|/user-environment|toolchain-cscs'; then
    echo "warning: $BIN depends on libraries of the build toolchain;" \
         "it may not run outside the uenv/toolchain" >&2
  fi
fi
