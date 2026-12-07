#!/bin/sh
# Hand-compiled `-O2 -DNDEBUG` xaihorn, as used for xaihorn_speedup_sweep_XAI.csv
# (see simpEquivClasses_speedup_report_XAI.md, section 1.1).
# Reuses the Z3, GMP and Boost already built by CMake in an existing build
# directory, so CMake is not reconfigured and Z3 is not rebuilt.
#
# Usage: ./build_xaihorn_O2.sh [deps-build-dir] [output-dir]
#   deps-build-dir  default: build      (must contain run/lib/libz3.a, deps/lib/libgmp*.a)
#   output-dir      default: build-O2   (the binary is <output-dir>/xaihorn)
set -e
cd "$(dirname "$0")"

DEPS=${1:-build}
OUT=${2:-build-O2}
# -arch is a macOS-only flag; Linux (e.g. CSCS Eiger) needs -pthread instead.
if [ "$(uname)" = Darwin ]; then
  PLATFORM_OPT="-arch $(uname -m)"
else
  PLATFORM_OPT="-pthread"
fi

for f in "$DEPS/run/lib/libz3.a" "$DEPS/deps/lib/libgmpxx.a" "$DEPS/deps/lib/libgmp.a"; do
  [ -f "$f" ] || { echo "missing $f: build $DEPS with CMake first" >&2; exit 1; }
done

mkdir -p "$OUT"
c++ -std=gnu++14 $PLATFORM_OPT -w -O2 -DNDEBUG \
    -I"$DEPS/include" -Iinclude -I"$DEPS/deps/include" -I"$DEPS/run/include" \
    -c tools/xai/XAIHorn.cpp -o "$OUT/XAIHorn.o"
c++ $PLATFORM_OPT "$OUT/XAIHorn.o" -o "$OUT/xaihorn" \
    "$DEPS/run/lib/libz3.a" "$DEPS/deps/lib/libgmpxx.a" "$DEPS/deps/lib/libgmp.a"

echo "built $OUT/xaihorn"
