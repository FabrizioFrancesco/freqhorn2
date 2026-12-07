#!/bin/sh
# Release build of freqhorn2 (all targets) into build-release/.
# BUILD_JOBS sets the parallel compile jobs (default 3).
set -e
cd "$(dirname "$0")"

cmake -S . -B build-release -DCMAKE_BUILD_TYPE=Release -DFREQHORN_DEPENDENCY_JOBS=${BUILD_JOBS:-3}
cmake --build build-release -j${BUILD_JOBS:-3}
