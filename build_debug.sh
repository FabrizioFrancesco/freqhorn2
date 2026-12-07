#!/bin/sh
# Debug build of freqhorn2 (includes xaihorn) into build-debug/.
# BUILD_JOBS sets the parallel compile jobs (default 3).
set -e
cd "$(dirname "$0")"

cmake -S . -B build-debug -DCMAKE_BUILD_TYPE=Debug -DFREQHORN_DEPENDENCY_JOBS=${BUILD_JOBS:-3}
cmake --build build-debug -j${BUILD_JOBS:-3}
