#!/bin/sh
# Debug build of freqhorn2 (includes xaihorn) into build-debug/.
set -e
cd "$(dirname "$0")"

cmake -S . -B build-debug -DCMAKE_BUILD_TYPE=Debug
cmake --build build-debug -j3
