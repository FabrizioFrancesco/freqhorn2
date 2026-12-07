#!/bin/sh
# Release build of freqhorn2 (all targets) into build-release/.
set -e
cd "$(dirname "$0")"

cmake -S . -B build-release -DCMAKE_BUILD_TYPE=Release
cmake --build build-release -j3
