#!/usr/bin/env bash
# Writes the array-free version of every .smt2 under ../bench_xai_<d>_compact_padding
# into ../bench_xai_<d>_compact_no_arrays/class<c>/ (same file names), using remove_arrays.py.
# <d> is the dataset name, e.g. gtsrb, cifar or mnist; generate the compact padding folder first
# (../preprocessing/gen_bench_xai_nnet.sh <d> compact).
# Runs JOBS conversions in parallel (default: number of cores; up to ~2.2 GB of memory and
# ~5 min each for the 14-layer 3072-input networks). Files already converted are skipped,
# so an interrupted run resumes.
#   JOBS=64 ./gen_bench_xai_no_arrays.sh gtsrb
set -euo pipefail

cd "$(dirname "$0")"

if [ $# -ne 1 ]; then
    echo "usage: $0 <dataset name>" >&2
    exit 1
fi

IN="../bench_xai_$1_compact_padding"
OUT="../bench_xai_$1_compact_no_arrays"
PART="$OUT/.partial"    # files being written, moved to $OUT once complete
JOBS="${JOBS:-$(getconf _NPROCESSORS_ONLN)}"

if [ ! -d "$IN" ]; then
    echo "$IN does not exist: run ../preprocessing/gen_bench_xai_nnet.sh $1 compact first" >&2
    exit 1
fi

convert_one() {
    local file
    file=$(basename "$1")
    # already converted: sort.py has moved it into a class folder
    if [ -n "$(find "$OUT" -path "$PART" -prune -o -name "$file" -print -quit)" ]; then
        return 0
    fi
    python3 remove_arrays.py -o "$PART/$file" "$1"
    mv "$PART/$file" "$OUT/$file"
}
export -f convert_one
export OUT PART

mkdir -p "$PART"
status=0
find "$IN" -name '*.smt2' -print0 \
    | xargs -0 -P "$JOBS" -n 1 bash -c 'set -euo pipefail; convert_one "$1"' _ || status=$?
rm -rf "$PART"

python3 ../preprocessing/sort.py "$OUT"

echo "Generated $(find "$OUT" -name '*.smt2' | wc -l | tr -d ' ') files in $OUT"
if [ $status -ne 0 ]; then
    echo "some conversions failed (see above); run the same command again to retry them" >&2
    exit $status
fi
