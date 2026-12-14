#!/usr/bin/env bash
# Generates one .smt2 per (network, sample) pair of the dataset folder <d> (e.g. gtsrb, cifar):
#   ../bench_xai_<d>/class<c>/<net>_s<i>.smt2                  (default: every layer padded)
#   ../bench_xai_<d>_compact_padding/class<c>/<net>_s<i>.smt2  (with "compact")
# for every <d>/*.nnet and every sample index i in SAMPLES. Sample i is on line i+2 of the
# single <d>/*.csv (line 1 is the header); SAMPLES defaults to every row.
# The last CSV column is the class and is passed as which_class;
# the features are zero-padded up to the network's maximum layer size.
# Runs JOBS conversions in parallel (default: number of cores; ~1.3 GB of memory each for
# 3072-input networks). Files already generated are skipped, so an interrupted run resumes.
#   SAMPLES="0 3 7" JOBS=16 ./gen_bench_xai_nnet.sh gtsrb compact
set -euo pipefail

cd "$(dirname "$0")"

if [ $# -lt 1 ] || [ $# -gt 2 ] || [ ! -d "$1" ] || { [ $# -eq 2 ] && [ "$2" != "compact" ]; }; then
    echo "usage: $0 <dataset folder> [compact]" >&2
    exit 1
fi

DATA="${1%/}"
MODE="${2:-}"
csvs=("$DATA"/*.csv)
if [ ${#csvs[@]} -ne 1 ] || [ ! -f "${csvs[0]}" ]; then
    echo "expected exactly one .csv in $DATA" >&2
    exit 1
fi
CSV="${csvs[0]}"
OUT="../bench_xai_$(basename "$DATA")"
[ "$MODE" = "compact" ] && OUT="${OUT}_compact_padding"
PART="$OUT/.partial"    # files being written, moved to $OUT once complete
SAMPLES="${SAMPLES:-$(seq 0 $(( $(wc -l < "$CSV") - 2 )))}"
JOBS="${JOBS:-$(getconf _NPROCESSORS_ONLN)}"

gen_one() {
    local nnet=$1 i=$2
    local file="$(basename "$nnet" .nnet)_s${i}.smt2"
    # already generated: sort.py has moved it into a class folder
    if [ -n "$(find "$OUT" -path "$PART" -prune -o -name "$file" -print -quit)" ]; then
        return 0
    fi
    local mls row cls sample
    mls=$(awk -F, '!/^\/\// {print $4; exit}' "$nnet")
    row=$(awk -v n=$((i+2)) 'NR==n {print; exit}' "$CSV" | tr -d '\r')
    if [ -z "$row" ]; then
        echo "no sample $i in $CSV" >&2
        return 1
    fi
    cls=${row##*,}
    sample=$(echo "${row%,*}" | awk -F, -v n="$mls" '{s=$0; for (k=NF; k<n; k++) s=s",0"; print s}')
    python3 nnet2smt_tie_break.py "$nnet" "$PART/$file" "$cls" "$sample" $MODE
    mv "$PART/$file" "$OUT/$file"
    echo "$file"
}
export -f gen_one
export CSV OUT PART MODE

mkdir -p "$PART"
status=0
for nnet in "$DATA"/*.nnet; do
    for i in $SAMPLES; do
        echo "$nnet $i"
    done
done | xargs -P "$JOBS" -n 2 bash -c 'set -euo pipefail; gen_one "$@"' _ || status=$?
rm -rf "$PART"

# move every file into $OUT/class<c>/, by the class its query encodes
python3 sort.py "$OUT"

echo "Generated $(find "$OUT" -name '*.smt2' | wc -l | tr -d ' ') files in $OUT"
if [ $status -ne 0 ]; then
    echo "some conversions failed (see above); run the same command again to retry them" >&2
    exit $status
fi
