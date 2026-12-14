#!/usr/bin/env bash
# Generates the three GTSRB benchmark folders from gtsrb/*.nnet and gtsrb/gtsrb_s100_scaled.csv:
#   ../bench_xai_gtsrb_compact_padding   samples SAMPLES (default: all 100)
#   ../bench_xai_gtsrb_compact_no_arrays the same files without arrays
#   ../bench_xai_gtsrb                   samples SAMPLES_FULL (default: 0); every layer is padded
#                                        to 3072x3072, ~1.2-6 GB per file, ~42 GB per sample
#                                        (SAMPLES_FULL= skips it)
# JOBS (default: number of cores) is passed to both generators; rerun to resume.
set -euo pipefail

cd "$(dirname "$0")"

./gen_bench_xai_nnet.sh gtsrb compact
../encoding_no_arrays/gen_bench_xai_no_arrays.sh gtsrb
if [ -n "${SAMPLES_FULL-0}" ]; then
    SAMPLES="${SAMPLES_FULL-0}" ./gen_bench_xai_nnet.sh gtsrb
fi
