#!/bin/sh

# Call counts and timings (xaihorn --profile) for every benchmark of bench_xai_synth
# (both classes), run JOBS at a time. Full reports go to profile_synth.txt, one summary
# line per benchmark to profile_synth_summary.txt. Per-run time limit (seconds): TIMEOUT.

DIR="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$DIR/.." && pwd)"
BIN="${XAIHORN:-$ROOT/build/tools/xai/xaihorn}"
BENCH="$ROOT/bench_xai_synth"
OUT="$DIR/profile_synth.txt"
SUM="$DIR/profile_synth_summary.txt"
TIMEOUT="${TIMEOUT:-90}"
JOBS="${JOBS:-6}"
TMP="$(mktemp -d)"

if [ ! -x "$BIN" ]; then
  echo "xaihorn binary not found: $BIN" >&2
  exit 1
fi

export BIN TIMEOUT TMP
find "$BENCH" -name "*.smt2" | xargs -P "$JOBS" -n 1 sh -c '
  f="$1"; cls=$(basename "$(dirname "$f")")
  {
    echo "######## $cls/$(basename "$f")"
    perl -e "alarm shift; exec @ARGV" "$TIMEOUT" "$BIN" --profile "$f" 2>&1 >/dev/null |
      grep -v "^INV SYN ROUND\|^$"
    echo
  } > "$TMP/$cls-$(basename "$f").txt"' _

# order: class, then width, then layers
ls "$TMP" | awk -F'[_x-]' '{ print $1, $3, $4, $0 }' | sort -k1,1 -k2,2n -k3,3n |
  cut -d' ' -f4 | while read -r f; do cat "$TMP/$f"; done > "$OUT"
rm -rf "$TMP"

# one line per benchmark; empty fields mean the run hit the time limit
awk '
  function flush() {
    if (name == "") return
    if (wall == "") wall = "TIMEOUT"
    printf "%-26s %9s %9s %9s %9s %9s %9s %9s %9s %6s\n", name, wall, q + t + f, f, t, find,
           rew, build, bp, (wall + 0 > 0 ? sprintf("%.1f", 100 * (q + t + f) / wall) : "-")
  }
  BEGIN {
    printf "%-26s %9s %9s %9s %9s %9s %9s %9s %9s %6s\n", "benchmark", "wall s", "simpEC s",
           "fact s", "trans s", "find s", "rewrite s", "build s", "backprop", "simpEC%"
  }
  /^########/ { flush(); name = $2; wall = ""; q = t = f = find = rew = build = bp = 0 }
  /^== profile/ { gsub(/[^0-9.]/, "", $5); wall = $5 }
  /^invSyn: simpEquivClasses \(query\)/ { q = $(NF-2) }
  /^invSyn: simpEquivClasses \(trans\)/ { t = $(NF-2) }
  /^invSyn: simpEquivClasses \(fact\)/  { f = $(NF-2) }
  /^simpEquivClasses: find hard var/    { find = $(NF-2) }
  /^simpEquivClasses: rewrite/          { rew = $(NF-2) }
  /^simpEquivClasses: build classes/    { build = $(NF-2) }
  /^processFact: (preimage|BackwardRewriter)/ { bp += $(NF-2) }
  END { flush() }
' "$OUT" > "$SUM"
cat "$SUM"
