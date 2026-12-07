#!/bin/sh
# Runs the three xaihorn binaries (Release, Debug, hand-compiled -O2) on every
# heart-attack benchmark, writes one CSV row per run, and plots the PAR2
# average runtime per layer.
#
# Build the binaries first:
#   ./build_release.sh      -> build-release/tools/xai/xaihorn
#   ./build_debug.sh        -> build-debug/tools/xai/xaihorn
#   ./build_xaihorn_O2.sh   -> build-O2/xaihorn
#
# Settings (environment variables):
#   TIMEOUT  wall-clock limit per run in seconds (default 60). PAR2 counts a
#            timeout or a crash as 2*TIMEOUT.
#   JOBS     runs in parallel (default 1). More than 1 inflates wall times.
#   SAMPLES  max samples per (class, layer), e.g. 8 (default: all 50).
#   OUT      output directory (default results_ha).
#
# Example: TIMEOUT=60 JOBS=2 SAMPLES=8 ./run_experiments.sh
#
# Outputs, in $OUT:
#   runtimes.csv         one row per (binary, file); rows already present are
#                        skipped, so an interrupted run can be resumed
#   par2_per_layer.csv   PAR2 average per (binary, layer)
#   par2_per_layer.png   the plot
#
# Only plot an existing runtimes.csv: ./run_experiments.sh --plot-only
set -e
cd "$(dirname "$0")"

export TIMEOUT=${TIMEOUT:-60}
export JOBS=${JOBS:-1}
export SAMPLES=${SAMPLES:-0}
export OUT=${OUT:-results_ha}
export PLOT_ONLY=0
[ "$1" = "--plot-only" ] && PLOT_ONLY=1

exec python3 - <<'EOF'
import csv, os, re, signal, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime
from pathlib import Path

BINARIES = [  # (name, path, build script)
    ("release", "build-release/tools/xai/xaihorn", "build_release.sh"),
    ("debug",   "build-debug/tools/xai/xaihorn",   "build_debug.sh"),
    ("O2",      "build-O2/xaihorn",                "build_xaihorn_O2.sh"),
]
TIMEOUT = float(os.environ["TIMEOUT"])
JOBS = int(os.environ["JOBS"])
SAMPLES = int(os.environ["SAMPLES"])
OUT = Path(os.environ["OUT"])
CSV = OUT / "runtimes.csv"
FIELDS = ["binary", "layers", "class", "sample", "file", "wall_s", "status",
          "exit_code", "timeout_s", "finished_at"]

def benchmarks():
    pat = re.compile(r"heart_attack_\d+x(\d+)_s(\d+)\.smt2$")
    found = []
    for f in Path("bench_xai_ha").glob("class*/*.smt2"):
        m = pat.search(f.name)
        if m:
            found.append((int(m[1]), f.parent.name, int(m[2]), f))
    found.sort()
    if SAMPLES > 0:
        kept, seen = [], {}
        for b in found:
            key = (b[0], b[1])
            seen[key] = seen.get(key, 0) + 1
            if seen[key] <= SAMPLES:
                kept.append(b)
        found = kept
    return found

def run(binary, path, bench):
    layers, cls, sample, f = bench
    start = time.monotonic()
    p = subprocess.Popen([path, str(f)], stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL, start_new_session=True)
    try:
        code = p.wait(timeout=TIMEOUT)
        status = "ok" if code == 0 else "error"
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.wait()
        code, status = "", "timeout"
    wall = time.monotonic() - start
    return {"binary": binary, "layers": layers, "class": cls,
            "sample": f"s{sample}", "file": str(f), "wall_s": f"{wall:.3f}",
            "status": status, "exit_code": code, "timeout_s": TIMEOUT,
            "finished_at": datetime.now().strftime("%H:%M:%S")}

def run_all():
    missing = [(p, s) for _, p, s in BINARIES if not os.access(p, os.X_OK)]
    if missing:
        for p, s in missing:
            print(f"missing {p}: run ./{s} first", file=sys.stderr)
        sys.exit(1)

    OUT.mkdir(parents=True, exist_ok=True)
    done = set()
    if CSV.exists():
        with open(CSV) as fh:
            done = {(r["binary"], r["file"]) for r in csv.DictReader(fh)}
    # Interleave binaries file by file, so that all three see the same load.
    todo = [(name, path, b) for b in benchmarks() for name, path, _ in BINARIES
            if (name, str(b[3])) not in done]
    print(f"{len(todo)} runs to do ({len(done)} already in {CSV}), "
          f"timeout {TIMEOUT:g} s, {JOBS} job(s)", flush=True)

    new = not CSV.exists()
    with open(CSV, "a", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=FIELDS)
        if new:
            w.writeheader()
        with ThreadPoolExecutor(max_workers=JOBS) as pool:
            futures = [pool.submit(run, *t) for t in todo]
            for i, fut in enumerate(as_completed(futures), 1):
                r = fut.result()
                w.writerow(r)
                fh.flush()
                print(f"[{i}/{len(todo)}] {r['binary']:7} {r['file']}: "
                      f"{r['wall_s']} s {r['status']}", flush=True)

def par2_and_plot():
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    with open(CSV) as fh:
        rows = list(csv.DictReader(fh))
    par2, unsolved = {}, {}
    for r in rows:
        t = float(r["wall_s"]) if r["status"] == "ok" else 2 * float(r["timeout_s"])
        key = (r["binary"], int(r["layers"]))
        par2.setdefault(key, []).append(t)
        unsolved[key] = unsolved.get(key, 0) + (r["status"] != "ok")

    with open(OUT / "par2_per_layer.csv", "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(["binary", "layers", "runs", "unsolved", "par2_s"])
        for (b, l), ts in sorted(par2.items()):
            w.writerow([b, l, len(ts), unsolved[(b, l)], f"{sum(ts)/len(ts):.3f}"])

    colors = {"release": "#2a78d6", "debug": "#eb6834", "O2": "#1baf7a"}
    labels = {"release": "Release (CMake)", "debug": "Debug (CMake)",
              "O2": "-O2 -DNDEBUG (by hand)"}
    ink, muted, grid = "#0b0b0b", "#52514e", "#e4e3df"
    fig, ax = plt.subplots(figsize=(8, 4.8), dpi=150)
    fig.patch.set_facecolor("#fcfcfb")
    ax.set_facecolor("#fcfcfb")
    ymax = max(sum(ts) / len(ts) for ts in par2.values())
    labelled = []  # y of end labels already drawn, to skip overlapping ones
    for name, _, _ in BINARIES:
        pts = sorted((l, sum(ts) / len(ts)) for (b, l), ts in par2.items() if b == name)
        if not pts:
            continue
        xs, ys = zip(*pts)
        ax.plot(xs, ys, color=colors[name], linewidth=2, marker="o", markersize=6,
                markeredgecolor="#fcfcfb", markeredgewidth=1.5, label=labels[name])
        if all(abs(ys[-1] - y) > 0.04 * ymax for y in labelled):
            ax.annotate(f"{ys[-1]:.1f} s", (xs[-1], ys[-1]), xytext=(6, 0),
                        textcoords="offset points", va="center", fontsize=9, color=ink)
            labelled.append(ys[-1])
    timeouts = {float(r["timeout_s"]) for r in rows}
    t = timeouts.pop() if len(timeouts) == 1 else None
    if t:
        ax.axhline(2 * t, color=muted, linewidth=1, linestyle=(0, (4, 3)))
        ax.annotate("all runs unsolved (2 × timeout)", (0, 2 * t),
                    xycoords=("axes fraction", "data"), xytext=(4, 4),
                    textcoords="offset points", fontsize=8, color=muted)
    ax.set_title("xaihorn on heart-attack benchmarks: PAR2 average per layer"
                 + (f" (timeout {t:g} s)" if t else ""), loc="left",
                 fontsize=11, color=ink)
    ax.set_xlabel("hidden layers", color=muted)
    ax.set_ylabel("PAR2 average runtime (s)", color=muted)
    ax.set_xticks(sorted({l for _, l in par2}))
    ax.set_ylim(bottom=0)
    ax.grid(axis="y", color=grid, linewidth=0.8)
    ax.set_axisbelow(True)
    for s in ("top", "right"):
        ax.spines[s].set_visible(False)
    for s in ("left", "bottom"):
        ax.spines[s].set_color(grid)
    ax.tick_params(colors=muted, labelsize=9)
    ax.legend(frameon=False, fontsize=9, labelcolor=ink)
    fig.tight_layout()
    fig.savefig(OUT / "par2_per_layer.png", facecolor=fig.get_facecolor())
    print(f"wrote {OUT/'par2_per_layer.csv'} and {OUT/'par2_per_layer.png'}")

if os.environ["PLOT_ONLY"] != "1":
    run_all()
par2_and_plot()
EOF
