#!/usr/bin/env python3
"""Compare the average xaihorn user time per number of hidden layers (results_csv/times_<dataset>.csv,
written by collect_user_times.py) with the SpExplain runtimes in spexplain_data/<dataset>.csv.

Only datasets with a CSV in both folders are plotted. For SpExplain, each method (naive, guide-all,
fix-all, hybrid) is drawn for one network width and one interpolation config. The SpExplain value
is PAR-2 by default: the average time where a timed-out run counts as twice the time limit. With
--metric time, the average over completed runs only ("Time [s]") is used instead. A hollow marker
means that not every SpExplain run at that depth completed.

Writes, into the output folder:
  comparison_<dataset>.png/.pdf  one chart per dataset (log scale)
  comparison.csv                 the plotted values as a table

Examples (from the repository root):
  python3 experiments/plot_spexplain_comparison.py
  python3 experiments/plot_spexplain_comparison.py --config itp_astrong_bstrong --metric time
"""

import argparse
import csv
import os
import re

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator

from plot_avg_runtime_per_layer import (LABELS, SERIES, INK, MUTED, SURFACE, ROOT,
                                        read_times, averages, style, label_ends, save)

METHODS = ["naive", "guide-all", "fix-all", "hybrid"]
METRIC_COLUMN = {"par2": "PAR-2", "time": "Time [s]"}


def read_spexplain(path, width, config, column):
    """{method: [(layers, value, %completed)]} for one width and interpolation config."""
    rows = {}
    timeout = None
    with open(path) as f:
        for row in csv.DictReader(f):
            if int(row["Width"]) != width or row["Experiment Name"] != "%s/%s" % (row["Method"], config):
                continue
            completed = float(row["%Completed"])
            if completed == 0 and row["PAR-2"]:
                timeout = float(row["PAR-2"])
            if not row[column]:
                continue
            rows.setdefault(row["Method"], []).append(
                (int(row["Model Size"]), float(row[column]), completed))
    return {m: sorted(v) for m, v in rows.items()}, timeout


def plot_series(ax, points, color, label):
    xs = [p[0] for p in points]
    ys = [p[1] for p in points]
    ax.plot(xs, ys, color=color, linewidth=2, zorder=3, label=label)
    for x, y, completed in points:
        ax.plot([x], [y], marker="o", markersize=7, zorder=4, linestyle="none",
                color=color if completed >= 100 else SURFACE,
                markeredgecolor=color if completed < 100 else SURFACE,
                markeredgewidth=2)
    return xs, ys


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("--xaihorn", default=os.path.join(ROOT, "results_csv"),
                   help="folder with the times_<dataset>.csv files (default: %(default)s)")
    p.add_argument("--spexplain", default=os.path.join(ROOT, "spexplain_data"),
                   help="folder with the SpExplain <dataset>.csv files (default: %(default)s)")
    p.add_argument("-o", "--out", default=os.path.join(ROOT, "plot_comparison"),
                   help="output folder for the plots (default: %(default)s)")
    p.add_argument("--width", type=int, default=50, help="SpExplain network width (default: %(default)s)")
    p.add_argument("--config", default="itp_aweak_bstrong",
                   help="SpExplain interpolation config (default: %(default)s)")
    p.add_argument("--metric", choices=sorted(METRIC_COLUMN), default="par2",
                   help="SpExplain value to plot (default: %(default)s)")
    args = p.parse_args()
    os.makedirs(args.out, exist_ok=True)

    names = sorted(m.group(1) for m in (re.match(r"(.+)\.csv$", f) for f in os.listdir(args.spexplain))
                   if m and os.path.exists(os.path.join(args.xaihorn, "times_%s.csv" % m.group(1))))
    if not names:
        raise SystemExit("no dataset has a CSV in both %s and %s" % (args.xaihorn, args.spexplain))

    table = []
    for n in names:
        ours = [(k, avg, 100.0) for k, avg, _ in averages(read_times(os.path.join(args.xaihorn, "times_%s.csv" % n)))]
        theirs, timeout = read_spexplain(os.path.join(args.spexplain, "%s.csv" % n),
                                         args.width, args.config, METRIC_COLUMN[args.metric])
        series = [("xaihorn", ours)] + [("SpExplain " + m, theirs[m]) for m in METHODS if m in theirs]

        fig, ax = plt.subplots(figsize=(8.5, 5.6), facecolor=SURFACE)
        ends = []
        for i, (label, points) in enumerate(series):
            xs, ys = plot_series(ax, points, SERIES[i], label)
            ends.append((xs[-1], ys[-1], label))
            table += [(n, label, k, "%.3f" % v, c) for k, v, c in points]
        if timeout and args.metric == "par2":
            ax.axhline(timeout, color=MUTED, linestyle="--", linewidth=1, zorder=1)

        ax.set_yscale("log")
        ax.yaxis.set_major_locator(FixedLocator([1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000]))
        ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: "%g" % v))
        ax.yaxis.set_minor_locator(NullLocator())
        style(ax, "%s: xaihorn vs SpExplain (width %d, %s)" % (LABELS.get(n, n), args.width, args.config),
              sorted({k for _, pts in series for k, _, _ in pts}))
        ax.set_ylabel("average time (s)" if args.metric == "time"
                      else "average time (s), SpExplain as PAR-2", color=MUTED)
        ax.set_xlim(right=ax.get_xlim()[1] + 2.5)
        if timeout and args.metric == "par2":
            ax.set_ylim(top=timeout * 1.6)
            ax.annotate("all runs timed out", (4.5, timeout), xytext=(0, 4), textcoords="offset points",
                        ha="center", color=MUTED, fontsize=8)
        # name only the lines that reach the deepest network; the legend covers the others
        last = max(e[0] for e in ends)
        label_ends(ax, [e for e in ends if e[0] == last])

        handles, labels = ax.get_legend_handles_labels()
        handles.append(Line2D([], [], linestyle="none", marker="o", markersize=7,
                              color=SURFACE, markeredgecolor=MUTED, markeredgewidth=2))
        labels.append("not every run completed")
        ax.legend(handles, labels, frameon=False, labelcolor=INK, fontsize=9, ncol=3,
                  loc="upper center", bbox_to_anchor=(0.5, -0.13))
        save(fig, args.out, "comparison_%s" % n)

    path = os.path.join(args.out, "comparison.csv")
    with open(path, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["dataset", "tool", "layers",
                    "avg_time_s" if args.metric == "time" else "avg_time_s_or_par2", "pct_completed"])
        w.writerows(table)
    print("wrote %s" % path)


if __name__ == "__main__":
    main()
