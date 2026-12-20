#!/usr/bin/env python3
"""Plot the average user runtime per number of hidden layers from the CSVs in results_csv/
(written by collect_user_times.py, one times_<dataset>.csv per dataset).

Writes, into the output folder:
  avg_runtime_per_layer.png/.pdf            every dataset in one chart (log scale)
  avg_runtime_per_layer_<dataset>.png/.pdf  one chart per dataset (linear scale)
  avg_runtime_per_layer.csv                 the plotted averages as a table

Examples (from the repository root):
  python3 experiments/plot_avg_runtime_per_layer.py
  python3 experiments/plot_avg_runtime_per_layer.py results_csv -o plots_csv
"""

import argparse
import csv
import os
import re
from collections import defaultdict

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FuncFormatter, NullLocator

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# results_ha/class0/heart_attack_50x3_s17.smt2.out -> 3 hidden layers
NAME = re.compile(r"x(?P<layers>\d+)_s\d+\.smt2\.out$")

LABELS = {"ha": "Heart attack", "obesity": "Obesity", "mnist": "MNIST",
          "cifar": "CIFAR", "gtsrb": "GTSRB"}
# fixed order, so a dataset keeps its color in every chart
ORDER = ["ha", "obesity", "mnist", "cifar", "gtsrb"]
SERIES = ["#2a78d6", "#eb6834", "#1baf7a", "#eda100", "#e87ba4", "#008300", "#6250d6", "#e34948"]
INK = "#0b0b0b"
MUTED = "#898781"
GRID = "#e1e0d9"
AXIS = "#c3c2b7"
SURFACE = "#fcfcfb"


def read_times(path):
    """{layers: [user times]} for one times_<dataset>.csv; rows without a time are skipped."""
    times = defaultdict(list)
    with open(path) as f:
        for row in csv.DictReader(f):
            m = NAME.search(row["file"])
            if m and row["user_time"].strip():
                times[int(m.group("layers"))].append(float(row["user_time"]))
    return times


def averages(times):
    return [(k, sum(times[k]) / len(times[k]), len(times[k])) for k in sorted(times)]


def style(ax, title, layers):
    ax.set_facecolor(SURFACE)
    ax.set_title(title, loc="left", color=INK, fontsize=11)
    ax.set_xlabel("hidden layers", color=MUTED)
    ax.set_ylabel("average user time (s)", color=MUTED)
    ax.xaxis.set_major_locator(FixedLocator(layers))
    ax.set_xlim(min(layers) - 0.5, max(layers) + 0.5)
    ax.grid(axis="y", which="major", color=GRID, linewidth=0.8)
    ax.set_axisbelow(True)
    ax.tick_params(colors=MUTED, length=0)
    for side in ("top", "right", "left"):
        ax.spines[side].set_visible(False)
    ax.spines["bottom"].set_color(AXIS)


def line(ax, points, color, label=None):
    xs = [p[0] for p in points]
    ys = [p[1] for p in points]
    ax.plot(xs, ys, color=color, linewidth=2, marker="o", markersize=7,
            markeredgecolor=SURFACE, markeredgewidth=2, zorder=3, label=label)
    return xs, ys


def label_ends(ax, ends, gap=12):
    """Name each line at its last point, pushing labels apart vertically so they do not overlap."""
    to_px = ax.transData.transform
    placed = []
    for x, y, text in sorted(ends, key=lambda e: to_px((e[0], e[1]))[1]):
        py = to_px((x, y))[1]
        same_x = [q for qx, q in placed if qx == x]
        if same_x and py - same_x[-1] < gap:
            py = same_x[-1] + gap
        placed.append((x, py))
        ax.annotate(text, (x, y), xytext=(10, py - to_px((x, y))[1]), textcoords="offset points",
                    va="center", color=INK, fontsize=9)


def save(fig, out_dir, name):
    fig.tight_layout()
    for ext in ("png", "pdf"):
        path = os.path.join(out_dir, "%s.%s" % (name, ext))
        fig.savefig(path, dpi=200, facecolor=SURFACE)
        print("wrote %s" % path)
    plt.close(fig)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("csv_dir", nargs="?", default=os.path.join(ROOT, "results_csv"),
                   help="folder with the times_<dataset>.csv files (default: %(default)s)")
    p.add_argument("-o", "--out", default=os.path.join(ROOT, "plots_csv"),
                   help="output folder for the plots (default: %(default)s)")
    args = p.parse_args()
    os.makedirs(args.out, exist_ok=True)

    data = {}
    for fname in os.listdir(args.csv_dir):
        m = re.match(r"times_(.+)\.csv$", fname)
        if m:
            data[m.group(1)] = averages(read_times(os.path.join(args.csv_dir, fname)))
    names = sorted(data, key=lambda n: (ORDER.index(n) if n in ORDER else len(ORDER), n))
    colors = {n: SERIES[i % len(SERIES)] for i, n in enumerate(names)}

    # 1) every dataset in one chart: runtimes differ by orders of magnitude, so log scale
    fig, ax = plt.subplots(figsize=(8, 4.8), facecolor=SURFACE)
    ends = []
    for n in names:
        xs, ys = line(ax, data[n], colors[n], LABELS.get(n, n))
        ends.append((xs[-1], ys[-1], LABELS.get(n, n)))
    ax.set_yscale("log")
    ax.yaxis.set_major_locator(FixedLocator([0.5, 1, 2, 5, 10, 20, 50, 100, 200, 500, 1000]))
    ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: "%g" % v))
    ax.yaxis.set_minor_locator(NullLocator())
    style(ax, "Average xaihorn user time by number of hidden layers",
          sorted({k for n in names for k, _, _ in data[n]}))
    ax.set_xlim(right=ax.get_xlim()[1] + 1.5)
    label_ends(ax, ends)
    ax.legend(frameon=False, labelcolor=INK, fontsize=9)
    save(fig, args.out, "avg_runtime_per_layer")

    # 2) one chart per dataset, linear scale
    for n in names:
        fig, ax = plt.subplots(figsize=(7, 4.2), facecolor=SURFACE)
        xs, ys = line(ax, data[n], colors[n])
        style(ax, "%s: average user time by number of hidden layers" % LABELS.get(n, n), xs)
        top = max(ys)
        ax.annotate("%.1f s" % ys[-1], (xs[-1], ys[-1]), xytext=(0, 10), textcoords="offset points",
                    ha="center", color=INK, fontsize=10)
        ax.set_ylim(0, top * 1.15)
        save(fig, args.out, "avg_runtime_per_layer_%s" % n)

    # 3) the plotted numbers as a table
    table = os.path.join(args.out, "avg_runtime_per_layer.csv")
    with open(table, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["dataset", "layers", "avg_user_time_s", "samples"])
        for n in names:
            for k, avg, cnt in data[n]:
                w.writerow([n, k, "%.3f" % avg, cnt])
    print("wrote %s" % table)


if __name__ == "__main__":
    main()
