#!/usr/bin/env python3
"""Plot a 2D cut of the lemma at counter = 0 dumped by `xaihorn --dump-lemma0`.

The cut varies two input features over [0, 1] (the datasets are min-max scaled)
and fixes every other input to its value in the sample of the .smt2 benchmark.
The region where the formula holds is brown; the dataset points are drawn on
top, one marker per class, filled when the formula holds at the full point
(all its features, not just the two of the cut) and hollow otherwise.

Example:
  xaihorn --expl --expl-seed 3 --dump-lemma0 expl.l0 bench_xai_ha/class0/heart_attack_50x1_s0.smt2
  xaihorn --dump-lemma0 class.l0 bench_xai_ha/class0/heart_attack_50x1_s0.smt2
  python3 experiments/plot_lemma0.py expl.l0 --smt2 bench_xai_ha/class0/heart_attack_50x1_s0.smt2 \\
      --boundary class.l0 --fx 0 --fy 7 --out cut.png
"""
import argparse
import csv
import os
import re
from fractions import Fraction

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import Patch

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CSV = os.path.join(HERE, "..", "preprocessing", "heart_attack", "heart_attack_s100_scaled.csv")
BROWN = "#8b5a2b"
CLASS_COLORS = ["#1f6feb", "#2ca02c", "#9467bd", "#e377c2"]
CLASS_MARKERS = ["o", "^", "s", "D"]


def read_formula(path):
    """Straight-line program: list of (op, args), children before parents."""
    prog = []
    with open(path) as f:
        for line in f:
            tok = line.split()
            if not tok:
                continue
            assert int(tok[0]) == len(prog), "node ids must be consecutive"
            prog.append((tok[1], tok[2:]))
    return prog


def evaluate(prog, inputs):
    """inputs[j] is the value (scalar or array) of input x_j; var 0 is the counter."""
    val = []
    for op, args in prog:
        a = [val[int(i)] for i in args] if op not in ("var", "num") else args
        if op == "var":
            k = int(a[0])
            v = 0.0 if k == 0 else inputs[k - 1]
        elif op == "num":
            v = float(Fraction(a[0]))
        elif op == "true":
            v = True
        elif op == "false":
            v = False
        elif op == "+":
            v = sum(a[1:], a[0])
        elif op == "*":
            v = a[0]
            for x in a[1:]:
                v = v * x
        elif op == "-":
            v = a[0] - sum(a[2:], a[1])
        elif op == "neg":
            v = -a[0]
        elif op == "ite":
            v = np.where(a[0], a[1], a[2])
        elif op == ">=":
            v = a[0] >= a[1]
        elif op == "<=":
            v = a[0] <= a[1]
        elif op == ">":
            v = a[0] > a[1]
        elif op == "<":
            v = a[0] < a[1]
        elif op == "=":
            v = a[0] == a[1]
        elif op == "!=":
            v = a[0] != a[1]
        elif op == "and":
            v = np.logical_and.reduce(np.broadcast_arrays(*a))
        elif op == "or":
            v = np.logical_or.reduce(np.broadcast_arrays(*a))
        elif op == "not":
            v = np.logical_not(a[0])
        else:
            raise ValueError("unknown operator " + op)
        val.append(v)
    return val[-1]


def read_sample(smt2):
    """Values of x_j fixed by the fact of the benchmark (the sample being explained)."""
    sample = {}
    with open(smt2) as f:
        for line in f:
            if "(rule" in line and sample:
                break
            m = re.match(r"\s*\(= x(\d+) (\S+)\)\s*$", line)
            if m:
                sample[int(m.group(1))] = float(m.group(2))
    return [sample[j] for j in range(len(sample))]


def read_dataset(path):
    with open(path) as f:
        rows = list(csv.reader(f))
    header, data = rows[0], np.array([[float(x) for x in r] for r in rows[1:] if r])
    return header[:-1], header[-1], data[:, :-1], data[:, -1].astype(int)


def feature_index(s, names):
    return int(s) if s.isdigit() else names.index(s)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("lemma", help="formula dumped by xaihorn --dump-lemma0")
    ap.add_argument("--smt2", required=True, help="benchmark the formula comes from (gives the fixed inputs)")
    ap.add_argument("--csv", default=DEFAULT_CSV, help="scaled dataset, last column = class")
    ap.add_argument("--fx", default="0", help="feature on the x axis (index or CSV name)")
    ap.add_argument("--fy", default="7", help="feature on the y axis (index or CSV name)")
    ap.add_argument("--boundary", help="optional second formula drawn as a dashed contour "
                    "(e.g. the classification property dumped without --expl)")
    ap.add_argument("--label", default="lemma at counter = 0 holds", help="legend text of the brown region")
    ap.add_argument("--title", default=None)
    ap.add_argument("--res", type=int, default=400, help="grid points per axis")
    ap.add_argument("--out", default="lemma0_cut.png")
    args = ap.parse_args()

    names, class_name, X, y = read_dataset(args.csv)
    sample = read_sample(args.smt2)
    fx, fy = feature_index(args.fx, names), feature_index(args.fy, names)
    prog = read_formula(args.lemma)

    # the 2D cut: every input but fx, fy fixed to the sample
    g = np.linspace(-0.05, 1.05, args.res)
    GX, GY = np.meshgrid(g, g)
    cut = list(sample)
    cut[fx], cut[fy] = GX, GY
    Z = np.broadcast_to(evaluate(prog, cut), GX.shape)

    # the formula at each full data point (padding inputs stay at the sample's 0s)
    full = [X[:, j] if j < X.shape[1] else np.full(len(X), sample[j]) for j in range(len(sample))]
    holds = np.broadcast_to(evaluate(prog, full), y.shape)

    fig, ax = plt.subplots(figsize=(7.5, 6.5))
    ax.contourf(GX, GY, Z.astype(float), levels=[0.5, 1.5], colors=[BROWN], alpha=0.45)
    ax.contour(GX, GY, Z.astype(float), levels=[0.5], colors=[BROWN], linewidths=1.2)
    handles = [Patch(facecolor=BROWN, alpha=0.45, edgecolor=BROWN, label=args.label)]

    if args.boundary:
        B = np.broadcast_to(evaluate(read_formula(args.boundary), cut), GX.shape)
        ax.contour(GX, GY, B.astype(float), levels=[0.5], colors="k", linestyles="--", linewidths=1.2)
        label = "boundary of --boundary formula"
        if B.all() or not B.any():
            label += " (%s on the whole cut)" % ("true" if B.all() else "false")
        handles.append(Line2D([], [], color="k", ls="--", label=label))
        pred = np.broadcast_to(evaluate(read_formula(args.boundary), full), y.shape)
        print("--boundary formula holds at %d/%d data points" % (pred.sum(), len(y)))

    for c in np.unique(y):
        col, mk = CLASS_COLORS[c % len(CLASS_COLORS)], CLASS_MARKERS[c % len(CLASS_MARKERS)]
        for h in (True, False):
            sel = (y == c) & (holds == h)
            ax.scatter(X[sel, fx], X[sel, fy], marker=mk, s=42, linewidths=1.3, edgecolors=col,
                       facecolors=col if h else "none", zorder=3)
        handles.append(Line2D([], [], marker=mk, ls="", color=col, markerfacecolor=col,
                              label="class %d (%d points)" % (c, (y == c).sum())))
    handles.append(Line2D([], [], marker="o", ls="", color="gray", markerfacecolor="none",
                          label="hollow: formula false at the full point"))
    ax.scatter([sample[fx]], [sample[fy]], marker="*", s=320, c="k", edgecolors="w", zorder=4)
    handles.append(Line2D([], [], marker="*", ls="", color="k", markersize=14, label="explained sample"))

    ax.set_xlim(g[0], g[-1])
    ax.set_ylim(g[0], g[-1])
    ax.set_xlabel("x%d: %s" % (fx, names[fx]))
    ax.set_ylabel("x%d: %s" % (fy, names[fy]))
    ax.set_title(args.title or "%s  (other inputs fixed to the sample)" % os.path.basename(args.lemma), fontsize=10)
    ax.legend(handles=handles, loc="upper left", bbox_to_anchor=(1.01, 1), fontsize=8, frameon=False)
    fig.tight_layout()
    fig.savefig(args.out, dpi=150)
    print("formula holds at %d/%d data points; on %.1f%% of the cut" % (holds.sum(), len(y), 100 * Z.mean()))
    print("saved", args.out)


if __name__ == "__main__":
    main()
