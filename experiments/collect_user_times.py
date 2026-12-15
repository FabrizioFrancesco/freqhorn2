#!/usr/bin/env python3
"""Collect the "user" runtime from every *.smt2.out file under a directory.

The last non-empty line of each file is expected to look like:
    user: 7.24 wall: 7.67 CPU: 96% CPU

Usage:
    python3 collect_user_times.py <dir> [-o out.csv]
"""

import argparse
import csv
import re
import sys
from pathlib import Path

USER_RE = re.compile(r"user:\s*([0-9]+(?:\.[0-9]+)?)")


def last_line(path):
    with open(path, "r", errors="replace") as f:
        lines = [l.strip() for l in f if l.strip()]
    return lines[-1] if lines else ""


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", type=Path, help="root directory to scan recursively")
    ap.add_argument("-o", "--output", type=Path, default=Path("user_times.csv"),
                    help="output CSV file (default: user_times.csv)")
    args = ap.parse_args()

    if not args.dir.is_dir():
        sys.exit(f"error: {args.dir} is not a directory")

    rows = []
    for path in sorted(args.dir.rglob("*.smt2.out")):
        m = USER_RE.search(last_line(path))
        if m:
            rows.append((str(path), m.group(1)))
        else:
            print(f"warning: no 'user:' time in last line of {path}", file=sys.stderr)
            rows.append((str(path), ""))

    with open(args.output, "w", newline="") as f:
        w = csv.writer(f)
        w.writerow(["file", "user_time"])
        w.writerows(rows)

    print(f"wrote {len(rows)} rows to {args.output}")


if __name__ == "__main__":
    main()
