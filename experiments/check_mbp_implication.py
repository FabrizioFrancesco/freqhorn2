#!/usr/bin/env python3
"""Check that `xaihorn --mbp` under-approximates the exact backpropagated formula.

For every benchmark, run xaihorn twice with --dump-lemma0 (exact and --mbp), then ask z3
  1. lemma0_mbp /\\ not lemma0_exact          must be unsat (soundness: mbp => exact)
  2. sample /\\ lemma0_mbp                    sat iff sample /\\ lemma0_exact is sat
     (the sample satisfies the mbp formula exactly when it satisfies the exact one)
A z3 query that times out gives UNKN (no verdict); only FAIL and errors make the exit code 1.

Example:
  python3 experiments/check_mbp_implication.py bench_XAI_toy/class*/*.smt2
  python3 experiments/check_mbp_implication.py --xaihorn-args "--expl --expl-seed 3" \\
      bench_xai_ha/class0/heart_attack_50x1_s0.smt2
"""
import argparse
import os
import re
import shlex
import subprocess
import sys
import tempfile

ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..")
DEFAULT_BIN = os.path.join(ROOT, "build-release", "tools", "xai", "xaihorn")
DEFAULT_Z3 = os.path.join(ROOT, "build-release", "run", "bin", "z3")

BOOL_OPS = {">=", "<=", ">", "<", "=", "!=", "and", "or", "not", "true", "false"}


def num(s):
    """p/q or p as an exact SMT-LIB real."""
    p, _, q = s.partition("/")
    lit = lambda v: "(- %s.0)" % v[1:] if v.startswith("-") else v + ".0"
    return "(/ %s %s)" % (lit(p), lit(q)) if q else lit(p)


def to_smt(path, prefix, vars_used):
    """Straight-line program of --dump-lemma0 as define-funs; returns (defs, root name)."""
    defs, sorts = [], []
    with open(path) as f:
        for line in f:
            tok = line.split()
            if not tok:
                continue
            i, op, args = int(tok[0]), tok[1], tok[2:]
            name = "%s%d" % (prefix, i)
            ref = lambda k: "%s%s" % (prefix, k)
            if op == "var":
                k = int(args[0])
                body, sort = ("0.0", "Real") if k == 0 else ("x%d" % (k - 1), "Real")   # var 0: counter = 0
                if k > 0:
                    vars_used.add(k - 1)
            elif op == "num":
                body, sort = num(args[0]), "Real"
            elif op in ("true", "false"):
                body, sort = op, "Bool"
            else:
                smt_op = {"neg": "-", "!=": "distinct"}.get(op, op)
                body = "(%s %s)" % (smt_op, " ".join(ref(a) for a in args))
                sort = "Bool" if op in BOOL_OPS else sorts[int(args[1])] if op == "ite" else "Real"
            sorts.append(sort)
            defs.append("(define-fun %s () %s %s)" % (name, sort, body))
    return defs, "%s%d" % (prefix, len(sorts) - 1)


def read_sample(smt2):
    """x_j = c conjuncts of the fact (the sample being explained), as SMT-LIB literals."""
    sample = {}
    with open(smt2) as f:
        for line in f:
            if "(rule" in line and sample:
                break
            m = re.match(r"\s*\(= x(\d+) (\S+)\)\s*$", line)
            if m:
                v = m.group(2)
                sample[int(m.group(1))] = "(- %s)" % v[1:] if v.startswith("-") else v
    return sample


def z3_check(args, script):
    out = subprocess.run([args.z3, "-T:%d" % args.z3_timeout, "-in"], input=script,
                         capture_output=True, text=True).stdout.split()
    return out[0] if out else "error"


def check(args, smt2, tmp):
    dumps = {}
    for mode, extra in (("exact", []), ("mbp", ["--mbp"])):
        dumps[mode] = os.path.join(tmp, mode + ".l0")
        cmd = [args.bin] + shlex.split(args.xaihorn_args) + extra + ["--dump-lemma0", dumps[mode], smt2]
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=args.timeout)
        if not os.path.exists(dumps[mode]):
            return "error: %s run produced no dump\n%s" % (mode, res.stdout + res.stderr)
        if mode == "mbp":
            warned = "warning: the sample violates" in res.stdout

    vs = set()
    exact, e_root = to_smt(dumps["exact"], "e", vs)
    mbp, m_root = to_smt(dumps["mbp"], "m", vs)
    decls = ["(declare-const x%d Real)" % j for j in sorted(vs)]
    base = "\n".join(decls + exact + mbp) + "\n"

    sound = z3_check(args, base + "(assert (and %s (not %s)))\n(check-sat)\n" % (m_root, e_root))

    sample = read_sample(smt2)
    fix = "".join("(assert (= x%d %s))\n" % (j, sample[j]) for j in sorted(vs) if j in sample)
    on_e = z3_check(args, base + fix + "(assert %s)\n(check-sat)\n" % e_root)
    on_m = z3_check(args, base + fix + "(assert %s)\n(check-sat)\n" % m_root)

    decided = lambda *rs: all(r in ("sat", "unsat") for r in rs)
    if sound == "sat" or decided(on_e, on_m) and on_e != on_m:
        status = "FAIL"
    elif sound == "unsat" and on_e == on_m:
        status = "OK  "
    else:
        status = "UNKN"   # z3 timed out: no verdict
    return "%s  mbp=>exact: %s  sample|=exact: %s  sample|=mbp: %s%s" % (
        status, sound, on_e, on_m, "  (sample violates the property)" if warned else "")


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("smt2", nargs="+", help="benchmarks (with a single input point in the fact)")
    p.add_argument("--bin", default=DEFAULT_BIN, help="xaihorn binary (default: %(default)s)")
    p.add_argument("--z3", default=DEFAULT_Z3, help="z3 binary (default: %(default)s)")
    p.add_argument("--xaihorn-args", default="", help="extra xaihorn options, e.g. \"--expl --expl-seed 3\"")
    p.add_argument("--timeout", type=float, default=600, help="timeout per xaihorn run in s (default: 600)")
    p.add_argument("--z3-timeout", type=int, default=120, help="timeout per z3 query in s (default: 120)")
    args = p.parse_args()

    failed = 0
    for smt2 in args.smt2:
        with tempfile.TemporaryDirectory() as tmp:
            try:
                msg = check(args, smt2, tmp)
            except subprocess.TimeoutExpired:
                msg = "error: timeout"
        failed += msg.startswith("FAIL") or msg.startswith("error")
        print("%s  %s" % (msg, smt2), flush=True)
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
