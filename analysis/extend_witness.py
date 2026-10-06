#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Can a fixed (k,a,b)-free colouring on m vertices be extended to n > m vertices, keeping every
old triple?  (docs/HUMAN-P756.md §8: do the L1(5,6) counterexamples reach P(7,5,6) at 26?)

One CNF for n vertices (no red a-path, no blue b-path, no weak k-gon; `l1_verify.forbid`), then
for every placement of the n-m new vertices among the n positions, one incremental solve under
assumptions fixing the old triples.  SAT = a counterexample to P(k,a,b) on n vertices (saved).

    analysis/extend_witness.py 7 5 6 26 data/l1-56-nosplit-1.json [more.json ...] --cap 300
"""
import argparse
import itertools
import json
import os
import sys
import time

from pysat.solvers import Solver

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from l1_verify import CNF, forbid  # noqa: E402


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("k", type=int)
    ap.add_argument("a", type=int)
    ap.add_argument("b", type=int)
    ap.add_argument("n", type=int)
    ap.add_argument("witnesses", nargs="+")
    ap.add_argument("--cap", type=float, default=300)
    ap.add_argument("--out")
    args = ap.parse_args()
    if args.cap > 600:
        sys.exit("extend_witness: <= 600 s per call (shared machine)")
    t0 = time.time()
    F = CNF(args.n)
    forbid(F, args.k, args.a, args.b)
    s = Solver(name="cadical153", bootstrap_with=F.cl)
    for path in args.witnesses:
        with open(path) as fh:
            w = json.load(fh)
        m = w["n"]
        old = {t: c == "+" for t, c in zip(itertools.combinations(range(m), 3), w["witness"])}
        tried = sat = 0
        done = True
        for new in itertools.combinations(range(args.n), args.n - m):
            if time.time() - t0 > args.cap:
                done = False
                break
            keep = [v for v in range(args.n) if v not in new]       # keep[i] = image of old i
            assum = [F.O[keep[i], keep[j], keep[l]] * (1 if c else -1)
                     for (i, j, l), c in old.items()]
            tried += 1
            if s.solve(assumptions=assum):
                sat += 1
                mod = set(x for x in s.get_model() if x > 0)
                wit = "".join("+" if F.O[t] in mod else "-" for t in sorted(F.O))
                rec = {"k": args.k, "a": args.a, "b": args.b, "n": args.n, "sig_span": 2,
                       "gon": "convex", "witness": wit, "from": path, "new": list(new)}
                with open(path.replace(".json", f"-ext{args.n}.json"), "w") as fh:
                    json.dump(rec, fh)
                break
        rec = {"rung": [args.k, args.a, args.b], "n": args.n, "witness": path, "m": m,
               "placements_tried": tried, "complete": done, "result": "SAT" if sat else
               ("UNSAT" if done else "TIMEOUT"), "time": round(time.time() - t0, 1)}
        print(json.dumps(rec), flush=True)
        if args.out:
            with open(args.out, "a") as fh:
                fh.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
