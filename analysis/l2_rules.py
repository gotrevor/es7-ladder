#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Split RULES for the refined Pascal split L2(5,6) (docs/HUMAN-P756.md §13).

L2(5,6): a (7,5,6)-free colouring partitions as A1 + A2 + B with A1 (5,5,4)-free, A2 (5,4,5)-free
and B (6,4,6)-free.  A rule is a definable choice of the partition.  Rules tested:

  strip2      B = a Pascal strip of the alpha-statistic of S (any k, both slope labellings, S or
              its mirror), then A2 = a Pascal strip of the (5,5) alpha-statistic of the induced
              colouring on A = S - B (same freedom), A1 = the rest.  "Strip of strip".
  strip2+flipN  the same, allowing N vertices to change class afterwards (any of the 3 classes).
  levels      the cups-caps level partition: B = {longest cup ending here >= 5}, A2 = {= 4},
              A1 = {<= 3} (path conditions hold by the junction argument; gons may fail), and its
              mirror and colour-dual versions.

Sources: --seeds FILE (JSONL/JSON witnesses of size --m), or in-process SAT samples.

    analysis/l2_rules.py --m 25 --seeds data/l1-56-nosplit-all.jsonl
    analysis/l2_rules.py --m 25 --samples 100 --seed 1
"""
import argparse
import itertools
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from split_rules import colourings, strip, mirror, longest  # noqa: E402
from subset_hunt import find_structure  # noqa: E402

PARTS = [(5, 4), (4, 5), (4, 6)]                 # A1, A2, B


def ok(blue, cls):
    return all(find_structure(sorted(c), blue, pa + pb - 4, pa, pb) is None
               for c, (pa, pb) in zip(cls, PARTS))


def strips_on(V, blue, a, b):
    """All Pascal strips of the (a,b) alpha-statistic of the induced colouring on V, as vertex
    sets of V (both labellings, V and its mirror)."""
    V = sorted(V)
    m = len(V)
    sub = {(i, j, k): blue[V[i], V[j], V[k]] for i, j, k in itertools.combinations(range(m), 3)}
    out = []
    for side in (False, True):
        bl = mirror(m, sub) if side else sub
        for lb in ("start", "end"):
            for k in range(1, a + b - 3):
                S = strip(range(m), bl, a, k, lb)
                S = [m - 1 - v for v in S] if side else S
                out.append(frozenset(V[v] for v in S))
    return list(dict.fromkeys(out))


def strip2(m, blue, flips=0):
    V = list(range(m))
    cands = []
    for B in strips_on(V, blue, 5, 6):
        if find_structure(sorted(B), blue, 6, 4, 6) is not None and flips == 0:
            continue
        A = [v for v in V if v not in B]
        for A2 in strips_on(A, blue, 5, 5):
            A1 = frozenset(A) - A2
            cands.append((A1, A2, frozenset(B)))
    for cl in cands:
        if ok(blue, cl):
            return cl, 0
    for d in range(1, flips + 1):
        for cl in cands:
            for vs in itertools.combinations(V, d):
                for tgt in itertools.product(range(3), repeat=d):
                    new = [set(c) for c in cl]
                    for v, t in zip(vs, tgt):
                        for c in new:
                            c.discard(v)
                        new[t].add(v)
                    if ok(blue, new):
                        return new, d
    return None, None


def levels(m, blue):
    out = []
    for side in (False, True):
        bl = mirror(m, blue) if side else blue
        end, start, _, _ = longest(range(m), bl, True)
        for stat in (end, start):
            B = {v for v in range(m) if stat[v] >= 5}
            A2 = {v for v in range(m) if stat[v] == 4}
            A1 = {v for v in range(m) if stat[v] <= 3}
            cl = [A1, A2, B]
            if side:
                cl = [{m - 1 - v for v in c} for c in cl]
            out.append(cl)
    for cl in out:
        if ok(blue, cl):
            return cl
    return None


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--m", type=int, required=True)
    ap.add_argument("--seeds")
    ap.add_argument("--samples", type=int, default=50)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--flips", type=int, default=1)
    ap.add_argument("--out")
    args = ap.parse_args()
    m = args.m
    ts = list(itertools.combinations(range(m), 3))
    if args.seeds:
        txt = open(args.seeds).read()
        recs = [json.loads(txt)] if args.seeds.endswith(".json") else \
            [json.loads(x) for x in txt.splitlines() if x.strip()]
        src = ({t: c == "+" for t, c in zip(ts, r["witness"])} for r in recs if r["n"] == m)
    else:
        src = colourings(5, 6, m, samples=args.samples, seed=args.seed)
    t0 = time.time()
    tot = 0
    res = {"levels": 0, "strip2": 0}
    flipc = {}
    fails = []
    for blue in src:
        tot += 1
        if levels(m, blue) is not None:
            res["levels"] += 1
        cl, d = strip2(m, blue, args.flips)
        if cl is not None:
            if d == 0:
                res["strip2"] += 1
            flipc[d] = flipc.get(d, 0) + 1
        else:
            fails.append("".join("+" if blue[t] else "-" for t in ts))
    rec = {"rung": [5, 6], "m": m, "source": args.seeds or f"sat-sample seed {args.seed}",
           "colourings": tot, "valid": res, "strip2_flips_needed": {str(k): v for k, v in sorted(flipc.items())},
           f"strip2_fail_after_{args.flips}_flips": len(fails), "time": round(time.time() - t0, 1)}
    print(json.dumps(rec), flush=True)
    if args.out:
        rec["fail_witnesses"] = fails[:3]
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
