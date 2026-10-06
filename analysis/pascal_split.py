#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""First-diagonal Pascal split: test the decomposition conjecture L1 on solver-found colourings
(docs/HUMAN-P756.md §3).

First diagonal: rungs (k, a, b) with k = a + b - 4.  Their only gon type is (a-1, b-1), and the
ETV threshold obeys Pascal: N(k,a,b) = N(k-1,a,b-1) + N(k-1,a-1,b), both summands again on the
first diagonal.  L1(a,b) says every 2-colouring with no red a-path, no blue b-path and no weak
(a-1,b-1)-gon splits its vertices as A + B with

    A free of (red a,   blue b-1, weak (a-1, b-2)-gon)   -- the rung (k-1, a, b-1)
    B free of (red a-1, blue b,   weak (a-2, b-1)-gon)   -- the rung (k-1, a-1, b)

L1 for all a, b (bases a = 3 or b = 3 are cups-caps) gives the first-diagonal ETV statement for
2-colourings by induction, P(7,5,6) included.  This driver only TESTS it: it draws colourings of
the rung on m vertices from `./es7 solve --sig none` (a random cube per seed for diversity) and
searches a split by CEGAR (pysat): a SAT solver proposes A, an exact DP finds a forbidden
structure inside A or inside B, and the clause excluding it is added.

    analysis/pascal_split.py 5 6 --m 25 --seeds 1-10 [--out data/X.jsonl]

Prints one JSON line per colouring: result SPLIT (with A) or NOSPLIT (L1 fails on it: a
counterexample to the conjecture, re-checkable from the stored witness).
"""
import argparse
import itertools
import json
import os
import random
import subprocess
import sys

from pysat.card import CardEnc, EncType  # noqa: F401  (kept for symmetric use with subset_hunt)
from pysat.solvers import Solver

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from subset_hunt import find_structure  # noqa: E402

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ES7 = os.path.join(HERE, "es7")


def colouring(k, a, b, m, seed, cube_size, timeout=60):
    rng = random.Random(seed)
    T = len(list(itertools.combinations(range(m), 3)))
    idx = rng.sample(range(T), min(cube_size, T))
    cube = " ".join(str((i + 1) * (1 if rng.random() < 0.5 else -1)) for i in idx)
    out = subprocess.run([ES7, "solve", str(k), str(a), str(b), str(m), "--sig", "none",
                          "--sym", "none", "--witness", "--timeout", str(timeout), "--cube", cube],
                         capture_output=True, text=True)
    r = json.loads(out.stdout.strip().splitlines()[-1])
    if r["result"] != "SAT":
        return None, r["result"]
    ts = list(itertools.combinations(range(m), 3))
    return {t: c == "+" for t, c in zip(ts, r["witness"])}, r["witness"]


def split(m, blue, a, b, max_rounds=200000, bpart=None, force=()):
    """A + B as in L1(a,b), or None if none exists.  `bpart` = (k', a', b') overrides the rung
    the B part must avoid (default (k-1, a-1, b)); used only by l1_verify's teeth test.
    `force`: signed literals v+1 (v in A) / -(v+1) (v in B) the split must satisfy."""
    k = a + b - 4
    kb, ab, bb = bpart or (k - 1, a - 1, b)
    s = Solver(name="cadical153")
    for lit in force:
        s.add_clause([lit])
    rounds = 0
    while rounds < max_rounds:
        if not s.solve():
            return None, rounds
        mod = s.get_model() or []
        inA = {v: (v + 1 <= len(mod) and mod[v] > 0) for v in range(m)}
        A = [v for v in range(m) if inA[v]]
        B = [v for v in range(m) if not inA[v]]
        rounds += 1
        st = find_structure(A, blue, k - 1, a, b - 1)
        if st is not None:
            s.add_clause([-(v + 1) for v in st])
            continue
        st = find_structure(B, blue, kb, ab, bb)
        if st is not None:
            s.add_clause([v + 1 for v in st])
            continue
        return A, rounds
    raise RuntimeError("round cap")


def seeds(spec):
    lo, _, hi = spec.partition("-")
    return range(int(lo), int(hi or lo) + 1)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("a", type=int)
    ap.add_argument("b", type=int)
    ap.add_argument("--m", type=int, help="number of vertices (drawn colourings)")
    ap.add_argument("--seeds", default="1-5")
    ap.add_argument("--cube", type=int, default=None, help="random cube size (default m)")
    ap.add_argument("--witness", help="test this es7-format colouring instead of drawing ones")
    ap.add_argument("--out")
    args = ap.parse_args()
    a, b, m = args.a, args.b, args.m
    k = a + b - 4
    if args.witness:
        with open(args.witness) as fh:
            w = json.load(fh)
        ts = list(itertools.combinations(range(w["n"]), 3))
        blue = {t: c == "+" for t, c in zip(ts, w["witness"])}
        A, rounds = split(w["n"], blue, a, b)
        print(json.dumps({"L1": [a, b], "m": w["n"], "witness": args.witness,
                          "result": "SPLIT" if A is not None else "NOSPLIT", "rounds": rounds, "A": A}))
        return
    for seed in seeds(args.seeds):
        blue, w = colouring(k, a, b, m, seed, args.cube if args.cube is not None else m)
        rec = {"L1": [a, b], "rung": [k, a, b], "m": m, "seed": seed}
        if blue is None:
            rec["result"] = "no colouring (" + w + ")"
        else:
            A, rounds = split(m, blue, a, b)
            rec.update(result="SPLIT" if A is not None else "NOSPLIT", rounds=rounds,
                       A=A, witness=w)
        print(json.dumps({x: y for x, y in rec.items() if x != "witness"}), flush=True)
        if args.out:
            with open(args.out, "a") as fh:
                fh.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
