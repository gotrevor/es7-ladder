#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Targeted 2QBF for refined Pascal splits (docs/HUMAN-P756.md §10).

Statement tested, for a first-diagonal rung (a, b) and a list of part rungs (a_i, b_i):

    every 2-colouring of the triples of [m] with no red a-path, no blue b-path and no weak
    (a+b-4)-gon has a partition V = P_1 + ... + P_r with P_i free for (a_i+b_i-4, a_i, b_i).

L2(5,6) is parts 5,4;4,5;4,6 (7 + 7 + 11); the other one-step refinement is 5,5;4,5;3,6
(14 + 7 + 4); L1(5,6) itself is 5,5;4,6 (the known-answer control: it is false).

Outer: an incremental SAT solver over the colouring (`l1_verify.forbid`).  Each outer model is
checked by the inner `partition` (CEGAR: one-hot classes, `find_structure` finds a forbidden
structure in some class, the clause excluding it is added).  A partition found is refuted for
all later outer models by the clause "some class of it contains a structure forbidden for that
class" (`l1_verify.exists`), which is a fact about EVERY counterexample, so it is kept across
seeds.  Outer models are steered by assumptions:

  --seeds FILE   agree with a seed colouring on a random fraction --agree of its triples
                 (FILE: es7 witness JSON, or JSONL with a "witness" field per line; only
                 lines whose size is --m are used); each seed is tried --tries times
  (default)      random assumption cubes of size --cube (unseeded)

An UNSAT outer under a seed's assumptions means: no counterexample agrees with that seed on
those triples (a neighbourhood certified clean).  A COUNTEREXAMPLE is saved (es7 witness JSON)
and must be re-checked independently (`l1_nosplit_check.py --parts`, `./es7 check`).

    analysis/l2_cegar.py cegar 5 6 --m 25 --parts "5,4;4,5;4,6" --seeds data/l1-56-nosplit-all.jsonl --agree 0.7
    analysis/l2_cegar.py harvest --out data/l1-56-nosplit-all.jsonl     # the 49 L1 failures
"""
import argparse
import itertools
import json
import os
import random
import sys
import time

from pysat.solvers import Solver

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from l1_verify import CNF, forbid, exists  # noqa: E402
from subset_hunt import find_structure  # noqa: E402

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def parse_parts(s):
    return [tuple(map(int, x.split(","))) for x in s.split(";")]


def partition(m, blue, parts, max_rounds=100000, hint=None):
    """Classes (list of vertex lists) with class i free for parts[i], or None.  CEGAR: a SAT
    solver proposes a one-hot assignment, `find_structure` returns a forbidden structure inside
    some class, and 'not all of these in class i' is added.  `hint`: structures (i, set) known
    to be present, added up front."""
    P = len(parts)
    var = lambda v, i: v * P + i + 1  # noqa: E731
    s = Solver(name="cadical153")
    for v in range(m):
        s.add_clause([var(v, i) for i in range(P)])
        for i, j in itertools.combinations(range(P), 2):
            s.add_clause([-var(v, i), -var(v, j)])
    for i, st in hint or ():
        s.add_clause([-var(v, i) for v in st])
    rounds = 0
    found = []
    while rounds < max_rounds:
        if not s.solve():
            s.delete()
            return None, rounds, found
        mod = s.get_model()
        cls = [[v for v in range(m) if mod[var(v, i) - 1] > 0] for i in range(P)]
        rounds += 1
        bad = False
        for i, (pa, pb) in enumerate(parts):
            st = find_structure(cls[i], blue, pa + pb - 4, pa, pb)
            if st is not None:
                s.add_clause([-var(v, i) for v in st])
                found.append((i, frozenset(st)))
                bad = True
        if not bad:
            s.delete()
            return cls, rounds, found
    raise RuntimeError("inner round cap")


def load_seeds(path, m):
    out = []
    with open(path) as fh:
        txt = fh.read()
    recs = [json.loads(txt)] if path.endswith(".json") else [json.loads(x) for x in txt.splitlines() if x.strip()]
    for r in recs:
        n = r.get("n", r.get("m"))
        if n == m and "witness" in r:
            out.append(r["witness"])
    return out


def run_cegar(args):
    a, b, m = args.a, args.b, args.m
    k = a + b - 4
    parts = parse_parts(args.parts)
    t0 = time.time()
    F = CNF(m)
    forbid(F, k, a, b)
    s = Solver(name="cadical153", bootstrap_with=F.cl)
    F.cl = []
    ts = sorted(F.O)
    rng = random.Random(args.rng)
    seeds = load_seeds(args.seeds, m) if args.seeds else []
    jobs = []
    if seeds:
        for t in range(args.tries):
            for si, w in enumerate(seeds):
                jobs.append(("seed", si, w))
    else:
        jobs = [("cube", t, None) for t in range(args.tries)]
    stats = {"outer_rounds": 0, "inner_rounds_max": 0, "neighbourhoods_clean": 0,
             "neighbourhoods_open": 0}
    result, wit = "TIMEOUT", None
    for kind, si, w in jobs:
        if time.time() - t0 > args.cap:
            break
        if kind == "seed":
            idx = rng.sample(range(len(ts)), int(args.agree * len(ts)))
            assum = [F.O[ts[i]] if w[i] == "+" else -F.O[ts[i]] for i in idx]
        else:
            idx = rng.sample(range(len(ts)), min(args.cube, len(ts)))
            assum = [F.O[ts[i]] * (1 if rng.random() < 0.5 else -1) for i in idx]
        local = 0
        while time.time() - t0 < args.cap:
            if not s.solve(assumptions=assum):
                stats["neighbourhoods_clean"] += 1
                break
            mod = s.get_model()
            blue = {t: mod[F.O[t] - 1] > 0 for t in ts}
            cls, r, _ = partition(m, blue, parts)
            stats["outer_rounds"] += 1
            stats["inner_rounds_max"] = max(stats["inner_rounds_max"], r)
            local += 1
            if cls is None:
                result = "COUNTEREXAMPLE"
                wit = "".join("+" if blue[t] else "-" for t in ts)
                break
            lits = []
            for i, (pa, pb) in enumerate(parts):
                x = exists(F, cls[i], pa + pb - 4, pa, pb)
                if x is None:
                    raise RuntimeError("class already contains a structure")
                if x != 0:
                    lits.append(x)
            for c in F.cl:
                s.add_clause(c)
            F.cl = []
            s.add_clause(lits)
            if local >= args.per_seed:
                stats["neighbourhoods_open"] += 1
                break
        if result == "COUNTEREXAMPLE":
            break
    else:
        if result == "TIMEOUT" and time.time() - t0 <= args.cap:
            result = "EXHAUSTED_JOBS"
    if result != "COUNTEREXAMPLE" and not s.solve():
        result = "VERIFIED"                     # no counterexample at all on m vertices
    rec = {"rung": [a, b], "parts": parts, "m": m, "seeds": args.seeds, "agree": args.agree if seeds else None,
           "cube": None if seeds else args.cube, "rng": args.rng, "result": result, **stats,
           "time": round(time.time() - t0, 1), "cap": args.cap}
    print(json.dumps(rec), flush=True)
    if wit:
        rec["n"] = m
        rec["witness"] = wit
        if args.save:
            with open(args.save, "w") as fh:
                json.dump({"k": k, "a": a, "b": b, "n": m, "sig_span": 2, "gon": "convex", "witness": wit,
                           "found_by": "analysis/l2_cegar.py " + " ".join(sys.argv[1:])}, fh)
    if args.out:
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


def run_harvest(args):
    """Regenerate the round-2 L1(5,6) failures (deterministic seeds) and store all of them."""
    from split_rules import colourings
    from pascal_split import split
    runs = [(25, 100, 60), (25, 200, 200), (24, 300, 200), (23, 623, 400), (25, 900, 300),
            (24, 901, 300), (25, 1000, 600), (24, 2000, 400)]
    seen = set()
    n = 0
    with open(args.out, "w") as fh:
        for m, seed, samples in runs:
            for blue in colourings(5, 6, m, samples=samples, seed=seed):
                A, _ = split(m, blue, 5, 6)
                if A is not None:
                    continue
                w = "".join("+" if blue[t] else "-" for t in sorted(blue))
                if w in seen:
                    continue
                seen.add(w)
                n += 1
                fh.write(json.dumps({"n": m, "L1": [5, 6], "result": "NOSPLIT", "source_seed": seed,
                                     "witness": w}) + "\n")
                fh.flush()
    print(json.dumps({"harvested": n, "out": args.out}))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["cegar", "harvest"])
    ap.add_argument("a", type=int, nargs="?")
    ap.add_argument("b", type=int, nargs="?")
    ap.add_argument("--m", type=int)
    ap.add_argument("--parts", default="5,4;4,5;4,6")
    ap.add_argument("--seeds")
    ap.add_argument("--agree", type=float, default=0.7)
    ap.add_argument("--tries", type=int, default=3)
    ap.add_argument("--per-seed", type=int, default=400, help="outer rounds per neighbourhood")
    ap.add_argument("--cube", type=int, default=25)
    ap.add_argument("--rng", type=int, default=1)
    ap.add_argument("--cap", type=float, default=300)
    ap.add_argument("--save", help="write a counterexample here (es7 witness JSON)")
    ap.add_argument("--out")
    args = ap.parse_args()
    if args.cap > 600:
        sys.exit("l2_cegar: <= 600 s per call (shared machine)")
    if args.cmd == "harvest":
        run_harvest(args)
    else:
        run_cegar(args)


if __name__ == "__main__":
    main()
