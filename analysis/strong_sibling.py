#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""The STRONG-gon sibling of the a = 4 Pascal split (docs/HUMAN-P756.md §7).

A strong (3, j)-gon is a red triple x w z plus a blue j-path from x to z that avoids w (a weak
one may pass through w).  Balko-Valtr's SAT attack found 4-cap-free colourings beating the
strong analogue of Baek's bound, so the strong rung (b, 4, b) is FALSE for some b, while its
weak version is Baek's theorem.  A mechanism that proves L1(4,b) without using weakness would
prove the strong version too, so this tool tests

  rung    is there a colouring of m vertices with no red 4-path, no blue b-path and no strong
          (3, b-1)-gon?  (CEGAR: cups-caps base CNF, strong gons excluded lazily)
  split   L1-strong(4,b) on sampled such colourings: a cup set B of <= b-2 vertices whose
          complement has no blue (b-1)-path and no strong (3, b-2)-gon

    analysis/strong_sibling.py rung 7 --m 17 --cap 300
    analysis/strong_sibling.py split 6 --m 11 --samples 50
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
from l1_verify import CNF, forbid  # noqa: E402


def blue_path(V, blue, x, z, j):
    """A blue path on exactly j vertices from x to z inside the vertex list V, or None."""
    V = sorted(v for v in V if x <= v <= z)
    if j == 2:
        return [x, z] if x in V and z in V and x < z else None
    P = {(x, v): {2: [x, v]} for v in V if v > x}
    for i, y in enumerate(V):
        if y == x:
            continue
        for v in V[i + 1:]:
            cur = P.setdefault((y, v), {})
            for u in V[:i]:
                if (u, y) in P and blue[u, y, v]:
                    for ln, p in P[u, y].items():
                        if ln + 1 <= j and ln + 1 not in cur:
                            cur[ln + 1] = p + [v]
    for y in V:
        if y < z and j in P.get((y, z), {}):
            return P[y, z][j]
    return None


def strong_gon(V, blue, j):
    """A strong (3, j)-gon inside V: (x, w, z, path) or None."""
    V = sorted(V)
    for x, z in itertools.combinations(V, 2):
        for w in V:
            if x < w < z and not blue[x, w, z]:
                p = blue_path([v for v in V if v != w], blue, x, z, j)
                if p is not None:
                    return x, w, z, p
    return None


def cup(V, blue, j):
    """A blue j-path inside V, or None."""
    V = sorted(V)
    for x, z in itertools.combinations(V, 2):
        p = blue_path(V, blue, x, z, j)
        if p is not None:
            return p
    return None


def path_interiors(V, blue, colour, x, z, j):
    """All interiors (tuples) of colour-paths on exactly j vertices from x to z inside V."""
    V = sorted(v for v in V if x < v < z)
    out = []

    def rec(path):
        if len(path) == j - 1:
            if len(path) == 1 or blue[path[-2], path[-1], z] == colour:
                out.append(tuple(path[1:]))
            return
        for v in V:
            if v > path[-1] and (len(path) == 1 or blue[path[-2], path[-1], v] == colour):
                rec(path + [v])
    if j >= 2:
        rec([x])
    return out


def strong_gon_general(V, blue, types):
    """A strong gon of one of the (alpha, beta) types inside V: (red path, blue path) or None."""
    V = sorted(V)
    for x, z in itertools.combinations(V, 2):
        for al, be in types:
            reds = path_interiors(V, blue, False, x, z, al)
            if not reds:
                continue
            blues = path_interiors(V, blue, True, x, z, be)
            for r in reds:
                for u in blues:
                    if not set(r) & set(u):
                        return [x, *r, z], [x, *u, z]
    return None


def solve_general(k, a, b, m, cap):
    """CEGAR: a colouring with no red a-path, blue b-path or STRONG k-gon, None if UNSAT."""
    from l1_verify import gon_types
    F = CNF(m)
    forbid(F, a + b - 2, a, b)
    s = Solver(name="cadical153", bootstrap_with=F.cl)
    ts = sorted(F.O)
    types = gon_types(k, a, b)
    t0 = time.time()
    rounds = 0
    while time.time() - t0 < cap:
        if not s.solve():
            return None, rounds
        mod = s.get_model()
        blue = {t: mod[F.O[t] - 1] > 0 for t in ts}
        g = strong_gon_general(range(m), blue, types)
        rounds += 1
        if g is None:
            return blue, rounds
        rp, bp = g
        cl = [F.lit(rp[i], rp[i + 1], rp[i + 2], True) for i in range(len(rp) - 2)]
        cl += [F.lit(bp[i], bp[i + 1], bp[i + 2], False) for i in range(len(bp) - 2)]
        s.add_clause(cl)
    return "TIMEOUT", rounds


def solve_rung(b, m, cap, seed=None, avoid=()):
    """A colouring with no red 4-path, blue b-path, strong (3,b-1)-gon, or None (UNSAT) /
    'TIMEOUT'.  `avoid`: blue dicts to exclude (for sampling)."""
    F = CNF(m)
    forbid(F, 4 + b - 2, 4, b)          # no gon types at k = a+b-2: cups-caps base
    s = Solver(name="cadical153", bootstrap_with=F.cl)
    ts = sorted(F.O)
    for bl in avoid:
        s.add_clause([-F.O[t] if bl[t] else F.O[t] for t in ts])
    rng = random.Random(seed)
    t0 = time.time()
    rounds = 0
    while time.time() - t0 < cap:
        assum = []
        if seed is not None:
            idx = rng.sample(range(len(ts)), min(m, len(ts)))
            assum = [(i + 1) * (1 if rng.random() < 0.5 else -1) for i in idx]
        if not s.solve(assumptions=assum):
            if assum:
                seed = None
                continue
            return None, rounds
        mod = s.get_model()
        blue = {t: mod[F.O[t] - 1] > 0 for t in ts}
        g = strong_gon(range(m), blue, b - 1)
        rounds += 1
        if g is None:
            return blue, rounds
        x, w, z, p = g
        cl = [F.lit(x, w, z, True)]                       # xwz blue, or
        cl += [F.lit(p[i], p[i + 1], p[i + 2], False) for i in range(len(p) - 2)]  # path broken
        s.add_clause(cl)
    return "TIMEOUT", rounds


def splits_strong(m, blue, b):
    out = []
    for r in range(0, b - 1):
        for B in itertools.combinations(range(m), r):
            if any(not blue[t] for t in itertools.combinations(B, 3)):
                continue
            A = [v for v in range(m) if v not in B]
            if cup(A, blue, b - 1) is None and strong_gon(A, blue, b - 2) is None:
                out.append(B)
                return out
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["rung", "split", "general"])
    ap.add_argument("b", type=int)
    ap.add_argument("--ka", help="general: K,A (the rung is (K, A, b))")
    ap.add_argument("--m", type=int, required=True)
    ap.add_argument("--cap", type=float, default=300)
    ap.add_argument("--samples", type=int, default=20)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--out")
    args = ap.parse_args()
    if args.cap > 600:
        sys.exit("strong_sibling: <= 600 s per call (shared machine)")
    t0 = time.time()
    if args.cmd == "general":
        k, a = map(int, args.ka.split(","))
        blue, rounds = solve_general(k, a, args.b, args.m, args.cap)
        res = "TIMEOUT" if blue == "TIMEOUT" else ("UNSAT" if blue is None else "SAT")
        rec = {"strong_rung": [k, a, args.b], "m": args.m, "result": res, "rounds": rounds,
               "time": round(time.time() - t0, 1)}
        if res == "SAT":
            rec["witness"] = "".join("+" if blue[t] else "-" for t in sorted(blue))
    elif args.cmd == "rung":
        blue, rounds = solve_rung(args.b, args.m, args.cap)
        res = "TIMEOUT" if blue == "TIMEOUT" else ("UNSAT" if blue is None else "SAT")
        rec = {"strong_rung": [args.b, 4, args.b], "m": args.m, "result": res, "rounds": rounds,
               "time": round(time.time() - t0, 1)}
        if res == "SAT":
            rec["witness"] = "".join("+" if blue[t] else "-" for t in sorted(blue))
    else:
        tot = ok = 0
        bad = None
        seen = []
        for i in range(args.samples):
            blue, _ = solve_rung(args.b, args.m, args.cap, seed=args.seed + i, avoid=seen)
            if blue is None or blue == "TIMEOUT":
                break
            seen.append(blue)
            tot += 1
            if splits_strong(args.m, blue, args.b):
                ok += 1
            elif bad is None:
                bad = "".join("+" if blue[t] else "-" for t in sorted(blue))
        rec = {"L1strong": [4, args.b], "m": args.m, "colourings": tot, "split": ok,
               "nosplit": tot - ok, "time": round(time.time() - t0, 1)}
        if bad:
            rec["witness"] = bad
    print(json.dumps({x: y for x, y in rec.items() if x != "witness"}), flush=True)
    if args.out:
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
