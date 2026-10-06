#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Independent check that a colouring has NO Pascal split (docs/HUMAN-P756.md §8).

`pascal_split.split` decides split existence by CEGAR (a DP finds one forbidden structure at a
time).  This tool instead ENUMERATES every forbidden structure by brute force over vertex
subsets and path interiors (its own path test, straight from the triple colours), then asks one
SAT question:

    variables  inA(v)
    for every structure forbidden in A (red a-path, blue (b-1)-path, weak (a-1,b-2)-gon):
        not all of its vertices in A
    for every structure forbidden in B (red (a-1)-path, blue b-path, weak (a-2,b-1)-gon):
        not all of its vertices in B

UNSAT = no split, SAT = a split (re-verified here, then printed).  Two different SAT solvers are
run and must agree.

    analysis/l1_nosplit_check.py 5 6 data/l1-56-nosplit-1.json
"""
import argparse
import itertools
import json
import sys

from pysat.solvers import Solver


def is_path(blue, colour, p):
    return all(blue[p[i], p[i + 1], p[i + 2]] == colour for i in range(len(p) - 2))


def paths(n, blue, colour, length):
    """All colour-paths on `length` vertices (as sorted tuples)."""
    return [p for p in itertools.combinations(range(n), length) if is_path(blue, colour, p)]


def interiors(n, blue, colour, x, z, length):
    """Interiors of colour-paths on `length` vertices from x to z."""
    return [q for q in itertools.combinations(range(x + 1, z), length - 2)
            if is_path(blue, colour, (x, *q, z))]


def gons(n, blue, al, be):
    """Vertex sets of weak (al, be)-gons: red al-path and blue be-path, same two ends."""
    out = set()
    for x, z in itertools.combinations(range(n), 2):
        if z - x < max(al, be) - 1:
            continue
        R = interiors(n, blue, False, x, z, al)
        if not R:
            continue
        U = interiors(n, blue, True, x, z, be)
        for r in R:
            for u in U:
                out.add(frozenset((x, z, *r, *u)))
    return out


def structures(n, blue, a, b):
    """Forbidden sets for a part free of (a+b-2-?)... i.e. for the rung (k, a, b) with the
    single first-diagonal gon type (a-1, b-1): red a-paths, blue b-paths, weak (a-1,b-1)-gons."""
    S = set(frozenset(p) for p in paths(n, blue, False, a))
    S |= set(frozenset(p) for p in paths(n, blue, True, b))
    if a - 1 >= 2 and b - 1 >= 2:
        S |= gons(n, blue, a - 1, b - 1)
    return S


def check(n, blue, a, b):
    """A-part rung (k-1, a, b-1), gon type (a-1, b-2); B-part (k-1, a-1, b), type (a-2, b-1)."""
    SA = structures(n, blue, a, b - 1)
    SB = structures(n, blue, a - 1, b)
    cls = [[-(v + 1) for v in s] for s in SA] + [[v + 1 for v in s] for s in SB]
    res = []
    model = None
    for name in ("cadical153", "glucose4"):
        with Solver(name=name, bootstrap_with=cls) as s:
            ok = s.solve()
            res.append(ok)
            if ok and model is None:
                model = s.get_model()
    assert res[0] == res[1], "solvers disagree"
    if not res[0]:
        return None, len(SA), len(SB)
    A = [v for v in range(n) if model[v] > 0]
    As, Bs = set(A), set(range(n)) - set(A)
    assert not any(s <= As for s in SA) and not any(s <= Bs for s in SB)
    return A, len(SA), len(SB)


def partition(n, blue, parts):
    """Is there a partition of the vertices into len(parts) classes, class i free for the
    first-diagonal rung parts[i] = (a_i, b_i) (red a_i-path, blue b_i-path, weak
    (a_i-1, b_i-1)-gon)?  One-hot SAT over explicitly enumerated structures; two solvers.
    Returns the classes or None."""
    P = len(parts)
    var = lambda v, i: v * P + i + 1  # noqa: E731
    cls = [[var(v, i) for i in range(P)] for v in range(n)]
    cls += [[-var(v, i), -var(v, j)] for v in range(n) for i, j in itertools.combinations(range(P), 2)]
    Ss = [structures(n, blue, a, b) for a, b in parts]
    for i, S in enumerate(Ss):
        cls += [[-var(v, i) for v in st] for st in S]
    res, model = [], None
    for name in ("cadical153", "glucose4"):
        with Solver(name=name, bootstrap_with=cls) as s:
            ok = s.solve()
            res.append(ok)
            if ok and model is None:
                model = s.get_model()
    assert res[0] == res[1], "solvers disagree"
    if not res[0]:
        return None
    classes = [[v for v in range(n) if model[var(v, i) - 1] > 0] for i in range(P)]
    for i, S in enumerate(Ss):
        assert not any(st <= set(classes[i]) for st in S)
    return classes


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("a", type=int)
    ap.add_argument("b", type=int)
    ap.add_argument("witness")
    ap.add_argument("--parts", help="instead: partition into classes free for these rungs, "
                    "'a1,b1;a2,b2;...' (first diagonal, e.g. '5,4;4,5;4,6' = 7 + 7 + 11)")
    args = ap.parse_args()
    if args.parts:
        with open(args.witness) as fh:
            w = json.load(fh)
        n = w["n"]
        blue = {t: c == "+" for t, c in zip(itertools.combinations(range(n), 3), w["witness"])}
        parts = [tuple(map(int, x.split(","))) for x in args.parts.split(";")]
        C = partition(n, blue, parts)
        print(json.dumps({"parts": parts, "n": n, "witness": args.witness,
                          "result": "NONE" if C is None else "PARTITION", "classes": C}))
        return
    with open(args.witness) as fh:
        w = json.load(fh)
    n = w["n"]
    ts = list(itertools.combinations(range(n), 3))
    blue = {t: c == "+" for t, c in zip(ts, w["witness"])}
    A, na, nb = check(n, blue, args.a, args.b)
    print(json.dumps({"L1": [args.a, args.b], "n": n, "witness": args.witness,
                      "result": "NOSPLIT" if A is None else "SPLIT", "A": A,
                      "structures_A": na, "structures_B": nb}))


if __name__ == "__main__":
    sys.exit(main())
