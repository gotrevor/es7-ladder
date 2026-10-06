#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Exhaustive check of the first-diagonal Pascal split L1(a,b) on m vertices (docs/HUMAN-P756.md
§3), as a 2QBF solved by counterexample-guided refinement:

    for every 2-colouring chi of the triples of [m] with no red a-path, no blue b-path and no
    weak (a+b-4)-gon, there is A with A free of (a+b-5, a, b-1) and [m]-A free of (a+b-5, a-1, b).

Outer solver: a colouring chi that is (k,a,b)-free (forbidding clauses, one-way chains) and
defeats every split found so far (for each stored A: some forbidden structure inside A or
inside its complement, encoded with existence chains, i.e. the other implication direction).
Inner: `pascal_split.split` finds a split for the outer model, or proves there is none.

Result VERIFIED (outer UNSAT: L1 holds for every colouring on m vertices), COUNTEREXAMPLE
(a colouring with no split, saved as an es7 witness), or TIMEOUT.

    analysis/l1_verify.py 5 5 --m 14 --cap 300
"""
import argparse
import itertools
import json
import os
import sys
import time

from pysat.solvers import Solver

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pascal_split import split  # noqa: E402


class CNF:
    def __init__(self, m):
        self.m = m
        self.top = 0
        self.O = {}
        for t in itertools.combinations(range(m), 3):
            self.top += 1
            self.O[t] = self.top
        self.cl = []

    def new(self):
        self.top += 1
        return self.top

    def lit(self, x, y, z, colour):          # colour True = blue
        v = self.O[x, y, z]
        return v if colour else -v


def gon_types(k, a, b):
    return [(al, k + 2 - al) for al in range(2, k + 1)
            if 2 <= k + 2 - al and al <= a - 1 and k + 2 - al <= b - 1]


def forbid(F, k, a, b):
    """chi has no red a-path, no blue b-path, no weak k-gon (one-way chain definitions)."""
    m = F.m
    for colour, lim in ((False, a), (True, b)):
        E = {}
        for y, z in itertools.combinations(range(m), 2):
            E[2, y, z] = None                    # always true
        for t in range(3, lim + 1):
            for y, z in itertools.combinations(range(m), 2):
                v = F.new()
                E[t, y, z] = v
                for x in range(y):
                    pre = E[t - 1, x, y]
                    c = [-F.lit(x, y, z, colour), v] + ([] if pre is None else [-pre])
                    F.cl.append(c)
        for y, z in itertools.combinations(range(m), 2):
            F.cl.append([-E[lim, y, z]])
    types = gon_types(k, a, b)
    for s in range(m):
        Q = {}
        for colour, lim in ((False, max([al for al, _ in types], default=2)),
                            (True, max([be for _, be in types], default=2))):
            for z in range(s + 1, m):
                Q[colour, 2, s, z] = None
            for t in range(3, lim + 1):
                for y, z in itertools.combinations(range(s + 1, m), 2):
                    v = F.new()
                    Q[colour, t, y, z] = v
                    for x in range(s, y):
                        if (colour, t - 1, x, y) not in Q:
                            continue
                        pre = Q[colour, t - 1, x, y]
                        F.cl.append([-F.lit(x, y, z, colour), v] + ([] if pre is None else [-pre]))
        for al, be in types:
            for e in range(s + 1, m):
                for y1 in range(s, e):
                    for y2 in range(s, e):
                        r = Q.get((False, al, y1, e), 0)
                        u = Q.get((True, be, y2, e), 0)
                        if r == 0 or u == 0:
                            continue
                        F.cl.append(([] if r is None else [-r]) + ([] if u is None else [-u]))


def exists(F, V, k, a, b):
    """A literal that implies: chi has a red a-path, a blue b-path or a weak gon of a type
    (al, be), al <= a-1, be <= b-1, al + be = k+2, all inside the vertex list V."""
    V = sorted(V)
    alts = []
    for colour, lim in ((False, a), (True, b)):
        E = {}
        for i, j in itertools.combinations(range(len(V)), 2):
            E[2, V[i], V[j]] = None
        for t in range(3, lim + 1):
            for i, j, l in itertools.combinations(range(len(V)), 3):
                x, y, z = V[i], V[j], V[l]
                pre = E[t - 1, x, y]
                if pre == 0:
                    continue
                w = F.new()                       # w -> pre and w -> lit
                F.cl.append([-w, F.lit(x, y, z, colour)])
                if pre is not None:
                    F.cl.append([-w, pre])
                E.setdefault(("alts", t, y, z), []).append(w)
            for j, l in itertools.combinations(range(len(V)), 2):
                y, z = V[j], V[l]
                ws = E.pop(("alts", t, y, z), [])
                if not ws:
                    E[t, y, z] = 0
                    continue
                v = F.new()
                F.cl.append([-v] + ws)
                E[t, y, z] = v
        for j, l in itertools.combinations(range(len(V)), 2):
            v = E[lim, V[j], V[l]]
            if v not in (0, None):
                alts.append(v)
    for al, be in gon_types(k, a, b):
        for si, s in enumerate(V):
            W = V[si:]
            Q = {}
            for colour, lim in ((False, al), (True, be)):
                for z in W[1:]:
                    Q[colour, 2, s, z] = None
                for t in range(3, lim + 1):
                    acc = {}
                    for i, j, l in itertools.combinations(range(len(W)), 3):
                        x, y, z = W[i], W[j], W[l]
                        pre = Q.get((colour, t - 1, x, y), 0)
                        if pre == 0:
                            continue
                        w = F.new()
                        F.cl.append([-w, F.lit(x, y, z, colour)])
                        if pre is not None:
                            F.cl.append([-w, pre])
                        acc.setdefault((y, z), []).append(w)
                    for (y, z), ws in acc.items():
                        v = F.new()
                        F.cl.append([-v] + ws)
                        Q[colour, t, y, z] = v
            for e in W[1:]:
                rs = [Q[False, al, y, e] for y in W if (False, al, y, e) in Q]
                us = [Q[True, be, y, e] for y in W if (True, be, y, e) in Q]
                for r in rs:
                    for u in us:
                        if r is None and u is None:
                            return None            # unconditional structure
                        g = F.new()
                        if r is not None:
                            F.cl.append([-g, r])
                        if u is not None:
                            F.cl.append([-g, u])
                        alts.append(g)
    if not alts:
        return 0
    v = F.new()
    F.cl.append([-v] + alts)
    return v


def lex_leq(F, xs, ys):
    """Clauses: the literal sequence xs is lexicographically <= ys (False < True).
    Chain encoding: e_i = 'xs, ys agree on the first i positions'."""
    e = None                                   # e_0 = true
    for x, y in zip(xs, ys):
        # if equal so far then not (x and not y)
        pre = [] if e is None else [-e]
        F.cl.append(pre + [-x, y])
        ne = F.new()                           # ne -> (e and x == y)
        if e is not None:
            F.cl.append([-ne, e])
        F.cl.append([-ne, -x, y])
        F.cl.append([-ne, x, -y])
        # (e and x == y) -> ne
        F.cl.append(pre + [x, y, ne])
        F.cl.append(pre + [-x, -y, ne])
        e = ne


def symmetry(F, a, b):
    """Lex-leader breaking of the symmetries of L1(a,b) on the colouring (sound: the statement
    'chi has a split' is invariant under each).  Mirror (x -> m-1-x, colours kept) always;
    when a == b also the colour flip and flip+mirror (the flip swaps the two rungs, so it maps
    a split (A, B) of chi to the split (B, A) of the flipped colouring)."""
    m = F.m
    ts = sorted(F.O)
    xs = [F.O[t] for t in ts]
    mir = [F.O[tuple(sorted(m - 1 - v for v in t))] for t in ts]
    lex_leq(F, xs, mir)
    if a == b:
        lex_leq(F, xs, [-v for v in xs])
        lex_leq(F, xs, [-v for v in mir])


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("a", type=int)
    ap.add_argument("b", type=int)
    ap.add_argument("--m", type=int, required=True)
    ap.add_argument("--cap", type=float, default=300)
    ap.add_argument("--teeth", action="store_true",
                    help="checker teeth: demand B avoid (k-1, a-2, b) instead, which is false "
                         "at m = N (B can then hold at most one vertex)")
    ap.add_argument("--out")
    ap.add_argument("--sym", action="store_true", help="lex-leader symmetry breaking (mirror; "
                    "plus colour flip when a == b)")
    args = ap.parse_args()
    if args.cap > 600:
        sys.exit("l1_verify: <= 600 s per call (shared machine)")
    a, b, m = args.a, args.b, args.m
    k = a + b - 4
    t0 = time.time()
    F = CNF(m)
    forbid(F, k, a, b)
    if args.sym:
        symmetry(F, a, b)
    s = Solver(name="cadical153", bootstrap_with=F.cl)
    F.cl = []
    rounds = 0
    result, wit = "TIMEOUT", None
    while time.time() - t0 < args.cap:
        if not s.solve():
            result = "VERIFIED"
            break
        model = set(l for l in s.get_model() if l > 0)
        blue = {t: (v in model) for t, v in F.O.items()}
        bpart = (k - 1, a - 2, b) if args.teeth else (k - 1, a - 1, b)
        A, _ = split(m, blue, a, b, bpart=bpart)
        rounds += 1
        if A is None:
            result = "COUNTEREXAMPLE"
            wit = "".join("+" if blue[t] else "-" for t in sorted(F.O))
            break
        B = [v for v in range(m) if v not in A]
        la = exists(F, A, k - 1, a, b - 1)
        lb = exists(F, B, *bpart)
        lits = [x for x in (la, lb) if x not in (0,)]
        if None in lits:
            continue                                # cannot happen: the split was verified
        for c in F.cl:
            s.add_clause(c)
        F.cl = []
        s.add_clause(lits)                          # the next colouring must defeat this split
    rec = {"L1": [a, b], "m": m, "teeth": args.teeth, "sym": args.sym, "result": result, "rounds": rounds,
           "time": round(time.time() - t0, 1), "cap": args.cap}
    if wit:
        rec["witness"] = wit
    print(json.dumps({x: y for x, y in rec.items() if x != "witness"}), flush=True)
    if args.out:
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
