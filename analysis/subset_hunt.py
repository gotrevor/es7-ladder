#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Subset hunt for abstract counterexamples (docs/HUMAN-P756.md §1).

Paths of a sub-configuration are exactly the paths of the big colouring that use only kept
vertices (consecutiveness is along the path, not along the vertex order).  So "some m-subset of a
fixed 2-colouring has no red a-path, no blue b-path and no weak k-gon" is a hitting-set problem:
every forbidden structure must lose a vertex.  We solve it lazily (CEGAR): a SAT solver proposes
an m-subset (cardinality constraint), an exact DP finds one forbidden structure in it, and the
clause "not all of these vertices" is added, until the proposal is clean (a hit) or the clauses
are UNSAT (this colouring has no such m-subset).

Big colourings to search:
  --witness F       an `es7` witness JSON (e.g. data/witness-P777-n33-signone.json)
  --bb A,U --seed S Baek-Balko's Lemma 11 colouring chi_{A,U}(delta, <=_E) on all down-sets of
                    [A-2]x[U-2] (C(A+U-4, A-2) vertices, no red A-path, no blue U-path), with a
                    seeded random linear extension <=_E of inclusion and seeded random delta.

    analysis/subset_hunt.py 7 5 6 26 --bb 5,6 --seed 1 --cap 120 [--out data/X.jsonl]

A hit is written as an `es7 check`-able witness (sig_span 2 = no signotope axiom) and
re-checked by `./es7 check` before it is reported.
"""
import argparse
import itertools
import json
import os
import random
import subprocess
import sys
import tempfile
import time

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ES7 = os.path.join(HERE, "es7")


def gon_types(k, a, b):
    return [(al, k + 2 - al) for al in range(2, k + 1)
            if 2 <= k + 2 - al and al <= a - 1 and k + 2 - al <= b - 1]


def bb_colouring(A, U, seed):
    """[BB] Lemma 11: vertices = down-sets of [A-2]x[U-2] in a random linear extension of
    inclusion; chi(X,Y,Z) red iff delta(X,Y)_1 < delta(Y,Z)_1, delta(X,Y) a random element of
    Y minus X.  Returns (n, blue) with blue[(i,j,k)] for i<j<k."""
    rng = random.Random(seed)
    r, s = A - 2, U - 2
    parts = [p for p in itertools.product(range(s + 1), repeat=r)
             if all(p[i] >= p[i + 1] for i in range(r - 1))]
    sets = [frozenset((i + 1, j + 1) for i in range(r) for j in range(p[i])) for p in parts]
    # random linear extension of inclusion: repeatedly pick a random minimal element
    left = list(range(len(sets)))
    order = []
    while left:
        mins = [x for x in left if not any(sets[y] < sets[x] for y in left if y != x)]
        x = rng.choice(mins)
        order.append(x)
        left.remove(x)
    E = [sets[x] for x in order]
    n = len(E)
    delta = {}
    for i in range(n):
        for j in range(i + 1, n):
            diff = sorted(E[j] - E[i])
            delta[i, j] = rng.choice(diff)
    blue = {(i, j, k): not (delta[i, j][0] < delta[j, k][0])
            for i, j, k in itertools.combinations(range(n), 3)}
    return n, blue


def load_witness(path):
    with open(path) as fh:
        w = json.load(fh)
    n = w["n"]
    ts = list(itertools.combinations(range(n), 3))
    return n, {t: c == "+" for t, c in zip(ts, w["witness"])}


def find_structure(V, blue, k, a, b):
    """Some forbidden structure inside the sorted vertex list V (as a set of vertices), or None.
    Structures: red a-path, blue b-path, weak gon of a type (al, be) from gon_types."""
    m = len(V)
    types = gon_types(k, a, b)
    # P[c][(x,y)] = {length: a path (tuple) ending x,y} -- one witness per length
    for c, lim in ((False, a), (True, b)):
        P = {}
        for j in range(m):
            for l in range(j + 1, m):
                y, z = V[j], V[l]
                d = {2: (y, z)}
                for i in range(j):
                    x = V[i]
                    if blue[x, y, z] == c:
                        for ln, path in P[x, y].items():
                            if ln + 1 not in d:
                                d[ln + 1] = path + (z,)
                if lim in d:
                    return set(d[lim])
                P[y, z] = d
    # gons: start-indexed length sets per colour
    for si in range(m):
        s = V[si]
        Q = {False: {}, True: {}}
        for c in (False, True):
            for j in range(si, m):
                for l in range(j + 1, m):
                    y, z = V[j], V[l]
                    d = {2: (y, z)} if j == si else {}
                    for i in range(si, j):
                        x = V[i]
                        if (x, y) in Q[c] and blue[x, y, z] == c:
                            for ln, path in Q[c][x, y].items():
                                if ln + 1 not in d:
                                    d[ln + 1] = path + (z,)
                    Q[c][y, z] = d
        for l in range(si + 1, m):
            e = V[l]
            red = {}
            bl = {}
            for j in range(si, l):
                for ln, p in Q[False].get((V[j], e), {}).items():
                    red.setdefault(ln, p)
                for ln, p in Q[True].get((V[j], e), {}).items():
                    bl.setdefault(ln, p)
            for al, be in types:
                if al in red and be in bl:
                    return set(red[al]) | set(bl[be])
    return None


def hunt(n, blue, k, a, b, m, cap):
    t0 = time.time()
    if m > n:
        return "NONE", None, 0
    top = n
    card = CardEnc.equals(lits=list(range(1, n + 1)), bound=m, top_id=top, encoding=EncType.seqcounter)
    s = Solver(name="cadical153", bootstrap_with=card.clauses)
    rounds = 0
    while True:
        if time.time() - t0 > cap:
            return "TIMEOUT", None, rounds
        if not s.solve():
            return "NONE", None, rounds
        model = s.get_model()
        V = [v for v in range(n) if model[v] > 0]
        st = find_structure(V, blue, k, a, b)
        rounds += 1
        if st is None:
            return "HIT", V, rounds
        s.add_clause([-(v + 1) for v in st])


def es7_check(k, a, b, V, blue):
    m = len(V)
    w = "".join("+" if blue[V[i], V[j], V[l]] else "-"
                for i, j, l in itertools.combinations(range(m), 3))
    rec = {"k": k, "a": a, "b": b, "n": m, "sig_span": 2, "gon": "convex", "witness": w}
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
        json.dump(rec, fh)
        path = fh.name
    out = subprocess.run([ES7, "check", path], capture_output=True, text=True)
    os.unlink(path)
    return json.loads(out.stdout.strip().splitlines()[-1])["witness_ok"], w


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("k", type=int)
    ap.add_argument("a", type=int)
    ap.add_argument("b", type=int)
    ap.add_argument("m", type=int, help="subset size to find")
    ap.add_argument("--witness")
    ap.add_argument("--bb")
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--cap", type=float, default=120)
    ap.add_argument("--out")
    args = ap.parse_args()
    if args.cap > 600:
        sys.exit("subset_hunt: <= 600 s per call (shared machine)")
    if args.witness:
        n, blue = load_witness(args.witness)
        src = {"witness": args.witness}
    else:
        A, U = map(int, args.bb.split(","))
        n, blue = bb_colouring(A, U, args.seed)
        src = {"bb": [A, U], "seed": args.seed}
    t0 = time.time()
    res, V, rounds = hunt(n, blue, args.k, args.a, args.b, args.m, args.cap)
    rec = {"rung": [args.k, args.a, args.b], "m": args.m, "source_n": n, **src, "result": res,
           "rounds": rounds, "time": round(time.time() - t0, 2), "cap": args.cap}
    if V is not None:
        ok, w = es7_check(args.k, args.a, args.b, V, blue)
        rec.update(subset=V, witness_ok=ok, witness=w)
    print(json.dumps({x: y for x, y in rec.items() if x != "witness"}), flush=True)
    if args.out:
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")
    return 0 if res != "HIT" or rec.get("witness_ok") else 1


if __name__ == "__main__":
    sys.exit(main())
