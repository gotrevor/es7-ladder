#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Independent re-check: (7,5,6)-free?  and does V split into A (6,5,5)-free + B (6,4,6)-free?"""
import json, itertools, sys
from pysat.solvers import Cadical153
def load(p):
    d = json.load(open(p)); n = d['n']; w = d['witness']
    tri = list(itertools.combinations(range(n), 3)); assert len(tri) == len(w)
    return n, {t: c == '+' for t, c in zip(tri, w)}   # True = blue (cup), False = red (cap)
def paths(n, chi, c, L):
    """all c-coloured monotone paths with exactly L vertices, as tuples"""
    cur = [(i, j) for i in range(n) for j in range(i+1, n)] if L >= 2 else [(i,) for i in range(n)]
    if L == 1: return cur
    for _ in range(L - 2):
        cur = [p + (l,) for p in cur for l in range(p[-1]+1, n) if chi[(p[-2], p[-1], l)] == c]
    return cur
def gons(n, chi, k):
    """vertex sets of weak k-gons: red α-path + blue β-path, same two ends, α+β=k+2"""
    out = set()
    for al in range(2, k+1):
        be = k + 2 - al
        if be < 2: continue
        R = {}
        for p in paths(n, chi, False, al): R.setdefault((p[0], p[-1]), []).append(p)
        for q in paths(n, chi, True, be):
            for p in R.get((q[0], q[-1]), []):
                out.add(frozenset(p) | frozenset(q))
    return out
def free(n, chi, k, a, b):
    return not paths(n, chi, False, a) and not paths(n, chi, True, b) and not gons(n, chi, k)
def splits(n, chi):
    s = Cadical153()   # var v+1 true <=> v in A
    for S in [set(p) for p in paths(n, chi, False, 5)] + [set(p) for p in paths(n, chi, True, 5)] + [set(g) for g in gons(n, chi, 6)]:
        s.add_clause([-(v+1) for v in S])          # A is (6,5,5)-free
    for S in [set(p) for p in paths(n, chi, False, 4)] + [set(p) for p in paths(n, chi, True, 6)] + [set(g) for g in gons(n, chi, 6)]:
        s.add_clause([(v+1) for v in S])           # B is (6,4,6)-free
    return s.solve()
for p in sys.argv[1:]:
    n, chi = load(p)
    print(p.split('/')[-1], 'n=%d' % n, '(7,5,6)-free:', free(n, chi, 7, 5, 6), ' has Pascal split:', splits(n, chi))
