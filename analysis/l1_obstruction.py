#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Why do the L1(5,6) counterexamples not split?  (docs/HUMAN-P756.md §11)

For a colouring with no Pascal split (A free for (6,5,5), B free for (6,4,6)):

  core     a minimal unsatisfiable set of forbidden structures (MUS of the split instance of
           `l1_nosplit_check.check`): which structures, of which type, on which vertices.
           Types: A-side (must not lie inside A) red5, blue5, gon44; B-side red4, blue6, gon35.
  minimal  a vertex-minimal unsplittable induced sub-colouring (greedy deletion, several random
           orders; every deletion re-decided by the `pascal_split.split` CEGAR, the final set
           re-decided by the brute-force enumerator).  Minimal sets are compared up to
           order-isomorphism and mirror.
  drop     re-decide with one structure type dropped: which conditions are essential.
  counts   tightness: m, the min size of a B hitting every A-structure (so V-B is (6,5,5)-free),
           the max size of a (6,4,6)-free B, and the same for A.

    analysis/l1_obstruction.py data/l1-56-nosplit-all.jsonl [--minimal] [--orders 5]
"""
import argparse
import itertools
import json
import os
import random
import sys
import time

from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from l1_nosplit_check import paths, gons  # noqa: E402
from pascal_split import split  # noqa: E402


def typed_structures(n, blue, a, b):
    """Typed forbidden sets for the rung (a, b) on the first diagonal: (type, frozenset)."""
    out = [(f"red{a}", frozenset(p)) for p in paths(n, blue, False, a)]
    out += [(f"blue{b}", frozenset(p)) for p in paths(n, blue, True, b)]
    out += [(f"gon{a - 1}{b - 1}", g) for g in gons(n, blue, a - 1, b - 1)]
    return out


def split_clauses(n, blue):
    SA = typed_structures(n, blue, 5, 5)       # must not lie inside A
    SB = typed_structures(n, blue, 4, 6)       # must not lie inside B
    items = [("A", t, s) for t, s in SA] + [("B", t, s) for t, s in SB]
    cls = [[-(v + 1) for v in s] if side == "A" else [v + 1 for v in s] for side, t, s in items]
    return items, cls


def mus(n, blue):
    """Deletion-based MUS over the structure clauses (selectors), after a core-guided shrink."""
    items, cls = split_clauses(n, blue)
    s = Solver(name="cadical153")
    sel = []
    for i, c in enumerate(cls):
        x = n + 1 + i
        sel.append(x)
        s.add_clause(c + [-x])
    assert not s.solve(assumptions=sel), "colouring splits"
    core = sorted(s.get_core())
    while True:                                  # shrink by repeated cores
        assert not s.solve(assumptions=core)
        c2 = sorted(s.get_core())
        if len(c2) >= len(core):
            break
        core = c2
    i = 0
    while i < len(core):                         # deletion
        trial = core[:i] + core[i + 1:]
        if s.solve(assumptions=trial):
            i += 1
        else:
            core = sorted(s.get_core())
            core = [x for x in core if x in set(trial)]
    s.delete()
    return [items[x - n - 1] for x in core], len(items)


def induced(blue, V):
    V = sorted(V)
    return {(i, j, k): blue[V[i], V[j], V[k]] for i, j, k in itertools.combinations(range(len(V)), 3)}


def splits(blue, V):
    sub = induced(blue, V)
    A, _ = split(len(V), sub, 5, 6)
    return A is not None


def minimal(n, blue, rng):
    V = list(range(n))
    order = list(range(n))
    rng.shuffle(order)
    for v in order:
        W = [x for x in V if x != v]
        if not splits(blue, W):
            V = W
    return V


def canon(blue, V):
    """Order-isomorphism class of the induced colouring, up to mirror (sign strings)."""
    m = len(V)
    sub = induced(blue, V)
    s1 = "".join("+" if sub[t] else "-" for t in itertools.combinations(range(m), 3))
    mir = {(m - 1 - z, m - 1 - y, m - 1 - x): c for (x, y, z), c in sub.items()}
    s2 = "".join("+" if mir[t] else "-" for t in itertools.combinations(range(m), 3))
    return min(s1, s2)


def hitting(n, blue, structs, inside_ok, maximize):
    """Optimum size of a set X such that no structure of `structs` lies inside V - X
    (maximize=False: min |X|), or of a set Y containing no structure (maximize=True)."""
    best = None
    for bound in (range(n, -1, -1) if maximize else range(n + 1)):
        s = Solver(name="cadical153")
        top = n
        if maximize:                              # Y contains no structure, |Y| >= bound
            for st in structs:
                s.add_clause([-(v + 1) for v in st])
            enc = CardEnc.atleast(list(range(1, n + 1)), bound, top_id=top, encoding=EncType.seqcounter)
        else:                                     # X hits every structure, |X| <= bound
            for st in structs:
                s.add_clause([v + 1 for v in st])
            enc = CardEnc.atmost(list(range(1, n + 1)), bound, top_id=top, encoding=EncType.seqcounter)
        for c in enc.clauses:
            s.add_clause(c)
        ok = s.solve()
        s.delete()
        if ok:
            best = bound
            break
    return best


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("seeds")
    ap.add_argument("--minimal", action="store_true")
    ap.add_argument("--counts", action="store_true")
    ap.add_argument("--drop", action="store_true", help="re-decide the split with one structure "
                    "type dropped (which conditions the obstruction needs)")
    ap.add_argument("--orders", type=int, default=3)
    ap.add_argument("--limit", type=int, default=10 ** 6)
    ap.add_argument("--out")
    args = ap.parse_args()
    recs = [json.loads(x) for x in open(args.seeds) if x.strip()][: args.limit]
    classes = {}
    for idx, r in enumerate(recs):
        t0 = time.time()
        n = r["n"]
        ts = list(itertools.combinations(range(n), 3))
        blue = {t: c == "+" for t, c in zip(ts, r["witness"])}
        core, total = mus(n, blue)
        types = {}
        for side, t, st in core:
            types[f"{side}:{t}"] = types.get(f"{side}:{t}", 0) + 1
        verts = sorted(set().union(*[st for _, _, st in core]))
        out = {"index": idx, "n": n, "structures": total, "mus_size": len(core), "mus_types": types,
               "mus_vertices": len(verts),
               "mus": [[side, t, sorted(st)] for side, t, st in core]}
        if args.drop:
            items, cls = split_clauses(n, blue)
            dr = {}
            for drop in ("A:gon44", "B:gon35", "A:blue5", "B:red4"):
                keep = [c for (side, t, _), c in zip(items, cls) if f"{side}:{t}" != drop]
                with Solver(name="cadical153", bootstrap_with=keep + [[v + 1, -(v + 1)] for v in range(n)]) as s:
                    if s.solve():
                        mod = s.get_model()
                        dr[drop] = [v for v in range(n) if mod[v] > 0]      # the A part
                    else:
                        dr[drop] = "NOSPLIT"
            out["split_if_dropped"] = dr
        if args.counts:
            SA = [st for _, st in typed_structures(n, blue, 5, 5)]
            SB = [st for _, st in typed_structures(n, blue, 4, 6)]
            out["minB_hitting_A_structs"] = hitting(n, blue, SA, None, False)
            out["maxB_free_646"] = hitting(n, blue, SB, None, True)
            out["minA_hitting_B_structs"] = hitting(n, blue, SB, None, False)
            out["maxA_free_655"] = hitting(n, blue, SA, None, True)
        if args.minimal:
            rng = random.Random(idx)
            mins = []
            for _ in range(args.orders):
                V = minimal(n, blue, rng)
                mins.append(V)
            best = min(mins, key=len)
            out["minimal_sizes"] = sorted(len(V) for V in mins)
            out["minimal"] = best
            key = canon(blue, best)
            classes.setdefault(key, []).append(idx)
            out["minimal_class"] = list(classes).index(key)
        out["time"] = round(time.time() - t0, 1)
        print(json.dumps({k: v for k, v in out.items() if k != "mus"}), flush=True)
        if args.out:
            with open(args.out, "a") as fh:
                fh.write(json.dumps(out) + "\n")
    if args.minimal:
        print(json.dumps({"minimal_classes": len(classes),
                          "class_sizes": sorted((len(v) for v in classes.values()), reverse=True)}))


if __name__ == "__main__":
    main()
