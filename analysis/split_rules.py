#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Data-driven split rules for the Pascal split conjecture L1(a,b) (docs/HUMAN-P756.md §6).

L1(a,b): every 2-colouring with no red a-path, no blue b-path and no weak (a+b-4)-gon has a
split V = A + B with A free for (k-1, a, b-1) and B free for (k-1, a-1, b), k = a+b-4.

A *rule* is a definable choice of B (equivalently A).  This tool tests rules on colourings:

  sample   colourings of the rung on m vertices: all of them (--all, tiny m only, blocking
           clauses) or random ones (random assumption cubes, in-process pysat)
  rules    evaluate every registered rule on each colouring, report the first failure per rule
  splits   list all valid splits of each colouring (a = 4 only: all small cup sets B)

Every rule is a pure Python function `rule(m, blue, a, b) -> B` (list of vertices).  Sources:
--all (every colouring, tiny m), random SAT samples (default), --bb (Baek-Balko subsets),
--signotope (./es7 solve, full axiom), --witness FILE.  Other subcommands: `l1` (L1 itself by
CEGAR on each colouring), `l2` (L1, then the two one-step refined partitions on its failures),
`anchor` (splits with the first / last vertex forced into A or B).

    analysis/split_rules.py rules 4 6 --m 10 --samples 200 --seed 1 [--out data/X.jsonl]
    analysis/split_rules.py rules 4 5 --m 7 --all
    analysis/split_rules.py l1 5 6 --m 25 --samples 200 --seed 200 --out data/X.jsonl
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
from subset_hunt import bb_colouring, find_structure  # noqa: E402
from pascal_split import split as cegar_split  # noqa: E402


# ---------------------------------------------------------------- colourings

def colourings(a, b, m, all_=False, samples=100, seed=1, cube=None, limit=10 ** 6):
    """Yield blue dicts of colourings of [m] free for (a+b-4, a, b)."""
    k = a + b - 4
    F = CNF(m)
    forbid(F, k, a, b)
    s = Solver(name="cadical153", bootstrap_with=F.cl)
    ts = sorted(F.O)
    nv = len(ts)
    if all_:
        n = 0
        while n < limit and s.solve():
            mod = s.get_model()
            n += 1
            yield {t: mod[F.O[t] - 1] > 0 for t in ts}
            s.add_clause([-mod[F.O[t] - 1] for t in ts])
        return
    rng = random.Random(seed)
    got = 0
    tries = 0
    csize = cube if cube is not None else m
    while got < samples and tries < 20 * samples:
        tries += 1
        idx = rng.sample(range(nv), min(csize, nv))
        assum = [(i + 1) * (1 if rng.random() < 0.5 else -1) for i in idx]
        if not s.solve(assumptions=assum):
            continue
        mod = s.get_model()
        got += 1
        yield {t: mod[F.O[t] - 1] > 0 for t in ts}


def bb_subsets(a, b, m, seed, per=3, cap=120):
    """Free m-subsets of Baek-Balko's chi_{a,b} ([BB] Lemma 11: no red a-path, no blue b-path,
    C(a+b-4, a-2) vertices): CEGAR hitting set for the weak (a+b-4)-gons, each new subset
    blocked so the next differs.  Yields induced blue dicts on range(m)."""
    from pysat.card import CardEnc, EncType
    k = a + b - 4
    n, big = bb_colouring(a, b, seed)
    card = CardEnc.equals(lits=list(range(1, n + 1)), bound=m, top_id=n, encoding=EncType.seqcounter)
    s = Solver(name="cadical153", bootstrap_with=card.clauses)
    got = 0
    t0 = time.time()
    while got < per and time.time() - t0 < cap and s.solve():
        mod = s.get_model()
        V = [v for v in range(n) if mod[v] > 0]
        st = find_structure(V, big, k, a, b)
        if st is not None:
            s.add_clause([-(v + 1) for v in st])
            continue
        got += 1
        s.add_clause([-(v + 1) for v in V])
        yield {(i, j, l): big[V[i], V[j], V[l]] for i, j, l in itertools.combinations(range(m), 3)}


# ---------------------------------------------------------------- path statistics

def longest(V, blue, colour):
    """end[v], start[v]: longest colour-path inside V ending / starting at v (>= 1);
    E[(x,y)]: longest colour-path ending with edge xy; S[(x,y)]: starting with xy."""
    V = sorted(V)
    E = {}
    for j, y in enumerate(V):
        for z in V[j + 1:]:
            best = 2
            for x in V[:j]:
                if blue[x, y, z] == colour:
                    best = max(best, E[x, y] + 1)
            E[y, z] = best
    S = {}
    for j in range(len(V) - 1, -1, -1):
        y = V[j]
        for x in V[:j]:
            best = 2
            for z in V[j + 1:]:
                if blue[x, y, z] == colour:
                    best = max(best, S[y, z] + 1)
            S[x, y] = best
    end = {v: max([E[x, v] for x in V if x < v], default=1) for v in V}
    start = {v: max([S[v, z] for z in V if z > v], default=1) for v in V}
    return end, start, E, S


def labels(V, blue):
    """Slope labels (a = 4 only): s(xy) = 2 iff xy starts a 3-cap inside V, else 1."""
    V = sorted(V)
    return {(x, y): 2 if any(not blue[x, y, z] for z in V if z > y) else 1
            for x, y in itertools.combinations(V, 2)}


def alpha_beta(V, blue):
    """Baek's (alpha, beta) for a 4-cap-free V: beta(p) = longest cup ending at p,
    alpha(p) = longest cup ending at p whose last edge has label 1 (1 if none)."""
    V = sorted(V)
    _, _, E, _ = longest(V, blue, True)
    s = labels(V, blue)
    beta = {p: max([E[x, p] for x in V if x < p], default=1) for p in V}
    alpha = {p: max([E[x, p] for x in V if x < p and s[x, p] == 1], default=1) for p in V}
    return alpha, beta, s


# ---------------------------------------------------------------- validity

def valid(m, blue, a, b, B):
    k = a + b - 4
    Bs = set(B)
    A = [v for v in range(m) if v not in Bs]
    if find_structure(A, blue, k - 1, a, b - 1) is not None:
        return False, "A"
    if find_structure(sorted(Bs), blue, k - 1, a - 1, b) is not None:
        return False, "B"
    return True, ""


def all_splits_a4(m, blue, b):
    """a = 4: B is a cup set (no red triple) of <= b-2 vertices; enumerate them all."""
    out = []
    for r in range(0, b - 1):
        for B in itertools.combinations(range(m), r):
            if any(not blue[t] for t in itertools.combinations(B, 3)):
                continue
            if valid(m, blue, 4, b, B)[0]:
                out.append(B)
    return out


# ---------------------------------------------------------------- rules

RULES = {}
A4_ONLY = {"Delta", "Delta+mirror", "Delta|mirror", "Z:gonEnds", "Z:gonStarts", "R+gon3starts",
           "L+gon3ends", "R+gon3ends", "hookFamily", "hook|mirrorHook", "cutFamily"}
SLOW = {"strip4+flip2"}


def rule(name):
    def deco(f):
        RULES[name] = f
        return f
    return deco


def mirror(m, blue):
    return {(m - 1 - z, m - 1 - y, m - 1 - x): c for (x, y, z), c in blue.items()}


@rule("R:ends")            # B = right ends of (b-1)-cups
def r_ends(m, blue, a, b):
    end, _, _, _ = longest(range(m), blue, True)
    return [v for v in range(m) if end[v] >= b - 1]


@rule("L:starts")          # B = left ends of (b-1)-cups
def r_starts(m, blue, a, b):
    _, start, _, _ = longest(range(m), blue, True)
    return [v for v in range(m) if start[v] >= b - 1]


@rule("A=capEnds")         # A = right ends of red (a-1)-paths (B is then (a-1)-cap-free)
def r_capends(m, blue, a, b):
    end, _, _, _ = longest(range(m), blue, False)
    return [v for v in range(m) if end[v] < a - 1]


@rule("A=capStarts")       # A = left ends of red (a-1)-paths
def r_capstarts(m, blue, a, b):
    _, start, _, _ = longest(range(m), blue, False)
    return [v for v in range(m) if start[v] < a - 1]


@rule("any4canonical")     # whichever of the four cups-caps junction splits is valid
def r_any4(m, blue, a, b):
    return first_valid(m, blue, a, b, [r_ends(m, blue, a, b), r_starts(m, blue, a, b),
                                       r_capends(m, blue, a, b), r_capstarts(m, blue, a, b)])


def first_valid(m, blue, a, b, cands):
    for B in cands:
        if valid(m, blue, a, b, B)[0]:
            return B
    return cands[0]


@rule("RorL")              # whichever of R, L is valid
def r_rorl(m, blue, a, b):
    return first_valid(m, blue, a, b, [r_ends(m, blue, a, b), r_starts(m, blue, a, b)])


def delta(m, blue, b):
    """Baek's Delta: the leftmost point of each beta-row 1..b-2."""
    alpha, beta, _ = alpha_beta(range(m), blue)
    D = []
    for i in range(1, b - 1):
        row = [p for p in range(m) if beta[p] == i]
        if row:
            D.append(min(row))
    return D


@rule("Delta")             # Baek's Delta, no mirror choice
def r_delta(m, blue, a, b):
    return delta(m, blue, b)


@rule("Delta+mirror")      # Baek: Delta in S if q_S starts no (b-2)-cup, else in the mirror
def r_delta_mirror(m, blue, a, b):
    end, start, _, _ = longest(range(m), blue, True)
    R = [v for v in range(m) if end[v] >= b - 1]
    if R and start[min(R)] < b - 2:
        return delta(m, blue, b)
    return sorted(m - 1 - v for v in delta(m, mirror(m, blue), b))


@rule("Delta|mirror")      # whichever of Delta, mirror-Delta is valid
def r_delta_or(m, blue, a, b):
    return first_valid(m, blue, a, b, [delta(m, blue, b),
                                       sorted(m - 1 - v for v in delta(m, mirror(m, blue), b))])


def gon_ends(m, blue, j, side="right"):
    """Right (left) endpoints of the weak j-gons of a 4-cap-free colouring: j-cups and
    (3, j-1)-gons (a cup x..z of j-1 points plus w, x < w < z, xwz red)."""
    end, start, E, S = longest(range(m), blue, True)
    out = set()
    for v in range(m):
        if (end if side == "right" else start)[v] >= j:
            out.add(v)
    # (3, j-1)-gons: cup from x to z with j-1 points; longest cup from x to z needed
    C = cup_between(m, blue)
    for x, z in itertools.combinations(range(m), 2):
        if C.get((x, z), 0) >= j - 1 and any(not blue[x, w, z] for w in range(x + 1, z)):
            out.add(z if side == "right" else x)
    return sorted(out)


def cup_between(m, blue):
    """C[(x,z)]: the longest cup from x to z (2 for any edge)."""
    C = {}
    for x in range(m):
        Q = {(x, z): 2 for z in range(x + 1, m)}
        for y in range(x + 1, m):
            for z in range(y + 1, m):
                best = 0
                for w in range(x, y):
                    if (w, y) in Q and blue[w, y, z]:
                        best = max(best, Q[w, y] + 1)
                if best:
                    Q[y, z] = best
        for z in range(x + 1, m):
            C[x, z] = max(Q.get((y, z), 0) for y in range(x, z))
    return C


@rule("Z:gonEnds")
def r_gonends(m, blue, a, b):
    return gon_ends(m, blue, b - 1, "right")


@rule("Z:gonStarts")
def r_gonstarts(m, blue, a, b):
    return gon_ends(m, blue, b - 1, "left")


def gon3_ends(m, blue, j, V=None, side="right"):
    """Ends of the weak (3, j-1)-gons inside V (default all): cup of exactly... at least j-1
    points from x to z (longest cup inside V) and a red xwz with w in V."""
    V = sorted(range(m) if V is None else V)
    sub = {t: blue[t] for t in itertools.combinations(V, 3)}
    idx = {v: i for i, v in enumerate(V)}
    loc = {(idx[x], idx[y], idx[z]): c for (x, y, z), c in sub.items()}
    Cb = cup_between(len(V), loc)
    out = set()
    for i, k in itertools.combinations(range(len(V)), 2):
        if Cb[i, k] >= j - 1 and any(not loc[i, w, k] for w in range(i + 1, k)):
            out.add(V[k] if side == "right" else V[i])
    return out


@rule("R+gon3starts")      # right ends of (b-1)-cups, then left ends of (3,b-2)-gons left over
def r_rg3(m, blue, a, b):
    R = set(r_ends(m, blue, a, b))
    return sorted(R | gon3_ends(m, blue, b - 1, [v for v in range(m) if v not in R], "left"))


@rule("L+gon3ends")        # mirror of the above
def r_lg3(m, blue, a, b):
    L = set(r_starts(m, blue, a, b))
    return sorted(L | gon3_ends(m, blue, b - 1, [v for v in range(m) if v not in L], "right"))


@rule("R+gon3ends")
def r_rg3e(m, blue, a, b):
    R = set(r_ends(m, blue, a, b))
    return sorted(R | gon3_ends(m, blue, b - 1, [v for v in range(m) if v not in R], "right"))


def hook_split(m, blue, a, b):
    """A valid B inside some Pascal strip H_k = {alpha = k} + {beta = k-1, alpha < k} of the
    (alpha, beta)-plane (k = 1..b), or None."""
    al, be, _ = alpha_beta(range(m), blue)
    for k in range(1, b + 1):
        H = [p for p in range(m) if (be[p] == k - 1 and al[p] < k) or (al[p] == k and be[p] >= k)]
        for r in range(min(len(H), b - 2), -1, -1):
            for B in itertools.combinations(H, r):
                if valid(m, blue, a, b, B)[0]:
                    return list(B)
    return None


@rule("hookFamily")        # a = 4: some subset of an (alpha, beta) hook (a Pascal strip of T_{4,b})
def r_hook(m, blue, a, b):
    B = hook_split(m, blue, a, b)
    return list(range(m)) if B is None else B


@rule("hook|mirrorHook")   # the same in the plane of S or of its mirror S^op
def r_hook2(m, blue, a, b):
    B = hook_split(m, blue, a, b)
    if B is None:
        Bm = hook_split(m, mirror(m, blue), a, b)
        B = list(range(m)) if Bm is None else sorted(m - 1 - v for v in Bm)
    return B


def alpha_stat(V, blue, a, labels="start"):
    """Moshkovitz-Shapira/Baek alpha-statistic for an a-cap-free V: label s(xy) = (longest
    red path starting with xy) - 1 in {1..a-2}; alpha_i(p) = longest blue path ending at p whose
    last edge has label <= i (1 if none).  Returns {p: (alpha_1, ..., alpha_{a-2})}."""
    V = sorted(V)
    _, _, Er, Sr = longest(V, blue, False)
    if labels == "start":
        lab = {e: Sr[e] - 1 for e in Sr}
    else:                                   # end-based: s'(xy) = a - 1 - (longest cap ending xy - 1)
        lab = {e: a - Er[e] for e in Er}
    _, _, Eb, _ = longest(V, blue, True)
    out = {}
    for p in V:
        out[p] = tuple(max([Eb[x, p] for x in V if x < p and lab[x, p] <= i], default=1)
                       for i in range(1, a - 1))
    return out


def strip(V, blue, a, k, labels="start"):
    """The Pascal strip H_k: points whose subset {alpha_i + i - 1} of [a+b-4] contains k."""
    al = alpha_stat(V, blue, a, labels)
    return [p for p in sorted(V) if any(al[p][i - 1] + i - 1 == k for i in range(1, a - 1))]


def strip_split(m, blue, a, b, both=True, labelings=("start",)):
    """B = H_k (all of it) for the first k in 1..a+b-4 (in S, then in S^op) that is valid."""
    for side in ((False, True) if both else (False,)):
        bl = mirror(m, blue) if side else blue
        for lb in labelings:
            for k in range(1, a + b - 3):
                B = strip(range(m), bl, a, k, lb)
                if valid(m, bl, a, b, B)[0]:
                    return sorted(m - 1 - v for v in B) if side else B
    return None


def all_strips(m, blue, a, b):
    out = []
    for side in (False, True):
        bl = mirror(m, blue) if side else blue
        for lb in ("start", "end"):
            for k in range(1, a + b - 3):
                B = strip(range(m), bl, a, k, lb)
                out.append(sorted(m - 1 - v for v in B) if side else B)
    return out


@rule("strip4+flip2")      # a strip with at most two vertices flipped between A and B
def r_stripflip(m, blue, a, b):
    S = all_strips(m, blue, a, b)
    for d in range(3):
        for B in S:
            for fl in itertools.combinations(range(m), d):
                C = sorted(set(B) ^ set(fl))
                if valid(m, blue, a, b, C)[0]:
                    return C
    return list(range(m))


@rule("strip4")            # strips of both slope labellings (cap-start, cap-end) of S and S^op
def r_strip4(m, blue, a, b):
    B = strip_split(m, blue, a, b, labelings=("start", "end"))
    return list(range(m)) if B is None else B


@rule("strip")             # B = a whole Pascal strip of the alpha-statistic of S
def r_strip(m, blue, a, b):
    B = strip_split(m, blue, a, b, both=False)
    return list(range(m)) if B is None else B


@rule("strip|mirror")      # ... of S or of its mirror S^op
def r_strip2(m, blue, a, b):
    B = strip_split(m, blue, a, b)
    return list(range(m)) if B is None else B


@rule("cutFamily")         # left ends of (b-1)-gons before a cut c, right ends from c on
def r_cut(m, blue, a, b):
    X = set(gon_ends(m, blue, b - 1, "left"))
    Y = set(gon_ends(m, blue, b - 1, "right"))
    return first_valid(m, blue, a, b, [sorted({v for v in X if v < c} | {v for v in Y if v >= c})
                                       for c in range(m + 1)])


def greedy(m, blue, a, b, order, prefer="A"):
    """Assign vertices in `order`; each goes to the preferred part if that part stays free,
    else to the other part (no check there: validity is tested afterwards)."""
    k = a + b - 4
    A, B = [], []
    for v in order:
        if prefer == "A":
            if find_structure(sorted(A + [v]), blue, k - 1, a, b - 1) is None:
                A.append(v)
            else:
                B.append(v)
        else:
            if find_structure(sorted(B + [v]), blue, k - 1, a - 1, b) is None:
                B.append(v)
            else:
                A.append(v)
    return sorted(B)


@rule("greedyA:LR")
def r_gal(m, blue, a, b):
    return greedy(m, blue, a, b, range(m), "A")


@rule("greedyA:RL")
def r_gar(m, blue, a, b):
    return greedy(m, blue, a, b, range(m - 1, -1, -1), "A")


@rule("greedyB:LR")
def r_gbl(m, blue, a, b):
    return greedy(m, blue, a, b, range(m), "B")


@rule("greedyB:RL")
def r_gbr(m, blue, a, b):
    return greedy(m, blue, a, b, range(m - 1, -1, -1), "B")


def source(args):
    if args.witness:
        with open(args.witness) as fh:
            w = json.load(fh)
        assert w["n"] == args.m, "--m must equal the witness size"
        ts = list(itertools.combinations(range(w["n"]), 3))
        return iter([{t: c == "+" for t, c in zip(ts, w["witness"])}])
    if args.signotope:
        k = args.a + args.b - 4

        def gen_sig():
            import subprocess
            ES7 = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "es7")
            rng = random.Random(args.seed)
            got = 0
            for _ in range(5 * args.samples):
                if got >= args.samples:
                    return
                T = len(list(itertools.combinations(range(args.m), 3)))
                idx = rng.sample(range(T), min(args.cube or args.m, T))
                cube = " ".join(str((i + 1) * (1 if rng.random() < 0.5 else -1)) for i in idx)
                out = subprocess.run([ES7, "solve", str(k), str(args.a), str(args.b), str(args.m),
                                      "--sym", "none", "--witness", "--timeout", "120", "--cube", cube],
                                     capture_output=True, text=True)
                r = json.loads(out.stdout.strip().splitlines()[-1])
                if r["result"] != "SAT":
                    continue
                got += 1
                ts = list(itertools.combinations(range(args.m), 3))
                yield {t: c == "+" for t, c in zip(ts, r["witness"])}
        return gen_sig()
    if args.bb:
        def gen():
            for sd in range(args.seed, args.seed + args.samples):
                yield from bb_subsets(args.a, args.b, args.m, sd, args.per)
        return gen()
    return colourings(args.a, args.b, args.m, args.all, args.samples, args.seed, args.cube)


def run_l1(args):
    """L1 itself (CEGAR split, exact per colouring) on each colouring of the source."""
    tot = ok = 0
    t0 = time.time()
    rounds = []
    for blue in source(args):
        tot += 1
        A, r = cegar_split(args.m, blue, args.a, args.b)
        rounds.append(r)
        if A is not None:
            ok += 1
        elif args.out:
            with open(args.out, "a") as fh:
                fh.write(json.dumps({"L1": [args.a, args.b], "m": args.m, "result": "NOSPLIT",
                                     "witness": "".join("+" if blue[t] else "-" for t in sorted(blue))}) + "\n")
    rec = {"L1": [args.a, args.b], "m": args.m, "source": "witness" if args.witness else "signotope" if args.signotope else "bb" if args.bb else ("all" if args.all else "sat-sample"),
           "seed": args.seed, "colourings": tot, "split": ok, "nosplit": tot - ok,
           "max_rounds": max(rounds, default=0), "time": round(time.time() - t0, 1)}
    print(json.dumps(rec), flush=True)
    if args.out:
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


def run_l2(args):
    """L1, and on its failures the two one-step refinements (docs §8): A refined (Pascal on the
    (k-1, a, b-1) part) and B refined.  Partitions by l1_nosplit_check.partition."""
    from l1_nosplit_check import partition
    a, b, m = args.a, args.b, args.m
    refA = [(a, b - 2), (a - 1, b - 1), (a - 1, b)]
    refB = [(a, b - 1), (a - 1, b - 1), (a - 2, b)]
    tot = l1 = ra = rb = 0
    t0 = time.time()
    for blue in source(args):
        tot += 1
        A, _ = cegar_split(m, blue, a, b)
        if A is not None:
            l1 += 1
            continue
        if partition(m, blue, refA) is not None:
            ra += 1
        elif args.out:
            with open(args.out, "a") as fh:
                fh.write(json.dumps({"L2A": [a, b], "m": m, "result": "NONE",
                                     "witness": "".join("+" if blue[t] else "-" for t in sorted(blue))}) + "\n")
        if partition(m, blue, refB) is not None:
            rb += 1
    rec = {"L2": [a, b], "m": m, "source": "signotope" if args.signotope else "bb" if args.bb else
           ("all" if args.all else "sat-sample"), "seed": args.seed, "colourings": tot,
           "L1_split": l1, "L1_fail": tot - l1, "refinedA_ok_on_L1_fails": ra,
           "refinedB_ok_on_L1_fails": rb, "time": round(time.time() - t0, 1)}
    print(json.dumps(rec), flush=True)
    if args.out:
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


def run_anchor(args):
    """Anchored L1: is there a split with the leftmost / rightmost vertex in A / in B?"""
    m = args.m
    keys = {"first_in_B": [-1], "first_in_A": [1], "last_in_B": [-m], "last_in_A": [m],
            "first_last_in_B": [-1, -m]}
    cnt = {x: 0 for x in keys}
    tot = 0
    t0 = time.time()
    for blue in source(args):
        tot += 1
        for x, f in keys.items():
            A, _ = cegar_split(m, blue, args.a, args.b, force=f)
            cnt[x] += A is not None
    rec = {"anchor": [args.a, args.b], "m": m, "source": "bb" if args.bb else ("all" if args.all else "sat-sample"),
           "seed": args.seed, "colourings": tot, **cnt, "time": round(time.time() - t0, 1)}
    print(json.dumps(rec), flush=True)
    if args.out:
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


def run_rules(args):
    names = args.rules.split(",") if args.rules else [n for n in RULES if (args.a == 4 or n not in A4_ONLY) and n not in SLOW]
    stats = {n: {"pass": 0, "fail": 0, "first_fail": None} for n in names}
    t0 = time.time()
    tot = 0
    for blue in source(args):
        tot += 1
        for n in names:
            B = RULES[n](args.m, blue, args.a, args.b)
            ok, why = valid(args.m, blue, args.a, args.b, B)
            st = stats[n]
            if ok:
                st["pass"] += 1
            else:
                st["fail"] += 1
                if st["first_fail"] is None:
                    st["first_fail"] = {"index": tot, "part": why, "B": list(B),
                                        "witness": "".join("+" if blue[t] else "-"
                                                           for t in sorted(blue))}
    rec = {"L1": [args.a, args.b], "m": args.m, "all": args.all, "colourings": tot,
           "seed": args.seed, "time": round(time.time() - t0, 1),
           "rules": {n: {x: y for x, y in s.items() if x != "first_fail"}
                     | ({"first_fail_index": s["first_fail"]["index"],
                         "first_fail_part": s["first_fail"]["part"]} if s["first_fail"] else {})
                     for n, s in stats.items()}}
    print(json.dumps(rec), flush=True)
    if args.out:
        rec["first_fail_witnesses"] = {n: s["first_fail"] for n, s in stats.items() if s["first_fail"]}
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cmd", choices=["rules", "splits", "l1", "anchor", "l2"])
    ap.add_argument("a", type=int)
    ap.add_argument("b", type=int)
    ap.add_argument("--m", type=int, required=True)
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--samples", type=int, default=100)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--cube", type=int, default=None)
    ap.add_argument("--rules", default=None)
    ap.add_argument("--bb", action="store_true", help="source: free m-subsets of Baek-Balko chi_{a,b}, "
                    "seeds seed..seed+samples-1, --per subsets each")
    ap.add_argument("--per", type=int, default=3)
    ap.add_argument("--signotope", action="store_true", help="source: signotopes (point-set "
                    "colourings, full axiom) from ./es7 solve with random cubes")
    ap.add_argument("--witness", help="source: this one es7-format colouring (JSON with n, witness)")
    ap.add_argument("--out")
    args = ap.parse_args()
    if args.cmd == "rules":
        run_rules(args)
    elif args.cmd == "l2":
        run_l2(args)
    elif args.cmd == "anchor":
        run_anchor(args)
    elif args.cmd == "l1":
        run_l1(args)
    else:
        for blue in colourings(args.a, args.b, args.m, args.all, args.samples, args.seed, args.cube):
            sp = all_splits_a4(args.m, blue, args.b)
            print(json.dumps({"n_splits": len(sp), "splits": sp[:10]}))


if __name__ == "__main__":
    main()
