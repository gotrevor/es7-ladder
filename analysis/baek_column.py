#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Split RULES for the two-step Pascal split on Baek's column (docs/HUMAN-P756.md §14).

Two-step split T(b), refining the a = 4 Pascal split once more on its A side:

    a 2-colouring with no red 4-path, no blue b-path and no weak (3, b-1)-gon partitions as
    A1 + A2 + B with
      A1 free for the rung (b-2, 4, b-2)  (Baek's rung two below: <= C(b-3,2) + 1 points)
      A2 free for (b-2, 3, b-1)           (a cup set, all triples blue, <= b-3 points)
      B  free for (b-1, 3, b)             (a cup set, <= b-2 points)

By hand: N(b,4,b) = C(b-1,2) + 1 = [C(b-3,2) + 1] + (b-3) + (b-2).  At b = 5 the leaves are
(3,4,3), (3,3,4) (any two points each) and (4,3,5) (a blue triple), so T(5) is trivial; the
first non-trivial case is b = 6 (4 + 3 + 4 = 11).  The theorem P(b,4,b) is known (Baek), so
this is where a definable rule should be easiest to find.

A *rule* is a definable choice of (A1, A2, B).  Rules tested (each a small definable family;
the family passes on a colouring if some member is a valid partition):

  ends2    B = R(S) or L(S) (right/left ends of (b-1)-cups), then A2 = R or L of S - B for
           (b-2)-cups, A1 = the rest (4 members)
  delta2   Baek's deletion set: B = Delta(X), X = S or its mirror, Delta = leftmost point of
           each beta-row 1..b-2; then A2 = Delta of S - B the same way (4 members)
  baek2    delta2 with Baek's own mirror choice (S unless q_S starts a (n-2)-cup) at each step
  fixed2   one alpha-statistic of S (cap-start or cap-end labels, S or mirror): sigma(p) =
           {alpha(p), beta(p)+1}, B = {k1 in sigma}, A2 = {k2 in sigma} - B, all k1 != k2
  strip2   B = a Pascal strip of S, A2 = a Pascal strip of S - B with its own statistic
           (all k, both labellings, S or mirror, at each step)
  any      some member of any family above
  exists   some partition at all (CEGAR, analysis/l2_cegar.partition): the truth of T(b)

Sources: in-process SAT samples (default), --bb (free subsets of Baek-Balko colourings),
--witness FILE, --strong (colourings with no red 4-path, no blue b-path and no STRONG
(3,b-1)-gon, from analysis/strong_sibling.py; validity is then judged with strong gons in A1).

    analysis/baek_column.py 6 --m 11 --samples 200 --seed 1
    analysis/baek_column.py 7 --m 16 --samples 100 --seed 1 --out data/X.jsonl
    analysis/baek_column.py 7 --m 16 --strong --samples 20
"""
import argparse
import itertools
import json
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from split_rules import colourings, bb_subsets, alpha_stat, alpha_beta, longest, mirror  # noqa: E402
from subset_hunt import find_structure  # noqa: E402
from l2_cegar import partition  # noqa: E402

FAMILIES = ["ends2", "delta2", "baek2", "fixed2", "strip2"]


def parts_of(b):
    """(k, a, b) rungs of A1, A2, B."""
    return [(b - 2, 4, b - 2), (b - 2, 3, b - 1), (b - 1, 3, b)]


def class_ok(V, blue, rung, strong=False):
    k, a, bb = rung
    V = sorted(V)
    if not strong or a != 4:
        return find_structure(V, blue, k, a, bb) is None
    from strong_sibling import strong_gon
    # strong A1: no red 4-path, no blue bb-path (find_structure with no gon type), no strong (3, bb-1)-gon
    if find_structure(V, blue, 4 + bb - 2, 4, bb) is not None:
        return False
    return strong_gon(V, blue, bb - 1) is None


def valid(blue, cls, b, strong=False):
    return all(class_ok(c, blue, r, strong) for c, r in zip(cls, parts_of(b)))


# ------------------------------------------------------------- definable sets on a subset V

def view(V, blue, m, side):
    """(vertex list, colouring, back-map) of V in S (side False) or in the mirror S^op."""
    if not side:
        return sorted(V), blue, (lambda x: x)
    return sorted(m - 1 - v for v in V), mirror(m, blue), (lambda x: m - 1 - x)


def ends(V, blue, j, which):
    """Right (which='R') / left ('L') ends of j-cups inside V."""
    end, start, _, _ = longest(sorted(V), blue, True)
    st = end if which == "R" else start
    return {v for v in V if st[v] >= j}


def delta_on(V, blue, m, side, rows):
    """Baek's Delta of V (in S or S^op): leftmost point of each beta-row 1..rows."""
    W, bl, back = view(V, blue, m, side)
    if not W:
        return set()
    _, beta, _ = alpha_beta(W, bl)
    D = set()
    for i in range(1, rows + 1):
        row = [p for p in W if beta[p] == i]
        if row:
            D.add(back(min(row)))
    return D


def baek_side(V, blue, n):
    """Baek's WLOG: use S unless q_S (leftmost right end of an (n-1)-cup) starts an (n-2)-cup."""
    W = sorted(V)
    end, start, _, _ = longest(W, blue, True)
    R = [v for v in W if end[v] >= n - 1]
    return bool(R) and start[min(R)] >= n - 2


def sigma_on(V, blue, m, side, lab):
    """{p: subset {alpha_1, alpha_2 + 1}} of the (4, .) alpha-statistic of V."""
    W, bl, back = view(V, blue, m, side)
    if not W:
        return {}
    al = alpha_stat(W, bl, 4, lab)
    return {back(p): {al[p][0], al[p][1] + 1} for p in W}


def strips_on(V, blue, m, kmax):
    out = []
    for side in (False, True):
        for lab in ("start", "end"):
            sg = sigma_on(V, blue, m, side, lab)
            for k in range(1, kmax + 1):
                out.append(frozenset(p for p, s in sg.items() if k in s))
    return list(dict.fromkeys(out))


# ------------------------------------------------------------- the families

def fam_ends2(m, blue, b):
    S = set(range(m))
    for w1 in "RL":
        B = ends(S, blue, b - 1, w1)
        for w2 in "RL":
            A2 = ends(S - B, blue, b - 2, w2)
            yield [S - B - A2, A2, B]


def fam_delta2(m, blue, b):
    S = set(range(m))
    for s1 in (False, True):
        B = delta_on(S, blue, m, s1, b - 2)
        for s2 in (False, True):
            A2 = delta_on(S - B, blue, m, s2, b - 3)
            yield [S - B - A2, A2, B]


def fam_baek2(m, blue, b):
    S = set(range(m))
    B = delta_on(S, blue, m, baek_side(S, blue, b), b - 2)
    A2 = delta_on(S - B, blue, m, baek_side(S - B, blue, b - 1), b - 3)
    yield [S - B - A2, A2, B]


def fam_fixed2(m, blue, b):
    S = set(range(m))
    for side in (False, True):
        for lab in ("start", "end"):
            sg = sigma_on(S, blue, m, side, lab)
            for k1, k2 in itertools.permutations(range(1, b + 1), 2):
                B = {p for p in S if k1 in sg[p]}
                A2 = {p for p in S if k2 in sg[p]} - B
                yield [S - B - A2, A2, B]


def fixed2_members(m, blue, b):
    """(key, partition) for every member of fixed2; key = (mirror?, labelling, k1, k2)."""
    S = set(range(m))
    for side in (False, True):
        for lab in ("start", "end"):
            sg = sigma_on(S, blue, m, side, lab)
            for k1, k2 in itertools.permutations(range(1, b + 1), 2):
                B = {p for p in S if k1 in sg[p]}
                A2 = {p for p in S if k2 in sg[p]} - B
                yield ("op" if side else "S", lab, k1, k2), [S - B - A2, A2, B]


def fam_strip2(m, blue, b, strong=False):
    S = set(range(m))
    p1, p2, p3 = parts_of(b)
    for B in strips_on(S, blue, m, b):
        if not class_ok(B, blue, p3):
            continue
        for A2 in strips_on(S - B, blue, m, b):
            A2 = set(A2)
            if not class_ok(A2, blue, p2):
                continue
            yield [S - set(B) - A2, A2, set(B)]


FAM = {"ends2": fam_ends2, "delta2": fam_delta2, "baek2": fam_baek2, "fixed2": fam_fixed2,
       "strip2": fam_strip2}


def first_valid(fam, m, blue, b, strong):
    seen = set()
    for cls in FAM[fam](m, blue, b):
        key = tuple(frozenset(c) for c in cls)
        if key in seen:
            continue
        seen.add(key)
        if valid(blue, cls, b, strong):
            return cls
    return None


def why_fail(fam, m, blue, b, strong):
    """For a single-member family (baek2): which classes fail."""
    cls = next(FAM[fam](m, blue, b))
    return [n for n, c, r in zip(("A1", "A2", "B"), cls, parts_of(b)) if not class_ok(c, blue, r, strong)]


# ------------------------------------------------------------- sources

def source(args):
    b, m = args.b, args.m
    if args.witness:
        txt = open(args.witness).read()
        recs = [json.loads(txt)] if args.witness.endswith(".json") else \
            [json.loads(x) for x in txt.splitlines() if x.strip()]
        for r in recs:
            n = r.get("n", r.get("m"))
            ts = list(itertools.combinations(range(n), 3))
            blue = {t: c == "+" for t, c in zip(ts, r["witness"])}
            if args.delete_one:
                for d in range(n):
                    keep = [v for v in range(n) if v != d]
                    yield {(i, j, k): blue[keep[i], keep[j], keep[k]]
                           for i, j, k in itertools.combinations(range(n - 1), 3)}, n - 1
            else:
                yield blue, n
        return
    if args.cupscaps:
        # no red 4-path, no blue b-path, NO gon condition (Baek's Theorem 5.10 world)
        import random
        from pysat.solvers import Solver
        from l1_verify import CNF, forbid
        F = CNF(m)
        forbid(F, 4 + b - 2, 4, b)              # k = a+b-2: no gon type
        sv = Solver(name="cadical153", bootstrap_with=F.cl)
        ts = sorted(F.O)
        rng = random.Random(args.seed)
        got = 0
        while got < args.samples:
            idx = rng.sample(range(len(ts)), min(m, len(ts)))
            if not sv.solve(assumptions=[(i + 1) * (1 if rng.random() < 0.5 else -1) for i in idx]):
                continue
            mod = sv.get_model()
            got += 1
            yield {t: mod[F.O[t] - 1] > 0 for t in ts}, m
        return
    if args.strong:
        from strong_sibling import solve_rung
        seen = []
        for i in range(args.samples):
            blue, _ = solve_rung(b, m, 120, seed=args.seed + i, avoid=seen)
            if blue is None or blue == "TIMEOUT":
                return
            seen.append(blue)
            yield blue, m
        return
    if args.bb:
        for sd in range(args.seed, args.seed + args.samples):
            for blue in bb_subsets(4, b, m, sd, args.per):
                yield blue, m
        return
    for blue in colourings(4, b, m, samples=args.samples, seed=args.seed, cube=args.cube):
        yield blue, m


def delta_audit(m, blue, b, side="baek"):
    """Baek's proof read as an algorithm on one colouring: Delta with his mirror choice.
    Returns (Delta is a cup set, S - Delta is (b-1)-cup-free, S - Delta has no (3, b-2)-gon).
    [Baek] (**): for |S| >= C(b-1,2) + 1 and his choice of side, S - Delta is (b-1)-cup-free."""
    S = set(range(m))
    sd = baek_side(S, blue, b) if side == "baek" else (side == "op")
    D = delta_on(S, blue, m, sd, b - 2)
    R = sorted(S - D)
    cupset = all(blue[t] for t in itertools.combinations(sorted(D), 3))
    nocup = find_structure(R, blue, 4 + (b - 1) - 2, 4, b - 1) is None      # no gon type at k=a+b-2
    nogon = find_structure(R, blue, b - 1, 4, b - 1) is None
    return cupset, nocup, nogon


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("b", type=int)
    ap.add_argument("--m", type=int, default=0)
    ap.add_argument("--samples", type=int, default=50)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--cube", type=int, default=None)
    ap.add_argument("--bb", action="store_true")
    ap.add_argument("--per", type=int, default=3)
    ap.add_argument("--strong", action="store_true")
    ap.add_argument("--cupscaps", action="store_true", help="source: no red 4-path, no blue b-path, "
                    "no gon condition (for the Delta audit's teeth: Baek's (**) needs his side choice)")
    ap.add_argument("--witness")
    ap.add_argument("--delete-one", action="store_true", help="witness: use every one-vertex deletion")
    ap.add_argument("--no-exists", action="store_true")
    ap.add_argument("--cap", type=float, default=540)
    ap.add_argument("--repair", action="store_true", help="instead (with --witness): fewest vertex "
                    "moves (0, 1, or >=2) from any family member to a valid partition, and a partition "
                    "found by explicit structure enumeration (l1_nosplit_check.partition, two solvers)")
    ap.add_argument("--members", action="store_true", help="instead: validity count of every "
                    "single member of fixed2 (is one fixed choice always valid?)")
    ap.add_argument("--delta-audit", action="store_true", help="instead: Baek's Delta (his mirror "
                    "choice) as an L1 split: is Delta a cup set, is S - Delta (b-1)-cup-free, gon-free?")
    ap.add_argument("--delta-side", default="baek", choices=["baek", "S", "op"],
                    help="delta audit: Baek's mirror choice (default) or a forced side (teeth)")
    ap.add_argument("--out")
    args = ap.parse_args()
    if args.cap > 600:
        sys.exit("baek_column: <= 600 s per call (shared machine)")
    b = args.b
    if args.repair:
        # one vertex moved to another class, starting from any member of any family
        t0 = time.time()
        for blue, n in source(args):
            best = None
            members = []
            for f in FAMILIES:
                members += [tuple(frozenset(c) for c in cls) for cls in FAM[f](n, blue, b)]
            members = list(dict.fromkeys(members))
            if any(valid(blue, cls, b, args.strong) for cls in members):
                best = 0
            else:
                for cls in members:
                    for v in range(n):
                        src_i = next(i for i, c in enumerate(cls) if v in c)
                        for t in range(3):
                            if t == src_i:
                                continue
                            new = [set(c) - {v} for c in cls]
                            new[t].add(v)
                            if valid(blue, new, b, args.strong):
                                best = 1
                                break
                        if best:
                            break
                    if best:
                        break
            from l1_nosplit_check import partition as brute_partition
            P = brute_partition(n, blue, [(r[1], r[2]) for r in parts_of(b)])
            rec = {"repair": [4, b], "n": n, "source": args.witness, "members": len(members),
                   "moves_needed": best if best is not None else ">=2",
                   "partition_brute_force": P, "time": round(time.time() - t0, 1)}
            print(json.dumps(rec), flush=True)
            if args.out:
                with open(args.out, "a") as fh:
                    fh.write(json.dumps(rec) + "\n")
        return
    if args.members:
        t0 = time.time()
        cnt = {}
        tot = 0
        for blue, n in source(args):
            if time.time() - t0 > args.cap:
                break
            tot += 1
            for key, cls in fixed2_members(n, blue, b):
                if valid(blue, cls, b, args.strong):
                    cnt[key] = cnt.get(key, 0) + 1
        best = sorted(cnt.items(), key=lambda x: -x[1])[:8]
        rec = {"fixed2_members": [4, b], "m": args.m, "seed": args.seed, "colourings": tot,
               "best": [["/".join(map(str, k)), v] for k, v in best],
               "single_member_always_valid": [ "/".join(map(str, k)) for k, v in cnt.items() if v == tot],
               "time": round(time.time() - t0, 1)}
        print(json.dumps(rec), flush=True)
        if args.out:
            with open(args.out, "a") as fh:
                fh.write(json.dumps(rec) + "\n")
        return
    if args.delta_audit:
        t0 = time.time()
        cnt = {"colourings": 0, "delta_cupset": 0, "rest_cup_free": 0, "rest_gon_free": 0,
               "valid_L1_split": 0}
        for blue, n in source(args):
            if time.time() - t0 > args.cap:
                break
            c, u, g = delta_audit(n, blue, b, args.delta_side)
            cnt["colourings"] += 1
            cnt["delta_cupset"] += c
            cnt["rest_cup_free"] += u
            cnt["rest_gon_free"] += g
            cnt["valid_L1_split"] += c and u and g
        rec = {"delta_audit": [4, b], "side": args.delta_side, "m": args.m, "seed": args.seed, **cnt,
               "time": round(time.time() - t0, 1)}
        print(json.dumps(rec), flush=True)
        if args.out:
            with open(args.out, "a") as fh:
                fh.write(json.dumps(rec) + "\n")
        return
    t0 = time.time()
    tot = 0
    passed = {f: 0 for f in FAMILIES + ["any", "exists"]}
    baek_fail = {}
    first_fail = {}
    sizes = set()
    for blue, n in source(args):
        if time.time() - t0 > args.cap:
            break
        tot += 1
        sizes.add(n)
        anyok = False
        for f in FAMILIES:
            cls = first_valid(f, n, blue, b, args.strong)
            if cls is not None:
                passed[f] += 1
                anyok = True
            elif f not in first_fail:
                first_fail[f] = "".join("+" if blue[t] else "-" for t in sorted(blue))
            if f == "baek2" and cls is None:
                key = "+".join(why_fail(f, n, blue, b, args.strong))
                baek_fail[key] = baek_fail.get(key, 0) + 1
        passed["any"] += anyok
        if not anyok and "any" not in first_fail:
            first_fail["any"] = "".join("+" if blue[t] else "-" for t in sorted(blue))
        if not args.no_exists and not args.strong:
            cls, _, _ = partition(n, blue, [(r[1], r[2]) for r in parts_of(b)])
            passed["exists"] += cls is not None
            if cls is None and "exists" not in first_fail:
                first_fail["exists"] = "".join("+" if blue[t] else "-" for t in sorted(blue))
    src = ("witness " + args.witness + (" (one-vertex deletions)" if args.delete_one else "")) if args.witness \
        else "strong" if args.strong else "bb" if args.bb else "sat-sample"
    rec = {"T": b, "parts": [list(r) for r in parts_of(b)], "m": sorted(sizes), "source": src,
           "seed": args.seed, "colourings": tot, "valid": passed, "baek2_failing_classes": baek_fail,
           "strong": args.strong, "time": round(time.time() - t0, 1)}
    if args.no_exists or args.strong:
        rec["valid"].pop("exists")
    print(json.dumps(rec), flush=True)
    if args.out:
        rec["first_fail_witnesses"] = first_fail
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
