#!/usr/bin/env -S uv run --quiet --with python-sat python3
"""Holes of the alpha-statistic on the first diagonal (docs/HUMAN-P756.md §12).

Baek's alpha-statistic (Moshkovitz-Shapira labels) maps an a-cap-free, b-cup-free set
injectively into T_{a,b} = the (a-2)-subsets {alpha_i + i - 1} of [a+b-4], C(a+b-4, a-2) slots
(the cups-caps bound).  On the first diagonal the ETV value is exactly C(a+b-6, a-3) =
|T_{a-1,b-1}| smaller: the number of holes equals the cups-caps count of the gon type
(a-1, b-1).  This probe records, for gon-free colourings, the image and the missed slots, to
test whether the holes have a fixed shape (a mechanism candidate) or wander.

    analysis/alpha_holes.py 5 6 --m 25 --samples 40 --seed 1
"""
import argparse
import itertools
import json
import os
import sys
from collections import Counter

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from split_rules import colourings, alpha_stat, mirror  # noqa: E402


def image(m, blue, a, lab):
    al = alpha_stat(range(m), blue, a, lab)
    return {p: tuple(al[p][i - 1] + i - 1 for i in range(1, a - 1)) for p in range(m)}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("a", type=int)
    ap.add_argument("b", type=int)
    ap.add_argument("--m", type=int, required=True)
    ap.add_argument("--samples", type=int, default=40)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--out")
    ap.add_argument("--examples", help="write one colouring per distinct hole pattern of the plain "
                    "view (S, cap-start labels) to this JSONL")
    args = ap.parse_args()
    a, b, m = args.a, args.b, args.m
    slots = set(itertools.combinations(range(1, a + b - 3), a - 2))
    pats = Counter()
    examples = {}
    noninj = 0
    tot = 0
    for blue in colourings(a, b, m, args.all, args.samples, args.seed):
        tot += 1
        for side in (False, True):
            bl = mirror(m, blue) if side else blue
            for lab in ("start", "end"):
                im = image(m, bl, a, lab)
                vals = list(im.values())
                if len(set(vals)) < m or not set(vals) <= slots:
                    noninj += 1
                    continue
                holes = tuple(sorted(slots - set(vals)))
                pats[(side, lab, holes)] += 1
                if not side and lab == "start" and holes not in examples:
                    examples[holes] = "".join("+" if blue[t] else "-" for t in sorted(blue))
    by = Counter()
    for (side, lab, holes), c in pats.items():
        by[(side, lab)] += 1
    rec = {"rung": [a, b], "m": m, "colourings": tot, "non_injective_or_out_of_range": noninj,
           "distinct_hole_patterns": len(pats), "patterns_per_view": {f"{s}:{l}": c for (s, l), c in by.items()},
           "top": [[list(map(list, h)), c, f"{s}:{l}"] for (s, l, h), c in pats.most_common(6)]}
    print(json.dumps(rec))
    if args.examples:
        with open(args.examples, "w") as fh:
            for h, w in examples.items():
                fh.write(json.dumps({"n": m, "rung": [a + b - 4, a, b], "holes": [list(x) for x in h],
                                     "witness": w}) + "\n")
    if args.out:
        with open(args.out, "a") as fh:
            fh.write(json.dumps(rec) + "\n")


if __name__ == "__main__":
    main()
