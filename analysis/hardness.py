#!/usr/bin/env -S uv run --quiet python3
"""What predicts subcube hardness in a run?  Read-only over runs/<id>/results.jsonl.

Each Run-1 subcube id is "<parent>.<j>": parent = index into the L=16 window cubes
(runs/cubes-L16.txt, same order as `es7 cubes --list`), j = index into
itertools.product((False, True), repeat=m) over the parent's (+,-,+) split variables
o(i, i+2, i+4), taken in increasing i (es7 refine_alt).  So bit t of j (MSB first) is the sign
of the t-th split variable.

usage: analysis/hardness.py RUN_ID [--cubes runs/cubes-L16.txt]
"""
import argparse
import json
import math
import os
from collections import defaultdict

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def occ(s, pat):
    return [i for i in range(len(s) - 2) if s[i:i + 3] == pat]


def features(sig, j):
    """Features of subcube j of a parent with window sign string `sig`."""
    plus = occ(sig, "+-+")
    minus = occ(sig, "-+-")
    m = len(plus)
    bits = [(j >> (m - 1 - t)) & 1 for t in range(m)]
    changes = sum(sig[i] != sig[i + 1] for i in range(len(sig) - 1))
    # longest alternating run (maximal substring with no two equal neighbours)
    best = cur = 1
    for i in range(1, len(sig)):
        cur = cur + 1 if sig[i] != sig[i - 1] else 1
        best = max(best, cur)
    return {"m_plus": m, "m_minus": len(minus), "changes": changes, "alt_run": best,
            "split_pos": sum(bits), "split_neg": m - sum(bits),
            "cups": sig.count("+"), "bits": tuple(bits)}


def load(run_id, cubes_path):
    with open(cubes_path) as fh:
        head = json.loads(fh.readline())
        sigs = ["".join("+" if int(x) > 0 else "-" for x in line.split()) for line in fh]
    assert len(sigs) == head["cubes"]
    recs = []
    with open(os.path.join(HERE, "runs", run_id, "results.jsonl")) as fh:
        for line in fh:
            try:
                r = json.loads(line)
            except json.JSONDecodeError:
                continue
            if "id" in r and r["result"] == "unsat" and r["id"].count(".") == 1:
                p, j = map(int, r["id"].split("."))
                recs.append((p, j, r["seconds"]))
    return sigs, recs


def table(rows, key, total):
    groups = defaultdict(list)
    for r in rows:
        groups[r[key]].append(r["t"])
    print(f"\n{key:>10} {'n':>6} {'mean s':>8} {'median':>7} {'>10s %':>7} {'time %':>7}")
    for k in sorted(groups):
        ts = sorted(groups[k])
        print(f"{k:>10} {len(ts):>6} {sum(ts)/len(ts):>8.2f} {ts[len(ts)//2]:>7.2f} "
              f"{100*sum(t > 10 for t in ts)/len(ts):>7.1f} {100*sum(ts)/total:>7.1f}")


def spearman(xs, ys):
    def rank(v):
        o = sorted(range(len(v)), key=lambda i: v[i])
        r = [0.0] * len(v)
        i = 0
        while i < len(o):
            j = i
            while j + 1 < len(o) and v[o[j + 1]] == v[o[i]]:
                j += 1
            for t in range(i, j + 1):
                r[o[t]] = (i + j) / 2
            i = j + 1
        return r
    rx, ry = rank(xs), rank(ys)
    mx, my = sum(rx) / len(rx), sum(ry) / len(ry)
    cov = sum((a - mx) * (b - my) for a, b in zip(rx, ry))
    return cov / math.sqrt(sum((a - mx) ** 2 for a in rx) * sum((b - my) ** 2 for b in ry))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("run_id")
    ap.add_argument("--cubes", default=os.path.join(HERE, "runs", "cubes-L16.txt"))
    args = ap.parse_args()
    sigs, recs = load(args.run_id, args.cubes)
    rows = []
    for p, j, t in recs:
        f = features(sigs[p], j)
        f.update(p=p, t=t)
        rows.append(f)
    total = sum(r["t"] for r in rows)
    ts = sorted(r["t"] for r in rows)
    print(f"{len(rows)} unsat subcubes, {total/3600:.2f} CPU h, mean {total/len(rows):.2f} s, "
          f"median {ts[len(ts)//2]:.2f} s, max {ts[-1]:.0f} s")
    for cut in (1, 10, 60, 300):
        sel = [t for t in ts if t > cut]
        print(f"  > {cut:>3} s: {len(sel):>6} subcubes ({100*len(sel)/len(ts):5.1f}%) "
              f"carry {100*sum(sel)/total:5.1f}% of time")
    for key in ("m_plus", "m_minus", "changes", "alt_run", "split_pos", "cups"):
        table(rows, key, total)
    print("\nSpearman rank correlation with time:")
    for key in ("m_plus", "m_minus", "changes", "alt_run", "split_pos", "split_neg", "cups"):
        print(f"  {key:>10}: {spearman([r[key] for r in rows], [r['t'] for r in rows]):+.3f}")
    # residual hardness after the (+,-,+) split: unsplit (-,+,-) count among cubes by m_plus
    print("\nmean s by (m_plus, m_minus):")
    g = defaultdict(list)
    for r in rows:
        g[r["m_plus"], r["m_minus"]].append(r["t"])
    for k in sorted(g):
        v = g[k]
        print(f"  {k}: n={len(v):>5} mean {sum(v)/len(v):7.2f}  time% {100*sum(v)/total:5.1f}")


if __name__ == "__main__":
    main()
