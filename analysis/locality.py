#!/usr/bin/env -S uv run --quiet python3
"""Locality spectrum: the least signotope-axiom span s* each ETV rung needs (docs/LOCALITY.md).

For a rung P(k,a,b) at n = N(k,a,b)+1, solve the CNF with the signotope axiom imposed only on
quadruples of span <= s, for s = none (pure 2-colouring), 3, 4, ..., n-2, and stop at the first
UNSAT.  Dropping clauses weakens the theory, so UNSAT at s implies UNSAT at every s' > s
(the CNF at s' contains the CNF at s); the answer is the bracket

    s* in (largest s with SAT, least s with UNSAT]

with any TIMEOUT spans in between recorded as unknown.  SAT models are re-checked by es7's
independent checker under the same weakened axioms (`witness_ok`), and `full_signotope`
says whether the model happens to satisfy every quadruple (it never may at an n where the
full theory is UNSAT).

Drives the real CLI (`./es7 solve ... --sig none | --sig-span S`), one rung per worker.

    analysis/locality.py --rungs 6,5,6 7,4,7 --cap 300 --jobs 2 --out data/locality-X.jsonl
"""
import argparse
import json
import os
import subprocess
import sys
import threading
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ES7 = os.path.join(HERE, "es7")
LOCK = threading.Lock()


def es7(*args):
    out = subprocess.run([ES7, *map(str, args)], capture_output=True, text=True)
    if out.returncode != 0:
        raise RuntimeError(out.stderr)
    return json.loads(out.stdout.strip().splitlines()[-1])


def ladder(kab, cap, out, spans=None, n=None, sym="mirror", solver="cadical"):
    k, a, b = kab
    if n is None:
        n = es7("info", k, a, b)["threshold"]
    spans = spans or (["none"] + list(range(3, n - 1)))
    recs = []
    for s in spans:
        flag = ["--sig", "none"] if s == "none" else ["--sig-span", s]
        r = es7("solve", k, a, b, n, "--sym", sym, *flag, "--timeout", cap, "--witness",
                "--solver", solver)
        rec = {"rung": [k, a, b], "n": n, "span": s, "result": r["result"], "time": r["time"],
               "cap": cap, "sym": sym, "solver": solver}
        if r["result"] == "SAT":
            rec["witness_ok"] = r["witness_ok"]
            rec["full_signotope"] = r.get("full_signotope")
            rec["witness"] = r.get("witness")
        recs.append(rec)
        with LOCK:
            print(json.dumps({x: y for x, y in rec.items() if x != "witness"}), flush=True)
            if out:
                with open(out, "a") as fh:
                    fh.write(json.dumps(rec) + "\n")
        if r["result"] == "UNSAT":
            break
    sat = [r["span"] for r in recs if r["result"] == "SAT"]
    unsat = [r["span"] for r in recs if r["result"] == "UNSAT"]
    summ = {"summary": True, "rung": [k, a, b], "n": n,
            "last_sat": sat[-1] if sat else None,
            "first_unsat": unsat[0] if unsat else None,
            "timeouts": [r["span"] for r in recs if r["result"] == "TIMEOUT"]}
    with LOCK:
        print(json.dumps(summ), flush=True)
        if out:
            with open(out, "a") as fh:
                fh.write(json.dumps(summ) + "\n")
    return summ


def extend(kab, cap, out, spans, base_sym="none", base_sig="full", base_solver="cadical",
           keep=None, tries=1, seed=1):
    """One-point extension search (a cheap SAT hunt): take a full-theory model on N = n-1
    points (`./es7 solve k a b N --witness`), fix all its triples as units, insert one new point
    at every x-position p = 1..n, and solve only for the new point's triples under the weakened
    theory.  A SAT answer is a genuine (re-checked) weakened-theory counterexample at n, so it
    proves s* > span.  UNSAT says only that this base does not extend.

    keep=M relaxes the hunt: only the triples among a random M-subset of the base points are
    fixed (fresh subset and insertion position per try, `tries` tries), the rest are free."""
    import itertools
    import random
    k, a, b = kab
    n = es7("info", k, a, b)["threshold"]
    base = es7("solve", k, a, b, n - 1, "--sym", base_sym, "--timeout", cap, "--witness",
               "--sig", base_sig, "--solver", base_solver)
    if base["result"] != "SAT":
        raise SystemExit(f"base at {n - 1}: {base['result']}")
    bt = list(itertools.combinations(range(1, n), 3))
    sign = dict(zip(bt, base["witness"]))
    vid = {t: i + 1 for i, t in enumerate(itertools.combinations(range(1, n + 1), 3))}
    rng = random.Random(seed)
    for s in spans:
        flag = ["--sig", "none"] if s == "none" else ["--sig-span", s]
        hit = None
        plan = ([(p, None) for p in range(1, n + 1)] if keep is None else
                [(rng.randint(1, n), set(rng.sample(range(1, n), keep))) for _ in range(tries)])
        for p, K in plan:
            m = {i: (i if i < p else i + 1) for i in range(1, n)}
            lits = [vid[m[x], m[y], m[z]] * (1 if sign[x, y, z] == "+" else -1) for x, y, z in bt
                    if K is None or (x in K and y in K and z in K)]
            r = es7("solve", k, a, b, n, "--sym", "none", *flag, "--timeout", cap,
                    "--witness", "--cube", " ".join(map(str, lits)))
            rec = {"rung": [k, a, b], "n": n, "span": s, "mode": "extend", "base_sym": base_sym,
                   "base_sig": base_sig, "base_solver": base_solver,
                   "insert_at": p, "keep": keep, "seed": seed, "result": r["result"], "time": r["time"], "cap": cap}
            if r["result"] == "SAT":
                rec.update(witness_ok=r["witness_ok"], full_signotope=r.get("full_signotope"),
                           witness=r.get("witness"))
            with LOCK:
                print(json.dumps({x: y for x, y in rec.items() if x != "witness"}), flush=True)
                if out:
                    with open(out, "a") as fh:
                        fh.write(json.dumps(rec) + "\n")
            if r["result"] == "SAT":
                hit = p
                break
        if hit is None and keep is None:
            break                       # no extension at this span: higher spans have none either


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--rungs", nargs="+", required=True, help="k,a,b triples, e.g. 6,5,6")
    ap.add_argument("--spans", help="comma list, e.g. none,3,4 (default: none,3..n-2)")
    ap.add_argument("--n", type=int, help="override n (default: the ETV threshold N+1)")
    ap.add_argument("--cap", type=float, default=120)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--sym", default="mirror", choices=["none", "mirror"])
    ap.add_argument("--solver", default="cadical")
    ap.add_argument("--out")
    ap.add_argument("--extend", action="store_true",
                    help="one-point extension SAT hunt from a full-theory model at N (see extend)")
    ap.add_argument("--base-sym", default="none", choices=["none", "mirror"])
    ap.add_argument("--base-sig", default="full", choices=["full", "none"])
    ap.add_argument("--base-solver", default="cadical")
    ap.add_argument("--keep", type=int, help="fix only an M-subset of the base points' triples")
    ap.add_argument("--tries", type=int, default=1)
    ap.add_argument("--seed", type=int, default=1)
    args = ap.parse_args()
    if args.jobs > 2 or args.cap > 600:
        sys.exit("locality: <= 2 jobs, <= 600 s per call (shared machine)")
    spans = None
    if args.spans:
        spans = [s if s == "none" else int(s) for s in args.spans.split(",")]
    rungs = [tuple(int(x) for x in r.split(",")) for r in args.rungs]
    if args.extend:
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            list(ex.map(lambda r: extend(r, args.cap, args.out, spans or ["none"], args.base_sym,
                                         args.base_sig, args.base_solver, args.keep, args.tries,
                                         args.seed),
                        rungs))
        return
    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        list(ex.map(lambda r: ladder(r, args.cap, args.out, spans, args.n, args.sym, args.solver), rungs))


if __name__ == "__main__":
    main()
