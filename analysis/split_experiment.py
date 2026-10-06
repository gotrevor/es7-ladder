#!/usr/bin/env -S uv run --quiet python3
"""Paired split experiment: does splitting a finished Run-1 subcube further pay?

For each sampled subcube X (picked by its Run-1 time from results.jsonl, read-only), solve X
itself (baseline) and every child of X under a candidate extra split, side by side on the same
worker pool, so the ratio sum(children)/baseline is measured under the same load.

Variants (each child set covers X exactly: 2^m sign assignments to m fresh variables):
  minus    split o(i,i+2,i+4) at every (-,+,-) on the window (es7 refine_alt, the driver's stage 1)
  ext2     split the two consecutive triples just outside the window, s_{lo-1} and s_{hi+1}
  hs       the (+,-,+) split itself (use with --level parent: unrefined parent vs Run 1's split)

--level parent picks whole window cubes whose every Run-1 subcube is done, by the SUM of their
subcube times, and uses the unrefined parent as the baseline.

usage: analysis/split_experiment.py RUN_ID --lo 15 --hi 60 --sample 6 --variant minus
         [--jobs 2] [--deadline 570] [--cap 300] [--seed 1] [--out data/split-....jsonl]
Every solver call is hard-killed at min(cap, time left before the deadline).
"""
import argparse
import importlib.machinery
import importlib.util
import itertools
import json
import os
import random
import threading
import time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def load_es7():
    loader = importlib.machinery.SourceFileLoader("es7mod", os.path.join(HERE, "es7"))
    spec = importlib.util.spec_from_loader("es7mod", loader)
    mod = importlib.util.module_from_spec(spec)
    loader.exec_module(mod)
    return mod


def children(es7, variant, lits, O, n, W):
    if variant == "minus":
        return es7.refine_alt(lits, O, n, "-+-")
    if variant == "hs":
        return es7.refine_alt(lits, O, n, "+-+")
    if variant == "ext2":
        vs = [O[i, i + 1, i + 2] for i in (W[0] - 1, W[-1] + 1)]
        return [lits + [v if bit else -v for v, bit in zip(vs, bits)]
                for bits in itertools.product((False, True), repeat=len(vs))]
    raise SystemExit(f"unknown variant {variant}")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("run_id")
    ap.add_argument("--lo", type=float, required=True)
    ap.add_argument("--hi", type=float, required=True)
    ap.add_argument("--sample", type=int, default=6)
    ap.add_argument("--variant", action="append", required=True)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--deadline", type=float, default=570)
    ap.add_argument("--cap", type=float, default=300)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--level", default="subcube", choices=["subcube", "parent"])
    ap.add_argument("--out")
    args = ap.parse_args()
    if args.jobs > 2:
        raise SystemExit("this experiment shares the Mac with Run 1: --jobs <= 2")
    t_start = time.time()
    es7 = load_es7()
    with open(os.path.join(HERE, "runs", args.run_id, "config.json")) as fh:
        cfg = json.load(fh)
    times = {}
    with open(os.path.join(HERE, "runs", args.run_id, "results.jsonl")) as fh:
        for line in fh:
            try:
                r = json.loads(line)
            except json.JSONDecodeError:
                continue
            if "id" in r and r["result"] == "unsat" and r["id"].count(".") == 1:
                times[r["id"]] = r["seconds"]
    if args.level == "parent":
        groups = {}
        for i, t in times.items():
            groups.setdefault(i.split(".")[0], []).append(t)
        with open(os.path.join(HERE, "runs", "cubes-L16.txt")) as fh:
            fh.readline()
            sig = ["".join("+" if int(x) > 0 else "-" for x in line.split()) for line in fh]
        full = {p: sum(ts) for p, ts in groups.items()
                if len(ts) == 2 ** sum(sig[int(p)][i:i + 3] == "+-+" for i in range(len(sig[0]) - 2))}
        times = full
    pool = sorted(i for i, t in times.items() if args.lo <= t <= args.hi)
    rng = random.Random(args.seed)
    pick = rng.sample(pool, min(args.sample, len(pool)))
    k, a, b, n = cfg["k"], cfg["a"], cfg["b"], cfg["n"]
    E, O, meta = es7.encode(k, a, b, n, cfg["sym"], cfg["lex"])
    inv = {v: t for t, v in O.items()}
    W, cubes, _ = es7.gen_cubes(k, a, b, n, cfg["len"], cfg["sym"], O)
    assert W == cfg["window"]
    body = es7.dimacs(E).split("\n", 1)[1]
    tasks = []
    for sid in pick:
        if args.level == "parent":
            x = cubes[int(sid)]
        else:
            p, j = map(int, sid.split("."))
            x = es7.refine_alt(cubes[p], O, n, "+-+", inv)[j]
        tasks.append((sid, "base", 0, x))
        for v in args.variant:
            for ci, c in enumerate(children(es7, v, x, O, n, W)):
                tasks.append((sid, v, ci, c))
    deadline = t_start + args.deadline
    lock = threading.Lock()
    out = open(args.out, "a") if args.out else None
    header = {"experiment": "split", "run_id": args.run_id, "lo": args.lo, "hi": args.hi,
              "variants": args.variant, "picked": {s: times[s] for s in pick}, "jobs": args.jobs,
              "cap": args.cap, "deadline_s": args.deadline, "seed": args.seed,
              "t": time.strftime("%Y-%m-%dT%H:%M:%S")}
    print(json.dumps(header), flush=True)
    if out:
        out.write(json.dumps(header) + "\n")

    def one(task):
        sid, v, ci, lits = task
        left = deadline - time.time()
        if left <= 1:
            rec = {"id": sid, "variant": v, "child": ci, "result": "SKIPPED", "time": 0}
        else:
            text = f"p cnf {E.nv} {len(E.cl) + len(lits)}\n" + body + "".join(f"{x} 0\n" for x in lits)
            res, dt, _ = es7.run_solver(text, cfg["solver"], min(args.cap, left))
            rec = {"id": sid, "variant": v, "child": ci, "result": res, "time": round(dt, 2)}
        with lock:
            print(json.dumps(rec), flush=True)
            if out:
                out.write(json.dumps(rec) + "\n")
                out.flush()
        return rec

    with ThreadPoolExecutor(max_workers=args.jobs) as ex:
        recs = list(ex.map(one, tasks))
    summ = {"summary": True, "pairs": []}
    for sid in pick:
        base = [r for r in recs if r["id"] == sid and r["variant"] == "base"][0]
        row = {"id": sid, "run1_s": times[sid], "base": base["time"], "base_result": base["result"]}
        for v in args.variant:
            ch = [r for r in recs if r["id"] == sid and r["variant"] == v]
            row[v] = {"n": len(ch), "sum": round(sum(r["time"] for r in ch), 2),
                      "max": max(r["time"] for r in ch),
                      "complete": all(r["result"] == "UNSAT" for r in ch)}
        summ["pairs"].append(row)
    print(json.dumps(summ), flush=True)
    if out:
        out.write(json.dumps(summ) + "\n")


if __name__ == "__main__":
    main()
