"""`es7 probe --refine hs` and `--deadline`, driven through the real CLI.

Expected values are hand-derived, never captured from the tool:
* `--refine hs` samples from the (+,-,+) refinement of every window cube, so the population
  size is sum over kept cubes of 2^m, m = number of (+,-,+) occurrences in the cube's sign
  string (counted here from `es7 cubes --list`, the same rule as tests/test_run.py).
* P(6,5,6) at n = 16 without symmetry breaking takes about 80 s as one instance (PLAN §3), so
  with a 2-cube window some cube needs well over 2 s; a 2 s deadline must cut or skip it.
"""
import json
import os
import subprocess
import time

ES7 = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "es7")


def run(*args, timeout=300):
    r = subprocess.run([ES7, *map(str, args)], capture_output=True, text=True, timeout=timeout)
    assert r.returncode == 0, r.stderr
    return [json.loads(line) for line in r.stdout.strip().splitlines()]


def test_refine_hs_population_is_all_subcubes():
    out = subprocess.run([ES7, "cubes", "6", "5", "6", "16", "--len", "13", "--sym", "mirror",
                          "--lex", "consec", "--list"], capture_output=True, text=True, check=True)
    lines = out.stdout.splitlines()[1:]
    sigs = ["".join("+" if int(x) > 0 else "-" for x in line.split()) for line in lines]
    expected = sum(2 ** sum(s[i:i + 3] == "+-+" for i in range(len(s) - 2)) for s in sigs)
    assert expected > len(sigs)                     # the refinement really splits something
    recs = run("probe", 6, 5, 6, 16, "--len", 13, "--sym", "mirror", "--lex", "consec",
               "--refine", "hs", "--sample", 2, "--cap", 60, "--jobs", 2)
    assert recs[0]["cubes"] == expected
    assert recs[0]["refine"] == "hs"
    assert all(r["result"] == "UNSAT" for r in recs if "cube" in r)   # n = N+1 is UNSAT


def test_deadline_bounds_wall_time():
    t0 = time.time()
    recs = run("probe", 6, 5, 6, 16, "--len", 2, "--sym", "none", "--sample", 4, "--cap", 60,
               "--jobs", 2, "--deadline", 2)
    wall = time.time() - t0
    cubes = [r for r in recs if "cube" in r]
    assert all(r["time"] <= 4 for r in cubes), cubes
    assert any(r["result"] in ("DEADLINE", "SKIPPED") for r in cubes), cubes
    assert recs[-1]["summary"] and recs[-1]["deadline_cut"] >= 1
    assert wall < 30                                 # encode + 2 s of solving, not 4 x 60 s
