"""The locality flags (`--sig none`, `--sig-span S`) and split gons (`--gon split`), driving the
real CLI via subprocess.  docs/LOCALITY.md, docs/SPLIT-ETV.md.

Expected values are hand-derived or cited, never captured from the tool:

* clause counts: a quadruple p<q<r<t has span d = t-p; there are (n-d)*C(d-1,2) of them per d,
  and each contributes the 4 Heule-Scheucher clauses.  For n = 6: d=3: 3, d=4: 6, d=5: 6.
* the span-4 teeth instance (hand-built colouring in `test_span_flag_really_drops_a_quadruple`);
* cups-caps for arbitrary 2-colourings: Baek-Balko Thm 5 (Moshkovitz-Shapira), so a rung with
  no gon clause is UNSAT under `--sig none` at C(a+b-4, a-2)+1;
* split gons for arbitrary 2-colourings: Baek-Balko Thm 6, C_split(a,u,k) = the ETV threshold,
  so `--gon split --sig none` is SAT at N and UNSAT at N+1;
* the 33-vertex witness: Baek-Balko Thm 7 says such a 2-colouring exists (C_weak(7) > 33).
"""
import itertools
import json
import os
import subprocess

import pytest

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ES7 = os.path.join(HERE, "es7")
LOCALITY = os.path.join(HERE, "analysis", "locality.py")


def run(*args, check=True):
    out = subprocess.run([ES7, *map(str, args)], capture_output=True, text=True, timeout=300)
    if check:
        assert out.returncode == 0, out.stderr
    return out


def es7(*args):
    return json.loads(run(*args).stdout.strip().splitlines()[-1])


def clauses(*flags):
    out = run("encode", 7, 4, 5, 6, "--sym", "none", *flags)
    return json.loads(out.stderr.strip().splitlines()[-1])["clauses"]


def test_clause_counts_by_span():
    none = clauses("--sig", "none")
    assert clauses("--sig-span", 3) - none == 4 * 3
    assert clauses("--sig-span", 4) - none == 4 * (3 + 6)
    assert clauses() - none == 4 * (3 + 6 + 6)                # C(6,4) = 15 quadruples
    assert clauses("--sig-span", 5) == clauses()                # span n-1 is the full theory


def test_span_flag_really_drops_a_quadruple():
    # n = 5, P(7,4,5) (no gon clause; 4-caps and 5-cups forbidden).  Cube: o123=+, o125=-,
    # o135=+, so the span-4 quadruple (1,2,3,5) reads +,-,+,... : two sign changes.
    # Variables are numbered in itertools.combinations order: (1,2,3)=1, (1,2,5)=3, (1,3,5)=5.
    # By hand, "every triple + except o125 and o345" satisfies the cube, both span-3
    # quadruples ((1234): ++++, (2345): +++-), has no red 4-path (red triples 125, 345 are not
    # consecutive) and no blue 5-path (12345 needs o345 = +).  So SAT at span 3, while any
    # span >= 4 contains (1,2,3,5) and refutes the cube.
    cube = "1 -3 5"
    r3 = es7("solve", 7, 4, 5, 5, "--sym", "none", "--sig-span", 3, "--cube", cube)
    assert r3["result"] == "SAT" and r3["witness_ok"] and r3["full_signotope"] is False
    assert es7("solve", 7, 4, 5, 5, "--sym", "none", "--sig-span", 4, "--cube", cube)["result"] == "UNSAT"
    assert es7("solve", 7, 4, 5, 5, "--sym", "none", "--cube", cube)["result"] == "UNSAT"


@pytest.mark.parametrize("kab,n", [((7, 4, 5), 11), ((7, 5, 5), 21), ((6, 4, 5), 11)])
def test_cups_caps_rungs_need_no_axiom(kab, n):
    # C(a+b-4, a-2) + 1: (4,5): C(5,2)+1 = 11; (5,5): C(6,3)+1 = 21
    assert es7("solve", *kab, n, "--sig", "none")["result"] == "UNSAT"


@pytest.mark.parametrize("kab,N", [((4, 4, 4), 4), ((5, 4, 5), 7), ((5, 5, 5), 8),
                                   ((6, 4, 6), 11), ((6, 5, 6), 15)])
def test_split_etv_is_baek_balko_thm6(kab, N):
    # N = ETV threshold - 1, hand values in tests/test_controls.py THRESHOLDS
    # ((5,4,5): C(3,0)+C(3,1)+C(3,2) = 7; (6,4,6): C(4,0)+C(4,1)+C(4,2) = 11)
    flags = ("--gon", "split", "--sym", "none", "--sig", "none")
    sat = es7("solve", *kab, N, *flags)
    assert sat["result"] == "SAT" and sat["witness_ok"]
    assert es7("solve", *kab, N + 1, *flags)["result"] == "UNSAT"


def test_split_needs_sym_none_and_run_needs_full_theory():
    assert run("solve", 5, 5, 5, 8, "--gon", "split", check=False).returncode != 0
    assert run("solve", 6, 6, 6, 10, "--sym", "hs", "--sig", "none", check=False).returncode != 0
    assert run("run", 7, 5, 6, 26, "--len", 4, "--run-id", "x", "--sig", "none", "--dry-run",
               check=False).returncode != 0


def test_weak_seven_gon_witness():
    # Baek-Balko Thm 7: a 33-vertex 2-colouring with no 7-cap, 7-cup or weak 7-gon exists.
    path = os.path.join(HERE, "data", "witness-P777-n33-signone.json")
    assert json.loads(run("check", path).stdout)["witness_ok"]
    # It is 3-local: recompute the least span of a non-monotone quadruple here, independently.
    w = json.load(open(path))
    n = w["n"]
    o = dict(zip(itertools.combinations(range(1, n + 1), 3), (c == "+" for c in w["witness"])))
    spans = [t - p for p, q, r, t in itertools.combinations(range(1, n + 1), 4)
             if sum(x != y for x, y in itertools.pairwise(
                 [o[p, q, r], o[p, q, t], o[p, r, t], o[q, r, t]])) > 1]
    assert min(spans) == 4


def test_locality_driver_on_a_cups_caps_rung():
    out = subprocess.run([LOCALITY, "--rungs", "7,4,5", "--cap", "60", "--jobs", "1"],
                         capture_output=True, text=True, timeout=300)
    assert out.returncode == 0, out.stderr
    summ = json.loads(out.stdout.strip().splitlines()[-1])
    assert summ["summary"] and summ["first_unsat"] == "none" and summ["last_sat"] is None
