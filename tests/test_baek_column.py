"""The two-step Pascal split on Baek's column (docs/HUMAN-P756.md §14), driving
`analysis/baek_column.py` via subprocess.

Expected values are hand-derived or taken from Baek's paper (arXiv 2206.04260), never captured
from the tool:

* N(b,4,b) = C(b-1,2) + 1 splits as [C(b-3,2) + 1] + (b-3) + (b-2) (Pascal twice, by hand);
* at b = 5 the leaves are "any two points" twice and "a blue triple" once, and any 4 vertices
  of a 4-cap-free colouring carry a blue triple (all four triples red is a red 4-path), so
  every (5,4,5)-free colouring has the two-step partition;
* Baek's (**) ([Baek] proof of Thm 5.10): on a 4-cap, n-cup-free set with all beta-rows
  nonempty and his choice of side, S - Delta has no (n-1)-cup.  On gon-free sets at
  m = C(n-1,2)+1 the side choice is always available (Lemmas 5.7 + 5.2), so S - Delta is
  (n-1)-cup-free on every such colouring.  Teeth: at full occupancy m = C(n,2) (cups-caps, no
  gon condition) the top beta-row is an (n-1)-cup of label-1 edges (Cor. 4.3) and Delta takes
  only rows 1..n-2, so S - Delta keeps it on either side;
* the all-blue colouring on 5 vertices at b = 6: no red triple, beta(p) = p + 1, every edge has
  label 1, so Delta = {0,1,2,3} (a cup set of 4 = b-2 points), then Delta of {4} is {4}, A1
  empty: valid; ends: R(S) = {4} (the only 5-cup ends there), R({0..3}) for 4-cups = {3},
  A1 = {0,1,2} has no 4-path and no red triple: valid.
"""
import itertools
import json
import math
import os
import subprocess
import tempfile

from test_human_p756 import free_brute, last_json

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ES7 = os.path.join(HERE, "es7")
TOOL = os.path.join(HERE, "analysis", "baek_column.py")


def run(*args):
    return last_json([TOOL, *map(str, args)])


def test_two_step_arithmetic_and_leaves():
    for b in range(5, 10):
        assert math.comb(b - 1, 2) + 1 == (math.comb(b - 3, 2) + 1) + (b - 3) + (b - 2)
    r = run(7, "--m", 12, "--samples", 3, "--seed", 1)
    assert r["parts"] == [[5, 4, 5], [5, 3, 6], [6, 3, 7]]


def test_two_step_trivial_at_b5():
    r = run(5, "--m", 7, "--samples", 40, "--seed", 3)
    assert r["colourings"] == 40 and r["valid"]["exists"] == 40


def test_all_blue_control():
    n = 5
    w = "+" * math.comb(n, 3)
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
        json.dump({"n": n, "witness": w}, fh)
        path = fh.name
    try:
        r = run(6, "--witness", path)
    finally:
        os.unlink(path)
    assert r["colourings"] == 1
    assert r["valid"]["baek2"] == 1 and r["valid"]["ends2"] == 1 and r["valid"]["exists"] == 1


def test_baek_delta_cup_half_on_gon_free_sets():
    r = run(6, "--m", 11, "--samples", 100, "--seed", 9, "--delta-audit")
    assert r["colourings"] == 100
    assert r["rest_cup_free"] == 100           # Baek's (**)
    assert r["rest_gon_free"] < 100            # the gon half is not given (the finding)


def test_baek_delta_teeth_full_occupancy():
    r = run(6, "--m", 15, "--samples", 20, "--seed", 9, "--cupscaps", "--delta-audit")
    assert r["colourings"] == 20 and r["rest_cup_free"] == 0


def load(name):
    with open(os.path.join(HERE, "data", name)) as fh:
        w = json.load(fh)
    ts = list(itertools.combinations(range(w["n"]), 3))
    return w, {t: c == "+" for t, c in zip(ts, w["witness"])}


def test_t7_witness_is_free_and_partitions_by_brute_force():
    name = "baek-column-T7-anyfail-s31.json"
    r = last_json([ES7, "check", os.path.join(HERE, "data", name)])
    assert r["witness_ok"], r
    w, blue = load(name)
    assert w["n"] == 16 and (w["k"], w["a"], w["b"]) == (7, 4, 7)
    P = w["partition"]
    A1, A2, B = P["A1 (5,4,5)"], P["A2 (5,3,6)"], P["B (6,3,7)"]
    assert sorted(A1 + A2 + B) == list(range(16))
    assert (len(A1), len(A2), len(B)) == (7, 4, 5)       # 7 + 4 + 5 = 16 = N(7,4,7)
    assert free_brute(blue, A1, 4, 5)
    assert free_brute(blue, A2, 3, 6) and free_brute(blue, B, 3, 7)


def test_t7_witness_defeats_every_rule_family():
    r = run(7, "--witness", os.path.join(HERE, "data", "baek-column-T7-anyfail-s31.json"))
    v = r["valid"]
    assert r["colourings"] == 1 and v["exists"] == 1
    assert all(v[f] == 0 for f in ("ends2", "delta2", "baek2", "fixed2", "strip2", "any"))


def test_t8_witnesses_partition_by_brute_force():
    for name in ("baek-column-T8-anyfail-s81.json", "baek-column-T8-anyfail-s91.json"):
        w, blue = load(name)
        P = list(w["partition"].values())
        assert sorted(sum(P, [])) == list(range(22))
        assert [len(c) for c in P] == [11, 5, 6]          # 11 + 5 + 6 = 22 = N(8,4,8)
        assert free_brute(blue, P[1], 3, 7) and free_brute(blue, P[2], 3, 8)
