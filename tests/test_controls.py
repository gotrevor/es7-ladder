"""Known-answer controls for the es7 encoder, driving the real CLI via subprocess.

Every expected value below comes from the literature, never from this tool's output:

* threshold N(k,a,b)+1 = sum_{i=k-b}^{a-2} C(k-2,i) + 1  (Erdos-Tuza-Valtr; Baek 2206.04260
  Conj. 2 / Def. 1.4).  Hand-computed values are written out literally in THRESHOLDS.
* SAT at N(k,a,b): the ETV lower-bound constructions (Valtr's construction, Baek-Balko 2025 §3)
  give N points with no k-gon / a-cap / b-cup, so the signotope CNF must be SAT there.
* UNSAT at N+1 for the k <= 6 rungs: P(6,6,6) is g(6) = 17 (Szekeres-Peters 2006); the other
  k <= 6 rungs follow from it by ETV Theorem 1.5 (Baek 2206.04260: P(n,a,b) => P(n,a',b')
  for a' <= a, b' <= b).  P(k,a,b) with k >= a+b-3 is the cups-caps theorem (P(7,5,5)).
  P(7,4,7) is Baek's theorem P(n,4,n) (C(n-1,2)+2 points force a 4-cap or an n-gon).
* P(7,5,6) is OPEN at 26; only the SAT side at 25 is a control.  Likewise the next rungs
  P(7,5,7) (open at 27) and P(7,6,6) (open at 31) contribute only their SAT side at N.

Each solver call here is bounded (timeouts below); the whole suite runs in a few minutes.
"""
import json
import os
import subprocess

import pytest

ES7 = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "es7")

# (k, a, b): threshold N+1, hand-computed from the ETV formula
THRESHOLDS = {
    (4, 4, 4): 5,    # C(2,0)+C(2,1)+C(2,2) = 4
    (5, 5, 5): 9,    # 2^3 = 8
    (6, 5, 5): 15,   # C(4,1)+C(4,2)+C(4,3) = 4+6+4 = 14
    (6, 5, 6): 16,   # C(4,0)+...+C(4,3) = 1+4+6+4 = 15
    (6, 6, 6): 17,   # 2^4 = 16  (g(6) = 17)
    (7, 4, 7): 17,   # C(5,0)+C(5,1)+C(5,2) = 1+5+10 = 16 = C(6,2)+1
    (7, 5, 5): 21,   # C(5,2)+C(5,3) = 20 = C(6,3)
    (7, 5, 6): 26,   # C(5,1)+C(5,2)+C(5,3) = 5+10+10 = 25
    (7, 5, 7): 27,   # C(5,0)+...+C(5,3) = 1+5+10+10 = 26
    (7, 6, 6): 31,   # C(5,1)+...+C(5,4) = 5+10+10+5 = 30
    (7, 6, 7): 32,   # C(5,0)+...+C(5,4) = 31
    (7, 7, 7): 33,   # 2^5 = 32  (Erdos-Szekeres conjecture for k = 7)
}


def es7(*args, timeout=700):
    out = subprocess.run([ES7, *map(str, args)], capture_output=True, text=True, timeout=timeout)
    assert out.returncode == 0, out.stderr
    return json.loads(out.stdout.strip().splitlines()[-1])


@pytest.mark.parametrize("kab,expected", sorted(THRESHOLDS.items()))
def test_threshold_formula(kab, expected):
    assert es7("info", *kab)["threshold"] == expected


def test_gon_types_P756():
    # a 7-gon = alpha-cap + beta-cup sharing endpoints, alpha+beta = 9; alpha <= 4 (no 5-cap),
    # beta <= 5 (no 6-cup) leaves exactly (4,5).
    assert es7("info", 7, 5, 6)["gon_types"] == [[4, 5]]


def test_gon_types_next_rungs():
    # P(7,5,7): alpha <= 4, beta <= 6, alpha+beta = 9 -> (3,6), (4,5).
    # P(7,6,6): alpha <= 5, beta <= 5 -> (4,5), (5,4).
    assert es7("info", 7, 5, 7)["gon_types"] == [[3, 6], [4, 5]]
    assert es7("info", 7, 6, 6)["gon_types"] == [[4, 5], [5, 4]]


SAT_AT_N = [(4, 4, 4, 4), (5, 5, 5, 8), (6, 5, 5, 14), (6, 5, 6, 15), (6, 6, 6, 16),
            (7, 4, 7, 16), (7, 5, 5, 20), (7, 5, 6, 25), (7, 5, 7, 26), (7, 6, 6, 30)]


@pytest.mark.parametrize("sym", ["none", "mirror"])
@pytest.mark.parametrize("k,a,b,n", SAT_AT_N)
def test_sat_at_threshold_minus_one(k, a, b, n, sym):
    assert n == THRESHOLDS[k, a, b] - 1
    r = es7("solve", k, a, b, n, "--sym", sym, "--timeout", 120)
    assert r["result"] == "SAT"
    assert r["witness_ok"], r          # independent DP checker agrees it is a counterexample


UNSAT_AT_N1 = [(4, 4, 4, 5, 30), (5, 5, 5, 9, 30), (6, 5, 5, 15, 60), (7, 5, 5, 21, 60),
               (7, 4, 7, 17, 60), (6, 5, 6, 16, 300)]


@pytest.mark.parametrize("k,a,b,n,limit", UNSAT_AT_N1)
def test_unsat_at_threshold_mirror(k, a, b, n, limit):
    assert n == THRESHOLDS[k, a, b]
    r = es7("solve", k, a, b, n, "--sym", "mirror", "--timeout", limit)
    assert r["result"] == "UNSAT", r


def test_g6_unsat_hs_break():
    # g(6) = 17 with the Heule-Scheucher projective break (valid because a = b = k).
    r = es7("solve", 6, 6, 6, 17, "--sym", "hs", "--timeout", 300)
    assert r["result"] == "UNSAT", r


def test_g6_sat_at_16_hs_break():
    r = es7("solve", 6, 6, 6, 16, "--sym", "hs", "--timeout", 60)
    assert r["result"] == "SAT" and r["witness_ok"], r


def test_hs_refused_for_cap_cup_problems():
    out = subprocess.run([ES7, "solve", "7", "5", "6", "10", "--sym", "hs"],
                         capture_output=True, text=True, timeout=60)
    assert out.returncode != 0 and "only sound" in (out.stderr + out.stdout)


@pytest.mark.parametrize("k,a,b,n", [(6, 5, 6, 15), (7, 5, 6, 25)])
def test_mirror_break_keeps_sat_models_on_both_sides(k, a, b, n):
    """Teeth check for the lex-leader: forcing the most significant mirror comparison to be
    strict in the allowed direction stays SAT, and forcing the forbidden direction is UNSAT."""
    # s_i = o(i,i+1,i+2) is variable index of triple (i,i+1,i+2) in lexicographic order of
    # combinations(1..n, 3); compute it here independently of the encoder.
    from itertools import combinations
    idx = {t: j + 1 for j, t in enumerate(combinations(range(1, n + 1), 3))}
    # most central mirror pair (i, n-1-i), i < n-1-i
    i = (n - 2) // 2 if (n - 1) % 2 else (n - 1) // 2 - 1
    j = n - 1 - i
    left, right = idx[i, i + 1, i + 2], idx[j, j + 1, j + 2]
    bad = es7("solve", k, a, b, n, "--cube", f"{left} {-right}", "--timeout", 120)
    assert bad["result"] == "UNSAT", bad
    none = es7("solve", k, a, b, n, "--sym", "none", "--cube", f"{left} {-right}", "--timeout", 120)
    assert none["result"] == "SAT", none   # the region exists; only the break removes it


def test_cube_cover_P656_n16():
    """Cube-and-conquer is complete on a known-UNSAT instance: every kept cube is UNSAT."""
    r = subprocess.run([ES7, "probe", "6", "5", "6", "16", "--len", "6", "--sample", "1000",
                        "--cap", "120", "--jobs", "2"], capture_output=True, text=True, timeout=900)
    assert r.returncode == 0, r.stderr
    lines = [json.loads(x) for x in r.stdout.strip().splitlines()]
    head, recs, summ = lines[0], lines[1:-1], lines[-1]
    assert len(recs) == head["cubes"] > 0
    assert all(x["result"] == "UNSAT" for x in recs), recs


def test_cube_cover_P756_n25_has_sat_cube():
    """...and on a known-SAT instance, some kept cube is SAT (the cubes do not lose models)."""
    r = subprocess.run([ES7, "probe", "7", "5", "6", "25", "--len", "4", "--sample", "1000",
                        "--cap", "120", "--jobs", "2"], capture_output=True, text=True, timeout=900)
    assert r.returncode == 0, r.stderr
    summ = json.loads(r.stdout.strip().splitlines()[-1])
    assert summ["sat"] >= 1, summ


@pytest.mark.parametrize("k,a,b,n,L", [(7, 5, 6, 25, 6), (6, 5, 6, 15, 6), (6, 6, 6, 16, 5)])
def test_dropped_cubes_are_refuted(k, a, b, n, L):
    """Teeth for the cube generator: every cube it drops (pattern-forbidden or lex-violating)
    must be UNSAT against the full formula, on SAT instances where wrongly dropping a region
    would lose models.  Together with the kept cubes, the window is covered exhaustively."""
    r = subprocess.run([ES7, "cubes", str(k), str(a), str(b), str(n), "--len", str(L), "--list-dropped"],
                       capture_output=True, text=True, timeout=120)
    lines = r.stdout.strip().splitlines()
    head = json.loads(lines[0])
    dropped = lines[1:]
    assert len(dropped) == head["dropped"] > 0
    assert head["cubes"] + head["dropped"] == 2 ** L
    for c in dropped:
        res = es7("solve", k, a, b, n, "--cube", c, "--timeout", 60)
        assert res["result"] == "UNSAT", (c, res)


def test_refinement_splits_each_alternation():
    """HS §5 refinement.  Cube 1385 of P(7,5,6) n=26 L=16 has window s_5..s_20 with signs
    -+-++-+-+-+-+-+- : the (+,-,+) pattern starts at window offsets 1,4,6,8,10,12 (counted by
    hand), so it splits into 2^6 = 64 subcubes, each extending the parent by 6 literals."""
    r = subprocess.run([ES7, "cubes", "7", "5", "6", "26", "--len", "16", "--list"],
                       capture_output=True, text=True, timeout=120)
    parent = r.stdout.splitlines()[1 + 1385].split()
    assert "".join("+" if int(x) > 0 else "-" for x in parent) == "-+-++-+-+-+-+-+-"
    r = subprocess.run([ES7, "cubes", "7", "5", "6", "26", "--len", "16", "--parent", "1385", "--list"],
                       capture_output=True, text=True, timeout=120)
    lines = r.stdout.splitlines()
    assert json.loads(lines[0])["cubes"] == 64
    subs = [x.split() for x in lines[1:]]
    assert all(s[:16] == parent and len(s) == 22 for s in subs)
    assert len({tuple(s[16:]) for s in subs}) == 64      # all sign combinations, i.e. a cover
