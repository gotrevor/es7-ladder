"""The P(7,5,6) human-proof attempt (docs/HUMAN-P756.md), driving the real tools via subprocess.

Expected values are hand-derived or cited, never captured from the tool:

* witness certificates (data/human-p756-w25.json, -w14.json) are re-verified here by direct
  triple lookups, independently of the analysis code that found them, and the colourings
  themselves by `./es7 check` (no red a-path, no blue b-path, no weak k-gon, no axiom);
* N(6,5,5) = C(4,1)+C(4,2)+C(4,3) = 14, N(6,4,6) = C(4,0)+C(4,1)+C(4,2) = 11 (by hand);
* Baek-Balko Lemma 11: chi_{5,6} lives on C(7,3) = 35 down-sets and its 25 down-sets with
  bounding box r+s <= 6 carry no split (hence no weak) 7-gon, so a 25-subset exists;
* Moshkovitz-Shapira / [BB] Thm 5 tightness: chi_{5,5} (C(6,3) = 20 vertices) has no red 5-path
  and no blue 5-path, so with k = a+b-2 = 8 (no gon type) the whole set is a hit;
* the all-blue colouring on 7 vertices: a part free of (4,4,4) has no blue 4-path (<= 3 points),
  a part free of (4,3,5) has no weak 4-gon of type (2,4), i.e. no blue 4-path (<= 3 points), so
  no split for L1(4,5) exists (3 + 3 < 7).
"""
import itertools
import json
import os
import subprocess
import tempfile

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ES7 = os.path.join(HERE, "es7")
HUNT = os.path.join(HERE, "analysis", "subset_hunt.py")
SPLIT = os.path.join(HERE, "analysis", "pascal_split.py")


def last_json(cmd):
    out = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
    assert out.stdout.strip(), out.stderr
    return json.loads(out.stdout.strip().splitlines()[-1])


def load(name):
    with open(os.path.join(HERE, "data", name)) as fh:
        w = json.load(fh)
    ts = list(itertools.combinations(range(w["n"]), 3))
    return w, {t: c == "+" for t, c in zip(ts, w["witness"])}


def is_path(blue, colour, p):
    return (all(p[i] < p[i + 1] for i in range(len(p) - 1))
            and all(blue[p[i], p[i + 1], p[i + 2]] == colour for i in range(len(p) - 2)))


def test_witnesses_are_gon_free():
    for name in ("human-p756-w25.json", "human-p756-w14.json"):
        r = last_json([ES7, "check", os.path.join(HERE, "data", name)])
        assert r["witness_ok"], (name, r)


def test_join_of_long_cups_without_gon():
    # Baek Lemma 5.1 (a = 4) forbids this; at a = 5 it happens in gon-free colourings.
    for name, b in (("human-p756-w25.json", 6), ("human-p756-w14.json", 5)):
        w, blue = load(name)
        j = w["join"]
        x, c1, c2 = j["vertex"], j["cup_ending_here"], j["cup_starting_here"]
        assert len(c1) == b - 1 and len(c2) == b - 1
        assert c1[-1] == x and c2[0] == x
        assert is_path(blue, True, c1) and is_path(blue, True, c2)


def test_separation_fails():
    # Baek Lemma 5.6 (a = 4): p_S <= q_S.  Here a (b-1)-cup starts right of where one ends.
    for name, b in (("human-p756-w25.json", 6), ("human-p756-w14.json", 5)):
        w, blue = load(name)
        s = w["separation"]
        assert s["p_S"] > s["q_S"]
        assert s["cup_starting_at_p_S"][0] == s["p_S"] and s["cup_ending_at_q_S"][-1] == s["q_S"]
        for c in (s["cup_starting_at_p_S"], s["cup_ending_at_q_S"]):
            assert len(c) == b - 1 and is_path(blue, True, c)


def test_pascal_split_by_red4_ends_too_big():
    # The right ends of red 4-paths number 16 > N(6,5,5) = 14.
    w, blue = load("human-p756-w25.json")
    ends = {c[-1] for c in w["red4_ends"]}
    assert len(ends) == 16 > 14
    for c in w["red4_ends"]:
        assert len(c) == 4 and is_path(blue, False, c)


def test_seven_interweaved_laced_cups_without_gon():
    w, blue = load("human-p756-w25.json")
    L = w["interweaved_laced"]
    assert len(L) == 7
    for t in L:
        c, l, r = t["cup"], t["lace_left"], t["lace_right"]
        assert len(c) == 5 and is_path(blue, True, c)
        assert l[-1] == c[0] and r[0] == c[-1] and len(l) + len(r) == 5
        assert is_path(blue, True, l) and is_path(blue, True, r)
    for s, t in itertools.combinations(L, 2):
        p, rr, q, ss = s["cup"][0], s["cup"][-1], t["cup"][0], t["cup"][-1]
        assert (p < q <= rr < ss) or (q < p <= ss < rr)


def test_bb_colouring_size_and_positive_control():
    r = last_json([HUNT, "7", "5", "6", "25", "--bb", "5,6", "--seed", "3", "--cap", "60"])
    assert r["source_n"] == 35 and r["result"] == "HIT" and r["witness_ok"]


def test_cups_caps_tightness_hit_and_card_none():
    r = last_json([HUNT, "8", "5", "5", "20", "--bb", "5,5", "--seed", "2", "--cap", "60"])
    assert r["source_n"] == 20 and r["result"] == "HIT" and r["witness_ok"]
    r = last_json([HUNT, "8", "5", "5", "21", "--bb", "5,5", "--seed", "2", "--cap", "60"])
    assert r["result"] == "NONE"


def test_hunt_finds_the_33_witness_itself():
    r = last_json([HUNT, "7", "7", "7", "33", "--witness",
                   os.path.join(HERE, "data", "witness-P777-n33-signone.json"), "--cap", "60"])
    assert r["result"] == "HIT" and r["witness_ok"]


def test_pascal_split_teeth_all_blue():
    n = 7
    w = "+" * len(list(itertools.combinations(range(n), 3)))
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
        json.dump({"n": n, "witness": w}, fh)
    try:
        r = last_json([SPLIT, "4", "5", "--witness", fh.name])
    finally:
        os.unlink(fh.name)
    assert r["result"] == "NOSPLIT"


def test_pascal_split_on_baek_rung():
    # L1(4,5) on drawn colourings of P(5,4,5) at N = 7 (Baek's rung, small): the tool must
    # return SPLITs whose parts it re-verifies; sizes must then be <= 4 and <= 3 (hand).
    out = subprocess.run([SPLIT, "4", "5", "--m", "7", "--seeds", "1-3", "--cube", "3"],
                         capture_output=True, text=True, timeout=300)
    recs = [json.loads(x) for x in out.stdout.splitlines() if x.strip()]
    hits = [r for r in recs if r["result"] == "SPLIT"]
    assert hits, recs
    for r in hits:
        assert len(r["A"]) <= 4 and r["m"] - len(r["A"]) <= 3


VERIFY = os.path.join(HERE, "analysis", "l1_verify.py")


def test_l1_verify_teeth_finds_counterexample():
    # --teeth demands B avoid (k-1, a-2, b) = (4, 2, 5): every edge is a red 2-path, so |B| <= 1;
    # A avoids (4, 4, 4), so |A| <= 4 by hand: on 5 vertices with no weak (3,3)-gon every pair
    # s < e (e - s >= 2) has all triples (s, x, e) of one colour c(s,e); no monochromatic 4-path
    # a<b<c<d needs c(a,c) != c(b,d) for all five 4-subsets, which forces c24 = c25 = c35 and
    # c24 != c35.  4 + 1 < 7, so on 7 vertices some colouring has no split.
    r = last_json([VERIFY, "4", "5", "--m", "7", "--teeth", "--cap", "60"])
    assert r["result"] == "COUNTEREXAMPLE"


def test_l1_verify_trivial_positive():
    # On 3 vertices A = all is free of (4,4,4): no 4-path fits, and a weak 4-gon of type (3,3)
    # would need the one triple to be red and blue at once.
    r = last_json([VERIFY, "4", "5", "--m", "3", "--cap", "60"])
    assert r["result"] == "VERIFIED"


# ---------------------------------------------------------------- round 2 (docs §6-§7)

RULES = os.path.join(HERE, "analysis", "split_rules.py")
STRONG = os.path.join(HERE, "analysis", "strong_sibling.py")


def test_strong_witness_17_by_brute_force():
    # data/strong-P747-n17.json: no red 4-path, no blue 7-path, no STRONG (3,6)-gon, checked
    # here over vertex subsets (independent of the CEGAR's path DP).  By Baek's theorem
    # (17 = C(6,2) + 2) it must contain a WEAK (3,6)-gon: a cup through w with xwz red.
    w, blue = load("strong-P747-n17.json")
    n = w["n"]
    assert n == 17
    for p in itertools.combinations(range(n), 4):
        assert not is_path(blue, False, p)
    for p in itertools.combinations(range(n), 7):
        assert not is_path(blue, True, p)
    weak = False
    for p in itertools.combinations(range(n), 6):
        if not is_path(blue, True, p):
            continue
        x, z = p[0], p[-1]
        for v in range(x + 1, z):
            if not blue[x, v, z]:
                assert v in p, ("strong (3,6)-gon", p, v)
                weak = True
    assert weak
    r = last_json([ES7, "check", os.path.join(HERE, "data", "strong-P747-n17.json")])
    assert not r["witness_ok"]          # es7 check sees the weak 7-gon


def test_strong_rung_control_sat_below_threshold():
    # Weak-free implies strong-free, and weak (6,4,6)-free colourings on 11 = C(5,2)+1 vertices
    # exist (Baek's bound is tight), so the strong CNF must be SAT at 11, in both checkers.
    for cmd in ([STRONG, "rung", "6", "--m", "11", "--cap", "60"],
                [STRONG, "general", "6", "--ka", "6,4", "--m", "11", "--cap", "60"]):
        assert last_json(cmd)["result"] == "SAT"


def _hand_colouring_4():
    # 4 vertices: 012 red, 013 red, 023 blue, 123 blue.  No 4-cap (123 blue), no 4-cup (012
    # red), no weak (3,4)-gon (no 4-cup at all): free for (5,4,5).  It has the (3,3)-gon
    # red 013 + blue 023.
    w = {(0, 1, 2): "-", (0, 1, 3): "-", (0, 2, 3): "+", (1, 2, 3): "+"}
    return {"n": 4, "witness": "".join(w[t] for t in sorted(w))}


def test_rules_on_hand_colouring():
    # R:ends takes B = ends of blue 4-paths = {} (there are none), leaving the (3,3)-gon in A:
    # fails on A.  The strip rule: canonical labels s(01) = 2 (012 red), all others 1; so
    # (alpha, beta) = 0:(1,1) 1:(1,2) 2:(2,2) 3:(3,3), subsets {alpha, beta+1} = {1,2} {1,3}
    # {2,3} {3,4}; the strip k = 1 is B = {0,1}, leaving A = {2,3}: valid.  L1 itself: B = {1}.
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
        json.dump(_hand_colouring_4(), fh)
    try:
        r = last_json([RULES, "rules", "4", "5", "--m", "4", "--witness", fh.name,
                       "--rules", "R:ends,strip"])
        assert r["rules"]["R:ends"]["fail"] == 1 and r["rules"]["R:ends"]["first_fail_part"] == "A"
        assert r["rules"]["strip"]["pass"] == 1
        r = last_json([RULES, "l1", "4", "5", "--m", "4", "--witness", fh.name])
        assert r["split"] == 1
    finally:
        os.unlink(fh.name)


def test_rules_all_colourings_on_three_vertices():
    # m = 3: the 2 colourings of one triple are both free for (5,4,5); no blue 4-path exists, so
    # R:ends picks B = {} and A = all has no (3,3)-gon (it would need the triple red and blue).
    r = last_json([RULES, "rules", "4", "5", "--m", "3", "--all", "--rules", "R:ends"])
    assert r["colourings"] == 2 and r["rules"]["R:ends"]["pass"] == 2


def test_l1_verify_symmetry_keeps_teeth():
    # Same hand argument as test_l1_verify_teeth_finds_counterexample: with lex-leader symmetry
    # breaking the orbit representative of the bad colouring must survive.
    r = last_json([VERIFY, "4", "5", "--m", "7", "--teeth", "--sym", "--cap", "60"])
    assert r["result"] == "COUNTEREXAMPLE"
    r = last_json([VERIFY, "5", "5", "--m", "3", "--sym", "--cap", "60"])
    assert r["result"] == "VERIFIED"


NOSPLIT = os.path.join(HERE, "analysis", "l1_nosplit_check.py")
EXTEND = os.path.join(HERE, "analysis", "extend_witness.py")


def free_brute(blue, V, a, b):
    """First-diagonal rung (a+b-4, a, b) inside V, by brute force over subsets: no red a-path,
    no blue b-path, no weak (a-1, b-1)-gon (red and blue paths with the same two ends)."""
    V = sorted(V)
    if any(is_path(blue, False, p) for p in itertools.combinations(V, a)):
        return False
    if any(is_path(blue, True, p) for p in itertools.combinations(V, b)):
        return False
    for x, z in itertools.combinations(V, 2):
        mid = [v for v in V if x < v < z]
        reds = [q for q in itertools.combinations(mid, a - 3)
                if is_path(blue, False, (x, *q, z))]
        if reds and any(is_path(blue, True, (x, *q, z))
                        for q in itertools.combinations(mid, b - 3)):
            return False
    return True


def test_l1_56_counterexample_is_free_and_unsplittable():
    # data/l1-56-nosplit-1.json: (7,5,6)-free (brute force here and ./es7 check), and BOTH
    # split instruments (CEGAR, explicit-structure SAT with two solvers) find no L1 split.
    w, blue = load("l1-56-nosplit-1.json")
    assert w["n"] == 25 and free_brute(blue, range(25), 5, 6)
    path = os.path.join(HERE, "data", "l1-56-nosplit-1.json")
    assert last_json([ES7, "check", path])["witness_ok"]
    assert last_json([NOSPLIT, "5", "6", path])["result"] == "NOSPLIT"
    assert last_json([SPLIT, "5", "6", "--witness", path])["result"] == "NOSPLIT"


def test_split_instrument_positive_control():
    # On w25 the explicit-structure check must find a split, re-verified here by brute force:
    # A free of (6,5,5), the rest free of (6,4,6); sizes then 14 + 11 (Pascal, tight at 25).
    r = last_json([NOSPLIT, "5", "6", os.path.join(HERE, "data", "human-p756-w25.json")])
    assert r["result"] == "SPLIT"
    _, blue = load("human-p756-w25.json")
    A = set(r["A"])
    assert free_brute(blue, A, 5, 5) and free_brute(blue, set(range(25)) - A, 4, 6)
    assert len(A) == 14


def test_refined_partition_on_counterexample():
    # L2(5,6): the counterexample does split into (5,5,4)-, (5,4,5)- and (6,4,6)-free classes,
    # each re-verified here by brute force; 7 + 7 + 11 = 25 forces the sizes.
    path = os.path.join(HERE, "data", "l1-56-nosplit-1.json")
    r = last_json([NOSPLIT, "5", "6", path, "--parts", "5,4;4,5;4,6"])
    assert r["result"] == "PARTITION"
    _, blue = load("l1-56-nosplit-1.json")
    C = r["classes"]
    assert sorted(v for c in C for v in c) == list(range(25))
    assert free_brute(blue, C[0], 5, 4) and free_brute(blue, C[1], 4, 5)
    assert free_brute(blue, C[2], 4, 6)
    assert [len(c) for c in C] == [7, 7, 11]


def test_extend_witness_control_and_counterexample():
    # Control: w25 with vertex 0 deleted extends back to 25 (re-insert it).  The L1
    # counterexample does not extend to 26 at any of the 26 positions (recorded result).
    w, blue = load("human-p756-w25.json")
    s = "".join("+" if blue[i + 1, j + 1, k + 1] else "-"
                for i, j, k in itertools.combinations(range(24), 3))
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
        json.dump({"n": 24, "witness": s}, fh)
    try:
        assert last_json([EXTEND, "7", "5", "6", "25", fh.name, "--cap", "120"])["result"] == "SAT"
    finally:
        os.unlink(fh.name)
        ext = fh.name.replace(".json", "-ext25.json")
        if os.path.exists(ext):
            os.unlink(ext)
    r = last_json([EXTEND, "7", "5", "6", "26", os.path.join(HERE, "data", "l1-56-nosplit-1.json"),
                   "--cap", "120"])
    assert r["result"] == "UNSAT" and r["placements_tried"] == 26


# ---------------------------------------------------------------- round 3 (docs §10-§13)

L2CEGAR = os.path.join(HERE, "analysis", "l2_cegar.py")
OBSTR = os.path.join(HERE, "analysis", "l1_obstruction.py")
HOLES = os.path.join(HERE, "analysis", "alpha_holes.py")


def has_path(blue, V, colour, length):
    return any(is_path(blue, colour, p) for p in itertools.combinations(sorted(V), length))


def has_gon(blue, V, al, be):
    V = sorted(V)
    for x, z in itertools.combinations(V, 2):
        mid = [v for v in V if x < v < z]
        if any(is_path(blue, False, (x, *q, z)) for q in itertools.combinations(mid, al - 2)) and \
                any(is_path(blue, True, (x, *q, z)) for q in itertools.combinations(mid, be - 2)):
            return True
    return False


def test_l2_cegar_known_answers():
    # Teeth: aimed at L1 itself (parts 5,5;4,6) next to a known L1 counterexample, the 2QBF must
    # return a counterexample, and the brute-force enumerator must confirm it has no split.
    # Trivial positive: on 6 vertices every colouring has the L2 partition 2 + 2 + 2 (no
    # forbidden structure of any part has fewer than 3 vertices), so the full 2QBF must VERIFY.
    with tempfile.TemporaryDirectory() as d:
        out = os.path.join(d, "cx.json")
        r = last_json([L2CEGAR, "cegar", "5", "6", "--m", "25", "--parts", "5,5;4,6", "--seeds",
                       os.path.join(HERE, "data", "l1-56-nosplit-1.json"), "--agree", "0.7",
                       "--tries", "2", "--cap", "120", "--save", out])
        assert r["result"] == "COUNTEREXAMPLE"
        assert last_json([NOSPLIT, "5", "6", out])["result"] == "NOSPLIT"
    r = last_json([L2CEGAR, "cegar", "5", "6", "--m", "6", "--cube", "0", "--tries", "1",
                   "--per-seed", "100000", "--cap", "120"])
    assert r["result"] == "VERIFIED"


def test_refinement_b_is_false_but_l2_holds_there():
    # data/l2b-56-nopartition-1.json: (7,5,6)-free (brute force + ./es7 check); no partition
    # into (6,5,5)-, (5,4,5)-, (5,3,6)-free classes (two solvers over explicit structures); but an
    # L2 partition exists, re-verified here by brute force, sizes forced to 7 + 7 + 11.
    path = os.path.join(HERE, "data", "l2b-56-nopartition-1.json")
    w, blue = load("l2b-56-nopartition-1.json")
    assert w["n"] == 25 and free_brute(blue, range(25), 5, 6)
    assert last_json([ES7, "check", path])["witness_ok"]
    assert last_json([NOSPLIT, "5", "6", path, "--parts", "5,5;4,5;3,6"])["result"] == "NONE"
    r = last_json([NOSPLIT, "5", "6", path, "--parts", "5,4;4,5;4,6"])
    C = r["classes"]
    assert sorted(v for c in C for v in c) == list(range(25))
    assert free_brute(blue, C[0], 5, 4) and free_brute(blue, C[1], 4, 5)
    assert free_brute(blue, C[2], 4, 6)


def test_every_structure_type_is_needed_for_the_obstruction():
    # On the first L1 counterexample, dropping any one of the four structure types that occur
    # (A side: blue 5-paths, (4,4)-gons; B side: red 4-paths, (3,5)-gons) lets it split.  Each
    # relaxed split is re-verified here by brute force against the relaxed definition.
    w, blue = load("l1-56-nosplit-1.json")
    with tempfile.NamedTemporaryFile("w", suffix=".jsonl", delete=False) as fh:
        fh.write(json.dumps(w) + "\n")
    try:
        r = last_json([OBSTR, fh.name, "--drop"])
    finally:
        os.unlink(fh.name)
    d = r["split_if_dropped"]
    V = set(range(25))
    A = set(d["A:gon44"])
    assert not has_path(blue, A, False, 5) and not has_path(blue, A, True, 5)
    assert free_brute(blue, V - A, 4, 6)
    A = set(d["A:blue5"])
    assert not has_path(blue, A, False, 5) and not has_gon(blue, A, 4, 4)
    assert free_brute(blue, V - A, 4, 6)
    A = set(d["B:red4"])
    assert free_brute(blue, A, 5, 5)
    assert not has_path(blue, V - A, True, 6) and not has_gon(blue, V - A, 3, 5)
    A = set(d["B:gon35"])
    assert free_brute(blue, A, 5, 5)
    assert not has_path(blue, V - A, False, 4) and not has_path(blue, V - A, True, 6)


def test_vertex_minimal_l1_counterexample_on_21():
    # data/l1-56-nosplit-m21.json: (7,5,6)-free, no L1 split, and every one-vertex deletion
    # splits (the split re-verified here by brute force): a vertex-minimal counterexample.
    path = os.path.join(HERE, "data", "l1-56-nosplit-m21.json")
    w, blue = load("l1-56-nosplit-m21.json")
    assert w["n"] == 21 and free_brute(blue, range(21), 5, 6)
    assert last_json([NOSPLIT, "5", "6", path])["result"] == "NOSPLIT"
    with tempfile.TemporaryDirectory() as d:
        for v in range(21):
            keep = [x for x in range(21) if x != v]
            s = "".join("+" if blue[keep[i], keep[j], keep[k]] else "-"
                        for i, j, k in itertools.combinations(range(20), 3))
            p = os.path.join(d, f"del{v}.json")
            with open(p, "w") as fh:
                json.dump({"n": 20, "witness": s}, fh)
            r = last_json([NOSPLIT, "5", "6", p])
            assert r["result"] == "SPLIT", v
            A = {keep[i] for i in r["A"]}
            assert free_brute(blue, A, 5, 5) and free_brute(blue, set(keep) - A, 4, 6)


def test_alpha_statistic_injective_with_three_holes_at_4_5():
    # [Baek] section 3: the alpha-statistic is injective on 4-cap-free sets, into the 2-subsets
    # of [5] (C(5,2) = 10 slots); a (5,4,5)-free set on N = 7 vertices therefore misses exactly
    # 10 - 7 = 3 = C(3,1) slots (the holes), whatever their positions.
    r = last_json([HOLES, "4", "5", "--m", "7", "--all"])
    assert r["non_injective_or_out_of_range"] == 0 and r["colourings"] > 0
    assert all(len(h) == 3 for h, _, _ in r["top"])
