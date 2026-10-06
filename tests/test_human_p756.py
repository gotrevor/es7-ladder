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
