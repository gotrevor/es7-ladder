"""`analysis/witness_to_lean.py`: the Lean data file for the 33-vertex witness, driving the real CLI.

The Lean side checks the decode (`rank_enum`: the closed-form rank enumerates 0..C(33,3)-1 in
lexicographic order).  Here: the committed data file is exactly what the generator produces from
the committed JSON, the signs survive verbatim, and malformed input is refused.
"""
import json
import os
import re
import subprocess

HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GEN = os.path.join(HERE, "analysis", "witness_to_lean.py")
JSON = "data/witness-P777-n33-signone.json"
LEAN = os.path.join(HERE, "lean", "ES7Compute", "Witness33Data.lean")


def gen(src, out):
    return subprocess.run([GEN, src, "--name", "witness33", "--out", out], cwd=HERE,
                          capture_output=True, text=True)


def test_committed_file_is_regenerable(tmp_path):
    out = tmp_path / "W.lean"
    r = gen(JSON, str(out))
    assert r.returncode == 0, r.stderr
    assert out.read_text() == open(LEAN).read()


def test_signs_verbatim():
    signs = "".join(re.findall(r'"([+-]+)"', open(LEAN).read()))
    with open(os.path.join(HERE, JSON)) as f:
        assert signs == json.load(f)["witness"]
    assert len(signs) == 33 * 32 * 31 // 6  # C(33,3) = 5456


def test_refuses_wrong_length(tmp_path):
    bad = tmp_path / "bad.json"
    bad.write_text(json.dumps({"n": 33, "witness": "+-" * 10}))
    r = gen(str(bad), str(tmp_path / "W.lean"))
    assert r.returncode != 0 and "bad witness" in r.stderr
