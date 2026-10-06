"""analysis/hardness.py decodes Run-1 subcube ids "<parent>.<j>" without re-running the encoder.
These tests pin that decoding against the real CLI (`es7 cubes --parent P --list`) and against
hand-worked sign strings.

Hand-worked: for the window string "+-+-+" the (+,-,+) occurrences start at 0 and 2 and the
(-,+,-) occurrence starts at 1; there are 4 sign changes and the whole string is one alternating
run of length 5.  With m = 2 split variables, j = 2 = 0b10 sets the first split variable (MSB)
positive and the second negative, so split_pos = 1.
"""
import importlib.machinery
import importlib.util
import os
import subprocess

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))


def hardness():
    path = os.path.join(ROOT, "analysis", "hardness.py")
    loader = importlib.machinery.SourceFileLoader("hardness", path)
    spec = importlib.util.spec_from_loader("hardness", loader)
    mod = importlib.util.module_from_spec(spec)
    loader.exec_module(mod)
    return mod


def test_features_hand_worked():
    h = hardness()
    f = h.features("+-+-+", 2)
    assert (f["m_plus"], f["m_minus"], f["changes"], f["alt_run"]) == (2, 1, 4, 5)
    assert (f["split_pos"], f["split_neg"], f["cups"]) == (1, 1, 3)
    assert h.features("+-+-+", 0)["split_pos"] == 0
    assert h.features("+-+-+", 3)["split_pos"] == 2
    assert h.features("+-+-+", 1)["bits"] == (0, 1)


def test_subcube_index_decoding_matches_cli():
    """For each listed refinement of a P(6,5,6)@16 window cube, the extra literals are the
    split variables in order, so their signs must equal the bits hardness.py assigns to j."""
    h = hardness()
    checked = 0
    for parent in (0, 7, 40, 200):
        out = subprocess.run([os.path.join(ROOT, "es7"), "cubes", "6", "5", "6", "16", "--len", "13",
                              "--sym", "mirror", "--lex", "consec", "--parent", str(parent), "--list"],
                             capture_output=True, text=True, check=True).stdout.splitlines()
        subs = [line.split() for line in out[1:]]
        sig = "".join("+" if int(x) > 0 else "-" for x in subs[0][:13])
        m = sum(sig[i:i + 3] == "+-+" for i in range(11))
        assert len(subs) == 2 ** m
        for j, lits in enumerate(subs):
            extra = lits[13:]
            assert len(extra) == m
            assert h.features(sig, j)["bits"] == tuple(int(int(x) > 0) for x in extra)
            checked += 1
    assert checked > 4      # parent 200 has m = 2, so j = 1 vs 2 pins the MSB-first order
