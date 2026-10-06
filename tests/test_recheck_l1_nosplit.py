"""Independent re-check of the L1(5,6) counterexamples (Ren, 2026-10-06).

analysis/recheck_l1_nosplit.py shares no code with es7 or l1_nosplit_check.py: it enumerates the
forbidden paths/gons itself and asks pysat for a Pascal split (A (6,5,5)-free, B (6,4,6)-free).
Expected values are the claims under test, plus a positive control that must split.
"""
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOOL = ROOT / "analysis" / "recheck_l1_nosplit.py"


def run(name):
    out = subprocess.run([str(TOOL), str(ROOT / "data" / name)], capture_output=True, text=True,
                         timeout=900, check=True).stdout
    return out


def test_counterexamples_are_free_and_unsplittable():
    for name in ["l1-56-nosplit-1.json", "l1-56-nosplit-2.json"]:
        out = run(name)
        assert "(7,5,6)-free: True" in out and "has Pascal split: False" in out, out


def test_positive_control_splits():
    out = run("human-p756-w25.json")
    assert "(7,5,6)-free: True" in out and "has Pascal split: True" in out, out
