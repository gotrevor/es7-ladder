"""Known-answer controls for the GPU feasibility prototypes in gpu/ (docs/GPU.md).

Expected values are from the literature or hand counts, never from these tools:

* A006245 (OEIS): number of rank-3 signotopes / simple pseudoline arrangements on n elements,
  1, 1, 2, 8, 62, 908, 24698, 1232944 for n = 1..8.  The unconstrained enumerator must hit these.
* P(4,4,4) on 4 points: of the 8 monotone sign sequences (abc,abd,acd,bcd), 0000 is a 4-cap,
  1111 a 4-cup, 0011 and 1100 are 4-gons (o(1,2,4) != o(1,3,4): one of 2,3 above segment 14,
  the other below); the 4 left are 0001, 0111, 1000, 1110.  So 4 counterexamples, 0 on 5 points.
* Thresholds N(k,a,b)+1 are the ETV values listed in tests/test_controls.py (literature).
* The constrained enumerator is cross-checked against es7's independent DP checker
  (check_witness) applied to every unconstrained signotope.

Binaries are built by gpu/build.sh (clang; the Metal kernel is compiled at runtime).  The GPU test
is skipped where no Metal device exists.
"""
import importlib.machinery
import importlib.util
import itertools
import json
import os
import subprocess

import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
GPU = os.path.join(ROOT, "gpu")
ES7 = os.path.join(ROOT, "es7")
A006245 = {3: 2, 4: 8, 5: 62, 6: 908, 7: 24698, 8: 1232944}


def build(*args):
    out = subprocess.run([os.path.join(GPU, "build.sh"), *map(str, args)], capture_output=True,
                         text=True, check=True)
    return out.stdout.strip().splitlines()[-1]


def run_json(cmd, timeout=300):
    out = subprocess.run(list(map(str, cmd)), capture_output=True, text=True, timeout=timeout)
    assert out.returncode == 0, out.stderr
    return json.loads(out.stdout.strip().splitlines()[-1])


def es7_module():
    loader = importlib.machinery.SourceFileLoader("es7mod", ES7)
    spec = importlib.util.spec_from_loader("es7mod", loader)
    mod = importlib.util.module_from_spec(spec)
    loader.exec_module(mod)
    return mod


@pytest.mark.parametrize("n", sorted(A006245))
def test_enum_unconstrained_matches_A006245(n):
    r = run_json([build(n, 0, 0, 0), "count"])
    assert r["sols"] == A006245[n]


def test_enum_P444_hand_count():
    assert run_json([build(4, 4, 4, 4), "count"])["sols"] == 4
    assert run_json([build(5, 4, 4, 4), "count"])["result"] == "UNSAT"


@pytest.mark.parametrize("k,a,b,n,expect", [(5, 5, 5, 8, "SAT"), (5, 5, 5, 9, "UNSAT")])
def test_enum_thresholds(k, a, b, n, expect):
    assert run_json([build(n, k, a, b), "count"])["result"] == expect


@pytest.mark.parametrize("k,a,b,n", [(5, 5, 5, 7), (5, 4, 5, 6), (6, 5, 5, 7)])
def test_enum_equals_filtered_unconstrained(k, a, b, n):
    """Every signotope the constrained search returns, and no other, passes check_witness."""
    es7 = es7_module()
    ts = list(itertools.combinations(range(1, n + 1), 3))

    def dump(binary):
        out = subprocess.run([binary, "dump"], capture_output=True, text=True, check=True)
        return set(out.stdout.split())
    allsig = dump(build(n, 0, 0, 0))
    assert len(allsig) == A006245[n]
    good = {w for w in allsig
            if not es7.check_witness(k, a, b, n, {t: c == "+" for t, c in zip(ts, w)})}
    assert dump(build(n, k, a, b)) == good


def test_enum_witness_passes_checker(tmp_path):
    w = subprocess.run([build(12, 6, 5, 6), "solve"], capture_output=True, text=True,
                       check=True, timeout=120).stdout
    f = tmp_path / "w.json"
    f.write_text(w)
    assert run_json([ES7, "check", f])["witness_ok"]


def test_knuth_estimator_unbiased_on_A006245():
    r = run_json([build(7, 0, 0, 0), "knuth", 200000, 7])
    # points_est[i] estimates the number of (i+3)-point signotopes
    est = r["points_est"][7 - 3]
    assert abs(est - A006245[7]) < 0.05 * A006245[7]


@pytest.fixture(scope="module")
def cnfs(tmp_path_factory):
    d = tmp_path_factory.mktemp("cnf")
    out = {}
    for k, a, b, n in [(5, 5, 5, 8), (5, 5, 5, 9), (6, 5, 5, 14), (6, 5, 5, 15), (7, 4, 7, 17)]:
        p = d / f"p{k}{a}{b}-{n}.cnf"
        subprocess.run(list(map(str, [ES7, "encode", k, a, b, n, "--sym", "mirror", "--lex",
                                      "consec", "-o", p])), check=True, capture_output=True)
        out[k, a, b, n] = str(p)
        if (k, a, b, n) == (6, 5, 5, 15):
            cubes = subprocess.run(list(map(str, [ES7, "cubes", k, a, b, n, "--len", 10, "--sym",
                                                  "mirror", "--lex", "consec", "--list"])), check=True,
                                   capture_output=True, text=True).stdout
            (d / "cubes655-15.txt").write_text(cubes)
            out["cubes"] = str(d / "cubes655-15.txt")
    return out


@pytest.mark.parametrize("kabn,expect", [((5, 5, 5, 8), "SAT"), ((5, 5, 5, 9), "UNSAT"),
                                         ((6, 5, 5, 14), "SAT"), ((6, 5, 5, 15), "UNSAT"),
                                         ((7, 4, 7, 17), "UNSAT")])
def test_dpll_thresholds(cnfs, kabn, expect):
    n = kabn[3]
    r = run_json([build("dpll"), cnfs[kabn], "span", 120, n * (n - 1) * (n - 2) // 6])
    assert r["result"] == expect
    g = run_json([build("dpllg"), cnfs[kabn], n, "-", "span", 120])
    assert g["result"] == expect
    assert g["decisions"] == r["decisions"]     # same search tree, different propagator


def test_gpu_matches_cpu_reference_on_cubes(cnfs):
    if subprocess.run(["system_profiler", "SPDisplaysDataType"], capture_output=True,
                      text=True).stdout.find("Metal") < 0:
        pytest.skip("no Metal device")
    cpu = run_json([build("dpllg"), cnfs[6, 5, 5, 15], 15, cnfs["cubes"], "span", 120])
    gpu = run_json([build("gpu"), cnfs[6, 5, 5, 15], 15, cnfs["cubes"], "span", 120, 64])
    assert cpu["result"] == gpu["result"] == "UNSAT"
    assert gpu["unsat_cubes"] == gpu["cubes"] == cpu["cubes"]
    for key in ("decisions", "conflicts", "propagations"):
        assert gpu[key] == cpu[key], key
