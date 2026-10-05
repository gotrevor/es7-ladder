"""The Run-1 driver (`es7 run` / `resume` / `status` / `check`), driven through the real CLI.

Expected values are hand-derived, never captured from the tool:
* P(6,5,6) at n = 16 = N+1 is UNSAT (g(6) = 17 + ETV Thm 1.5, see test_controls.py), so every
  window cube of it is UNSAT; at n = 15 = N it is SAT, so some cube is SAT.
* Subcube counts come from counting the alternating patterns in sign strings, in this file.
* A witness with every triple positive (all cup triples) on 15 points is a 15-cup, hence it
  contains a 6-cup, so the checker must reject it.
"""
import json
import os
import signal
import subprocess
import time
from itertools import combinations
from math import comb

ES7 = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "es7")


def cli(*args, timeout=300):
    r = subprocess.run([ES7, *map(str, args)], capture_output=True, text=True, timeout=timeout)
    return r.returncode, r.stdout, r.stderr


def last_json(stdout):
    return json.loads(stdout.strip().splitlines()[-1])


def records(runs, run_id):
    out = []
    with open(os.path.join(runs, run_id, "results.jsonl")) as fh:
        for line in fh:
            try:
                out.append(json.loads(line))
            except json.JSONDecodeError:
                pass
    return out


def status(runs, run_id):
    rc, out, err = cli("status", run_id, "--runs-dir", runs)
    assert rc == 0, err
    return last_json(out)


def signs(lits):
    return "".join("+" if int(x) > 0 else "-" for x in lits)


def count(s, pat):
    return sum(s[i:i + 3] == pat for i in range(len(s) - 2))


def listed_cubes(k, a, b, n, L):
    rc, out, err = cli("cubes", k, a, b, n, "--len", L, "--list")
    assert rc == 0, err
    lines = out.splitlines()
    return json.loads(lines[0]), [x.split() for x in lines[1:]]


def test_run1_plan_is_the_full_hs_refinement():
    """Run 1's work list: every one of the window cubes, each split on its (+,-,+) occurrences,
    so the subcube total is sum over cubes of 2^m with m counted here from the sign strings."""
    head, cubes = listed_cubes(7, 5, 6, 26, 16)
    expected = sum(2 ** count(signs(c), "+-+") for c in cubes)
    rc, out, err = cli("run", 7, 5, 6, 26, "--sym", "mirror", "--lex", "consec", "--len", 16,
                       "--run-id", "plan", "--dry-run")
    assert rc == 0, err
    plan = last_json(out)
    assert plan["parent_cubes"] == head["cubes"] == len(cubes)
    assert plan["total_gen0"] == expected
    assert plan["cap"] == 3600 and plan["refine"] == "hs" and plan["solver"] == "cadical"


def test_resume_after_kill9_skips_done_cubes(tmp_path):
    runs = str(tmp_path)
    head, _ = listed_cubes(6, 5, 6, 16, 8)
    args = ["run", 6, 5, 6, 16, "--len", 8, "--refine", "none", "--cap", 60, "--jobs", 2,
            "--run-id", "kill", "--runs-dir", runs, "--no-caffeinate"]
    proc = subprocess.Popen([ES7, *map(str, args)], stdout=subprocess.DEVNULL,
                            stderr=subprocess.DEVNULL)
    res = os.path.join(runs, "kill", "results.jsonl")
    deadline = time.time() + 60
    while time.time() < deadline:
        if os.path.exists(res) and sum(1 for _ in open(res)) >= 6:   # start event + 5 cubes
            break
        time.sleep(0.05)
    assert proc.poll() is None, "driver finished before it could be killed"
    # a second driver on the same run is refused while the first holds the run lock
    rc, _, err = cli("resume", "kill", "--runs-dir", runs, "--no-caffeinate")
    assert rc != 0 and "in use" in err
    # kill -9 the python driver itself (the pid it logged), not the `uv run` wrapper above it
    pid = next(r["pid"] for r in records(runs, "kill") if r.get("event") == "start")
    os.kill(pid, signal.SIGKILL)
    proc.wait()
    before = {r["id"] for r in records(runs, "kill") if "id" in r and r["result"] == "unsat"}
    assert 5 <= len(before) < head["cubes"]
    with open(res, "a") as fh:            # a torn write, as a kill -9 mid-line would leave
        fh.write('{"id": "torn", "res')

    rc, out, err = cli("resume", "kill", "--runs-dir", runs, "--jobs", 2, "--no-caffeinate")
    assert rc == 0, err
    recs = records(runs, "kill")
    starts = [r for r in recs if r.get("event") == "start"]
    assert len(starts) == 2 and starts[1]["skipped_done"] == len(before)
    ids = [r["id"] for r in recs if "id" in r and r["result"] in ("unsat", "sat", "timeout")]
    assert len(ids) == len(set(ids)) == head["cubes"]          # nothing re-solved, nothing missed
    assert all(r["result"] == "unsat" for r in recs if r.get("id") in before)
    s = status(runs, "kill")
    assert (s["done"], s["total"], s["unsat"], s["sat"], s["timeout"]) == (head["cubes"],) * 3 + (0, 0)
    assert s["verdict"] == "UNSAT" and s["sessions"] == 2 and s["last_stop"] == "done"


def test_stop_on_first_sat_dumps_checked_witness(tmp_path):
    runs = str(tmp_path)
    rc, out, err = cli("run", 6, 5, 6, 15, "--len", 6, "--refine", "none", "--cap", 60,
                       "--jobs", 1, "--run-id", "sat", "--runs-dir", runs, "--no-caffeinate")
    assert rc == 10, err
    recs = records(runs, "sat")
    cube_recs = [r for r in recs if "id" in r]
    assert cube_recs[-1]["result"] == "sat" and cube_recs[-1]["witness_ok"]
    assert all(r["result"] == "unsat" for r in cube_recs[:-1])     # jobs=1: stopped right there
    assert recs[-1] == {**recs[-1], "event": "stop", "reason": "sat"}
    wfile = cube_recs[-1]["witness_file"]
    w = json.load(open(wfile))
    assert len(w["witness"]) == comb(15, 3) == 455
    rc, out, _ = cli("check", wfile)
    assert rc == 0 and last_json(out)["witness_ok"]
    s = status(runs, "sat")
    assert s["sat"] == 1 and s["verdict"] == "SAT" and s["last_stop"] == "sat"
    # a SAT run is final: resume refuses and adds no session
    rc, out, _ = cli("resume", "sat", "--runs-dir", runs, "--no-caffeinate")
    assert rc == 10 and len(records(runs, "sat")) == len(recs)


def test_checker_rejects_all_cup_witness(tmp_path):
    p = tmp_path / "w.json"
    p.write_text(json.dumps({"k": 6, "a": 5, "b": 6, "n": 15, "witness": "+" * comb(15, 3)}))
    rc, out, _ = cli("check", str(p))
    assert rc == 1 and not last_json(out)["witness_ok"]


def test_budget_ceiling_stops_and_holds(tmp_path):
    runs = str(tmp_path)
    head, _ = listed_cubes(6, 5, 6, 16, 8)
    budget_h = 0.0003                                   # 1.08 CPU s; the whole rung is ~20 s
    base = ["--runs-dir", runs, "--jobs", 2, "--no-caffeinate"]
    rc, out, err = cli("run", 6, 5, 6, 16, "--len", 8, "--refine", "none", "--cap", 60,
                       "--run-id", "bud", "--budget-cpu-hours", budget_h, *base)
    assert rc == 2, err
    s = status(runs, "bud")
    assert s["last_stop"] == "budget" and s["done"] < head["cubes"] and s["verdict"] == "open"
    assert s["cpu_seconds"] <= budget_h * 3600 + 1.0     # in-flight cubes are killed promptly
    n_before = len(records(runs, "bud"))
    rc, out, err = cli("resume", "bud", "--budget-cpu-hours", budget_h, *base)
    assert rc == 2
    recs = records(runs, "bud")
    assert [r for r in recs[n_before:] if "id" in r] == []   # already over: nothing dispatched
    assert recs[-1]["reason"] == "budget"
    rc, out, err = cli("resume", "bud", "--budget-cpu-hours", 1, *base)   # raise the ceiling
    assert rc == 0, err
    s = status(runs, "bud")
    assert s["done"] == s["unsat"] == head["cubes"] and s["verdict"] == "UNSAT"


def test_timeout_is_rerefined_not_retried(tmp_path):
    """Cube 674 has no (+,-,+) and no (-,+,-); cube 100 has one of each (hand count below).
    With a 1 ms cap nothing can finish (reading the 2.4 MB CNF alone takes longer), so:
    674 -> 674.0 (timeout, unresolved); 100 -> 100.0, 100.1 (HS split on o(15,17,19)), each
    timing out and re-refined on (-,+,-) at s_6 into o(6,8,10) children; those are unresolved.
    7 timeouts, 4 requeued children, 5 unresolved."""
    runs = str(tmp_path)
    _, cubes = listed_cubes(7, 5, 6, 26, 16)          # window s_5..s_20
    assert signs(cubes[674]) == "--+++--++--+++--"     # +-+: none; -+-: none
    assert signs(cubes[100]) == "--+--++--++-++--"     # +-+ at offset 10 (s_15); -+- at offset 1 (s_6)
    idx = {t: j + 1 for j, t in enumerate(combinations(range(1, 27), 3))}
    hs, alt = idx[15, 17, 19], idx[6, 8, 10]
    rc, out, err = cli("run", 7, 5, 6, 26, "--sym", "mirror", "--lex", "consec", "--len", 16,
                       "--parents", "674,100", "--cap", 0.001, "--jobs", 2, "--run-id", "to",
                       "--runs-dir", runs, "--no-caffeinate")
    assert rc == 2, err
    recs = [r for r in records(runs, "to") if "id" in r]
    by = {r["id"]: r for r in recs}
    assert set(by) == {"674.0", "100.0", "100.1", "100.0.0", "100.0.1", "100.1.0", "100.1.1"}
    assert len(recs) == 7 and all(r["result"] == "timeout" for r in recs)
    for j in (0, 1):
        assert by[f"100.{j}"]["lits"] == [int(x) for x in cubes[100]] + [hs if j else -hs]
        assert by[f"100.{j}"]["pattern"] == "-+-" and by[f"100.{j}"]["requeued"] == 2
        for i in (0, 1):
            assert by[f"100.{j}.{i}"]["lits"] == by[f"100.{j}"]["lits"] + [alt if i else -alt]
    s = status(runs, "to")
    assert (s["done"], s["total"], s["timeout"], s["requeued_children"]) == (7, 7, 7, 4)
    assert s["unresolved"] == ["100.0.0", "100.0.1", "100.1.0", "100.1.1", "674.0"]
    assert s["verdict"] == "open"

    # kill -9 right after the parents' timeout records: the children must be rebuilt on resume
    res = os.path.join(runs, "to", "results.jsonl")
    keep = [ln for ln in open(res) if json.loads(ln).get("id") in (None, "674.0", "100.0", "100.1")
            and json.loads(ln).get("event") != "stop"]
    with open(res, "w") as fh:
        fh.writelines(keep)
    rc, out, err = cli("resume", "to", "--runs-dir", runs, "--jobs", 2, "--no-caffeinate")
    assert rc == 2, err
    start = [r for r in records(runs, "to") if r.get("event") == "start"][-1]
    assert start["skipped_done"] == 3 and start["requeued_restored"] == 4
    s = status(runs, "to")
    assert (s["done"], s["total"], s["timeout"]) == (7, 7, 7) and len(s["unresolved"]) == 5


def test_sigterm_stops_cleanly_and_resumes(tmp_path):
    """A Claude Code task stop sends SIGTERM to the launched process (the `uv run` wrapper, which
    forwards it): the driver kills its in-flight solvers, logs them as aborted, writes a stop
    record, and a resume finishes the rung (all UNSAT, hand-derived as above)."""
    runs = str(tmp_path)
    head, _ = listed_cubes(6, 5, 6, 16, 8)
    args = ["run", 6, 5, 6, 16, "--len", 8, "--refine", "none", "--cap", 60, "--jobs", 2,
            "--run-id", "term", "--runs-dir", runs, "--no-caffeinate"]
    proc = subprocess.Popen([ES7, *map(str, args)], stdout=subprocess.DEVNULL,
                            stderr=subprocess.DEVNULL)
    res = os.path.join(runs, "term", "results.jsonl")
    deadline = time.time() + 60
    while time.time() < deadline:
        if os.path.exists(res) and sum(1 for _ in open(res)) >= 4:
            break
        time.sleep(0.05)
    assert proc.poll() is None
    proc.send_signal(signal.SIGTERM)
    assert proc.wait(timeout=30) == 2
    s = status(runs, "term")
    assert s["last_stop"] == "interrupted" and 0 < s["done"] < head["cubes"]
    rc, out, err = cli("resume", "term", "--runs-dir", runs, "--jobs", 2, "--no-caffeinate")
    assert rc == 0, err
    s = status(runs, "term")
    assert s["done"] == s["unsat"] == head["cubes"] and s["verdict"] == "UNSAT"
