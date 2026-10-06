# es7-ladder

A SAT attack on the first open rung of the Erdős–Tuza–Valtr (ETV) ladder toward ES(7) = 33:

> **P(7,5,6):** every 26 points in general position (distinct x-coordinates) contain a convex 7-gon, a 5-cap, or a 6-cup.

Open per Baek–Balko (SoCG 2025): the ETV conjecture is known only for the trivial triples (k ≥ a+b−3) and when a or b equals 4.  By ETV Theorem 1.5 (P(7,a,b) ⇒ P(7,a′,b′) for a′ ≤ a, b′ ≤ b, at the thresholds), P(7,7,7) = ES(7) implies every k=7 rung.  Above P(7,5,6) [26] the next open rungs are P(7,5,7) [27] and P(7,6,6) [31], which are incomparable; both sit below P(7,6,7) [32] < P(7,7,7) [33] (docs/PLAN.md §9).

**Phase 1 (this commit range) is prep only:** encoding, symmetry break with written soundness arguments, known-answer controls as a persistent test suite, and short timing probes to price the real run.  No long runs.  See [docs/PLAN.md](docs/PLAN.md) for the encoding, soundness arguments, control results, cost extrapolation and the recommended next run.

## Use

```
./es7 info 7 5 6                       # threshold and the gon types that need clauses
./es7 solve 7 5 6 25                   # SAT control (prints JSON; SAT models are re-checked)
./es7 cubes 7 5 6 26 --len 12          # cube count on consecutive-triple window
./es7 probe 7 5 6 26 --len 16 --sample 30 --cap 180 --jobs 4 --out data/x.jsonl
./es7 cubes 7 5 6 26 --len 16 --parent 1385   # HS alternating-pattern refinement of one cube
./es7 run 7 5 6 26 --sym mirror --lex consec --len 16 --run-id R --dry-run   # full-run plan (PLAN §7)
./es7 status R                         # progress of a run; `./es7 resume R` continues it
./es7 test                             # the known-answer suite (pytest, drives the CLI)
```

Solvers: `cadical` (brew, run with Heule–Scheucher's options) and `kissat` binaries; every call is hard-killed at its timeout.  Python runs via `uv` inline shebangs; no packages beyond the stdlib (pytest via `uvx`).

## Layout

- `es7`: encoder, independent witness checker, solver driver, cube generator, probe.
- `tests/test_controls.py`: literature-backed controls (thresholds hand-computed from the ETV formula).
- `tests/test_run.py`: the run driver (resume after kill -9, stop on SAT, budget ceiling, timeout re-refinement, status).
- `runs/<run-id>/`: a run's config, append-only results JSONL and any witness (git-ignored).
- `data/`: probe results (JSONL, one record per cube, summary last).
- `docs/PLAN.md`: the record.
- `analysis/`: read-only analysis of a run (`hardness.py`) and the paired split experiment (`split_experiment.py`); docs/PLAN.md §10.
- `lean/`: the Lean statements (P k a b n in ℝ², thresholds, k=7 rungs, literature Props); `LEAN_NUM_THREADS=2 lake build`.
- `docs/GPU.md`, `gpu/`, `tests/test_gpu.py`: why the GPU does not help (prototypes + measurements; verdict: not worth it).
- `docs/LOCALITY.md`, `analysis/locality.py`, `tests/test_locality.py`: how much of the signotope axiom each rung needs (`--sig none`, `--sig-span S`).
- `docs/SPLIT-ETV.md`: split gons for all (k,a,b) (Baek–Balko Thm 4/6; `--gon split` controls).

License: Apache-2.0.
