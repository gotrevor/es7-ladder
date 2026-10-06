# GPU: can the M4 Max GPU beat cadical on the ETV ladder?

**Verdict: no.  Don't build it.**  The GPU is worth roughly 0.5-2 cadical cores on P(7,5,6)@26, against the 16 CPU cores already running cadical, and its share shrinks as the rung grows.  I am 90% confident that no GPU formulation beats cadical cube-and-conquer on this Mac for P(7,5,6) or any higher rung, and 95% for ES(7).  The motivating analogy fails at its root.  KataGo's GPU work is a dense, batched neural-net evaluation that is nearly all of its compute.  The only formulations of this problem that are GPU-shaped either enumerate counterexamples (hopeless) or give up clause learning, which already costs ~10× at n=26 and grows with n.

Prototypes, tests and raw numbers:
- `gpu/`: the code (build with `gpu/build.sh`; binaries in `gpu/bin/`, git-ignored);
- `tests/test_gpu.py`: 20 known-answer tests, all green, with teeth (disabling the gon check fails 5 of them);
- `data/gpu-probes-2026-10-05.jsonl`: the raw measurements.

All timings were taken on 1-2 cores while run1-P756-n26 (6 cadical jobs) and other work shared the machine (load average 35-60).  Absolute times are pessimistic.  Every **ratio** below compares two jobs run side by side under the same load.

## 1. The decisive numbers

| Instance | cadical (HS options) | learning-free DPLL, 1 CPU core | GPU (DPLL, 1 thread per cube) |
|---|---|---|---|
| P(6,5,5)@15 UNSAT | 0.13 s (PLAN §3) | 0.07 s | 5.0 s (1 thread) |
| P(7,4,7)@17 UNSAT | 0.53 s | 0.18 s | not run |
| P(7,5,5)@21 UNSAT | 0.82 s | 0.58 s | not run |
| **P(6,5,6)@16 UNSAT** | **18.3 s** (PLAN), 46.3 s here | 51.3 s | **349 s** (877 L=13 cubes; 4,500-thread runs below show the GPU is underfilled here) |
| P(7,5,6)@26, 6 L=16 cubes | 0.92 / 1.84 / 8.6 / 9.6 / 48.4 / 59.5 s | 5.0 / 26.6 / 72.9 / 141.8 / >540 / 538 s | throughput only, see §3 |

The DPLL/cadical ratio is 0.35-1.1 on the n ≤ 21 controls.  At n=26 it is **5.5, 14.4, 8.5, 14.7, >11, 9.0**, geometric mean ≈ 10.  On the decisive control, P(6,5,6)@16, the GPU took 349 s against cadical's 18-46 s.  It ran the identical search tree to the CPU reference (same decisions, conflicts and propagations, asserted in the tests), only slower.

## 2. Candidate (a): problem-specific exhaustive search (N-queens style)

`gpu/dfs.h` (one source for C and Metal) adds points left to right.  Point c is added by inserting y = 0..c−1 one at a time into c's slope order.  The triples o(·,·,c) form a transitive tournament, i.e. a permutation, so each insertion has ≤ y+1 branches.  The state is bitmasks of chain starts, and the search prunes on the signotope axiom (checked once per quadruple), on a-caps and b-cups, and on gon types (α,β).  It is exact:
- the unconstrained counts hit OEIS A006245 (2, 8, 62, 908, 24698, 1232944);
- P(4,4,4) gives the hand count 4;
- the full output set equals "all signotopes filtered by es7's independent `check_witness`" on three small instances.

It runs at 1-7×10⁷ nodes/s on one core.  It is also hopeless, by many orders of magnitude.  Knuth random-probe estimates of the tree size (validated: 1.04×10⁶ against the exact 1.08×10⁶ on P(5,5,5)@9):

| Instance | Est. nodes | cadical |
|---|---|---|
| P(6,5,5)@15 | ~2×10¹⁵ | 0.13 s |
| P(7,4,7)@17 | ~3×10¹⁵ | 0.5 s |
| P(6,5,6)@16 | ~6×10¹⁸ | 18 s |
| P(7,5,5)@21 | ~2×10²¹ | 0.8 s |
| P(7,5,6)@26 | ~10²⁵ | ~78 CPU h |
| ES(7)@33 | ~10³⁵ | ≥15,000 CPU h |

These are order-of-magnitude figures.  Knuth's estimator is heavy-tailed and usually *under*-estimates.  Even at an impossible 10¹⁰ nodes/s, P(6,5,6)@16 would take ~20 years.

**Why it fails:** the search visits every counterexample on fewer points, and there are astronomically many of them.  The estimates put ~7×10¹¹ P(6,5,5)-free signotopes at 13-14 points, and the P(7,5,6) level peaks at ~4×10²¹.  CDCL never enumerates them: it proves N+1 UNSAT through constraints that look ahead to all N+1 points.  The pseudoline-insertion picture does not make the extension count polynomial either: A006245 grows like 2^{Θ(n²)}, so the average number of extensions is 2^{Θ(n)}.  The same kind of search on the empty side even fails to *find* a SAT witness at P(6,5,6)@15 in 60 s, where cadical needs 0.04 s.

## 3. The GPU-shaped complete solver that does work: learning-free DPLL

Adding look-ahead without learning gives DPLL with unit propagation on the es7 CNF: a fixed decision order, chronological backtracking, no learning, no restarts.  This is Szekeres–Peters' 2006 method in SAT clothing (fixed window order, forcing, no learning; the subagent read their PDF).  It is the most GPU-friendly complete algorithm.  `gpu/dpll.c` (CPU, 2 watched literals) finds:

- **Decision order is everything.**  On P(6,5,5)@15, "point" or "lex" order times out at 60 s with ~6-8M decisions, while es7's own `consecutive_middle_out` order ("span") needs 3,276 decisions.
- **With span order, learning is nearly free on the small rungs** (ratio 0.35-1.1), but it costs ~10× at n=26.  That is the algorithmic gap any GPU must pay back.

The GPU port is `gpu/dpll_core.h`, one source for C and Metal:
- read-only shared CNF, occurrence-list propagation, all per-search state strided in unified memory;
- the kernel is compiled at runtime (the offline Metal toolchain is not installed and is not needed);
- `gpu/gpu.m` relaunches in decision-budget slices to stay under the GPU watchdog.

Its throughput on the P(7,5,6)@26 CNF (17,246 vars, 135,282 clauses):

| Threads (cubes) | Decisions/s | Clause visits/s |
|---|---|---|
| 1 | ~650 | - |
| 1,024 | 3.7×10³ | 0.07×10⁹ |
| 4,500 | 1.3×10⁴ | 0.25×10⁹ |
| 18,000 | 4.3×10⁴ | 0.80×10⁹ |
| 72,000 | 7.7×10⁴ (early-search phase, flattering) | 1.25×10⁹ (saturating) |
| 1 CPU core, 2WL `dpll.c` (loaded) | ~9.3×10³ | - |

A steady-state decision at n=26 costs 1,276 propagations, 22.3 BFS rounds and 16,700 clause visits (`dpllg` instrumentation).  So the saturated GPU does ≈ 7.5×10⁴ decisions/s.  That is about **8 CPU cores of DPLL, i.e. ≈ 0.8 cadical cores** after the ~10× learning gap.

## 4. Candidate (b): bit-parallel lockstep over many cubes

The densest formulation puts 32 searches per word as bitplanes (T[v], F[v]) and sweeps every clause each round, branch-free and coalesced.  `gpu/sweep_bench.m` measures the ceiling of one such sweep on the n=26 CNF: **2.0×10¹⁰ clause-word evaluations/s** (6.5×10¹¹ clause-lane evals/s).  A lockstep step needs about 22 rounds × 135,282 clauses = 3.0×10⁶ word evaluations to advance 32 lanes by one decision.  The ceiling is therefore **2.1×10⁵ lane-decisions/s ≈ 23 DPLL cores ≈ 2.3 cadical cores**.  That is before lockstep waste (each step takes the slowest lane's round count), per-lane trail/undo, and backtracking divergence.

Sparse, frontier-limited sweeps don't rescue it.  Each lane changes ~1,300 variables per decision, so 32 lanes touch nearly all 17k variables per step and the dense sweep is already the frontier.  As a co-processor next to the CPU, (b) could add at most ~5-15% at n=26.  The engineering is a lockstep DPLL with per-lane trails.  Not worth it.

**Filter easy cubes on the GPU before CPU CDCL** (the other half of (b)).  The easy cubes are already cheap.  The run's mean is 5.7 s per subcube, and the cost sits in the tail, which only learning handles.  A GPU pre-filter would save CPU time on the cubes that cost least.

## 5. Candidate (c): KataGo-literal, a learned or heuristic model guiding the split

In KataGo the GPU runs the network.  Here a split heuristic is evaluated ~10⁵ times per run, cheap on a CPU, so the GPU is not the bottleneck and gives no advantage.  The real question is "can better cubing cut total CPU time?", which is a CPU question.  Literature upside (subagent; sources opened):
- AlphaMapleSAT (MCTS cubing, deliberately no NN) is 1.6-7.6× vs march on Ramsey and Kochen–Specker instances;
- GaloisSAT (GPU-scored split variables feeding 128 CPU CDCL threads) is 1.18-1.29× on UNSAT;
- learned branching (RDC-SAT, the 4B-transformer cuber, GNN orders) shows no wall-clock win on hard combinatorial UNSAT.

Our HS alternating-pattern refinement already gives a super-linear speedup on the worst cube (PLAN §4).  A plausible further gain from smarter cubing is 1.2-2×, on CPU, with no GPU involved.

## 6. Candidate (d): literature

Read by a subagent, sources opened unless noted.  No GPU enumeration of order types, pseudoline arrangements or Erdős–Szekeres configurations exists:
- NumPSLA (Rote, arXiv 2503.02336) is CPU-only pseudoline insertion, ~10⁶ arrangements/s per core;
- the Aichholzer order-type database is CPU (method seen in summary only).

No GPU SAT system shows a speedup on hard combinatorial UNSAT:
- ParaFROST puts only inprocessing on the GPU, and its own authors find Kissat faster;
- TurboSAT reports SAT instances only;
- GaloisSAT is the 1.2-1.3× above.

GPU backtracking results (27-queens on 8× RTX 5090) are about embarrassingly parallel counting with no pruning-from-learning to lose.

## 7. Extrapolation

Learning gap (DPLL/cadical, same CNF, side by side):

| n | Gap |
|---|---|
| 15-21 | 0.35-1.1 |
| 16 (P(6,5,6)) | 1.1 |
| 26 (P(7,5,6) cubes) | ~10 (5.5-15) |

That is about ×1.25 per point, so at n=33 it projects to **~50 (range 15-300)**.  The ES(7) encoding (HS projective, three gon types) is a different CNF, so treat that as an order of magnitude.

The machine is 16 CPU cores ≈ 14 cadical-core equivalents (E-cores counted at ~half).

| Target | CPU (cadical) | GPU scalar DPLL (≈8 DPLL cores) | GPU dense ceiling (≈23 DPLL cores) |
|---|---|---|---|
| P(6,5,6)@16 | 18-46 s | 349 s measured (underfilled) | - |
| P(7,5,6)@26 | ≈78 CPU h (run1's own projection) → ~6 h wall on 14 cores | 78 × 10 / 8 ≈ **100 h wall** (50-200) | ≈ **34 h wall** |
| ES(7)@33 | ≥15,000 CPU h → ≥1,100 h wall | ≥15,000 × 50 / 8 ≈ **10⁵ h** (≈10 years) | ≥3×10⁴ h |

Even the unbuilt dense ceiling loses to the CPU on every rung, and the gap widens with n.

## 8. Recommendation

**Not worth it.**  The GPU cannot run CDCL, and the only GPU-shaped complete algorithms lose to cadical by 2-15× on this machine at n=26, with the loss growing toward ES(7).  The CPU fleet is the lever.  If more throughput is wanted, add cores (cloud CPUs), not a GPU port.  The one cheap CPU-side idea this work surfaced is smarter cubing (§5, ~1.2-2×), and it needs no GPU.

**Side finding worth keeping.**  On the n ≤ 21 controls, learning-free DPLL in es7's span order matches cadical.  So for this encoding, the variable order and the symmetry break carry most of the search, and learning starts paying only from about n ≈ 20 upward.

### Reproduce

```
gpu/build.sh 16 6 5 6 ; gpu/bin/enum-16-6-5-6 knuth 100000 1        # tree-size estimate
./es7 encode 6 5 6 16 --sym mirror --lex consec -o /tmp/p.cnf
gpu/build.sh dpll ; gpu/bin/dpll /tmp/p.cnf span 300 560             # 560 = C(16,3) o-variables
./es7 cubes 6 5 6 16 --len 13 --sym mirror --lex consec --list > /tmp/c.txt
gpu/build.sh gpu ; gpu/bin/gpu /tmp/p.cnf 16 /tmp/c.txt span 600 256  # GPU proof of the control
gpu/build.sh sweep_bench ; gpu/bin/sweep_bench /tmp/p.cnf 64 20      # dense-sweep ceiling
uvx pytest tests/test_gpu.py
```
