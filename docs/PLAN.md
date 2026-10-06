# PLAN: P(7,5,6) by SAT

Goal: prove **P(7,5,6)**: every 26 points in general position with distinct x-coordinates contain a convex 7-gon, a 5-cap, or a 6-cup.  It is the bottom open rung of the ETV ladder toward ES(7)=33 (README).  Novelty: Baek–Balko (SoCG 2025) list the ETV conjecture as known only for k ≥ a+b−3 and for a or b = 4; P(7,5,6) has k = 7 < a+b−3 = 8.  Novelty beyond that literature check is not a milestone: it will come out in the wash.

Phase 1 (this document) is prep: encoding, symmetry break, controls, cost.  The big run is a separate authorization.

---

## 1. Encoding (`./es7 encode`)

Points 1..n sorted by x.  One variable o(a,b,c) per triple a<b<c: true iff p_c is above line p_a p_b (counterclockwise; a "cup triple"), false = "cap triple".

| Block | Clauses | Size |
|---|---|---|
| Signotope axioms | Heule–Scheucher (HS) (5),(6): for a<b<c<d, `abc ∧ acd → abd`, `abc ∧ bcd → acd` and the negated versions.  These 4 clauses are equivalent to "(abc, abd, acd, bcd) changes sign at most once" (checked by hand: they exclude exactly the 8 non-monotone patterns) | 4·C(n,4) |
| No a-cap / no b-cup | E_t(y,z) ⇐ "some t-chain ends with y,z" (one-way), E_3 from single triples, E_{t+1}(y,z) ⇐ E_t(x,y) ∧ lit(x,y,z); forbid `¬E_{a−1}(x,y) ∨ ¬cap(x,y,z)` | O(a·n³) |
| No k-gon | Start-indexed chains C_t(s,y,z) and endpoint aggregates G_t(s,e) ⇐ C_t(s,y,e); clause `¬Gcap_α(s,e) ∨ ¬Gcup_β(s,e)` for each **gon type** (α,β) | O(k·n⁴) |

**Gon types.**  k points in convex position, with leftmost s and rightmost e, are exactly an α-cap from s to e plus a β-cup from s to e with α+β = k+2 (upper and lower hull chains; conversely a cap and a cup sharing endpoints bound a convex polygon, since all cap points lie above segment se, all cup points below, and every edge direction at s and e points rightward).  Types with α ≥ a or β ≥ b already contain a forbidden cap/cup, so only α ≤ a−1, β ≤ b−1 need clauses.  **For P(7,5,6) that leaves the single type (α,β) = (4,5)** (`./es7 info 7 5 6`; asserted in `test_gon_types_P756`).

**Soundness of the reduction (UNSAT ⇒ theorem).**  Real points with distinct x induce an o-assignment that satisfies the signotope axioms (HS §3.3, Fig. 4).  A t-cap/cup is an x-increasing sequence whose consecutive triples are all cap/cup triples (Baek–Balko §2.2: red/blue monotone paths of χ_P are exactly the caps/cups), and k-gons are characterised above.  Every auxiliary variable is defined by one-way implications only, so a genuine counterexample satisfies the CNF after setting each auxiliary to its intended meaning.  Hence UNSAT at n ⇒ P(k,a,b) holds at n, in fact for all **signotopes**, which is stronger.

**SAT direction.**  Every SAT model is re-checked by an independent dynamic program (`check_witness`, which shares no code with the encoder): monotone quadruples, longest cap < a, longest cup < b, and no s<e with maxcap(s,e) + maxcup(s,e) ≥ k+2.  The tests assert `witness_ok`.

**Alternative formulations considered.**  HS's own gon encoding is the same O(n⁴) chain construction (their u⁴/v⁴/u⁵ variables are start-indexed 4- and 5-chains), so the gon block already has their propagation.  Combining an HS-style projective labelling for the gon part with x-sorted cap/cup clauses needs a permutation linking two labellings (n² extra variables and a sorting network), which destroys exactly the propagation that makes HS fast.  Not pursued.

## 2. Symmetry breaking and its soundness

**Which symmetries preserve P(k,a,b)?**  An x-sorted signotope on n points is the same data as a rank-3 configuration on n+1 elements with a distinguished extremal element p₀ (the vertical point at infinity), the others in their angular order around p₀ (this is HS Lemma 1 read backwards).  A b-cup is a convex (b+1)-gon through p₀ and an a-cap is one through −p₀, so any relabelling that preserves the problem must fix p₀.  That leaves only reversing the linear order, i.e. the mirror x → −x.  Concretely, projective maps that keep vertical lines vertical act on sorted orientations as a global sign times an optional reversal (orientation of an image triple = sign(det M)·sign(w)³·(parity of the reordering)·orientation, and every factor is constant over the set), so they induce only {id, mirror, y-flip, mirror∘y-flip}.  The y-flip o ↦ ¬o swaps caps and cups, so **it is a symmetry only when a = b**; for P(7,5,6) the group is {id, mirror}.  HS's projective break (p₁ extremal, o(1,x,y)=+) sends a hull point to vertical infinity, which changes which triples are caps and cups, so it is **not** valid here (the CLI refuses `--sym hs` unless a = b = k; `test_hs_refused_for_cap_cup_problems`).

**Break 1, mirror (always valid).**  μ(o)(a,b,c) = o(n+1−c, n+1−b, n+1−a).
- μ maps signotopes to signotopes: the quadruple sequence (abc, abd, acd, bcd) maps to the reversed sequence of the mirrored quadruple, and "at most one sign change" is reversal-invariant.
- μ maps t-caps to t-caps and t-cups to t-cups: for a cap q₁<…<q_t, the mirrored sequence n+1−q_t < … < n+1−q₁ has consecutive triples o'(n+1−q_{i+2}, n+1−q_{i+1}, n+1−q_i) = o(q_i, q_{i+1}, q_{i+2}).
- μ maps an α-cap + β-cup from s to e to an α-cap + β-cup from n+1−e to n+1−s, so k-gons to k-gons.

So the set of counterexample signotopes is closed under μ.  This argument is purely combinatorial, so it holds in the signotope relaxation the solver actually searches.  We add the lex-leader constraint x ≤_lex μ(x) over a fixed variable order (consecutive triples o(i,i+1,i+2) middle-out, then all other triples by span, middle-out).  For every assignment, min_lex{x, μx} satisfies it, so no orbit is lost.  The chain variables e_i are defined one-way (e_{i−1} ∧ v_i = μv_i → e_i).  A spuriously true e_i only adds constraints, so the clauses are satisfiable iff the semantic constraint is.  With `--lex consec` the order stops after the consecutive triples, which is exactly HS (20) and EmptyHexagonLean's `RevLexMid3` / `σRevLex_total`, so that proof transfers to Lean.

**Break 2, y-flip (only a = b).**  ν(o) = ¬o swaps caps and cups and fixes gons, so for a = b the counterexample set is closed under the abelian group {id, μ, ν, μν}.  The lex-min element of each orbit satisfies x ≤ g(x) for all three non-identity g, so all three lex-leader constraints are added together (same order).  For ν this reduces to "the first variable is false".

**Teeth.**  `test_mirror_break_keeps_sat_models_on_both_sides` forces the most significant lex comparison the wrong way and gets UNSAT, while the same cube without the break is SAT (so the break really removes a nonempty region).

**Cube-and-conquer on consecutive triples.**  The window is the L most central variables s_i = o(i,i+1,i+2).  All 2^L sign patterns are enumerated.  Two kinds are dropped: (i) a contiguous run of a−2 cap signs or b−2 cup signs, which is an a-cap / b-cup on consecutive points; (ii) patterns whose decided prefix already violates the mirror lex-leader (the window is centred, so it holds whole mirror pairs).  Each dropped cube is refuted by unit propagation, so kept ∪ dropped is a tautology.  `test_dropped_cubes_are_refuted` checks every dropped cube is UNSAT on SAT instances (where wrongly dropping a region would lose models), and the cube-cover tests check that the kept cubes are all UNSAT on a known-UNSAT instance and include a SAT cube on a known-SAT one.

## 3. Known-answer controls (`./es7 test`)

Expected values come from the literature (thresholds hand-computed from the ETV formula, listed literally in `tests/test_controls.py`), never from this tool.  Single runs on the M4 Max, cadical 3.0.1 with HS's options (`--sat --reducetarget=10 --forcephase --phase=0`), mirror break unless noted.  Times were taken while another agent's solver shared the machine.

Raw log: `data/controls-2026-10-05.jsonl`.  The suite (`./es7 test`, 49 tests incl. the driver's in `tests/test_run.py`) runs green in about 2 min.

| Rung | Source of expectation | n = N (expect SAT) | n = N+1 (expect UNSAT) |
|---|---|---|---|
| P(4,4,4) | g(4)=5 | 4: SAT 0.0 s ✔ | 5: UNSAT 0.0 s ✔ |
| P(5,5,5) | g(5)=9 | 8: SAT 0.0 s ✔ | 9: UNSAT 0.0 s ✔ |
| P(6,5,5) | g(6)=17 + ETV Thm 1.5 | 14: SAT 0.01 s ✔ | 15: UNSAT 0.13 s ✔ |
| P(6,5,6) | g(6)=17 + ETV Thm 1.5 | 15: SAT 0.04 s ✔ | 16: **UNSAT 18.3 s** ✔ (no break: 79.6 s) |
| P(6,6,6) = g(6) | Szekeres–Peters 2006 | 16: SAT 0.02 s ✔ | 17: **UNSAT 20.3 s with `--sym hs`** ✔; x-sorted + mirror + y-flip: **TIMEOUT at 600 s** |
| P(7,4,7) | Baek's theorem P(n,4,n) | 16: SAT 0.01 s ✔ | 17: UNSAT 0.4 s ✔ |
| P(7,5,5) | cups-caps (k ≥ a+b−3) | 20: SAT 0.05 s ✔ | 21: UNSAT 0.4 s ✔ |
| **P(7,5,6)** | ETV lower bound only | 25: SAT 0.25 s ✔ | 26: **open**, see §4 |

All SAT models pass the independent checker.

Readings:
- The SAT side sits exactly at the ETV value on every rung, so the encoding is not over-constrained.
- **g(6).**  With HS's projective break, `--sym hs` reproduces HS's own number (their O4 encoding without cubes: 17.4 s, HS §6.1).  The x-sorted encoding with its only valid breaks cannot do g(6) in 10 min.  So the projective break is worth > 30× on a pure gon problem, and that factor is **not available** to P(7,5,6).  g(6) is the wrong proxy for P(7,5,6), though.  At a = b = k the cap/cup bounds add nothing beyond the gon clauses, while for P(7,5,6) the forbidden 5-cap/6-cup cuts the gon block to a single type and propagates hard.  The proxies that share P(7,5,6)'s structure (P(6,5,6), P(7,4,7)) are fast.
- **Mirror break.**  It is worth about 4× on P(6,5,6) (18.3 s vs 79.6 s; the unbroken run shared the CPU with 4 others, so the true factor is roughly 2-4×).  Full lex-leader vs consecutive-triples-only (`--lex consec`) makes no measurable difference (21.9 s vs 23.1 s), so use `consec`, which matches the Lean lemma.
- **Solver.**  cadical 3.0.1 with HS's options beats default cadical (36 s) and kissat (32 s; 63 s with `--unsat`) on P(6,5,6)@16 (concurrent runs).

## 4. P(7,5,6) at n = 26: cost extrapolation

Cubes: window of L consecutive triples centred at s_12/s_13.  At L = 16 there are **4,500 kept cubes** (of 65,536 patterns).  Each cube is a full instance (18,534 vars, 139,146 clauses) with the cube as units.  Times were taken with 4-6 concurrent jobs while another agent's solver shared the machine, so they are pessimistic for a clean run.

| Probe | Cubes | Sample | Cap | Solved / timeouts | Mean (censored at cap) | Total, censored-mean | Total, censored-lognormal MLE |
|---|---|---|---|---|---|---|---|
| L=12, seed 1 | 504 | 12 | 240 s | 8 / 4 | 141.5 s | ≥ 19.8 CPU h | 68 CPU h |
| L=16, seed 2 | 4,500 | 30 | 180 s | 29 / 1 | 23.8 s | ≥ 29.7 CPU h | 33 CPU h |
| L=16, seed 4 | 4,500 | 30 | 180 s | 28 / 2 | 38.2 s | ≥ 47.8 CPU h | 70 CPU h |
| **L=16 pooled** (60) | 4,500 | 60 | 180 s (one re-run at 600 s, still TIMEOUT) | 57 / 3 | 38.0 s | **≥ 47.5 CPU h** (bootstrap 95%: 26-78) | **55 CPU h** (σ ±0.2 → 41-77) |

No sampled cube was SAT (0 of 84 including the refinement sample).

**The tail is the alternating pattern, as HS found.**  Sorting the 60 L=16 cubes by time, the three timeouts are exactly the cubes with the most (+,−,+) and (−,+,−) occurrences in the window (10-12, against a median of about 5).  The hardest one, cube 1385 (`-+-++-+-+-+-+-+-`), did not finish in 600 s.  HS's refinement (§5: split on o(b,b+2,b+4) at every (+,−,+) at b; `refine_cube`, `--parent`) turns it into 64 subcubes.  A random 12 of these solved in 0.03-20.3 s, mean 4.4 s, so the whole parent is ≈ 285 CPU s (12/64 sampled; 95% bootstrap 72-540 s).  That is a super-linear speedup on the worst cube, so refinement should *lower* the total, not just flatten it.  Full refinement of the L=16 split gives **49,582 subcubes** (multiplicity histogram m: 0:118, 1:532, 2:1126, 3:1309, 4:939, 5:387, 6:84, 7:5).

**Estimate for P(7,5,6) at n = 26: ≈ 50 CPU h, plausible range 25-150 CPU h** (70% confidence that the true cost lands in that range).  The lower end is the censored sample mean.  The upper end allows tail mass that 60 samples cannot see (lognormal σ ≈ 1.6 is heavy).  On 6 cores that is about 4-25 h wall; on 12 cores, 2-12 h.  The ladder's next rungs are not priced here.  ES(7) itself is priced only by the lower bound below.

**Secondary milestone (ES(7) via the HS encoding).**  `./es7 probe 7 7 7 33 --sym hs --len 22`: 673,835 cubes, and **8 of 8 sampled cubes timed out at 120 s** (`data/probe-ES7-hs-n33-L22-s3.jsonl`).  With 0/8 solved, at 95% confidence at least 69% of cubes exceed 120 s (1 − 0.05^(1/8) = 0.31 is the most that can be fast).  So ES(7) at ℓ = 22 costs **≥ 15,000 CPU h** (95% lower bound; ≥ 22,000 CPU h if the sample is representative).  It is very likely far more, since no cube finished.  That is consistent with the 10⁵-10⁷ CPU h guess in the feasibility note, and it rules out a single-Mac ES(7) run.

## 5. Realizability risk

The CNF quantifies over **signotopes** (x-monotone pseudoline arrangements), not point sets.  UNSAT is therefore a stronger theorem and is fine.  The risk is SAT: a 26-element signotope with no 7-gon, 5-cap or 6-cup that no point set realises would make the CNF SAT even if P(7,5,6) is true.  Then the method stalls, and no amount of compute fixes it.
- Baek–Balko: for pure 2-colourings (no signotope axioms) the k=7 statement already fails, since C_weak(7) > 33 and C_strong(7) > 33 (Balko–Valtr).  So some realizability-type axiom is necessary.  Whether the signotope level suffices is the open Goodman–Pollack-type question, and they found no signotope counterexample.
- At the k=6 rungs the signotope encoding is exact (the controls are UNSAT at N+1).
- If a cube comes back SAT, the witness is already checked combinatorially.  The next step would be a realizability test, as in Krapivin–Przybocki–Heule (arXiv 2607.02958, "satisfiability modulo realizability"; read only via its abstract), before any claim either way.
- In the probe samples so far, no cube was SAT (§4).

## 6. Lean-certificate route (not started; no `lake build` in phase 1)

`bsubercaseaux/EmptyHexagonLean` (Lean `v4.7.0`; 6 uses of an `axiom mathlibSorry` for library facts) proves `gon_theorem (unsat : (gonCNF k (r+2)).isUnsat) : gonNumber k ≤ r+3`.  It does **not** transfer directly.  Its canonical form `symmetry_breaking : ∃ w : CanonicalPoints, …` is the projective one, which destroys caps/cups.  What transfers:
- `σ`, the signotope properties, `σHasConvexKGon_iff_HasConvexKGon` (convexity ⇔ orientation predicate);
- **`σRevLex_total`**, the mirror lex-leader on consecutive triples, which is exactly `--lex consec`;
- the verified-encoder pattern (`Geo/KGon/Encoding.lean`, `Geo/Gon/Encoding.lean`).

What is new:
1. an x-sorted canonical form (sort by x after a generic rotation, then `σRevLex_total`);
2. `HasCap`/`HasCup` defined geometrically (graph of a concave/convex function) plus the bridge "a-cap ⇔ consecutive cw triples";
3. the bridge "k points in convex position ⇔ α-cap + β-cup with shared extreme points";
4. a verified encoder for this CNF (or a checker relating it to the Lean-generated one);
5. the UNSAT hypothesis, discharged by cube-wise LRAT (cadical `--lrat`, cake_lpr) or Szeider's streaming kernel check (arXiv 2607.00815).

A tautology proof for the cube split is also needed.  It is the same shape as the repo's `cube_checking/`.  Estimate: 1-3 weeks of Lean, mostly the v4.7.0 port and bridges 2-3.

Caveat on the statement: ETV/Baek define caps and cups for point sets with distinct x-coordinates, and a rotation is **not** free here (caps and cups are direction-dependent).  The Lean statement should carry "distinct x" as a hypothesis, as the literature does.

## 7. Recommended next step

**Run 1, answer only: P(7,5,6) at n = 26.**
- `--sym mirror --lex consec`, L = 16, full HS refinement (49,582 subcubes), cadical with HS's options.
- Per-subcube cap 1 h.  Any subcube that hits it is refined again on o(b,b+2,b+4) for (−,+,−) as well, rather than being given more time.
- No proofs on this pass.
- **Budget: 150 CPU h hard ceiling** (expected ≈ 50).  That is about 12-25 h wall on 6-12 cores while sharing the Mac.
- Driver: `./es7 run` (built 2026-10-05, covered by `tests/test_run.py`).  Not launched; launching is Trevor's call.

**Launch** (foreground, as a Claude Code background task, never `nohup`/detached; the driver holds `caffeinate -i -s -w <its pid>` itself):

```
cd ~/src/es7-ladder && ./es7 run 7 5 6 26 --sym mirror --lex consec --len 16 --refine hs \
    --cap 3600 --solver cadical --jobs 6 --budget-cpu-hours 150 --run-id run1-P756-n26
```

- **Status** (any time, from any shell): `./es7 status run1-P756-n26` prints done/total, unsat/sat/timeout counts, unresolved ids, CPU hours spent, and the projected remaining CPU hours (mean so far × remaining) and wall hours (÷ jobs).
- **Resume** after a stop, a crash or a `kill -9`: `./es7 resume run1-P756-n26 --jobs 6 --budget-cpu-hours 150`.  It reads `runs/run1-P756-n26/config.json` and skips every subcube already in `results.jsonl`.  A `kill -9` loses only the in-flight cubes (and their CPU time goes unaccounted).  Re-running the launch command does the same, and a changed config is refused.  To go past the ceiling, resume with a larger `--budget-cpu-hours`.

How the driver behaves:
- **Work list**: all 4,500 window cubes, each split on its (+,−,+) occurrences, = 49,582 subcubes (`test_run1_plan_is_the_full_hs_refinement` recounts this from the sign strings).  Order is a fixed seeded shuffle, so the running mean in `status` is an unbiased projection.  Each subcube is the full CNF plus its units, piped to cadical on stdin (no temp files), hard-killed at the cap.
- **Bookkeeping**: `runs/<run-id>/results.jsonl`, append-only, fsync per line.  Each line holds `id` (`<cube>.<j>`, then `.<j>` per re-refinement), `result` (`unsat`/`sat`/`timeout`, or `aborted`/`error…`, which are re-run on resume), `seconds`, `solver`, `cap`.  `start`/`stop` event lines bracket each session.  A torn last line is skipped.  A `lock` file (flock) refuses a second driver on the same run.
- **First SAT stops everything**: in-flight solvers are killed, the model goes to `runs/<run-id>/witness-<id>.json`, and `check_witness` runs on it (`witness_ok` in the record).  Re-check with `./es7 check <file>`.  Exit code 10.
- **Timeouts are refined, never retried**: a subcube that hits the cap is re-split on o(b,b+2,b+4) at every (−,+,−) at b, and the children run next.  If it has no (−,+,−) to split on, or a re-refined child times out too, it is recorded as **unresolved** (listed by `status`).  The verdict stays "open" until the unresolved list is empty, so no UNSAT claim is possible with one outstanding.
- **Ceiling**: the budget is charged in solver wall-seconds (≥ CPU seconds, since cadical is single-threaded), cumulative over sessions, counting in-flight time.  On reaching it the driver kills the in-flight cubes (logged `aborted`) and stops (exit 2).  SIGTERM/SIGINT stop the same way.
- **Exit codes**: 0 = every subcube UNSAT; 10 = SAT; 2 = stopped early, or finished with unresolved/errored subcubes.
- `--jobs` may exceed 6 (up to the CPU count) if Trevor allows more cores (§8.1).

If it ends **SAT**, the witness is a signotope counterexample, checked by `check_witness`.  Next is a realizability test (§5) before saying anything.

If it ends **UNSAT**, Run 2 makes the certificate:
- the same cubes with `cadical --lrat`, checked on the fly (cake_lpr) and discarded, plus a cube-tautology check;
- by HS's ratio (180 TB LRAT for 17,300 CPU h, ≈ 10 GB per CPU h) proofs would be ~0.5 TB if stored, so check-and-discard is mandatory;
- budget about 2-3× Run 1.

Then start the Lean bridge (§6).

## 8. Decisions for Trevor

1. **Authorize Run 1** (≤ 150 CPU h, answer only), and say whether it may use more than 6 cores when the other agent is idle.
2. *(withdrawn 2026-10-05: no author outreach; novelty is a `papers followups` literature check, not an email.)*
3. **Proof plan**: whether Run 2 (LRAT, check-and-discard) is wanted at all, or only after a Lean port of EmptyHexagonLean is under way.
4. Noted, no decision needed: a GPU port was evaluated and rejected ([GPU.md](GPU.md): GPU ≈ 0.5-2 cadical cores at n=26, worse higher up).
5. Noted, no decision needed: g(6) in the x-sorted encoding stays out of the test suite (it times out at 10 min).  The suite covers g(6) via `--sym hs` and covers the x-sorted pipeline through P(6,5,6), P(7,4,7) and P(7,5,5).

**Standing constraint (Trevor, 2026-10-05): no cloud CPUs.**  Everything runs on the one Mac; "keep grinding as feasible".  Priority after Run 1 is climbing the ladder (price + run the next rung), not the Run-2 LRAT certificate, which is a publish-tier concern.
