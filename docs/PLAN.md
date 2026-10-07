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

## 9. Next rung (prepared 2026-10-05; nothing here runs before Run 1 finishes)

### 9.1 The k = 7 rungs

Sources: Baek, arXiv 2206.04260v2 (`~/personal/papers/erdos-tuza-valtr-convex-polygons.pdf`) and Baek–Balko, SoCG 2025 (`baek-balko-2025-erdos-szekeres-signotopes.pdf`).
- A triplet is 2 ≤ a, b ≤ k ≤ a+b−2 (Baek Def. 1.3, p. 1; BB's set T, p. 13:3).  So at k = 7 the rungs with 4 ≤ a, b ≤ 7 are those with a+b ≥ 9, and (7,4,4) is not one.
- Known cases: k ≥ a+b−3 follows from the cups-caps theorem (Baek p. 2, below Thm 1.7; BB p. 13:3 "known to be true only in the trivial case k ≥ a+u−3").  a or b = 4 is Baek's Thm 1.6 (p. 2) plus the y-flip (BB p. 13:3 "Baek proved it when a or u equals 4").
- Order: ETV Thm 1.5 (Baek p. 2) says P(k,a,b) ⇒ P(k,a',b') for a' ≤ a, b' ≤ b.  It is a statement *at the thresholds*, so it is not the trivial subset argument.
- Mirror: (x,y) ↦ (x,−y) swaps caps and cups and preserves gons, so P(k,a,b) ≡ P(k,b,a).  Proved in Lean as `P_symm`, via the reflection (`lean/ES7Ladder/Basic.lean`).

Thresholds by hand: N(7,a,b) = Σ_{i=7−b}^{a−2} C(5,i), with C(5,·) = 1, 5, 10, 10, 5, 1.

| (a,b) ≡ mirror | Σ | N+1 | status |
|---|---|---|---|
| (4,5) ≡ (5,4) | C(5,2) = 10 | 11 | known (cups-caps; k = a+b−2) |
| (4,6) ≡ (6,4) | 5+10 = 15 | 16 | known (cups-caps; k = a+b−3) |
| (5,5) | 10+10 = 20 | 21 | known (cups-caps; k = a+b−3) |
| (4,7) ≡ (7,4) | 1+5+10 = 16 | 17 | known (Baek Thm 1.6) |
| **(5,6) ≡ (6,5)** | 5+10+10 = 25 | **26** | **open: Run 1** |
| **(5,7) ≡ (7,5)** | 1+5+10+10 = 26 | **27** | open |
| **(6,6)** | 5+10+10+5 = 30 | **31** | open |
| (6,7) ≡ (7,6) | 1+5+10+10+5 = 31 | 32 | open |
| (7,7) | 2⁵ = 32 | 33 | open (ES(7)) |

The open rungs form a Hasse diagram, up to mirror: (5,6) < (5,7) and (5,6) < (6,6), then (5,7), (6,6) < (6,7) < (7,7).  **(5,7) and (6,6) are incomparable** (7 > 6).  The README's chain "(5,6) ⇐ (5,7) ⇐ (6,6)" was wrong and is fixed.  So the **minimal open rungs strictly above P(7,5,6) are P(7,5,7) at 27 and P(7,6,6) at 31**.  Proving either one implies P(7,5,6) through Thm 1.5 (`P_7_5_6_of_P_7_5_7`, `P_7_5_6_of_P_7_6_6` in `lean/ES7Ladder/Ladder.lean`).

Novelty check (2026-10-05): `papers followups 2206.04260` lists only the journal version of BB (JCTA 2026) and Damásdi–Dong–Scheucher 2023 (saturation).  Neither claims a new ETV case.

### 9.2 Encoding facts and controls (done; single core)

| Rung | n | gon types (`./es7 info`) | CNF vars / clauses | sym | L=16 window cubes → HS subcubes | L=18 | L=20 |
|---|---|---|---|---|---|---|---|
| P(7,5,6) | 26 | (4,5) | 17,246 / 135,282 | mirror | 4,500 → 49,582 | | |
| P(7,5,7) | 27 | (3,6), (4,5) | 21,869 / 174,134 | mirror | 6,890 → 68,318 | 21,916 → 303,200 | 69,719 → 1,344,217 |
| P(7,6,6) | 31 | (4,5), (5,4) | 33,803 / 308,778 | mirror + y-flip (a = b) | 5,362 → 38,170 | 18,052 → 171,653 | 60,939 → 777,214 |

- Gon types by hand: for P(7,5,7), α ≤ 4 and β ≤ 6 with α+β = 9 give (3,6) and (4,5).  For P(7,6,6), α, β ≤ 5 give (4,5) and (5,4).  Both are asserted in `test_gon_types_next_rungs`.
- **SAT at N, as the ETV lower bound requires**: P(7,5,7)@26 SAT in 1.3 s, P(7,6,6)@30 SAT in 3.0 s.  Both witnesses pass `check_witness`.  Both are now in `tests/test_controls.py`, under both `--sym none` and `--sym mirror`.

### 9.3 Pricing probes: run these once Run 1 is done

Each probe samples from the HS-refined subcubes, the unit `es7 run --refine hs` actually solves (`probe --refine hs`, added 2026-10-05).  This sampling is unbiased (total ≈ population × mean) and censored less than parent-level sampling.  `--deadline` bounds the whole probe, encoding included.  sample × cap / jobs ≤ deadline, so the deadline only binds if setup is slow.  Do **not** wrap a probe in `timeout`: the solvers run in their own sessions and would be orphaned.

```
cd ~/src/es7-ladder
# P(7,5,7) at 27: the cheaper next rung.  Two seeds, 72 samples.
./es7 probe 7 5 7 27 --sym mirror --lex consec --len 16 --refine hs --sample 36 --cap 90 \
    --jobs 6 --deadline 570 --seed 1 --out data/probe-P757-n27-L16hs-s1.jsonl
./es7 probe 7 5 7 27 --sym mirror --lex consec --len 16 --refine hs --sample 36 --cap 90 \
    --jobs 6 --deadline 570 --seed 2 --out data/probe-P757-n27-L16hs-s2.jsonl
# P(7,6,6) at 31: expected much harder (n = 31, two gon types).  First a lower bound at L=16 ...
./es7 probe 7 6 6 31 --sym mirror --lex consec --len 16 --refine hs --sample 24 --cap 120 \
    --jobs 6 --deadline 570 --seed 1 --out data/probe-P766-n31-L16hs-s1.jsonl
# ... and if half or more of those time out, the finer split (setup is slower, so less deadline):
./es7 probe 7 6 6 31 --sym mirror --lex consec --len 20 --refine hs --sample 24 --cap 120 \
    --jobs 6 --deadline 480 --seed 1 --out data/probe-P766-n31-L20hs-s1.jsonl
```

How to read the probes:
- `total_cpu_h_est` is the censored mean, a lower bound whenever `censored_is_lower_bound` is true.  `lognormal_total_cpu_h` is the point estimate, as in §4.
- Run 1 is the yardstick: its probe said ≈ 50 CPU h (25-150), and the run itself is tracking ≈ 72 CPU h.
- If P(7,5,7) prices under about 300 CPU h (≈ 2 days on 6 cores), its run is the next authorization, with the same driver:
  ```
  ./es7 run 7 5 7 27 --sym mirror --lex consec --len 16 --refine hs --cap 3600 --solver cadical \
      --jobs 6 --budget-cpu-hours <2x probe estimate> --run-id run-P757-n27
  ```
- If P(7,6,6) at L=20 still times out on most samples, it is out of single-Mac reach for now.  Record the lower bound, as for ES(7) in §4.

### 9.4 Lean record

`lean/` (Lean v4.34.0, mathlib CoW-linked from `~/.lake-base/4.34.0`, `LEAN_NUM_THREADS=2 lake build` green) states:
- `P k a b n` geometrically: ℝ², no three collinear, distinct x; caps and cups as graphs of concave and convex functions; convex position via `convexHull`.
- `etvThreshold` (all table values checked by `decide`), and sanity examples: a 3-cap, a 3-cup, a non-cap, general position and its failure.
- The literature as cited `Literature.*` Props: cups-caps, Baek, the ETV lower bound, ETV Thm 1.5 and Szekeres–Peters.
- The known k = 7 rungs, proved from those Props.
- `P_7_5_6` (~90%), `P_7_5_7` (~85%) and `P_7_6_6` (~80%) as `sorry` with evidence, plus the Thm-1.5 wiring.

## 10. Cubing analysis of Run 1 (read-only, 2026-10-05)

`analysis/hardness.py run1-P756-n26` covers 20,223 finished subcubes (29.2 CPU h):
- Mean 5.2 s, median 0.40 s, max 303 s.
- Subcubes > 10 s are 14.6% of the count and carry 72.9% of the time.  Those > 60 s are 0.9% and carry 16.9%.  None reached the 1 h cap.

**What predicts hardness: the number of cup signs, not alternation.**  Spearman ρ against time:

| Predictor | ρ |
|---|---|
| (+) consecutive triples in the window | −0.36 |
| split variables o(i,i+2,i+4) set to + | −0.37 |
| **their sum** (`score`) | **−0.49** |
| (−,+,−) count | +0.19 |
| sign changes | +0.17 |
| (+,−,+) count | −0.12 |
| longest alternating run | +0.04 |

- Subcubes with score ≤ 10 are 37% of the count and carry 63% of the time.  Those with score ≥ 13 average 0.04-0.7 s.
- The HS alternation signal that found cube 1385 is real but weak once the (+,−,+) split has been applied.  Cap-heavy cubes are the slow ones.  This fits the problem's asymmetry: a 6-cup needs 4 consecutive +, a 5-cap only 3 consecutive −, so cup-heavy cubes hit the cup bound and propagate fast.

**Does splitting predicted-hard cubes further cut the tail?  No: measured, not assumed.**  `analysis/split_experiment.py` re-solves a finished subcube and all children of a candidate extra split side by side on 2 cores, so both see the same load (`data/split-P756-n26-*.jsonl`):

| Sample | Baseline | (−,+,−) pre-split | Window +2 (s₄, s₂₁) |
|---|---|---|---|
| 5 subcubes, Run-1 time 15-60 s | 144.4 s | 171.8 s (×1.19) | 124.8 s (×0.86) |
| 3 subcubes, Run-1 time 60-300 s | 224.1 s | 234.2 s (×1.04) | 254.5 s (×1.14) |
| **pooled 8** | 368.5 s | 406.0 s (**×1.10**) | 379.4 s (**×1.03**) |

The same test one level up compares 3 unrefined parents (Run-1 sums 30-120 s) with their (+,−,+) refinement: 248.7 s against 231.4 s (×0.93).

**Finding.**  At Run 1's granularity the cube split sits on a cost plateau.
- Extra splits only redistribute the work: no super-linear gain is left.  Per-pair ratios run 0.61-1.58 and the pooled ratios are 0.93-1.10.
- The one super-linear win on record is the outlier parent 1385 (> 600 s → ≈ 285 s refined, §4).
- So a predicted-hard pre-split rule is estimated at **≈ 0% (−10% to +15%) of Run 1's total**.  It is **not implemented**.
- Re-measured baselines differ from Run 1's own times by up to 2× under the shared load, which bounds how fine any timing-based rule can be.

Consequences for the next rung:
1. Keep eager HS refinement, which costs the same as no refinement and caps the outliers, with timeouts re-refined by the driver.  Price in subcube units (`probe --refine hs`).
2. If a probe's variance is the problem, stratify the sample by `score`, the one strong a-priori predictor.  Rebuild `score` per rung, because the cap/cup asymmetry flips with a ↔ b.
3. Any real speed-up has to come from the encoding or symmetry, not the cube split.

**Run 1 result (2026-10-06 06:3x): UNSAT.**  All 49,582 subcubes UNSAT, 82.0 CPU h (sessions: 12 jobs, then 6), 0 timeouts, 0 unresolved, no SAT.  P(7,5,6) holds at 26 for x-sorted signotopes, hence for point sets with distinct x (answer-only; no LRAT).  Lean: `P_7_5_6` docstring updated, `sorry` stands.

**Next-rung pricing (2026-10-06, after Run 1; 6 jobs, censored means = LOWER bounds):**
- P(7,5,7)@27, L=16+HS (68,318 subcubes): 16/36 sampled subcubes timed out at 90 s, 0 SAT → **≥ 811 CPU h** (95% CI on the censored mean 541-1083); true cost likely several× that.  ≥ 5.6 days wall on 6 cores.
- P(7,6,6)@31, L=16+HS: 17/24 timed out at 120 s → ≥ 902 CPU h.  L=20+HS (777,214 subcubes): 16/24 timed out at 120 s → **≥ 17,000 CPU h**.  Finer cubes don't help; this rung is ES(7)-scale.
- Lognormal fits (σ ≈ 5-6) are meaningless at this censoring and are ignored.
Verdict: the ladder stalls after P(7,5,6) on one Mac unless the encoding/symmetry break improves (§10: cube splitting is not the lever).

## 11. Mechanisms instead of compute (2026-10-06)

- **Locality spectrum** ([LOCALITY.md](LOCALITY.md)): `--sig none | --sig-span S` drops the signotope axiom beyond span S.  Every solved rung with a gon clause (k ≤ 6 except (6,6,6), and (7,4,7)) holds for **arbitrary 2-colourings**, so the axiom is a speed-up there, not a necessity.  ES(7)@33 fails for 3-local signotopes (our witness, strengthening Baek–Balko Thm 7).  P(7,5,6) for 2-colourings is open (~50%).
- **Split ETV** ([SPLIT-ETV.md](SPLIT-ETV.md)): already Baek–Balko Thm 4/6 for every triplet.  `--gon split` reproduces it at N/N+1 for k ≤ 6.  Their injection sees only right endpoints, which is exactly what a convex gon needs beyond a split one.
- Lean: `ES7Ladder/Abstract.lean` (statements, wiring, open nodes) and `ES7Ladder/Maze.lean` (closed routes, `#maze_audit`).

**Standing mandate (Trevor, 2026-10-06): pursue a human proof of P(7,5,6) for 2-colourings (route: Pascal split L1, docs/HUMAN-P756.md) round by round until the probability of a hand proof falls below 1%.**  Each round updates the probability log in HUMAN-P756.md.

**Campaign closed (2026-10-06, round 3):** hand-proof estimate 0.5% (Pascal family) / 0.7% (any named route), below the 1% bar.  Closing verdict and what a future proof needs: docs/HUMAN-P756.md §15.
