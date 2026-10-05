# PLAN: P(7,5,6) by SAT

Goal: prove **P(7,5,6)**: every 26 points in general position with distinct x-coordinates contain a convex 7-gon, a 5-cap, or a 6-cup.  It is the bottom open rung of the ETV ladder toward ES(7)=33 (README).  Novelty: Baek–Balko (SoCG 2025) list the ETV conjecture as known only for k ≥ a+b−3 and for a or b = 4; P(7,5,6) has k = 7 < a+b−3 = 8.  ⚠️ Confirming with Baek/Balko that nobody has run it unpublished is Trevor's outreach, not done here.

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

RESULTS_TABLE

## 4. P(7,5,6) at n = 26: cost extrapolation

COST_SECTION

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

NEXT_STEP

## 8. Decisions for Trevor

DECISIONS
