/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Ladder.Literature

/-!
# The k = 7 rungs of the ETV ladder

For `4 ≤ a, b ≤ 7` the k = 7 triplets (`a + b ≥ 9`) and their thresholds `N + 1`, with
`N = ∑_{i = 7-b}^{a-2} C(5, i)` and `C(5, ·) = 1, 5, 10, 10, 5, 1` (hand-computed, `docs/PLAN.md`
§9; machine-checked by the `etvThreshold` examples in `Basic`):

| rung (≡ mirror) | threshold | status |
|---|---|---|
| (7,4,5) ≡ (7,5,4) | 11 | known: cups-caps, `P_7_4_5` |
| (7,4,6) ≡ (7,6,4) | 16 | known: cups-caps, `P_7_4_6` |
| (7,5,5) | 21 | known: cups-caps, `P_7_5_5` |
| (7,4,7) ≡ (7,7,4) | 17 | known: Baek 2022, `P_7_4_7`, `P_7_7_4` |
| (7,5,6) ≡ (7,6,5) | 26 | **open**, Run 1, `P_7_5_6` |
| (7,5,7) ≡ (7,7,5) | 27 | open, `P_7_5_7` |
| (7,6,6) | 31 | open, `P_7_6_6` |
| (7,6,7) ≡ (7,7,6) | 32 | open |
| (7,7,7) | 33 | open: Erdős–Szekeres for k = 7, `ES7` |

`(7,4,4)` is not a triplet (`7 > 4 + 4 - 2`).
-/

namespace ES7Ladder

open Literature

/-- The cups-caps theorem settles every rung whose threshold is the cups-caps number. -/
theorem P_of_capCup (h : capCup) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (k : ℕ) :
    P k a b ((a + b - 4).choose (a - 2) + 1) := fun S hS hgp hx =>
  Or.inr (h a b ha hb S hS hgp hx)

/-- `P(7,4,5)` at 11 = C(5,2) + 1 (trivial rung, `k = a + b - 2`). -/
theorem P_7_4_5 (h : capCup) : P 7 4 5 11 := P_of_capCup h (by norm_num) (by norm_num) 7

/-- `P(7,4,6)` at 16 = C(6,2) + 1 (trivial rung, `k = a + b - 3`). -/
theorem P_7_4_6 (h : capCup) : P 7 4 6 16 := P_of_capCup h (by norm_num) (by norm_num) 7

/-- `P(7,5,5)` at 21 = C(6,3) + 1 (trivial rung, `k = a + b - 3`). -/
theorem P_7_5_5 (h : capCup) : P 7 5 5 21 := P_of_capCup h (by norm_num) (by norm_num) 7

/-- `P(7,4,7)` at 17 = C(6,2) + 2, from Baek's theorem at `n = 7` (a 7-gon is a 7-gon). -/
theorem P_7_4_7 (h : baek2022) : P 7 4 7 17 := fun S hS hgp hx =>
  (h 7 (by norm_num) S (by rw [hS]; decide) hgp hx).elim (fun h4 => Or.inr (Or.inl h4)) Or.inl

/-- `P(7,7,4)` at 17: Baek's rung reflected (`P_symm`). -/
theorem P_7_7_4 (h : baek2022) : P 7 7 4 17 := (P_symm 7 4 7 17).1 (P_7_4_7 h)

/-- **`P(7,5,6)` at 26, settled by SAT 2026-10-06; no checked certificate yet** (confidence ~97%: the
residual doubt is encoding/driver bugs, since neither an LRAT proof nor this reduction is checked).

*Evidence.*  `es7` encodes "an `x`-sorted signotope on `n` points with no convex 7-gon, no
5-cap and no 6-cup" as CNF (`docs/PLAN.md` §1-2: signotope axioms, cap/cup chains, the single
gon type (4,5), mirror lex-leader).  The encoding reproduces every known-answer control
exactly at `N` (SAT, model re-checked independently) and `N + 1` (UNSAT): P(4,4,4), P(5,5,5),
P(6,5,5), P(6,5,6), P(6,6,6) = Szekeres–Peters, P(7,4,7) = Baek, P(7,5,5) = cups-caps; and
it is SAT at n = 25, matching the ETV lower bound.  **Run 1 (`runs/run1-P756-n26`): all 49,582
HS-refined subcubes UNSAT** (cadical 3.0.1, 82 CPU h, 0 timeouts, 0 unresolved, finished
2026-10-06; `./es7 status run1-P756-n26`).  No proof was logged, so the `sorry` stands.

*Argument.*  Points sorted by `x` induce orientations `o(i,j,l)` satisfying the signotope
axioms; caps/cups are monotone sign paths of consecutive triples and a convex 7-gon is an
`α`-cap plus `β`-cup between the same extreme points with `α + β = 9`.  All auxiliary variables
are one-way definitions, and the mirror `x ↦ -x` maps counterexamples to counterexamples, so
UNSAT of the CNF (in every subcube; the cube split is a tautology) proves the statement for
all signotopes, hence for point sets.  Formalising this reduction is `docs/PLAN.md` §6. -/
theorem P_7_5_6 : P 7 5 6 26 := by
  sorry

/-- **Conjecture `P(7,5,7)` at 27** (believed, confidence ~85%: it lies between `P(7,5,6)` and
`ES(7)` in the ETV order, and nothing in the literature or our runs distinguishes it).  Next
rung after Run 1, priced in `docs/PLAN.md` §9. -/
theorem P_7_5_7 : P 7 5 7 27 := by
  sorry

/-- **Conjecture `P(7,6,6)` at 31** (believed, confidence ~80%; same reasoning as `P_7_5_7`,
farther from the proven rungs).  Priced in `docs/PLAN.md` §9. -/
theorem P_7_6_6 : P 7 6 6 31 := by
  sorry

/-- The Erdős–Szekeres conjecture for `k = 7` as the top rung: 33 points force a convex
7-gon.  Stated only, no belief recorded here ([BB] Thm 7 shows the abstract weak-gon analogue
fails, so the conjecture needs geometry beyond 3-uniform colourings). -/
def ES7 : Prop := P 7 7 7 33

/-- Wiring (ETV Thm 1.5): the rung `P(7,5,7)` implies `P(7,5,6)`. -/
theorem P_7_5_6_of_P_7_5_7 (hm : etvMonotone) (h : P 7 5 7 27) : P 7 5 6 26 :=
  hm 7 5 7 5 6 (by unfold IsTriplet; omega) (by unfold IsTriplet; omega) le_rfl (by norm_num)
    (by simpa [show etvThreshold 7 5 7 = 27 by decide] using h) |>.mono_n
    (by rw [show etvThreshold 7 5 6 = 26 by decide])

/-- Wiring (ETV Thm 1.5): the rung `P(7,6,6)` implies `P(7,5,6)`. -/
theorem P_7_5_6_of_P_7_6_6 (hm : etvMonotone) (h : P 7 6 6 31) : P 7 5 6 26 :=
  hm 7 6 6 5 6 (by unfold IsTriplet; omega) (by unfold IsTriplet; omega) (by norm_num) le_rfl
    (by simpa [show etvThreshold 7 6 6 = 31 by decide] using h) |>.mono_n
    (by rw [show etvThreshold 7 5 6 = 26 by decide])

/-- Wiring (ETV Thm 1.5): `ES(7)` implies both next rungs. -/
theorem P_7_5_7_of_ES7 (hm : etvMonotone) (h : ES7) : P 7 5 7 27 :=
  hm 7 7 7 5 7 (by unfold IsTriplet; omega) (by unfold IsTriplet; omega) (by norm_num) le_rfl
    (by simpa [ES7, show etvThreshold 7 7 7 = 33 by decide] using h) |>.mono_n
    (by rw [show etvThreshold 7 5 7 = 27 by decide])

theorem P_7_6_6_of_ES7 (hm : etvMonotone) (h : ES7) : P 7 6 6 31 :=
  hm 7 7 7 6 6 (by unfold IsTriplet; omega) (by unfold IsTriplet; omega) (by norm_num)
    (by norm_num) (by simpa [ES7, show etvThreshold 7 7 7 = 33 by decide] using h) |>.mono_n
    (by rw [show etvThreshold 7 6 6 = 31 by decide])

end ES7Ladder
