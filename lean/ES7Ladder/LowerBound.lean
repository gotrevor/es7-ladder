/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Ladder.Literature

/-!
# The Erdős–Szekeres lower bound: wiring and the shape of the target

Statements only for the priced development in `docs/LOWER-BOUND.md`; nothing here proves the
1960/61 construction.

* `esLowerBound_of_etvLowerBound`: the ES lower bound is the `k = a = b = n` case of the ETV lower
  bound (`∑_{i=0}^{n-2} C(n-2, i) = 2^(n-2)`).
* `esNumber`: formal-conjectures' `Erdos107.f` transcribed to `ℝ × ℝ` (a `Nat` `sInf`, general
  position only, no distinct-`x` hypothesis).  Because `sInf ∅ = 0` in `ℕ`, the lower half
  `2^(n-2) + 1 ≤ f n` of `Erdos107.variants.ersz_bounds` is *not* a consequence of the
  construction alone: it also needs the set to be nonempty, i.e. some finite upper bound
  (`nonempty_of_le_esNumber`).  `le_esNumber` is the conditional adapter.
-/

namespace ES7Ladder.LowerBound

open ES7Ladder Literature

lemma sum_Icc_zero_choose (m : ℕ) : ∑ i ∈ Finset.Icc 0 m, m.choose i = 2 ^ m := by
  rw [← Nat.sum_range_choose m]
  congr 1
  ext i
  simp

lemma etvThreshold_diag (n : ℕ) : etvThreshold n n n = 2 ^ (n - 2) + 1 := by
  simp [etvThreshold, sum_Icc_zero_choose]

/-- The ES lower bound is the diagonal case of the ETV lower bound (dropping the cap/cup
clauses). -/
theorem esLowerBound_of_etvLowerBound (h : etvLowerBound) : esLowerBound := by
  intro n hn
  obtain ⟨S, hS, hgp, hx, hgon, -, -⟩ :=
    h n n n ⟨by omega, by omega, le_rfl, le_rfl, by omega⟩
  refine ⟨S, ?_, hgp, hx, hgon⟩
  rw [hS, etvThreshold_diag, Nat.add_sub_cancel]

/-- The `N` such that every `N` points in general position contain a convex `n`-gon
(formal-conjectures' `Erdos107.cardSet`, transcribed to `ℝ × ℝ`). -/
def esCardSet (n : ℕ) : Set ℕ :=
  {N | ∀ S : Finset (ℝ × ℝ), S.card = N → GeneralPosition S → HasConvexGon S n}

/-- formal-conjectures' `Erdos107.f`, transcribed: a `Nat` infimum, so `0` when no `N` works. -/
noncomputable def esNumber (n : ℕ) : ℕ :=
  sInf (esCardSet n)

/-- The lower half of `ersz_bounds` forces the defining set to be nonempty, which is an upper
bound statement (Erdős–Szekeres 1935 or any finite bound).  So the construction alone cannot
discharge it in this formulation. -/
theorem nonempty_of_le_esNumber {n : ℕ} (h : 2 ^ (n - 2) + 1 ≤ esNumber n) :
    (esCardSet n).Nonempty := by
  by_contra h'
  rw [Set.not_nonempty_iff_eq_empty] at h'
  simp [esNumber, h'] at h

/-- The conditional adapter: the construction plus nonemptiness gives the lower half. -/
theorem le_esNumber (hlb : esLowerBound) {n : ℕ} (hn : 3 ≤ n) (hne : (esCardSet n).Nonempty) :
    2 ^ (n - 2) + 1 ≤ esNumber n := by
  obtain ⟨S, hS, hgp, -, hno⟩ := hlb n hn
  refine le_csInf hne fun N hN => ?_
  by_contra hlt
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (show N ≤ S.card by omega)
  have hgpT : GeneralPosition T := fun p hp q hq r hr => hgp p (hTS hp) q (hTS hq) r (hTS hr)
  obtain ⟨Q, hQT, hQ, hcp⟩ := hN T hT hgpT
  exact hno ⟨Q, hQT.trans hTS, hQ, hcp⟩

end ES7Ladder.LowerBound
