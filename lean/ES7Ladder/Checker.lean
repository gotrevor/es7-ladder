/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Ladder.Abstract
import ES7Compute.Check

/-!
# Soundness of the colouring checkers

The checkers live in `ES7Compute/Check.lean` (core-only, precompiled).  Here each is proved
sound for the predicates of `Abstract.lean`:

* `sigCheck_iff : sigCheck s χ = true ↔ SigLocal s χ`;
* `noPath_of_check : noPathCheck χ c a = true → 2 ≤ a → ¬ ∃ l, l.length = a ∧ IsPath χ c l`;
* `not_hasWeakGon_of_check : noGonCheck χ k = true → ¬ HasWeakGon χ k`.

The content is `path_mem`: along a `c`-path whose first pair is in `T`, the `m`-th pair
`(l[m], l[m+1])` is in `(step χ c)^[m] T`.  `Tab.get_ofFn` removes the tabulation.
-/

namespace ES7Ladder.Abstract.Check

variable {n : ℕ}

@[simp] theorem Tab.get_ofFn (f : Fin n → Fin n → Bool) (j k : Fin n) :
    (Tab.ofFn f).get j k = f j k := by
  simp [Tab.ofFn, Tab.get, Array.getD_eq_getD_getElem?]

theorem iter_eq {α : Type} (f : α → α) (k : ℕ) (a : α) : iter f k a = f^[k] a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => exact ih (f a)

/-- **Soundness of the DP**: along a `c`-path whose first pair is in `T`, the `m`-th pair is in
`(step χ c)^[m] T`. -/
theorem path_mem {χ : Colouring n} {c : Bool} {T : Tab n} {l : List (Fin n)}
    (hl : IsPath χ c l) (h01 : ∀ h : 1 < l.length, T.get l[0] l[1] = true) :
    ∀ m (hm : m + 1 < l.length), ((step χ c)^[m] T).get l[m] l[m + 1] = true
  | 0, hm => h01 hm
  | m + 1, hm => by
    have ih := path_mem hl h01 m (by omega)
    have hp := List.pairwise_iff_getElem.1 hl.1
    rw [Function.iterate_succ_apply', step, Tab.get_ofFn]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange,
      true_and, beq_iff_eq]
    exact ⟨hp (m + 1) (m + 2) _ _ (by omega),
      l[m], ⟨ih, hp m (m + 1) _ _ (by omega)⟩, hl.2 m (by omega)⟩

theorem allFalse_spec {T : Tab n} (h : allFalse T = true) (j k : Fin n) :
    T.get j k = false := by
  have h' : ∀ j k, T.get j k = false := by simpa [allFalse] using h
  exact h' j k

theorem noPath_of_check {χ : Colouring n} {c : Bool} {a : ℕ} (h : noPathCheck χ c a = true)
    (ha : 2 ≤ a) : ¬ ∃ l, l.length = a ∧ IsPath χ c l := by
  rintro ⟨l, rfl, hl⟩
  rw [noPathCheck, iter_eq] at h
  have hm := path_mem hl (T := Tab.ofFn fun j k => decide (j < k))
    (fun h => by rw [Tab.get_ofFn]; exact decide_eq_true (List.pairwise_iff_getElem.1 hl.1 0 1 _ _ (by omega)))
    (l.length - 2) (by omega)
  rw [allFalse_spec h] at hm
  exact Bool.false_ne_true hm

theorem not_hasRed_of_check {χ : Colouring n} {a : ℕ} (h : noPathCheck χ false a = true)
    (ha : 2 ≤ a) : ¬ HasRed χ a := noPath_of_check h ha

theorem not_hasBlue_of_check {χ : Colouring n} {b : ℕ} (h : noPathCheck χ true b = true)
    (hb : 2 ≤ b) : ¬ HasBlue χ b := noPath_of_check h hb

theorem endsList_getElem? {χ : Colouring n} {c : Bool} :
    ∀ {M m : ℕ} (T : Tab n), m ≤ M →
      (endsList χ c M T)[m]? = some (ends ((step χ c)^[m] T))
  | 0, 0, _, _ => rfl
  | M + 1, 0, _, _ => rfl
  | M + 1, m + 1, T, hm => by
    rw [endsList, List.getElem?_cons_succ, endsList_getElem? _ (by omega),
      Function.iterate_succ_apply]

/-- The last pair of a path starting at `h` with `m + 2` vertices is in the `m`-th table. -/
theorem ends_of_path {χ : Colouring n} {c : Bool} {l : List (Fin n)} (hl : IsPath χ c l)
    (h2 : 2 ≤ l.length) :
    ends ((step χ c)^[l.length - 2] (startAt l[0])) l[l.length - 1] = true := by
  have hm := path_mem hl (T := startAt l[0])
    (fun h => by
      simp [startAt, Tab.get_ofFn]
      exact List.pairwise_iff_getElem.1 hl.1 0 1 _ _ (by omega))
    (l.length - 2) (by omega)
  simp only [ends, List.any_eq_true, List.mem_finRange, true_and]
  exact ⟨_, by simpa [show l.length - 2 + 1 = l.length - 1 by omega] using hm⟩

theorem not_hasWeakGon_of_check {χ : Colouring n} {k : ℕ} (h : noGonCheck χ k = true) :
    ¬ HasWeakGon χ k := by
  rintro ⟨l₁, l₂, h₁, h₂, hl₁, hl₂, hlen, hhead, hlast⟩
  have e0 : l₁[0] = l₂[0] := by
    simpa [List.head?_eq_getElem?, List.getElem?_eq_getElem, show 0 < l₁.length by omega,
      show 0 < l₂.length by omega] using hhead
  have e1 : l₁[l₁.length - 1] = l₂[l₂.length - 1] := by
    simpa [List.getLast?_eq_getElem?, List.getElem?_eq_getElem,
      show l₁.length - 1 < l₁.length by omega, show l₂.length - 1 < l₂.length by omega]
      using hlast
  have hR := ends_of_path h₁ hl₁
  have hB := ends_of_path h₂ hl₂
  rw [e0, e1] at hR
  simp only [noGonCheck, List.all_eq_true, List.mem_finRange, List.mem_range, true_implies]
    at h
  have h := h l₂[0] (l₁.length - 2) (by omega)
  have hk : k - 2 - (l₁.length - 2) = l₂.length - 2 := by omega
  rw [endsList_getElem? _ (by omega), hk, endsList_getElem? _ (by omega)] at h
  simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.not_eq_true',
    Bool.and_eq_false_iff] at h
  rcases h l₂[l₂.length - 1] with h | h
  · rw [hR] at h; exact Bool.false_ne_true h.symm
  · rw [hB] at h; exact Bool.false_ne_true h.symm

/-- The checker decides `SigLocal` exactly. -/
theorem sigCheck_iff {s : ℕ} {χ : Colouring n} : sigCheck s χ = true ↔ SigLocal s χ := by
  simp only [sigCheck, monoB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨fun h p q r t h1 h2 h3 h4 => by unfold MonotoneSeq; exact (h p q r t).resolve_left (not_not.2 ⟨h1, h2, h3, h4⟩),
    fun h p q r t => ?_⟩
  by_cases hq : p < q ∧ q < r ∧ r < t ∧ (t : ℕ) - p ≤ s
  · exact Or.inr (h p q r t hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 :)
  · exact Or.inl hq

theorem sigLocal_of_check {s : ℕ} {χ : Colouring n} (h : sigCheck s χ = true) :
    SigLocal s χ := sigCheck_iff.1 h

/-- Some quadruple of span `≤ s` is not monotone. -/
theorem not_sigLocal_of_check {s : ℕ} {χ : Colouring n} (h : sigCheck s χ = false) :
    ¬ SigLocal s χ := fun hs => by rw [sigCheck_iff.2 hs] at h; exact Bool.noConfusion h

end ES7Ladder.Abstract.Check
