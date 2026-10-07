/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Ladder.Abstract
import ES7Ladder.Checker
import ES7Compute.HumanWitnesses
import LeanLedger.MazeLinks

/-!
# Toward a human proof of `P(7,5,6)` for 2-colourings

`docs/HUMAN-P756.md` is the narrative; this file is the record.

**The first diagonal.**  `P(7,5,6)` is the rung `k = a + b - 4` with `(a, b) = (5, 6)`.  On that
diagonal the only gon type is `(a-1, b-1)` (`firstDiagonal_gonType`), and the ETV value obeys
Pascal, `N(k,a,b) = N(k-1,a,b-1) + N(k-1,a-1,b)`, with both summands again on the diagonal
(`d1N_5_6`, `d1N_5_5`).  Baek's theorem `P(m,4,m)` is the `a = 4` column of the same diagonal,
and the known-false sibling `ES(7) = P(7,7,7)` (`Literature.baekBalkoWeak7`) is **not** on it
(`k = a + b - 7`, four gon types).

**Statements on vertex sets.**  `FreeOn χ V k a b`: inside `V` there is no red `a`-path, no blue
`b`-path and no weak `k`-gon.  `D1On a b`: every such `V` on the diagonal has at most
`N(a+b-4, a, b)` vertices.  `D1On 5 6` gives `AbsP 0 7 5 6 26` (`absP_of_d1On`).

**The reduction.**  `PascalSplit a b` (conjecture L1): every diagonal-free `V` splits as
`A ∪ (V \ A)` with `A` free for the rung `(k-1, a, b-1)` and `V \ A` free for `(k-1, a-1, b)`.
With Baek's theorem (`Literature.baekOn`, machine-checked in lean-pool) and the colour flip
(`d1On_flip`, proved here), `PascalSplit 5 5` and `PascalSplit 5 6` give `P(7,5,6)` for
2-colourings (`absP_7_5_6_of_pascalSplit`, proved).  The open content is `PascalSplit`.

**What does not transfer from Baek's `a = 4` proof** (`Refuted`): the join lemma (his 5.1), the
separation `p_S ≤ q_S` (5.6), the interweaved-laced-cups mechanism (5.2), and the naive Pascal
split by 4-cap endpoints.  Each is refuted by a solver-found colouring in `data/`, re-checked by
`./es7 check` and by `tests/test_human_p756.py` (certificates verified by direct triple lookup).
-/

namespace ES7Ladder.Abstract.Human

open ES7Ladder

/-- Every vertex of `l` lies in `V`. -/
def Within {n : ℕ} (V : Finset (Fin n)) (l : List (Fin n)) : Prop := ∀ x ∈ l, x ∈ V

/-- Inside `V`: no red `a`-path, no blue `b`-path, no weak `k`-gon. -/
def FreeOn {n : ℕ} (χ : Colouring n) (V : Finset (Fin n)) (k a b : ℕ) : Prop :=
  (¬ ∃ l, l.length = a ∧ IsPath χ false l ∧ Within V l) ∧
  (¬ ∃ l, l.length = b ∧ IsPath χ true l ∧ Within V l) ∧
  (¬ ∃ l₁ l₂ : List (Fin n), IsPath χ false l₁ ∧ IsPath χ true l₂ ∧ 2 ≤ l₁.length ∧
      2 ≤ l₂.length ∧ l₁.length + l₂.length = k + 2 ∧ l₁.head? = l₂.head? ∧
      l₁.getLast? = l₂.getLast? ∧ Within V l₁ ∧ Within V l₂)

/-- Freeness is hereditary. -/
theorem FreeOn.mono {n k a b : ℕ} {χ : Colouring n} {V W : Finset (Fin n)}
    (h : FreeOn χ V k a b) (hW : W ⊆ V) : FreeOn χ W k a b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun ⟨l, hl, hp, hw⟩ => h1 ⟨l, hl, hp, fun x hx => hW (hw x hx)⟩,
    fun ⟨l, hl, hp, hw⟩ => h2 ⟨l, hl, hp, fun x hx => hW (hw x hx)⟩, ?_⟩
  rintro ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5, w1, w2⟩
  exact h3 ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5, fun x hx => hW (w1 x hx),
    fun x hx => hW (w2 x hx)⟩

/-- On all vertices, freeness is the negation of the `AbsP` disjunction. -/
theorem freeOn_univ {n k a b : ℕ} {χ : Colouring n}
    (h : ¬ (HasRed χ a ∨ HasBlue χ b ∨ HasWeakGon χ k)) : FreeOn χ Finset.univ k a b := by
  refine ⟨fun ⟨l, hl, hp, _⟩ => h (Or.inl ⟨l, hl, hp⟩),
    fun ⟨l, hl, hp, _⟩ => h (Or.inr (Or.inl ⟨l, hl, hp⟩)), ?_⟩
  rintro ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5, -, -⟩
  exact h (Or.inr (Or.inr ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5⟩))

/-- The first-diagonal ETV value `N(a+b-4, a, b)`. -/
abbrev d1N (a b : ℕ) : ℕ := etvThreshold (a + b - 4) a b - 1

/-- **First-diagonal ETV on vertex sets**: a set free of red `a`-paths, blue `b`-paths and weak
`(a+b-4)`-gons has at most `N(a+b-4, a, b)` vertices. -/
def D1On (a b : ℕ) : Prop :=
  ∀ n (χ : Colouring n) (V : Finset (Fin n)), FreeOn χ V (a + b - 4) a b → V.card ≤ d1N a b

/-- `D1On a b` is the rung `(a+b-4, a, b)` for 2-colourings above its threshold. -/
theorem absP_of_d1On {a b n : ℕ} (h : D1On a b) (hn : d1N a b < n) :
    AbsP 0 (a + b - 4) a b n := by
  intro χ _
  by_contra hc
  have := h n χ Finset.univ (freeOn_univ hc)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

/-! ### Arithmetic of the diagonal (by hand: `docs/HUMAN-P756.md` §2) -/

/-- On the first diagonal the only gon type with `α ≤ a-1`, `β ≤ b-1` is `(a-1, b-1)`. -/
theorem firstDiagonal_gonType {a b α β : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hα : α ≤ a - 1)
    (hβ : β ≤ b - 1) (h : α + β = (a + b - 4) + 2) : α = a - 1 ∧ β = b - 1 := by
  omega

/-- `N(7,5,6) = 25 = N(6,5,5) + N(6,4,6) = 14 + 11`. -/
theorem d1N_5_6 : d1N 5 6 = 25 ∧ d1N 5 5 = 14 ∧ d1N 4 6 = 11 := by decide

/-- `N(6,5,5) = 14 = N(5,5,4) + N(5,4,5) = 7 + 7`. -/
theorem d1N_5_5 : d1N 5 4 = 7 ∧ d1N 4 5 = 7 := by decide

/-- The holes: cups-caps allows `C(a+b-4, a-2)` vertices, the diagonal `C(a+b-6, a-3)` fewer.
At `(5,6)`: `35 - 25 = 10 = C(5,2)`; at `(5,5)`: `20 - 14 = 6 = C(4,2)`; Baek's `(4,b)`:
`b - 2`. -/
theorem holes : Nat.choose 7 3 - d1N 5 6 = Nat.choose 5 2 ∧
    Nat.choose 6 3 - d1N 5 5 = Nat.choose 4 2 ∧ Nat.choose 6 2 - d1N 4 6 = 6 - 2 := by decide

/-- **The holes, in general**: on the first diagonal, cups-caps exceeds the ETV value by exactly
the cups-caps count of the gon type, `C(a+b-6, a-3) = |T_{a-1,b-1}|`.  (Vandermonde: with
`n = a+b-6`, `j = a-4`, the diagonal value is `C(n,j) + C(n,j+1) + C(n,j+2)` and
`C(n+2, j+2)` counts the middle term twice.) -/
theorem d1N_add_holes {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) :
    d1N a b + (a + b - 6).choose (a - 3) = (a + b - 4).choose (a - 2) := by
  obtain ⟨j, rfl⟩ : ∃ j, a = j + 4 := ⟨a - 4, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 4 := ⟨b - 4, by omega⟩
  have e1 : j + c + 2 + 2 - (c + 4) = j := by omega
  have e3 : j + 4 - 2 = j + 2 := by omega
  have e4 : j + 4 + (c + 4) - 6 = j + c + 2 := by omega
  have e5 : j + 4 - 3 = j + 1 := by omega
  have e6 : j + 4 + (c + 4) - 4 = j + c + 2 + 2 := by omega
  simp only [d1N, etvThreshold, e3, e4, e5, e6, Nat.add_sub_cancel]
  rw [e1]
  have hI : Finset.Icc j (j + 2) = {j, j + 1, j + 2} := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]; omega
  rw [hI, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    Nat.choose_succ_succ (j + c + 2 + 1) (j + 1), Nat.choose_succ_succ (j + c + 2) j,
    Nat.choose_succ_succ (j + c + 2) (j + 1)]
  ring

/-! ### The Pascal split (conjecture L1) and the reduction -/

/-- **Conjecture L1(a,b)**: a first-diagonal-free vertex set splits into a part free for
`(k-1, a, b-1)` and a part free for `(k-1, a-1, b)`, `k = a + b - 4`. -/
def PascalSplit (a b : ℕ) : Prop :=
  ∀ n (χ : Colouring n) (V : Finset (Fin n)), FreeOn χ V (a + b - 4) a b →
    ∃ A ⊆ V, FreeOn χ A (a + b - 5) a (b - 1) ∧ FreeOn χ (V \ A) (a + b - 5) (a - 1) b

/-- **Pascal step**: L1 plus the two smaller diagonal rungs give the next one. -/
theorem d1On_of_pascalSplit {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b) (hL : PascalSplit a b)
    (h1 : D1On a (b - 1)) (h2 : D1On (a - 1) b) (hN : d1N a (b - 1) + d1N (a - 1) b = d1N a b) :
    D1On a b := by
  intro n χ V hV
  obtain ⟨A, hAV, hA, hB⟩ := hL n χ V hV
  have e1 : a + (b - 1) - 4 = a + b - 5 := by omega
  have e2 : a - 1 + b - 4 = a + b - 5 := by omega
  have c1 := h1 n χ A (by rw [e1]; exact hA)
  have c2 := h2 n χ (V \ A) (by rw [e2]; exact hB)
  have c3 := Finset.card_sdiff_of_subset hAV
  have c4 := Finset.card_le_card hAV
  omega

/-- The colour flip `χ ↦ !χ` swaps red and blue paths. -/
theorem isPath_flip {n : ℕ} {χ : Colouring n} {c : Bool} {l : List (Fin n)} :
    IsPath (fun i j k => !χ i j k) c l ↔ IsPath χ (!c) l := by
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun i h => ?_⟩ <;> have := h2 i h <;>
    cases c <;> simp_all

/-- Freeness under the colour flip: `(k, a, b)` becomes `(k, b, a)`. -/
theorem freeOn_flip {n k a b : ℕ} {χ : Colouring n} {V : Finset (Fin n)}
    (h : FreeOn χ V k b a) : FreeOn (fun i j k => !χ i j k) V k a b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun ⟨l, hl, hp, hw⟩ => h2 ⟨l, hl, isPath_flip.1 hp, hw⟩,
    fun ⟨l, hl, hp, hw⟩ => h1 ⟨l, hl, isPath_flip.1 hp, hw⟩, ?_⟩
  rintro ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5, w1, w2⟩
  exact h3 ⟨l₂, l₁, isPath_flip.1 p2, isPath_flip.1 p1, q2, q1, by omega, q4.symm, q5.symm,
    w2, w1⟩

/-- **Flip symmetry** of the diagonal statement. -/
theorem d1On_flip {a b : ℕ} (h : D1On b a) (hN : d1N b a = d1N a b) : D1On a b := by
  intro n χ V hV
  have hf : FreeOn (fun i j k => !χ i j k) V (a + b - 4) b a := freeOn_flip (a := b) (b := a) hV
  have := h n (fun i j k => !χ i j k) V (by rw [show b + a - 4 = a + b - 4 by omega]; exact hf)
  omega

namespace Literature

/-- **Baek's `P(m,4,m)` on vertex sets** ([Baek] Thm 2.7, arXiv 2206.04260; machine-checked
in lean-pool `LeanPool/ErdosTuzaValtr/Main/Main.lean`, `ErdosTuzaValtr.main`, which is stated for
a `Finset` of an arbitrary linear order with an arbitrary decidable `Cup3`, so this transcription
is the set form it proves): a set with no 4-cap and no weak `b`-gon has at most `C(b-1,2) + 1`
points (a blue `b`-path is a weak `b`-gon, so `FreeOn` only adds a hypothesis). -/
def baekOn : Prop :=
  ∀ b : ℕ, 3 ≤ b → ∀ n (χ : Colouring n) (V : Finset (Fin n)), FreeOn χ V b 4 b →
    V.card ≤ (b - 1).choose 2 + 1

end Literature

/-- Baek's theorem gives the `a = 4` column (`b = 5, 6` used below). -/
theorem d1On_4 (h : Literature.baekOn) {b : ℕ} (hb : b = 5 ∨ b = 6) : D1On 4 b := by
  intro n χ V hV
  have := h b (by omega) n χ V (by
    rw [show 4 + b - 4 = b by omega] at hV; exact hV)
  rcases hb with rfl | rfl
  · have e : d1N 4 5 = (5 - 1).choose 2 + 1 := by decide
    omega
  · have e : d1N 4 6 = (6 - 1).choose 2 + 1 := by decide
    omega

/-- **The reduction**: L1 at `(5,5)` and `(5,6)` plus Baek's theorem prove `P(7,5,6)` for
arbitrary 2-colourings. -/
theorem absP_7_5_6_of_pascalSplit (hB : Literature.baekOn) (hL55 : PascalSplit 5 5)
    (hL56 : PascalSplit 5 6) : AbsP 0 7 5 6 26 := by
  have h45 := d1On_4 hB (b := 5) (Or.inl rfl)
  have h46 := d1On_4 hB (b := 6) (Or.inr rfl)
  have h54 : D1On 5 4 := d1On_flip h45 (by decide)
  have h55 : D1On 5 5 := d1On_of_pascalSplit (by norm_num) (by norm_num) hL55 h54 h45
    (by decide)
  have h56 : D1On 5 6 := d1On_of_pascalSplit (by norm_num) (by norm_num) hL56 h55 h46
    (by decide)
  exact absP_of_d1On h56 (by decide)

/-! ### Evaluating witnesses (round 3)

`isPath_of_pathB` turns the Boolean path test `pathB` (`ES7Compute/HumanWitnesses.lean`) into
`IsPath`, and `freeOn_univ_of_check` turns the verified checkers of `Checker.lean` into
`FreeOn` on all vertices.  With the decoded colourings `humanW14`, `humanW25` this discharges
the round-1 witness facts below by `native_decide` on precompiled code. -/

theorem isPath_of_pathB {n : ℕ} {χ : Colouring n} {c : Bool} :
    ∀ {l : List (Fin n)}, pathB χ c l = true → IsPath χ c l
  | [], _ => ⟨List.Pairwise.nil, fun i h => by simp at h⟩
  | [_], _ => ⟨List.pairwise_singleton _ _, fun i h => by simp at h⟩
  | [x, y], h => by
    refine ⟨?_, fun i h => by simp at h⟩
    simp only [pathB, decide_eq_true_eq] at h
    simpa using h
  | x :: y :: z :: t, h => by
    simp only [pathB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨hxy, hc⟩, hr⟩ := h
    obtain ⟨hp, hi⟩ := isPath_of_pathB hr
    refine ⟨List.pairwise_cons.2 ⟨fun a ha => ?_, hp⟩, fun i hi' => ?_⟩
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact hxy
      · exact lt_trans hxy (List.rel_of_pairwise_cons hp ha)
    · cases i with
      | zero => simpa using hc
      | succ i =>
        have := hi i (by simp at hi' ⊢; omega)
        simpa using this

/-- `FreeOn` on all vertices from the three verified checkers. -/
theorem freeOn_univ_of_check {n k a b : ℕ} {χ : Colouring n} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h1 : Check.noPathCheck χ false a = true) (h2 : Check.noPathCheck χ true b = true)
    (h3 : Check.noGonCheck χ k = true) : FreeOn χ Finset.univ k a b :=
  freeOn_univ fun h => h.elim (Check.not_hasRed_of_check h1 ha)
    (·.elim (Check.not_hasBlue_of_check h2 hb) (Check.not_hasWeakGon_of_check h3))

/-! ### Open nodes -/

namespace Open

/-- **L1(5,6)**, the open content of the first reduction.  **REFUTED in round 2**
(`Refuted.not_pascalSplit_5_6`): 49 unsplittable `(7,5,6)`-free colourings on 23, 24 and 25
vertices, about 3% of in-process SAT samples at `m = 25` (round 1's 40 samples missed them).
Exhaustive for `m ≤ 11` (`l1_verify.py --sym`); kept as the name the Maze rows cite. -/
def pascalSplit_5_6 : Prop := PascalSplit 5 6

/-- **L1(5,5)**.  Exhaustive (2QBF refinement, `analysis/l1_verify.py`, with a teeth test) for
every colourings on `m ≤ 11` vertices (round 2: 53 s with `--sym`; `m = 12` TIMEOUT at 590 s);
sampled: 36 (round 1) + 600 at `m = 13, 14` + 85 Baek–Balko subsets at 14 (round 2), all split.
Data: `data/l1-verify-2026-10-06.jsonl`, `data/l1-round2-2026-10-06.jsonl`.  Confidence ~80%
(down from 85%: its sibling L1(5,6) failed at a rate that 60 samples could not see). -/
def pascalSplit_5_5 : Prop := PascalSplit 5 5

/-- **L1 on the `a = 4` column**, a different route to Baek's theorem: the `B` part is then a
cup of at most `b - 2` vertices (no red 3-path) meeting every blue `(b-1)`-path and every weak
`(3, b-2)`-gon.  Exhaustive for `b = 5` (every `m ≤ 7`) and `b = 6` (every `m ≤ 11`), which by
Baek's bound covers all colourings of those two rungs; `b = 7, 8` sampled (19 colourings, all
split).  Not proved by hand for any `b`. -/
def pascalSplit_4 : Prop := ∀ b, 5 ≤ b → PascalSplit 4 b

/-- **First-diagonal ETV for 2-colourings**, all `a, b ≥ 4`.  Known: `a = 4` or `b = 4`
(Baek, flip), `(5,5)` (`--sig none` UNSAT, `Abstract.absP_6_5_5`).  Open from `(5,6)` on.
Confidence ~55% for `(5,6)`, lower for the whole diagonal. -/
def firstDiagonal : Prop := ∀ a b, 4 ≤ a → 4 ≤ b → D1On a b

end Open

/-! ### Round 2: L1(5,6) is false; the refined split L2 -/

/-- **Conjecture L2(5,6)**, the Pascal split refined once on its `(6,5,5)` part, so every leaf
is Baek's theorem: a `(7,5,6)`-free set is a disjoint union of a `(5,5,4)`-free, a
`(5,4,5)`-free and a `(6,4,6)`-free part (`7 + 7 + 11 = 25`).  L1(5,6) ∧ L1(5,5) imply it;
it does not need L1(5,5) or the SAT result `P(6,5,5)`. -/
def PascalSplit3 : Prop :=
  ∀ n (χ : Colouring n) (V : Finset (Fin n)), FreeOn χ V 7 5 6 →
    ∃ A₁ ⊆ V, ∃ A₂ ⊆ V \ A₁,
      FreeOn χ A₁ 5 5 4 ∧ FreeOn χ A₂ 5 4 5 ∧ FreeOn χ ((V \ A₁) \ A₂) 6 4 6

/-- **The second reduction**: L2(5,6) and Baek's theorem prove `P(7,5,6)` for 2-colourings. -/
theorem absP_7_5_6_of_pascalSplit3 (hB : Literature.baekOn) (hL : PascalSplit3) :
    AbsP 0 7 5 6 26 := by
  have h45 := d1On_4 hB (b := 5) (Or.inl rfl)
  have h46 := d1On_4 hB (b := 6) (Or.inr rfl)
  have h54 : D1On 5 4 := d1On_flip h45 (by decide)
  have hN : d1N 5 4 = 7 ∧ d1N 4 5 = 7 ∧ d1N 4 6 = 11 ∧ d1N 5 6 = 25 := by decide
  refine absP_of_d1On (a := 5) (b := 6) ?_ (by decide)
  intro n χ V hV
  obtain ⟨A₁, hA₁, A₂, hA₂, h1, h2, h3⟩ := hL n χ V hV
  have c1 := h54 n χ A₁ h1
  have c2 := h45 n χ A₂ h2
  have c3 := h46 n χ ((V \ A₁) \ A₂) h3
  have e1 := Finset.card_sdiff_of_subset hA₁
  have e2 := Finset.card_sdiff_of_subset hA₂
  have e3 := Finset.card_le_card hA₁
  have e4 := Finset.card_le_card hA₂
  omega

namespace Refuted

/-- `data/l1-56-nosplit-1.json` (decoded in `ES7Compute/HumanWitnesses.lean`) is `(7,5,6)`-free:
the verified checkers, evaluated. -/
theorem l1W25_free : FreeOn l1W25 Finset.univ 7 5 6 :=
  freeOn_univ_of_check (by norm_num) (by norm_num) (by native_decide) (by native_decide)
    (by native_decide)

/-- No split of `l1W25`.  By the witness: the CEGAR of `pascal_split.split` and
`analysis/l1_nosplit_check.py` (every forbidden structure enumerated, two SAT solvers, both
UNSAT).  A universal over `2^25` subsets, not cheap to evaluate here.  Confidence ~97%. -/
theorem l1W25_noSplit : ∀ A ⊆ (Finset.univ : Finset (Fin 25)),
    ¬ (FreeOn l1W25 A 6 5 5 ∧ FreeOn l1W25 (Finset.univ \ A) 6 4 6) := by
  sorry

/-- The first L1(5,6) counterexample, `data/l1-56-nosplit-1.json`: a `(7,5,6)`-free colouring
on 25 vertices (`./es7 check`: no red 5-path, no blue 6-path, no weak 7-gon) with no split into
a `(6,5,5)`-free and a `(6,4,6)`-free part.  No-split is decided twice: by the CEGAR of
`pascal_split.split`, and by `analysis/l1_nosplit_check.py`, which enumerates every forbidden
structure by brute force and asks one SAT question to two solvers (both UNSAT).  The other 48
(`data/l1-56-nosplit-2..17.json` and the round-2 log) behave the same.  Confidence ~97%. -/
theorem l1Witness25 : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    ∀ A ⊆ Finset.univ, ¬ (FreeOn χ A 6 5 5 ∧ FreeOn χ (Finset.univ \ A) 6 4 6) :=
  ⟨l1W25, l1W25_free, l1W25_noSplit⟩

/-- **L1(5,6) is false.** -/
theorem not_pascalSplit_5_6 : ¬ PascalSplit 5 6 := by
  intro h
  obtain ⟨χ, hf, hn⟩ := l1Witness25
  obtain ⟨A, hA, h1, h2⟩ := h 25 χ Finset.univ hf
  exact hn A hA ⟨h1, h2⟩

/-- `l1W25` has no `(7,5,6)`-free one-vertex extension (`analysis/extend_witness.py`: all 26
placements UNSAT).  By the witness; confidence ~95%. -/
theorem l1W25_noExtension : ∀ (p : Fin 26) (χ' : Colouring 26), (∀ i j k : Fin 25,
    χ' (p.succAbove i) (p.succAbove j) (p.succAbove k) = l1W25 i j k) →
      ¬ FreeOn χ' Finset.univ 7 5 6 := by
  sorry

/-- None of the 17 stored L1(5,6) counterexamples extends to a `(7,5,6)`-free colouring on 26
vertices keeping its triples: every placement of the new vertices is UNSAT
(`analysis/extend_witness.py`, 26 / 325 / 2600 placements for `m = 25 / 24 / 23`, with a
known-answer control that re-inserts a deleted vertex).  Stated for the first witness. -/
theorem l1Witness25_noExtension : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    (∀ A ⊆ Finset.univ, ¬ (FreeOn χ A 6 5 5 ∧ FreeOn χ (Finset.univ \ A) 6 4 6)) ∧
    ∀ (p : Fin 26) (χ' : Colouring 26), (∀ i j k : Fin 25, χ' (p.succAbove i) (p.succAbove j)
      (p.succAbove k) = χ i j k) → ¬ FreeOn χ' Finset.univ 7 5 6 :=
  ⟨l1W25, l1W25_free, l1W25_noSplit, l1W25_noExtension⟩

end Refuted

namespace Open

/-- **L2(5,6)**.  Evidence: on all 49 L1(5,6) counterexamples (`m = 23..25`) the refined
partition exists (`l1_nosplit_check.py --parts "5,4;4,5;4,6"`, explicit structures, two
solvers), and so does the other refinement `(6,5,5) + (5,4,5) + (5,3,6)`
(`--parts "5,5;4,5;3,6"`, 14 + 7 + 4).  On every other sample L1(5,6) splits, and L2 then
follows wherever L1(5,5) splits the `(6,5,5)` part (never seen to fail).
Round 3 (`analysis/l2_cegar.py`, a 2QBF whose outer colouring must defeat every partition found
so far; `data/l2-cegar-2026-10-06.jsonl`): every neighbourhood of every known L1 failure is
certified clean, i.e. no L2 counterexample agrees with any of them on a random 35-70% of its
triples (m = 23, 24, 25: 245 neighbourhoods; m = 21, 22 around the vertex-minimal failures: 87
at 20-35%; the B-side counterexample: 20 at 20-35%).  Open runs with no counterexample: the
unrestricted 2QBF at m = 25 (739 rounds, 10 min) and random-cube runs at m = 23, 24 (902 and
635 rounds).  The same instrument found the B-side counterexample (`Refuted.not_pascalSplit3B`)
and recovers L1 counterexamples (test).  Any L2 counterexample is an L1 counterexample unless
L1(5,5) fails.  Confidence ~70%. -/
def pascalSplit3_5_6 : Prop := PascalSplit3

end Open

/-! ### What does not transfer from Baek's `a = 4` proof

Witnesses: `data/human-p756-w14.json` (`P(6,5,5)`-free, 14 vertices) and
`data/human-p756-w25.json` (`P(7,5,6)`-free, 25 vertices), with path certificates.  Since round
3 every witness fact here is a theorem: the colourings are decoded in
`ES7Compute/HumanWitnesses.lean` and checked by the verified checkers (`native_decide`). -/

/-- `l` is a blue path on `len` vertices ending at `x`. -/
def CupEndsAt {n : ℕ} (χ : Colouring n) (len : ℕ) (x : Fin n) : Prop :=
  ∃ l, l.length = len ∧ IsPath χ true l ∧ l.getLast? = some x

/-- `l` is a blue path on `len` vertices starting at `x`. -/
def CupStartsAt {n : ℕ} (χ : Colouring n) (len : ℕ) (x : Fin n) : Prop :=
  ∃ l, l.length = len ∧ IsPath χ true l ∧ l.head? = some x

namespace Refuted

/-- Baek's Lemma 5.1 (Balko–Valtr) at `a = 5`: a vertex ending one `(b-1)`-cup and starting
another forces a weak `(4, b-1)`-gon.  (At `a = 4` with a `(3, b-1)`-gon it is true.) -/
def baekJoin5 (b : ℕ) : Prop :=
  ∀ n (χ : Colouring n), ¬ HasRed χ 5 → ¬ HasBlue χ b → ∀ x,
    CupEndsAt χ (b - 1) x → CupStartsAt χ (b - 1) x → HasWeakGon χ (b + 1)

/-- Baek's Lemma 5.6 at `a = 5`, even granting gon-freeness: every `(b-1)`-cup start lies weakly
left of every `(b-1)`-cup end. -/
def baekSeparation5 (b : ℕ) : Prop :=
  ∀ n (χ : Colouring n), FreeOn χ Finset.univ (b + 1) 5 b → ∀ p q,
    CupStartsAt χ (b - 1) p → CupEndsAt χ (b - 1) q → p ≤ q

/-- The witness `data/human-p756-w14.json`: `P(6,5,5)`-free on 14 vertices, vertex 3 ends the
4-cup `0 1 2 3` and starts the 4-cup `3 4 6 7`, and the 4-cup `4 5 6 7` starts right of the end
of `0 1 2 3`. -/
theorem witness14 : ∃ χ : Colouring 14, FreeOn χ Finset.univ 6 5 5 ∧
    CupEndsAt χ 4 3 ∧ CupStartsAt χ 4 3 ∧ CupStartsAt χ 4 4 :=
  ⟨humanW14, freeOn_univ_of_check (by norm_num) (by norm_num) (by native_decide)
      (by native_decide) (by native_decide),
    ⟨[0, 1, 2, 3], rfl, isPath_of_pathB (by native_decide), rfl⟩,
    ⟨[3, 4, 6, 7], rfl, isPath_of_pathB (by native_decide), rfl⟩,
    ⟨[4, 5, 6, 7], rfl, isPath_of_pathB (by native_decide), rfl⟩⟩

/-- The witness `data/human-p756-w25.json`: `P(7,5,6)`-free on 25 vertices, vertex 18 ends the
5-cup `0 1 3 9 18` and starts `18 20 21 22 23`; the 5-cup `0 2 7 8 10` ends at 10 < 18. -/
theorem witness25 : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    CupEndsAt χ 5 18 ∧ CupStartsAt χ 5 18 ∧ CupEndsAt χ 5 10 :=
  ⟨humanW25, freeOn_univ_of_check (by norm_num) (by norm_num) (by native_decide)
      (by native_decide) (by native_decide),
    ⟨[0, 1, 3, 9, 18], rfl, isPath_of_pathB (by native_decide), rfl⟩,
    ⟨[18, 20, 21, 22, 23], rfl, isPath_of_pathB (by native_decide), rfl⟩,
    ⟨[0, 2, 7, 8, 10], rfl, isPath_of_pathB (by native_decide), rfl⟩⟩

theorem not_baekJoin5_5 : ¬ baekJoin5 5 := by
  intro h
  obtain ⟨χ, ⟨h1, h2, h3⟩, he, hs, -⟩ := witness14
  have := h 14 χ (fun ⟨l, hl, hp⟩ => h1 ⟨l, hl, hp, fun _ _ => Finset.mem_univ _⟩)
    (fun ⟨l, hl, hp⟩ => h2 ⟨l, hl, hp, fun _ _ => Finset.mem_univ _⟩) 3 he hs
  obtain ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5⟩ := this
  exact h3 ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5, fun _ _ => Finset.mem_univ _,
    fun _ _ => Finset.mem_univ _⟩

theorem not_baekJoin5_6 : ¬ baekJoin5 6 := by
  intro h
  obtain ⟨χ, ⟨h1, h2, h3⟩, he, hs, -⟩ := witness25
  have := h 25 χ (fun ⟨l, hl, hp⟩ => h1 ⟨l, hl, hp, fun _ _ => Finset.mem_univ _⟩)
    (fun ⟨l, hl, hp⟩ => h2 ⟨l, hl, hp, fun _ _ => Finset.mem_univ _⟩) 18 he hs
  obtain ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5⟩ := this
  exact h3 ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5, fun _ _ => Finset.mem_univ _,
    fun _ _ => Finset.mem_univ _⟩

theorem not_baekSeparation5_5 : ¬ baekSeparation5 5 := by
  intro h
  obtain ⟨χ, hf, he, -, hs⟩ := witness14
  have := h 14 χ hf 4 3 hs he
  exact absurd this (by decide)

theorem not_baekSeparation5_6 : ¬ baekSeparation5 6 := by
  intro h
  obtain ⟨χ, hf, -, hs, he⟩ := witness25
  have := h 25 χ hf 18 10 hs he
  exact absurd this (by decide)

/-- `p` to `r` is a laced `len`-cup ([Baek] Def. 4.5): a `len`-cup from `p` to `r`, a cup ending
at `p` and a cup starting at `r` whose sizes sum to `len`. -/
def Laced {n : ℕ} (χ : Colouring n) (len : ℕ) (p r : Fin n) : Prop :=
  (∃ l, l.length = len ∧ IsPath χ true l ∧ l.head? = some p ∧ l.getLast? = some r) ∧
  ∃ x y, 1 ≤ x ∧ 1 ≤ y ∧ x + y = len ∧ CupEndsAt χ x p ∧ CupStartsAt χ y r

/-- Baek's Lemma 5.2 mechanism at `a = 5`, in its most generous form: `j` mutually interweaved
laced `(b-1)`-cups force a weak `(4, b-1)`-gon. -/
def interweavedLacedForcesGon (b j : ℕ) : Prop :=
  ∀ n (χ : Colouring n), ¬ HasRed χ 5 → ¬ HasBlue χ b → ∀ P R : Fin j → Fin n,
    StrictMono P → StrictMono R → (∀ i i', P i' ≤ R i) → (∀ i, Laced χ (b - 1) (P i) (R i)) →
      HasWeakGon χ (b + 1)

/-- The witness `data/human-p756-w25.json` carries 7 mutually interweaved laced 5-cups
(`interweaved_laced` in the file: starts 0 1 2 3 5 6 9, ends 10 15 18 19 20 21 24). -/
theorem witness25_laced : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    ∃ P R : Fin 7 → Fin 25, StrictMono P ∧ StrictMono R ∧ (∀ i i', P i' ≤ R i) ∧
      ∀ i, Laced χ 5 (P i) (R i) := by
  refine ⟨humanW25, freeOn_univ_of_check (by norm_num) (by norm_num) (by native_decide)
      (by native_decide) (by native_decide), ![0, 1, 2, 3, 5, 6, 9], ![10, 15, 18, 19, 20, 21, 24],
    by decide, by decide, by decide, fun i => ?_⟩
  fin_cases i
  · exact ⟨⟨[0, 2, 7, 8, 10], rfl, isPath_of_pathB (by native_decide), rfl, rfl⟩, 1, 4,
      by norm_num, by norm_num, rfl, ⟨[0], rfl, isPath_of_pathB (by native_decide), rfl⟩,
      ⟨[10, 11, 13, 15], rfl, isPath_of_pathB (by native_decide), rfl⟩⟩
  · exact ⟨⟨[1, 2, 6, 13, 15], rfl, isPath_of_pathB (by native_decide), rfl, rfl⟩, 1, 4,
      by norm_num, by norm_num, rfl, ⟨[1], rfl, isPath_of_pathB (by native_decide), rfl⟩,
      ⟨[15, 17, 22, 23], rfl, isPath_of_pathB (by native_decide), rfl⟩⟩
  · exact ⟨⟨[2, 4, 5, 9, 18], rfl, isPath_of_pathB (by native_decide), rfl, rfl⟩, 1, 4,
      by norm_num, by norm_num, rfl, ⟨[2], rfl, isPath_of_pathB (by native_decide), rfl⟩,
      ⟨[18, 19, 22, 23], rfl, isPath_of_pathB (by native_decide), rfl⟩⟩
  · exact ⟨⟨[3, 4, 7, 16, 19], rfl, isPath_of_pathB (by native_decide), rfl, rfl⟩, 2, 3,
      by norm_num, by norm_num, rfl, ⟨[0, 3], rfl, isPath_of_pathB (by native_decide), rfl⟩,
      ⟨[19, 22, 23], rfl, isPath_of_pathB (by native_decide), rfl⟩⟩
  · exact ⟨⟨[5, 7, 11, 17, 20], rfl, isPath_of_pathB (by native_decide), rfl, rfl⟩, 1, 4,
      by norm_num, by norm_num, rfl, ⟨[5], rfl, isPath_of_pathB (by native_decide), rfl⟩,
      ⟨[20, 21, 22, 23], rfl, isPath_of_pathB (by native_decide), rfl⟩⟩
  · exact ⟨⟨[6, 7, 11, 17, 21], rfl, isPath_of_pathB (by native_decide), rfl, rfl⟩, 2, 3,
      by norm_num, by norm_num, rfl, ⟨[0, 6], rfl, isPath_of_pathB (by native_decide), rfl⟩,
      ⟨[21, 22, 23], rfl, isPath_of_pathB (by native_decide), rfl⟩⟩
  · exact ⟨⟨[9, 10, 17, 23, 24], rfl, isPath_of_pathB (by native_decide), rfl, rfl⟩, 4, 1,
      by norm_num, by norm_num, rfl, ⟨[0, 1, 3, 9], rfl, isPath_of_pathB (by native_decide), rfl⟩,
      ⟨[24], rfl, isPath_of_pathB (by native_decide), rfl⟩⟩

theorem not_interweavedLacedForcesGon : ¬ interweavedLacedForcesGon 6 7 := by
  intro h
  obtain ⟨χ, ⟨h1, h2, h3⟩, P, R, hP, hR, hPR, hL⟩ := witness25_laced
  have := h 25 χ (fun ⟨l, hl, hp⟩ => h1 ⟨l, hl, hp, fun _ _ => Finset.mem_univ _⟩)
    (fun ⟨l, hl, hp⟩ => h2 ⟨l, hl, hp, fun _ _ => Finset.mem_univ _⟩) P R hP hR hPR hL
  obtain ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5⟩ := this
  exact h3 ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5, fun _ _ => Finset.mem_univ _,
    fun _ _ => Finset.mem_univ _⟩

open Classical in
/-- The naive Pascal split, `A` = right ends of red 4-paths, cannot work by counting: in
`data/human-p756-w25.json` there are 16 such ends, more than `N(6,5,5) = 14`. -/
theorem witness25_red4Ends : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    d1N 5 5 < (Finset.univ.filter fun v : Fin 25 =>
      ∃ l, l.length = 4 ∧ IsPath χ false l ∧ l.getLast? = some v).card := by
  refine ⟨humanW25, freeOn_univ_of_check (by norm_num) (by norm_num) (by native_decide)
      (by native_decide) (by native_decide), ?_⟩
  let S : Finset (Fin 25) := {4, 7, 8, 10, 11, 12, 13, 14, 15, 17, 19, 20, 21, 22, 23, 24}
  have hS : S.card = 16 := by decide
  have hsub : S ⊆ Finset.univ.filter fun v : Fin 25 =>
      ∃ l, l.length = 4 ∧ IsPath humanW25 false l ∧ l.getLast? = some v := by
    intro v hv
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · exact ⟨[0, 1, 2, 4], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[0, 1, 5, 7], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[0, 1, 2, 8], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[4, 8, 9, 10], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[0, 1, 2, 11], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[2, 5, 6, 12], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[4, 8, 9, 13], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[0, 1, 2, 14], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[4, 8, 9, 15], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[0, 1, 2, 17], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[4, 5, 18, 19], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[4, 5, 18, 20], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[4, 5, 18, 21], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[0, 1, 2, 22], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[0, 1, 2, 23], rfl, isPath_of_pathB (by native_decide), rfl⟩
    · exact ⟨[0, 1, 2, 24], rfl, isPath_of_pathB (by native_decide), rfl⟩
  have := Finset.card_le_card hsub
  have h14 : d1N 5 5 = 14 := by decide
  omega

end Refuted

/-! ### Round 2 (2026-10-06): the strong-gon sibling on the `a = 4` column

A *strong* gon is a weak gon whose red and blue paths meet only at their two ends.  For point
sets the two notions agree; for 2-colourings strong-gon-freeness is the weaker hypothesis.
Measured (`analysis/strong_sibling.py`, `data/strong-sibling-2026-10-06.jsonl`): the strong
rungs `(5,4,5)`, `(6,4,6)`, `(6,5,5)` hold for 2-colourings at their weak thresholds `8, 12, 15`,
but the strong `(7,4,7)` FAILS at 17 (Baek's weak threshold): `data/strong-P747-n17.json`.
So the strong Pascal split `PascalSplitStrong 4 7` is false by counting
(`Refuted.not_pascalSplitStrong_4_7`), while on 20 sampled 16-vertex strong-free colourings it
holds.  Consequence: any proof of L1 on the `a = 4` column must use weakness (a cap and a cup
that may share interior vertices), and must use it at the global scale, since the strong
version fails only where the count does. -/

/-- Inside `V`: no red `a`-path, no blue `b`-path, no **strong** `k`-gon (the two paths share no
vertex besides their ends). -/
def StrongFreeOn {n : ℕ} (χ : Colouring n) (V : Finset (Fin n)) (k a b : ℕ) : Prop :=
  (¬ ∃ l, l.length = a ∧ IsPath χ false l ∧ Within V l) ∧
  (¬ ∃ l, l.length = b ∧ IsPath χ true l ∧ Within V l) ∧
  (¬ ∃ l₁ l₂ : List (Fin n), IsPath χ false l₁ ∧ IsPath χ true l₂ ∧ 2 ≤ l₁.length ∧
      2 ≤ l₂.length ∧ l₁.length + l₂.length = k + 2 ∧ l₁.head? = l₂.head? ∧
      l₁.getLast? = l₂.getLast? ∧
      (∀ x ∈ l₁, x ∈ l₂ → l₁.head? = some x ∨ l₁.getLast? = some x) ∧
      Within V l₁ ∧ Within V l₂)

/-- Weak-gon-freeness implies strong-gon-freeness. -/
theorem FreeOn.strong {n k a b : ℕ} {χ : Colouring n} {V : Finset (Fin n)}
    (h : FreeOn χ V k a b) : StrongFreeOn χ V k a b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, h2, ?_⟩
  rintro ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5, -, w1, w2⟩
  exact h3 ⟨l₁, l₂, p1, p2, q1, q2, q3, q4, q5, w1, w2⟩

/-- First-diagonal ETV for strong gons, on vertex sets. -/
def D1OnStrong (a b : ℕ) : Prop :=
  ∀ n (χ : Colouring n) (V : Finset (Fin n)), StrongFreeOn χ V (a + b - 4) a b →
    V.card ≤ d1N a b

/-- The strong Pascal split (L1 with strong gons throughout). -/
def PascalSplitStrong (a b : ℕ) : Prop :=
  ∀ n (χ : Colouring n) (V : Finset (Fin n)), StrongFreeOn χ V (a + b - 4) a b →
    ∃ A ⊆ V, StrongFreeOn χ A (a + b - 5) a (b - 1) ∧
      StrongFreeOn χ (V \ A) (a + b - 5) (a - 1) b

/-- The Pascal step for strong gons (same counting as `d1On_of_pascalSplit`). -/
theorem d1OnStrong_of_pascalSplitStrong {a b : ℕ} (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hL : PascalSplitStrong a b) (h1 : D1OnStrong a (b - 1)) (h2 : D1OnStrong (a - 1) b)
    (hN : d1N a (b - 1) + d1N (a - 1) b = d1N a b) : D1OnStrong a b := by
  intro n χ V hV
  obtain ⟨A, hAV, hA, hB⟩ := hL n χ V hV
  have e1 : a + (b - 1) - 4 = a + b - 5 := by omega
  have e2 : a - 1 + b - 4 = a + b - 5 := by omega
  have c1 := h1 n χ A (by rw [e1]; exact hA)
  have c2 := h2 n χ (V \ A) (by rw [e2]; exact hB)
  have c3 := Finset.card_sdiff_of_subset hAV
  have c4 := Finset.card_le_card hAV
  omega

/-- `N(7,4,7) = 16 = N(6,4,6) + N(6,3,7) = 11 + 5`. -/
theorem d1N_4_7 : d1N 4 7 = 16 ∧ d1N 4 6 = 11 ∧ d1N 3 7 = 5 := by decide

namespace Computed

/-- **Strong `(6,4,6)` for 2-colourings**: no 4-cap, 6-cup or strong `(3,5)`-gon on 12 vertices.
CEGAR UNSAT (`analysis/strong_sibling.py rung 6 --m 12`: cups-caps CNF, strong gons excluded
lazily, 578 rounds; the generic `general` mode agrees, 586 rounds), with the known-answer
control SAT at 11.  Computed, not proved here; confidence ~97% (one solver, a Python gon
checker re-implemented in the tests). -/
theorem d1OnStrong_4_6 : D1OnStrong 4 6 := by
  sorry

/-- Cups-caps at `(3,7)` for strong gons: no red triple and no blue 6-path (a strong `(2,6)`-gon
is a blue 6-path) leave at most 5 vertices.  By hand: six vertices would form a blue 6-path,
every triple being blue.  Confidence 99%; proof deferred (list bookkeeping). -/
theorem d1OnStrong_3_7 : D1OnStrong 3 7 := by
  sorry

end Computed

namespace Refuted

/-- The strong sibling witness `data/strong-P747-n17.json`: 17 vertices, no red 4-path, no blue
7-path, no strong `(3,6)`-gon (it has weak ones, as Baek's theorem forces; `./es7 check`
reports the weak 7-gon).  `tests/test_human_p756.py` re-checks it by brute force over vertex
subsets, independently of the CEGAR's checker.  Confidence ~97%. -/
theorem strongWitness17 : ∃ χ : Colouring 17, StrongFreeOn χ Finset.univ 7 4 7 := by
  sorry

/-- **The strong `(7,4,7)` fails for 2-colourings at Baek's threshold.** -/
theorem not_d1OnStrong_4_7 : ¬ D1OnStrong 4 7 := by
  intro h
  obtain ⟨χ, hχ⟩ := strongWitness17
  have := h 17 χ Finset.univ (by simpa using hχ)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  have := d1N_4_7.1
  omega

/-- **The strong Pascal split fails at `(4,7)`**: with the strong `(6,4,6)` and `(6,3,7)` bounds,
it would bound strong-free sets by `11 + 5 = 16 < 17`. -/
theorem not_pascalSplitStrong_4_7 : ¬ PascalSplitStrong 4 7 := fun hL =>
  not_d1OnStrong_4_7 (d1OnStrong_of_pascalSplitStrong (by norm_num) (by norm_num) hL
    Computed.d1OnStrong_4_6 Computed.d1OnStrong_3_7 (by decide))

end Refuted

/-! ### Round 2: definable split rules (`analysis/split_rules.py`)

A *rule* chooses `B` from the colouring.  The table in `docs/HUMAN-P756.md` §6 lists
twenty-four rules and their first failures (`data/split-rules-2026-10-06.jsonl`, failing colourings stored).
Here: the four cups-caps junction splits, defined in Lean, refuted together by one witness; and
the Pascal-strip rule as an open node with its refutation at `b = 7`. -/

/-- `x` ends a `c`-path on `len` vertices. -/
def PathEndsAt {n : ℕ} (χ : Colouring n) (c : Bool) (len : ℕ) (x : Fin n) : Prop :=
  ∃ l, l.length = len ∧ IsPath χ c l ∧ l.getLast? = some x

/-- `x` starts a `c`-path on `len` vertices. -/
def PathStartsAt {n : ℕ} (χ : Colouring n) (c : Bool) (len : ℕ) (x : Fin n) : Prop :=
  ∃ l, l.length = len ∧ IsPath χ c l ∧ l.head? = some x

/-- `B` is a valid L1 split of all vertices: `univ \ B` free for `(k-1, a, b-1)`, `B` free for
`(k-1, a-1, b)`. -/
def SplitValid {n : ℕ} (χ : Colouring n) (a b : ℕ) (B : Finset (Fin n)) : Prop :=
  FreeOn χ (Finset.univ \ B) (a + b - 5) a (b - 1) ∧ FreeOn χ B (a + b - 5) (a - 1) b

open Classical in
/-- The four cups-caps junction splits: `B` = right (left) ends of blue `(b-1)`-paths, or
`A` = right (left) ends of red `(a-1)`-paths.  Each satisfies every path condition of L1 by the
junction argument; only the gon conditions can fail. -/
noncomputable def junctionSplits {n : ℕ} (χ : Colouring n) (a b : ℕ) : List (Finset (Fin n)) :=
  [Finset.univ.filter (PathEndsAt χ true (b - 1)), Finset.univ.filter (PathStartsAt χ true (b - 1)),
    Finset.univ.filter (fun x => ¬ PathEndsAt χ false (a - 1) x),
    Finset.univ.filter (fun x => ¬ PathStartsAt χ false (a - 1) x)]

namespace Refuted

/-- The first colouring on which none of the four junction splits is valid
(`analysis/split_rules.py rules 4 5 --m 7 --all`, rule `any4canonical`, colouring #71 of the
enumeration; stored in `data/split-rules-2026-10-06.jsonl`).  It does split otherwise
(L1(4,5) is exhaustively verified at `m = 7`).  Confidence ~97% (by the witness). -/
theorem junctionSplits_fail_4_5 : ∃ χ : Colouring 7, FreeOn χ Finset.univ 5 4 5 ∧
    ∀ B ∈ junctionSplits χ 4 5, ¬ SplitValid χ 4 5 B := by
  sorry

end Refuted

/-! **The Pascal-strip rule.**  Baek's `α`-statistic maps an `a`-cap-free set injectively into
`T_{a,b}`, i.e. into the `(a-2)`-subsets `{α_i + i - 1}` of `[a+b-4]`, and
`|T_{a,b}| = |T_{a-1,b}| + |T_{a,b-1}|` is Pascal: subsets containing `k`, or not.  The rule
takes `B` = the points whose subset contains `k` (for `a = 4` the hook `{α = k} ∪ {β = k-1}`, a
cup set by Baek's Cor. 4.3) for some `k`, slope labelling (cap-start or cap-end) and side (`S` or
its mirror). -/

/-- The mirror colouring (reverse the vertex order, keep colours). -/
def mirrorC {n : ℕ} (χ : Colouring n) : Colouring n := fun i j k => χ k.rev j.rev i.rev

open Classical in
/-- Cap-start slope label: (longest red path starting with `x, y`) `- 1` ([Baek] Thm 3.2). -/
noncomputable def capStartLabel {n : ℕ} (χ : Colouring n) (x y : Fin n) : ℕ :=
  Nat.findGreatest (fun L => ∃ l, l.length = L ∧ IsPath χ false l ∧ l.take 2 = [x, y]) n - 1

open Classical in
/-- Cap-end slope label: `a - 1 - ((longest red path ending with x, y) - 1)`. -/
noncomputable def capEndLabel {n : ℕ} (a : ℕ) (χ : Colouring n) (x y : Fin n) : ℕ :=
  a - Nat.findGreatest
    (fun L => ∃ l, l.length = L ∧ IsPath χ false l ∧ l.drop (l.length - 2) = [x, y]) n

open Classical in
/-- `α_i(p)`: the longest blue path ending at `p` whose last edge has label `≤ i` (1 if none). -/
noncomputable def alphaStat {n : ℕ} (lab : Fin n → Fin n → ℕ) (χ : Colouring n) (i : ℕ)
    (p : Fin n) : ℕ :=
  max 1 (Nat.findGreatest (fun L => ∃ l x, l.length = L ∧ IsPath χ true l ∧
    l.drop (l.length - 2) = [x, p] ∧ lab x p ≤ i) n)

open Classical in
/-- The Pascal strip `H_k`: points whose subset `{α_i + i - 1}` contains `k`. -/
noncomputable def stripOf {n : ℕ} (a : ℕ) (lab : Fin n → Fin n → ℕ) (χ : Colouring n) (k : ℕ) :
    Finset (Fin n) :=
  Finset.univ.filter fun p => ∃ i ∈ Finset.Icc 1 (a - 2), alphaStat lab χ i p + i - 1 = k

open Classical in
/-- All strip candidates: `k ∈ [1, a+b-4]`, both labellings, `S` and its mirror (pulled back). -/
noncomputable def stripCandidates {n : ℕ} (a b : ℕ) (χ : Colouring n) : Finset (Finset (Fin n)) :=
  (Finset.Icc 1 (a + b - 4)).biUnion fun k =>
    {stripOf a (capStartLabel χ) χ k, stripOf a (capEndLabel a χ) χ k,
      (stripOf a (capStartLabel (mirrorC χ)) (mirrorC χ) k).image Fin.rev,
      (stripOf a (capEndLabel a (mirrorC χ)) (mirrorC χ) k).image Fin.rev}

namespace Open

/-- **Strip rule at `(4,5)`**: valid on every colouring with no 4-cap, 5-cup or weak 5-gon.
Checked on all of them (`m = 5, 6, 7`: 65, 484, 2052 colourings; none exist at 8 by Baek).
Computed, confidence ~95%. -/
def strip_4_5 : Prop := ∀ n (χ : Colouring n), FreeOn χ Finset.univ 5 4 5 →
  ∃ B ∈ stripCandidates 4 5 χ, SplitValid χ 4 5 B

/-- **Strip rule at `(4,6)`**: sampled, 1189 colourings at `m = 8..11` (incl. 89 Baek–Balko
subsets), all valid.  Confidence ~70% (the rule fails one rung up). -/
def strip_4_6 : Prop := ∀ n (χ : Colouring n), FreeOn χ Finset.univ 6 4 6 →
  ∃ B ∈ stripCandidates 4 6 χ, SplitValid χ 4 6 B

end Open

namespace Refuted

/-- **The strip rule fails at `(4,7)`** on a 16-vertex colouring that nevertheless splits
(`split_rules.py rules 4 7 --m 16 --samples 200 --seed 14`, rule `strip4`, 6 failures; first
stored in `data/split-rules-2026-10-06.jsonl`).  Confidence ~95% (by the witness). -/
theorem strip_fails_4_7 : ∃ χ : Colouring 16, FreeOn χ Finset.univ 7 4 7 ∧
    (∃ B, SplitValid χ 4 7 B) ∧ ∀ B ∈ stripCandidates 4 7 χ, ¬ SplitValid χ 4 7 B := by
  sorry

/-- **The strip rule fails at `(5,5)`** (8 of 100 sampled colourings at `m = 14`, seed 1,
rule `strip4`; all of them split). -/
theorem strip_fails_5_5 : ∃ χ : Colouring 14, FreeOn χ Finset.univ 6 5 5 ∧
    (∃ B, SplitValid χ 5 5 B) ∧ ∀ B ∈ stripCandidates 5 5 χ, ¬ SplitValid χ 5 5 B := by
  sorry

end Refuted

/-! ### Round 3 (2026-10-06): the refinement lattice, a targeted 2QBF, the L1 obstruction

`docs/HUMAN-P756.md` §10-§13.  Three findings.

* **Refining a leaf weakens the statement.**  L1 at a Baek leaf is verified exhaustively
  (`Open.pascalSplit_4` at `b = 5, 6`), so splitting a leaf once more gives a statement implied by
  the coarser one: `pascalSplit3B_of_pascalSplit` (L1 ⇒ the B-side refinement) and
  `pascalSplit4_of_pascalSplit3` (L2 ⇒ the four-part split `7 + 7 + 7 + 4`).  So L2 is not the
  weakest Pascal-type statement with hand-provable leaves; refining down to the cups-caps
  leaves (cup and cap sets of `≤ 2` points carry no condition) ends at a statement about as
  strong as `P(7,5,6)` itself.  A counterexample to L2 alone would not close the family.
* **The B-side refinement is false** (`Refuted.not_pascalSplit3B`), found by the same targeted
  2QBF (`analysis/l2_cegar.py`) that finds no L2 counterexample near any L1 failure.
* **The L1 obstruction is global.**  Every one of the four structure types that occur is needed
  (`Refuted.l1Witness25_everyTypeNeeded`), the minimal unsatisfiable cores use 253-380
  structures on all vertices, and the vertex-minimal unsplittable sub-colourings of the 49
  failures have 21-24 vertices and are pairwise non-isomorphic (`Refuted.l1Witness21`). -/

/-- **The B-side refinement** of the Pascal split: `(6,5,5) + (5,4,5) + (5,3,6)`, i.e.
`14 + 7 + 4`.  Its `(6,5,5)` leaf is the SAT result `Abstract.absP_6_5_5`, not Baek. -/
def PascalSplit3B : Prop :=
  ∀ n (χ : Colouring n) (V : Finset (Fin n)), FreeOn χ V 7 5 6 →
    ∃ A₁ ⊆ V, ∃ A₂ ⊆ V \ A₁,
      FreeOn χ A₁ 6 5 5 ∧ FreeOn χ A₂ 5 4 5 ∧ FreeOn χ ((V \ A₁) \ A₂) 5 3 6

/-- **The four-part refinement** `(5,5,4) + (5,4,5) + (5,4,5) + (5,3,6)`, `7 + 7 + 7 + 4`: L2
with its `(6,4,6)` leaf split once more.  Leaves: Baek, Baek, Baek and cups-caps. -/
def PascalSplit4 : Prop :=
  ∀ n (χ : Colouring n) (V : Finset (Fin n)), FreeOn χ V 7 5 6 →
    ∃ A₁ ⊆ V, ∃ A₂ ⊆ V \ A₁, ∃ A₃ ⊆ (V \ A₁) \ A₂,
      FreeOn χ A₁ 5 5 4 ∧ FreeOn χ A₂ 5 4 5 ∧ FreeOn χ A₃ 5 4 5 ∧
        FreeOn χ (((V \ A₁) \ A₂) \ A₃) 5 3 6

/-- L1(5,6) and L1(4,6) give the B-side refinement: split the `(6,4,6)` part once more. -/
theorem pascalSplit3B_of_pascalSplit (hL : PascalSplit 5 6) (h46 : PascalSplit 4 6) :
    PascalSplit3B := by
  intro n χ V hV
  obtain ⟨A, hAV, hA, hB⟩ := hL n χ V hV
  obtain ⟨A₂, hA₂, h2, h3⟩ := h46 n χ (V \ A) hB
  exact ⟨A, hAV, A₂, hA₂, hA, h2, h3⟩

/-- **L2 implies the four-part split** (with L1(4,6), verified exhaustively): refining a Baek leaf
weakens the statement. -/
theorem pascalSplit4_of_pascalSplit3 (hL : PascalSplit3) (h46 : PascalSplit 4 6) :
    PascalSplit4 := by
  intro n χ V hV
  obtain ⟨A₁, hA₁, A₂, hA₂, h1, h2, h3⟩ := hL n χ V hV
  obtain ⟨A₃, hA₃, h4, h5⟩ := h46 n χ ((V \ A₁) \ A₂) h3
  exact ⟨A₁, hA₁, A₂, hA₂, A₃, hA₃, h1, h2, h4, h5⟩

/-- A valid L2 partition of all vertices: `A₁` free for `(5,5,4)`, `A₂` (disjoint) for `(5,4,5)`,
the rest for `(6,4,6)`. -/
def SplitValid3 {n : ℕ} (χ : Colouring n) (A₁ A₂ : Finset (Fin n)) : Prop :=
  Disjoint A₁ A₂ ∧ FreeOn χ A₁ 5 5 4 ∧ FreeOn χ A₂ 5 4 5 ∧
    FreeOn χ ((Finset.univ \ A₁) \ A₂) 6 4 6

open Classical in
/-- The cups-caps **level partition** for L2: `A₁` = no blue 4-path ends here, `A₂` = a blue
4-path but no 5-path ends here, rest = a blue 5-path ends here; and the same with "starts".  The
path conditions of every class hold by the junction argument; only gons can fail. -/
noncomputable def levelSplits {n : ℕ} (χ : Colouring n) :
    List (Finset (Fin n) × Finset (Fin n)) :=
  [(Finset.univ.filter fun v => ¬ PathEndsAt χ true 4 v,
      Finset.univ.filter fun v => PathEndsAt χ true 4 v ∧ ¬ PathEndsAt χ true 5 v),
    (Finset.univ.filter fun v => ¬ PathStartsAt χ true 4 v,
      Finset.univ.filter fun v => PathStartsAt χ true 4 v ∧ ¬ PathStartsAt χ true 5 v)]

/-! **Strips on a vertex set.**  The `α`-statistic of the induced colouring on `V` (paths inside
`V`), for the strip-of-strip rule: `B` a strip of the `(5,6)` statistic, then `A₂` a strip of
the `(5,5)` statistic of the rest. -/

open Classical in
/-- Cap-start label inside `V`. -/
noncomputable def capStartLabelOn {n : ℕ} (χ : Colouring n) (V : Finset (Fin n)) (x y : Fin n) :
    ℕ :=
  Nat.findGreatest (fun L => ∃ l, l.length = L ∧ IsPath χ false l ∧ l.take 2 = [x, y] ∧
    Within V l) n - 1

open Classical in
/-- Cap-end label inside `V`. -/
noncomputable def capEndLabelOn {n : ℕ} (a : ℕ) (χ : Colouring n) (V : Finset (Fin n))
    (x y : Fin n) : ℕ :=
  a - Nat.findGreatest (fun L => ∃ l, l.length = L ∧ IsPath χ false l ∧
    l.drop (l.length - 2) = [x, y] ∧ Within V l) n

open Classical in
/-- `α_i(p)` inside `V`. -/
noncomputable def alphaStatOn {n : ℕ} (lab : Fin n → Fin n → ℕ) (χ : Colouring n)
    (V : Finset (Fin n)) (i : ℕ) (p : Fin n) : ℕ :=
  max 1 (Nat.findGreatest (fun L => ∃ l x, l.length = L ∧ IsPath χ true l ∧
    l.drop (l.length - 2) = [x, p] ∧ lab x p ≤ i ∧ Within V l) n)

open Classical in
/-- The strip `H_k` of the statistic inside `V`. -/
noncomputable def stripOfOn {n : ℕ} (a : ℕ) (lab : Fin n → Fin n → ℕ) (χ : Colouring n)
    (V : Finset (Fin n)) (k : ℕ) : Finset (Fin n) :=
  V.filter fun p => ∃ i ∈ Finset.Icc 1 (a - 2), alphaStatOn lab χ V i p + i - 1 = k

open Classical in
/-- All strips inside `V`: `k ∈ [1, a+b-4]`, both labellings, `V` and its mirror. -/
noncomputable def stripCandidatesOn {n : ℕ} (a b : ℕ) (χ : Colouring n) (V : Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  (Finset.Icc 1 (a + b - 4)).biUnion fun k =>
    {stripOfOn a (capStartLabelOn χ V) χ V k, stripOfOn a (capEndLabelOn a χ V) χ V k,
      (stripOfOn a (capStartLabelOn (mirrorC χ) (V.image Fin.rev)) (mirrorC χ)
        (V.image Fin.rev) k).image Fin.rev,
      (stripOfOn a (capEndLabelOn a (mirrorC χ) (V.image Fin.rev)) (mirrorC χ)
        (V.image Fin.rev) k).image Fin.rev}

namespace Refuted

/-- No `14 + 7 + 4` partition of `l2bW25` (explicit structures, two solvers).  By the witness. -/
theorem l2bW25_noPartition : ∀ A₁ A₂ : Finset (Fin 25), A₂ ⊆ Finset.univ \ A₁ →
    ¬ (FreeOn l2bW25 A₁ 6 5 5 ∧ FreeOn l2bW25 A₂ 5 4 5 ∧
      FreeOn l2bW25 ((Finset.univ \ A₁) \ A₂) 5 3 6) := by
  sorry

/-- The counterexample to the B-side refinement, `data/l2b-56-nopartition-1.json`: `(7,5,6)`-free
on 25 vertices with no `(6,5,5)` + `(5,4,5)` + `(5,3,6)` partition (explicit structures, two
solvers, `l1_nosplit_check.py --parts "5,5;4,5;3,6"`), though it has an L2 partition (test).
Found by `analysis/l2_cegar.py` seeded near the L1 failures at 35% agreement.  Confidence ~97%
(by the witness). -/
theorem l2bWitness25 : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    ∀ A₁ A₂ : Finset (Fin 25), A₂ ⊆ Finset.univ \ A₁ →
      ¬ (FreeOn χ A₁ 6 5 5 ∧ FreeOn χ A₂ 5 4 5 ∧ FreeOn χ ((Finset.univ \ A₁) \ A₂) 5 3 6) :=
  ⟨l2bW25, freeOn_univ_of_check (by norm_num) (by norm_num) (by native_decide) (by native_decide)
    (by native_decide), l2bW25_noPartition⟩

/-- **The B-side refinement of the Pascal split is false.** -/
theorem not_pascalSplit3B : ¬ PascalSplit3B := by
  intro h
  obtain ⟨χ, hf, hn⟩ := l2bWitness25
  obtain ⟨A₁, -, A₂, hA₂, h1, h2, h3⟩ := h 25 χ Finset.univ hf
  exact hn A₁ A₂ hA₂ ⟨h1, h2, h3⟩

/-- No split of `l1W21` (CEGAR and explicit structures).  By the witness. -/
theorem l1W21_noSplit : ∀ A ⊆ (Finset.univ : Finset (Fin 21)),
    ¬ (FreeOn l1W21 A 6 5 5 ∧ FreeOn l1W21 (Finset.univ \ A) 6 4 6) := by
  sorry

/-- Every one-vertex deletion of `l1W21` splits (21 splits stored and re-verified by brute force
in `tests/test_human_p756.py`).  By the witness. -/
theorem l1W21_deletionsSplit : ∀ v : Fin 21, ∃ A ⊆ Finset.univ.erase v,
    FreeOn l1W21 A 6 5 5 ∧ FreeOn l1W21 ((Finset.univ.erase v) \ A) 6 4 6 := by
  sorry

/-- A vertex-minimal L1(5,6) counterexample on **21** vertices, `data/l1-56-nosplit-m21.json`
(an induced sub-colouring of failure #22 of `data/l1-56-nosplit-all.jsonl`): no split, and
every one-vertex deletion splits (tests re-verify all 21 splits by brute force).  The 49 such
minimal sets have 21-24 vertices and are pairwise non-isomorphic, even up to mirror
(`analysis/l1_obstruction.py --minimal`, `data/l1-minimal-2026-10-06.jsonl`).  Confidence ~97%. -/
theorem l1Witness21 : ∃ χ : Colouring 21, FreeOn χ Finset.univ 7 5 6 ∧
    (∀ A ⊆ Finset.univ, ¬ (FreeOn χ A 6 5 5 ∧ FreeOn χ (Finset.univ \ A) 6 4 6)) ∧
    ∀ v : Fin 21, ∃ A ⊆ Finset.univ.erase v,
      FreeOn χ A 6 5 5 ∧ FreeOn χ ((Finset.univ.erase v) \ A) 6 4 6 :=
  ⟨l1W21, freeOn_univ_of_check (by norm_num) (by norm_num) (by native_decide) (by native_decide)
    (by native_decide), l1W21_noSplit, l1W21_deletionsSplit⟩

/-- No `c`-path on `len` vertices inside `V`. -/
def NoPathOn {n : ℕ} (χ : Colouring n) (V : Finset (Fin n)) (c : Bool) (len : ℕ) : Prop :=
  ¬ ∃ l, l.length = len ∧ IsPath χ c l ∧ Within V l

/-- No weak gon of the exact type `(α, β)` (red `α`-path, blue `β`-path, same two ends) inside
`V`. -/
def NoGonTypeOn {n : ℕ} (χ : Colouring n) (V : Finset (Fin n)) (α β : ℕ) : Prop :=
  ¬ ∃ l₁ l₂ : List (Fin n), IsPath χ false l₁ ∧ IsPath χ true l₂ ∧ l₁.length = α ∧
    l₂.length = β ∧ l₁.head? = l₂.head? ∧ l₁.getLast? = l₂.getLast? ∧ Within V l₁ ∧ Within V l₂

/-- The four relaxed splits of `l1W25` (each drops one structure type; stored by
`analysis/l1_obstruction.py --drop` and re-verified by brute force in the tests).  By the
witness. -/
theorem l1W25_relaxedSplits :
    (∃ A : Finset (Fin 25), NoPathOn l1W25 A false 5 ∧ NoPathOn l1W25 A true 5 ∧
      FreeOn l1W25 (Finset.univ \ A) 6 4 6) ∧
    (∃ A : Finset (Fin 25), NoPathOn l1W25 A false 5 ∧ NoGonTypeOn l1W25 A 4 4 ∧
      FreeOn l1W25 (Finset.univ \ A) 6 4 6) ∧
    (∃ A : Finset (Fin 25), FreeOn l1W25 A 6 5 5 ∧
      NoPathOn l1W25 (Finset.univ \ A) true 6 ∧ NoGonTypeOn l1W25 (Finset.univ \ A) 3 5) ∧
    (∃ A : Finset (Fin 25), FreeOn l1W25 A 6 5 5 ∧
      NoPathOn l1W25 (Finset.univ \ A) false 4 ∧ NoPathOn l1W25 (Finset.univ \ A) true 6) := by
  sorry

/-- **Every structure type is essential** to the obstruction on the first L1 counterexample
(`data/l1-56-nosplit-1.json`).  It has no split, but it splits as soon as any one of the four
conditions that can bite is dropped: on `A`, no blue 5-path or no `(4,4)`-gon; on `V \ A`, no
red 4-path or no `(3,5)`-gon.  (Red 5-paths and blue 6-paths occur nowhere.)  The same holds on
all 49 (`analysis/l1_obstruction.py --drop`, `data/l1-obstruction-2026-10-06.jsonl`), and the
four relaxed splits of this one are re-verified by brute force in the tests.  Confidence ~97%. -/
theorem l1Witness25_everyTypeNeeded : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    (∀ A ⊆ Finset.univ, ¬ (FreeOn χ A 6 5 5 ∧ FreeOn χ (Finset.univ \ A) 6 4 6)) ∧
    (∃ A : Finset (Fin 25), NoPathOn χ A false 5 ∧ NoPathOn χ A true 5 ∧
      FreeOn χ (Finset.univ \ A) 6 4 6) ∧
    (∃ A : Finset (Fin 25), NoPathOn χ A false 5 ∧ NoGonTypeOn χ A 4 4 ∧
      FreeOn χ (Finset.univ \ A) 6 4 6) ∧
    (∃ A : Finset (Fin 25), FreeOn χ A 6 5 5 ∧
      NoPathOn χ (Finset.univ \ A) true 6 ∧ NoGonTypeOn χ (Finset.univ \ A) 3 5) ∧
    (∃ A : Finset (Fin 25), FreeOn χ A 6 5 5 ∧
      NoPathOn χ (Finset.univ \ A) false 4 ∧ NoPathOn χ (Finset.univ \ A) true 6) :=
  ⟨l1W25, l1W25_free, l1W25_noSplit, l1W25_relaxedSplits⟩

/-- On `l1W25` an L2 partition exists and neither level split is valid
(`analysis/l2_rules.py`).  By the witness. -/
theorem l1W25_levels : (∃ A₁ A₂, SplitValid3 l1W25 A₁ A₂) ∧
    ∀ p ∈ levelSplits l1W25, ¬ SplitValid3 l1W25 p.1 p.2 := by
  sorry

/-- **The level rule fails for L2** on the first L1 counterexample (both the "ends" and the
"starts" version; on 98 of 100 sampled `(7,5,6)`-free colourings at `m = 25` too,
`analysis/l2_rules.py`).  Confidence ~95% (by the witness). -/
theorem levelSplits_fail : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    (∃ A₁ A₂, SplitValid3 χ A₁ A₂) ∧ ∀ p ∈ levelSplits χ, ¬ SplitValid3 χ p.1 p.2 :=
  ⟨l1W25, l1W25_free, l1W25_levels⟩

/-- On `data/l2-strip2-fail-1.json` an L2 partition exists and no strip-of-strip candidate is
valid (`analysis/l2_rules.py`).  By the witness. -/
theorem strip2W25_fails : (∃ A₁ A₂, SplitValid3 strip2W25 A₁ A₂) ∧
    ∀ B ∈ stripCandidates 5 6 strip2W25, ∀ A₂ ∈ stripCandidatesOn 5 5 strip2W25 (Finset.univ \ B),
      ¬ SplitValid3 strip2W25 ((Finset.univ \ B) \ A₂) A₂ := by
  sorry

/-- **The strip-of-strip rule fails for L2** on `data/l2-strip2-fail-1.json` (which has an L2
partition, and is also an L1 counterexample): no strip `B` of the `(5,6)` statistic and strip
`A₂` of the `(5,5)` statistic of the rest give a valid partition.  Rates
(`analysis/l2_rules.py`): valid on 91 of 100 sampled colourings at `m = 25` and on 22 of the 30
L1 failures at `m = 25`; one vertex moved afterwards repairs 5 of the other 8.  Confidence ~95%. -/
theorem strip2_fails : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    (∃ A₁ A₂, SplitValid3 χ A₁ A₂) ∧
    ∀ B ∈ stripCandidates 5 6 χ, ∀ A₂ ∈ stripCandidatesOn 5 5 χ (Finset.univ \ B),
      ¬ SplitValid3 χ ((Finset.univ \ B) \ A₂) A₂ :=
  ⟨strip2W25, freeOn_univ_of_check (by norm_num) (by norm_num) (by native_decide) (by native_decide)
    (by native_decide), strip2W25_fails⟩

open Classical in
/-- The image of the `α`-statistic: the `(a-2)`-subsets `{α_i + i - 1}` of `[a+b-4]` hit by the
points.  Injective on `a`-cap-free sets ([Baek] §3), so `|image| = n`. -/
noncomputable def alphaImage {n : ℕ} (a : ℕ) (lab : Fin n → Fin n → ℕ) (χ : Colouring n) :
    Finset (Finset ℕ) :=
  Finset.univ.image fun p => (Finset.Icc 1 (a - 2)).image fun i => alphaStat lab χ i p + i - 1

/-- **The `α`-holes have no fixed shape**, already at Baek's smallest rung.  On the first
diagonal the number of missed slots is `C(a+b-4, a-2) - N = C(a+b-6, a-3) = |T_{a-1,b-1}|`
(`d1N_add_holes`, `docs/HUMAN-P756.md` §12), which suggests an injection of the gon type's cups-caps
poset into the holes.  But two extremal `(5,4,5)`-free colourings on 7 vertices miss different
slots: `{13, 14, 15}` and `{14, 15, 24}` (`data/alpha-holes-4-5-examples.jsonl`, lines 1-2).
Over all 2052 such colourings the plain view shows 26 hole patterns, only one of them an
up-set and none a down-set of the Gale order; at `(5,6)`, 60 colourings show 235 patterns over
the four views (`analysis/alpha_holes.py`).  Confidence ~95% (by the witnesses). -/
theorem alphaHoles_wander : ∃ χ₁ χ₂ : Colouring 7, FreeOn χ₁ Finset.univ 5 4 5 ∧
    FreeOn χ₂ Finset.univ 5 4 5 ∧
    alphaImage 4 (capStartLabel χ₁) χ₁ ≠ alphaImage 4 (capStartLabel χ₂) χ₂ := by
  sorry

/-- **Two slope labellings give no joint hole bound**: on `data/alpha-two-labellings-4-5.json`
(`(5,4,5)`-free, 7 vertices) the `α`-images under the cap-start and the cap-end labellings
together cover all 10 slots of `T_{4,5}`.  At `(5,6)` the union reaches 30 of 35 slots on 60
sampled colourings, and the two images agree pointwise on all vertices only 28 times in 60.
Confidence ~95% (by the witness). -/
theorem alphaTwoLabellings_cover : ∃ χ : Colouring 7, FreeOn χ Finset.univ 5 4 5 ∧
    (alphaImage 4 (capStartLabel χ) χ ∪ alphaImage 4 (capEndLabel 4 χ) χ).card = Nat.choose 5 2 := by
  sorry

end Refuted

namespace Open

/-- **The four-part split** (`7 + 7 + 7 + 4`), weaker than L2 given L1(4,6)
(`pascalSplit4_of_pascalSplit3`).  Not tested separately: it holds wherever L2 does. -/
def pascalSplit4_5_6 : Prop := PascalSplit4

end Open

/-! ### Round 4 (campaign round 3, 2026-10-06): the two-step split on Baek's column

`docs/HUMAN-P756.md` §14-§15.  The decisive test of round 3's recommendation: look for a
definable split rule where the theorem is known, Baek's column `a = 4`, at the two-step level
`(4,b) → (4,b-2) + (3,b-1) + (3,b)`, i.e. `N(b,4,b) = [C(b-3,2) + 1] + (b-3) + (b-2)`
(`d1N_twoStep`).  The statement `PascalSplitTwo4 b` is implied by L1 on two rungs
(`pascalSplitTwo4_of_pascalSplit`) and gives Baek's bound by counting
(`d1On_of_pascalSplitTwo4`).  Findings (`analysis/baek_column.py`,
`data/baek-column-2026-10-06.jsonl`):

* the statement itself held on every sample (`b = 6, 7, 8, 9`), as the lattice predicts;
* four definable rule families (`TwoStepRuleFamilies`: Baek's deletion set Δ iterated, the
  cup-end levels, two strips of one α-statistic, a strip of the rest's statistic) and their
  union fail from `b = 7` on (`Refuted.not_twoStepRuleFamilies_7`), at rates rising with `b`
  (`1/6100`, `6/1000`, `2/150` at `b = 7, 8, 9`), every failure repaired by moving one vertex;
* at `b = 6` the union passed all 5000 samples, but no single member did better than 57% at
  `m = 11`: the families pass by search, not by a canonical choice;
* Baek's own proof, read as an algorithm, peels Δ and leaves a set with no `(b-1)`-cup (his
  (∗∗), `Literature.baekDeltaCupFree`; 100% of samples), but not a gon-free one (gon-free on
  only 33-79% of samples, `Refuted.baekT7_deltaKeepsGon`): his induction carries interweaved
  laced cups
  (Thm 5.10, no gon hypothesis), and gon-freeness enters once, at the top (Lemma 5.2).  It is
  not a Pascal split. -/

/-- **The two-step Pascal split `T(b)` on Baek's column**: a set free for `(b, 4, b)` is a
disjoint union of a `(b-2, 4, b-2)`-free part (Baek two rungs down), a `(b-2, 3, b-1)`-free
part (a cup set of at most `b-3` points) and a `(b-1, 3, b)`-free part (a cup set of at most
`b-2` points). -/
def PascalSplitTwo4 (b : ℕ) : Prop :=
  ∀ n (χ : Colouring n) (V : Finset (Fin n)), FreeOn χ V b 4 b →
    ∃ A₁ ⊆ V, ∃ A₂ ⊆ V \ A₁, FreeOn χ A₁ (b - 2) 4 (b - 2) ∧ FreeOn χ A₂ (b - 2) 3 (b - 1) ∧
      FreeOn χ ((V \ A₁) \ A₂) (b - 1) 3 b

/-- `N(b,4,b) = N(b-2,4,b-2) + N(b-2,3,b-1) + N(b-1,3,b)`, i.e.
`C(b-1,2) + 1 = [C(b-3,2) + 1] + (b-3) + (b-2)` (by hand), for `b = 6..9`. -/
theorem d1N_twoStep : ∀ b ∈ Finset.Icc 6 9,
    d1N 4 b = d1N 4 (b - 2) + d1N 3 (b - 1) + d1N 3 b := by decide

/-- The two-step split is a Pascal statement: with the three leaf bounds it gives Baek's. -/
theorem d1On_of_pascalSplitTwo4 {b : ℕ} (hb : 6 ≤ b) (hT : PascalSplitTwo4 b)
    (h1 : D1On 4 (b - 2)) (h2 : D1On 3 (b - 1)) (h3 : D1On 3 b)
    (hN : d1N 4 (b - 2) + d1N 3 (b - 1) + d1N 3 b = d1N 4 b) : D1On 4 b := by
  intro n χ V hV
  rw [show 4 + b - 4 = b by omega] at hV
  obtain ⟨A₁, hA₁, A₂, hA₂, f1, f2, f3⟩ := hT n χ V hV
  have c1 := h1 n χ A₁ (by rw [show 4 + (b - 2) - 4 = b - 2 by omega]; exact f1)
  have c2 := h2 n χ A₂ (by rw [show 3 + (b - 1) - 4 = b - 2 by omega]; exact f2)
  have c3 := h3 n χ ((V \ A₁) \ A₂) (by rw [show 3 + b - 4 = b - 1 by omega]; exact f3)
  have e1 := Finset.card_sdiff_of_subset hA₁
  have e2 := Finset.card_sdiff_of_subset hA₂
  have e3 := Finset.card_le_card hA₁
  have e4 := Finset.card_le_card hA₂
  omega

/-- **L1 on two rungs gives the two-step split** (refining a leaf weakens the statement, §10). -/
theorem pascalSplitTwo4_of_pascalSplit {b : ℕ} (hb : 6 ≤ b) (hL : PascalSplit 4 b)
    (hL' : PascalSplit 4 (b - 1)) : PascalSplitTwo4 b := by
  intro n χ V hV
  obtain ⟨A, hAV, hA, hB⟩ := hL n χ V (by rw [show 4 + b - 4 = b by omega]; exact hV)
  obtain ⟨A₁, hA₁A, h1, h2⟩ :=
    hL' n χ A (by rw [show 4 + (b - 1) - 4 = 4 + b - 5 by omega]; exact hA)
  have hset : (V \ A₁) \ (A \ A₁) = V \ A := by
    ext x
    simp only [Finset.mem_sdiff]
    constructor
    · rintro ⟨⟨hv, h1⟩, h2⟩
      exact ⟨hv, fun ha => h2 ⟨ha, h1⟩⟩
    · rintro ⟨hv, ha⟩
      exact ⟨⟨hv, fun h => ha (hA₁A h)⟩, fun h => ha h.1⟩
  refine ⟨A₁, hA₁A.trans hAV, A \ A₁, fun x hx => ?_, ?_, ?_, ?_⟩
  · simp only [Finset.mem_sdiff] at hx ⊢
    exact ⟨hAV hx.1, hx.2⟩
  · rw [show 4 + (b - 1) - 5 = b - 2 by omega, show b - 1 - 1 = b - 2 by omega] at h1
    exact h1
  · rw [show 4 + (b - 1) - 5 = b - 2 by omega] at h2
    exact h2
  · rw [show 4 + b - 5 = b - 1 by omega] at hB
    rw [hset]
    exact hB

/-- A valid two-step partition of all vertices, given by its `(b-2, 3, b-1)` part `A₂` and its
`(b-1, 3, b)` part `B`; the rest is the Baek part. -/
def TwoStepValid {n : ℕ} (χ : Colouring n) (b : ℕ) (A₂ B : Finset (Fin n)) : Prop :=
  Disjoint A₂ B ∧ FreeOn χ ((Finset.univ \ B) \ A₂) (b - 2) 4 (b - 2) ∧
    FreeOn χ A₂ (b - 2) 3 (b - 1) ∧ FreeOn χ B (b - 1) 3 b

/-! **The rule families** (`analysis/baek_column.py`).  Each is a small definable family of
partitions, and a family passes on a colouring if some member is valid. -/

/-- A strip of the `(4, ·)` `α`-statistic inside `V`, in one of four views: cap-start or cap-end
labels (`endLab`), `S` or its mirror (`mir`). -/
noncomputable def stripView {n : ℕ} (mir endLab : Bool) (χ : Colouring n) (V : Finset (Fin n))
    (k : ℕ) : Finset (Fin n) :=
  if mir then
    (stripOfOn 4 (if endLab then capEndLabelOn 4 (mirrorC χ) (V.image Fin.rev)
        else capStartLabelOn (mirrorC χ) (V.image Fin.rev)) (mirrorC χ) (V.image Fin.rev) k).image
      Fin.rev
  else stripOfOn 4 (if endLab then capEndLabelOn 4 χ V else capStartLabelOn χ V) χ V k

open Classical in
/-- Baek's `β` inside `V`: the longest blue path inside `V` ending at `p`. -/
noncomputable def betaOn {n : ℕ} (χ : Colouring n) (V : Finset (Fin n)) (p : Fin n) : ℕ :=
  Nat.findGreatest (fun L => ∃ l, l.length = L ∧ IsPath χ true l ∧ l.getLast? = some p ∧
    Within V l) n

open Classical in
/-- **Baek's deletion set Δ** inside `V` ([Baek] proof of Thm 5.10): the leftmost point of each
`β`-row `1..rows`. -/
noncomputable def deltaOn {n : ℕ} (χ : Colouring n) (V : Finset (Fin n)) (rows : ℕ) :
    Finset (Fin n) :=
  (Finset.Icc 1 rows).biUnion fun i =>
    if h : (V.filter fun p => betaOn χ V p = i).Nonempty then
      {(V.filter fun p => betaOn χ V p = i).min' h} else ∅

/-- Δ in `S` or in its mirror (pulled back). -/
noncomputable def deltaSide {n : ℕ} (mir : Bool) (χ : Colouring n) (V : Finset (Fin n))
    (rows : ℕ) : Finset (Fin n) :=
  if mir then (deltaOn (mirrorC χ) (V.image Fin.rev) rows).image Fin.rev else deltaOn χ V rows

open Classical in
/-- Right (`left = false`) or left ends of blue `len`-paths inside `V`. -/
noncomputable def cupEndsOn {n : ℕ} (χ : Colouring n) (V : Finset (Fin n)) (len : ℕ)
    (left : Bool) : Finset (Fin n) :=
  V.filter fun x => ∃ l, l.length = len ∧ IsPath χ true l ∧ Within V l ∧
    (if left then l.head? = some x else l.getLast? = some x)

/-- **The four rule families for `T(b)`** (some member valid):
`fixed2` two strips `k₁ ≠ k₂` of one statistic of `S` (`B` = the first, `A₂` = the second
minus `B`); `strip2` a strip `B` of `S`, then a strip of the rest's own statistic; `delta2` Δ
of `S`, then Δ of the rest (either side at each step; Baek's own choice is one member);
`ends2` the right or left ends of `(b-1)`-cups, then of `(b-2)`-cups in the rest. -/
def TwoStepRuleFamilies (b : ℕ) : Prop :=
  ∀ n (χ : Colouring n), FreeOn χ Finset.univ b 4 b →
    (∃ mir endLab, ∃ k₁ ∈ Finset.Icc 1 b, ∃ k₂ ∈ Finset.Icc 1 b, k₁ ≠ k₂ ∧
      TwoStepValid χ b (stripView mir endLab χ Finset.univ k₂ \ stripView mir endLab χ Finset.univ k₁)
        (stripView mir endLab χ Finset.univ k₁)) ∨
    (∃ m₁ e₁ m₂ e₂, ∃ k₁ ∈ Finset.Icc 1 b, ∃ k₂ ∈ Finset.Icc 1 b,
      TwoStepValid χ b (stripView m₂ e₂ χ (Finset.univ \ stripView m₁ e₁ χ Finset.univ k₁) k₂)
        (stripView m₁ e₁ χ Finset.univ k₁)) ∨
    (∃ s₁ s₂, TwoStepValid χ b
      (deltaSide s₂ χ (Finset.univ \ deltaSide s₁ χ Finset.univ (b - 2)) (b - 3))
      (deltaSide s₁ χ Finset.univ (b - 2))) ∨
    (∃ e₁ e₂, TwoStepValid χ b
      (cupEndsOn χ (Finset.univ \ cupEndsOn χ Finset.univ (b - 1) e₁) (b - 2) e₂)
      (cupEndsOn χ Finset.univ (b - 1) e₁))

namespace Literature

/-- **[Baek] (∗∗)** (proof of Thm 5.10, read on gon-free sets): if `V` is `(b,4,b)`-free with
`N(b,4,b)` points, then for one of the two sides, `V` minus Baek's Δ has no blue `(b-1)`-path.
(Every `β`-row is nonempty by his Lemma 5.9; the side is his WLOG, available because Lemmas 5.7
and 5.2 rule out the other case on gon-free sets.)  Faithful-or-weaker: `∃` side.  Measured as
a check of our Δ (`baek_column.py --delta-audit`): 100% on samples at `b = 5, 6, 7`, and it
fails off-hypothesis (full occupancy, no gon condition: the top row survives). -/
def baekDeltaCupFree : Prop :=
  ∀ b, 4 ≤ b → ∀ n (χ : Colouring n), FreeOn χ Finset.univ b 4 b → n = d1N 4 b →
    ∃ s : Bool, ¬ ∃ l, l.length = b - 1 ∧ IsPath χ true l ∧
      Within (Finset.univ \ deltaSide s χ Finset.univ (b - 2)) l

end Literature

theorem baekT7_free : FreeOn baekT7 Finset.univ 7 4 7 :=
  freeOn_univ_of_check (by norm_num) (by norm_num) (by native_decide) (by native_decide)
    (by native_decide)

namespace Open

/-- **`T(b)` on Baek's column.**  Implied by L1(4,b) ∧ L1(4,b-1) (`pascalSplitTwo4_of_pascalSplit`).
Held on every sample: 5000 at `b = 6` (`m = 7..11`), 12100 (`m = 13..16`) + 89 Baek–Balko subsets at `b = 7`,
1000 at `b = 8`, 150 at `b = 9` (`analysis/baek_column.py`, the `exists` count).  At `b = 5` it
is trivial (a blue triple plus two arbitrary pairs).  Confidence ~90% for all `b`. -/
def pascalSplitTwo4 : Prop := ∀ b, 6 ≤ b → PascalSplitTwo4 b

/-- **The rule families at `b = 6`**: valid on all 5000 samples (`m = 7..11`, the `fixed2` and
`strip2` families each), but no single member of `fixed2` is valid on more than 57% of them at
`m = 11`.  Not exhaustive (the `(6,4,6)`-free colourings number in the millions from `m = 7`).
Confidence ~60%; moot, since the families fail one rung up. -/
def twoStepRuleFamilies_6 : Prop := TwoStepRuleFamilies 6

end Open

namespace Refuted

/-- On `data/baek-column-T7-anyfail-s31.json` (`baekT7`, 16 vertices, `(7,4,7)`-free by
`baekT7_free`) a two-step partition exists (`A₂ = {1,7,10,12}`, `B = {9,11,13,14,15}`, found by
explicit structure enumeration with two solvers and re-verified by brute force in
`tests/test_baek_column.py`), and no member of any of the four rule families is valid
(`analysis/baek_column.py 7 --witness ...`; one vertex move repairs it).  It is the only such
colouring in 6100 samples at `b = 7`.  By the witness; confidence ~95%. -/
theorem baekT7_rulesFail : (∃ A₂ B, TwoStepValid baekT7 7 A₂ B) ∧
    ¬ ((∃ mir endLab, ∃ k₁ ∈ Finset.Icc 1 7, ∃ k₂ ∈ Finset.Icc 1 7, k₁ ≠ k₂ ∧
      TwoStepValid baekT7 7
        (stripView mir endLab baekT7 Finset.univ k₂ \ stripView mir endLab baekT7 Finset.univ k₁)
        (stripView mir endLab baekT7 Finset.univ k₁)) ∨
    (∃ m₁ e₁ m₂ e₂, ∃ k₁ ∈ Finset.Icc 1 7, ∃ k₂ ∈ Finset.Icc 1 7,
      TwoStepValid baekT7 7
        (stripView m₂ e₂ baekT7 (Finset.univ \ stripView m₁ e₁ baekT7 Finset.univ k₁) k₂)
        (stripView m₁ e₁ baekT7 Finset.univ k₁)) ∨
    (∃ s₁ s₂, TwoStepValid baekT7 7
      (deltaSide s₂ baekT7 (Finset.univ \ deltaSide s₁ baekT7 Finset.univ (7 - 2)) (7 - 3))
      (deltaSide s₁ baekT7 Finset.univ (7 - 2))) ∨
    (∃ e₁ e₂, TwoStepValid baekT7 7
      (cupEndsOn baekT7 (Finset.univ \ cupEndsOn baekT7 Finset.univ (7 - 1) e₁) (7 - 2) e₂)
      (cupEndsOn baekT7 Finset.univ (7 - 1) e₁))) := by
  sorry

/-- **No rule family works on Baek's column at `b = 7`**, where the theorem is known and the
two-step statement holds. -/
theorem not_twoStepRuleFamilies_7 : ¬ TwoStepRuleFamilies 7 := fun h =>
  baekT7_rulesFail.2 (h 16 baekT7 baekT7_free)

/-- **Baek's Δ keeps a gon.**  On `baekT7`, with Δ taken in `S` (`{0,1,3,5,7}`, not even a cup
set) or in the mirror (`{9,11,13,14,15}`), the rest has no blue 6-path (as (∗∗) says) but does
contain a weak `(3,5)`-gon (`{2,4,6,8,10,11}`, resp. `{0,1,3,5,10,12}`), so `S \ Δ` is not
`(6,4,6)`-free.  Over samples the rest is gon-free on 33-79% (`--delta-audit`).  By the
witness; confidence ~95%. -/
theorem baekT7_deltaKeepsGon : ∀ s : Bool,
    (¬ ∃ l, l.length = 6 ∧ IsPath baekT7 true l ∧
      Within (Finset.univ \ deltaSide s baekT7 Finset.univ 5) l) ∧
    ¬ FreeOn baekT7 (Finset.univ \ deltaSide s baekT7 Finset.univ 5) 6 4 6 := by
  sorry

end Refuted

/-- **The Pascal family as a proof strategy for `P(7,5,6)` (closing statement).**  Every Pascal
statement of the lattice is a vertex partition of the colouring into parts free for smaller
first-diagonal rungs; a human proof needs a rule choosing it.  This names the combined
reduction a future proof would have to discharge with the global coupling of §11: L2 plus
Baek. -/
def PascalRouteClosed : Prop := Literature.baekOn → PascalSplit3 → AbsP 0 7 5 6 26

theorem pascalRouteClosed : PascalRouteClosed := absP_7_5_6_of_pascalSplit3


/-! ### Maze rows for this route

Kept here rather than in `Maze.lean` (which another session is editing); same `#maze_audit`
contract: every row cites declarations, `wall` rows name their reopen `Prop`.  Move them into
the main register when that file settles. -/

namespace Maze

open LeanLedger

/-- Rows: name and whether the verdict is `wall` (none here: `refuted` or `closed`). -/
def rows : List RowInfo := [
  ⟨"Baek's a = 4 skeleton (joins, separation, interweaved laced cups) at a = 5", false⟩,
  ⟨"Pascal split of P(7,5,6) by 4-cap endpoints", false⟩,
  ⟨"count-based simulated annealing hunt for abstract P(7,5,6)", false⟩,
  ⟨"split mechanisms blind to weak vs strong gons on the a = 4 column", false⟩,
  ⟨"cups-caps junction splits (ends/starts of long cups or caps)", false⟩,
  ⟨"Pascal-strip split rule (alpha-statistic hooks, both labellings, mirror)", false⟩,
  ⟨"the two-part Pascal split L1(5,6)", false⟩,
  ⟨"the B-side refinement (6,5,5)+(5,4,5)+(5,3,6) of the Pascal split", false⟩,
  ⟨"a local template behind the L1(5,6) failures", false⟩,
  ⟨"level and strip-of-strip split rules for L2(5,6)", false⟩,
  ⟨"alpha-statistic holes of a fixed shape (one or both labellings)", false⟩,
  ⟨"definable rules for the two-step split on Baek's column (Delta, levels, strips)", false⟩,
  ⟨"Baek's own proof of P(n,4,n) read as a Pascal split (his Delta as a part)", false⟩,
  ⟨"the Pascal-split family as the route to a human proof of P(7,5,6)", false⟩]

/-- refuted: gon-free colourings at `a = 5` have joins of `(b-1)`-cups, cup starts right of cup
ends, and 7 mutually interweaved laced 5-cups.  refuted: right ends of red 4-paths number 16 >
`N(6,5,5)`.  closed (engineering): the annealer failed its 25-vertex control.
Round 2: refuted: the strong-gon Pascal split fails at `(4,7)` by counting (a proof of L1 must
use weakness, globally); refuted: none of the four junction splits is valid on a 7-vertex
`(5,4,5)`-free colouring; refuted: the Pascal-strip rule, exact on all `(4,5)` colourings and
on every `(4,6)` sample, fails at `(4,7)` and `(5,5)` (the other rules of the table in
`docs/HUMAN-P756.md` §6 have stored first failures in `data/split-rules-2026-10-06.jsonl`);
refuted: L1(5,6) itself, by 49 unsplittable colourings on 23-25 vertices, none of which
extends to 26 (so `P(7,5,6)` survives them); the route reopens as L2 (`PascalSplit3`).
Round 3: refuted: the B-side refinement `14 + 7 + 4` (a 25-vertex counterexample from the
targeted 2QBF, which finds no L2 counterexample near any L1 failure); refuted: a small or
recurring template behind the L1 failures (vertex-minimal ones have 21-24 vertices, 49 pairwise
non-isomorphic, every structure type essential); refuted: the level rule and the strip-of-strip
rule for L2 (valid on 2 and 91 of 100 sampled colourings at `m = 25`); refuted: a fixed
hole shape for the `α`-statistic (26 patterns at `(4,5)`), and a joint bound from both slope
labellings (together they can cover every slot).
Round 4 (campaign round 3): refuted: every rule family for the two-step split on Baek's
column, where the theorem is known (fails from `b = 7`, rates rising with `b`; at `b = 6` the
families pass only by searching ~100 members); refuted: Baek's proof as a Pascal split (his Δ
leaves a cup-free but not a gon-free rest; his induction carries a cup structure, not
gon-freeness).  closed: the Pascal-split family as a route to a human proof of `P(7,5,6)` -
its truth is cheap at the bottom of the lattice, its value is a rule, and no rule exists even
on Baek's column.  A future proof needs the global coupling of all four structure types (§11),
which no partition rule tested here encodes. -/
def links : List Link := [
  ⟨"Baek's a = 4 skeleton (joins, separation, interweaved laced cups) at a = 5",
    [``Refuted.not_baekJoin5_5, ``Refuted.not_baekJoin5_6, ``Refuted.not_baekSeparation5_5,
      ``Refuted.not_baekSeparation5_6, ``Refuted.not_interweavedLacedForcesGon],
    [``Open.pascalSplit3_5_6]⟩,
  ⟨"Pascal split of P(7,5,6) by 4-cap endpoints", [``Refuted.witness25_red4Ends],
    [``Open.pascalSplit3_5_6]⟩,
  ⟨"count-based simulated annealing hunt for abstract P(7,5,6)",
    [``Abstract.Open.absP_7_5_6_twoColouring], []⟩,
  ⟨"split mechanisms blind to weak vs strong gons on the a = 4 column",
    [``Refuted.not_pascalSplitStrong_4_7, ``Refuted.not_d1OnStrong_4_7],
    [``Open.pascalSplit_4]⟩,
  ⟨"cups-caps junction splits (ends/starts of long cups or caps)",
    [``Refuted.junctionSplits_fail_4_5], [``Open.pascalSplit3_5_6]⟩,
  ⟨"Pascal-strip split rule (alpha-statistic hooks, both labellings, mirror)",
    [``Refuted.strip_fails_4_7, ``Refuted.strip_fails_5_5, ``Open.strip_4_5, ``Open.strip_4_6],
    [``Open.pascalSplit_4, ``Open.pascalSplit3_5_6]⟩,
  ⟨"the two-part Pascal split L1(5,6)",
    [``Refuted.not_pascalSplit_5_6, ``Refuted.l1Witness25_noExtension],
    [``Open.pascalSplit3_5_6, ``absP_7_5_6_of_pascalSplit3]⟩,
  ⟨"the B-side refinement (6,5,5)+(5,4,5)+(5,3,6) of the Pascal split",
    [``Refuted.not_pascalSplit3B, ``pascalSplit3B_of_pascalSplit],
    [``Open.pascalSplit3_5_6, ``Open.pascalSplit4_5_6]⟩,
  ⟨"a local template behind the L1(5,6) failures",
    [``Refuted.l1Witness21, ``Refuted.l1Witness25_everyTypeNeeded], [``Open.pascalSplit3_5_6]⟩,
  ⟨"level and strip-of-strip split rules for L2(5,6)",
    [``Refuted.levelSplits_fail, ``Refuted.strip2_fails],
    [``Open.pascalSplit3_5_6, ``Open.pascalSplit4_5_6]⟩,
  ⟨"alpha-statistic holes of a fixed shape (one or both labellings)", [``Refuted.alphaHoles_wander, ``Refuted.alphaTwoLabellings_cover,
      ``d1N_add_holes],
    [``Open.firstDiagonal]⟩,
  ⟨"definable rules for the two-step split on Baek's column (Delta, levels, strips)",
    [``Refuted.not_twoStepRuleFamilies_7, ``Refuted.baekT7_rulesFail, ``baekT7_free,
      ``pascalSplitTwo4_of_pascalSplit, ``d1On_of_pascalSplitTwo4, ``d1N_twoStep],
    [``Open.pascalSplitTwo4, ``Open.twoStepRuleFamilies_6]⟩,
  ⟨"Baek's own proof of P(n,4,n) read as a Pascal split (his Delta as a part)",
    [``Refuted.baekT7_deltaKeepsGon, ``Literature.baekDeltaCupFree], []⟩,
  ⟨"the Pascal-split family as the route to a human proof of P(7,5,6)",
    [``Refuted.not_twoStepRuleFamilies_7, ``Refuted.not_pascalSplit_5_6,
      ``Refuted.not_pascalSplit3B, ``Refuted.levelSplits_fail, ``Refuted.strip2_fails,
      ``pascalSplit4_of_pascalSplit3, ``pascalRouteClosed],
    [``Open.pascalSplit3_5_6]⟩]

def legacy : List String := []

#maze_audit rows, links, legacy

end Maze

end ES7Ladder.Abstract.Human
