/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Ladder.Abstract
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

/-! ### Open nodes -/

namespace Open

/-- **L1(5,6)**: the open content of the reduction.  Evidence: all 40 sampled colourings of
`P(7,5,6)` without the axiom (`m = 18, 22, 25`, solver-drawn with random cubes) split
(`data/pascal-split-2026-10-06.jsonl`, `analysis/pascal_split.py`).  Sampled, not exhaustive.
Confidence ~65% (the samples are solver-biased; nothing excludes a rare unsplittable colouring). -/
def pascalSplit_5_6 : Prop := PascalSplit 5 6

/-- **L1(5,5)**.  Exhaustive (2QBF refinement, `analysis/l1_verify.py`, with a teeth test) for
every colouring on `m ≤ 11` vertices; `m = 12` and `14` sampled (36 colourings, all split);
`m = 12, 13, 14` not exhaustive (`m = 11` took 498 rounds, 264 s; the cap is 300 s).  Data:
`data/l1-verify-2026-10-06.jsonl`, `data/pascal-split-2026-10-06.jsonl`.  Confidence ~85%. -/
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

/-! ### What does not transfer from Baek's `a = 4` proof

Witnesses: `data/human-p756-w14.json` (`P(6,5,5)`-free, 14 vertices) and
`data/human-p756-w25.json` (`P(7,5,6)`-free, 25 vertices), with path certificates.  Each
`sorry` below is "by the witness"; both colourings pass `./es7 check`, and
`tests/test_human_p756.py` re-verifies every certificate by direct triple lookup.  A verified
Lean checker for colourings would discharge them by evaluation.  Confidence ~97% each. -/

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
    CupEndsAt χ 4 3 ∧ CupStartsAt χ 4 3 ∧ CupStartsAt χ 4 4 := by
  sorry

/-- The witness `data/human-p756-w25.json`: `P(7,5,6)`-free on 25 vertices, vertex 18 ends the
5-cup `0 1 3 9 18` and starts `18 20 21 22 23`; the 5-cup `0 2 7 8 10` ends at 10 < 18. -/
theorem witness25 : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    CupEndsAt χ 5 18 ∧ CupStartsAt χ 5 18 ∧ CupEndsAt χ 5 10 := by
  sorry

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
  sorry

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
  sorry

end Refuted

/-! ### Maze rows for this route

Kept here rather than in `Maze.lean` (which another session is editing); same `#maze_audit`
contract: every row cites declarations, `wall` rows name their reopen `Prop`.  Move them into
the main register when that file settles. -/

namespace Maze

open LeanLedger

/-- Rows: name and whether the verdict is `wall` (none here: two `refuted`, one `closed`). -/
def rows : List RowInfo := [
  ⟨"Baek's a = 4 skeleton (joins, separation, interweaved laced cups) at a = 5", false⟩,
  ⟨"Pascal split of P(7,5,6) by 4-cap endpoints", false⟩,
  ⟨"count-based simulated annealing hunt for abstract P(7,5,6)", false⟩]

/-- refuted: gon-free colourings at `a = 5` have joins of `(b-1)`-cups, cup starts right of cup
ends, and 7 mutually interweaved laced 5-cups.  refuted: right ends of red 4-paths number 16 >
`N(6,5,5)`.  closed (engineering): the annealer failed its 25-vertex control. -/
def links : List Link := [
  ⟨"Baek's a = 4 skeleton (joins, separation, interweaved laced cups) at a = 5",
    [``Refuted.not_baekJoin5_5, ``Refuted.not_baekJoin5_6, ``Refuted.not_baekSeparation5_5,
      ``Refuted.not_baekSeparation5_6, ``Refuted.not_interweavedLacedForcesGon],
    [``Open.pascalSplit_5_6]⟩,
  ⟨"Pascal split of P(7,5,6) by 4-cap endpoints", [``Refuted.witness25_red4Ends],
    [``Open.pascalSplit_5_6]⟩,
  ⟨"count-based simulated annealing hunt for abstract P(7,5,6)",
    [``Abstract.Open.absP_7_5_6_twoColouring], []⟩]

def legacy : List String := []

#maze_audit rows, links, legacy

end Maze

end ES7Ladder.Abstract.Human
