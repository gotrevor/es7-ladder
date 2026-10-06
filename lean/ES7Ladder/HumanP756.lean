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

/-- The first L1(5,6) counterexample, `data/l1-56-nosplit-1.json`: a `(7,5,6)`-free colouring
on 25 vertices (`./es7 check`: no red 5-path, no blue 6-path, no weak 7-gon) with no split into
a `(6,5,5)`-free and a `(6,4,6)`-free part.  No-split is decided twice: by the CEGAR of
`pascal_split.split`, and by `analysis/l1_nosplit_check.py`, which enumerates every forbidden
structure by brute force and asks one SAT question to two solvers (both UNSAT).  The other 48
(`data/l1-56-nosplit-2..17.json` and the round-2 log) behave the same.  Confidence ~97%. -/
theorem l1Witness25 : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    ∀ A ⊆ Finset.univ, ¬ (FreeOn χ A 6 5 5 ∧ FreeOn χ (Finset.univ \ A) 6 4 6) := by
  sorry

/-- **L1(5,6) is false.** -/
theorem not_pascalSplit_5_6 : ¬ PascalSplit 5 6 := by
  intro h
  obtain ⟨χ, hf, hn⟩ := l1Witness25
  obtain ⟨A, hA, h1, h2⟩ := h 25 χ Finset.univ hf
  exact hn A hA ⟨h1, h2⟩

/-- None of the 17 stored L1(5,6) counterexamples extends to a `(7,5,6)`-free colouring on 26
vertices keeping its triples: every placement of the new vertices is UNSAT
(`analysis/extend_witness.py`, 26 / 325 / 2600 placements for `m = 25 / 24 / 23`, with a
known-answer control that re-inserts a deleted vertex).  Stated for the first witness. -/
theorem l1Witness25_noExtension : ∃ χ : Colouring 25, FreeOn χ Finset.univ 7 5 6 ∧
    (∀ A ⊆ Finset.univ, ¬ (FreeOn χ A 6 5 5 ∧ FreeOn χ (Finset.univ \ A) 6 4 6)) ∧
    ∀ (p : Fin 26) (χ' : Colouring 26), (∀ i j k : Fin 25, χ' (p.succAbove i) (p.succAbove j)
      (p.succAbove k) = χ i j k) → ¬ FreeOn χ' Finset.univ 7 5 6 := by
  sorry

end Refuted

namespace Open

/-- **L2(5,6)**.  Evidence: on all 49 L1(5,6) counterexamples (`m = 23..25`) the refined
partition exists (`l1_nosplit_check.py --parts "5,4;4,5;4,6"`, explicit structures, two
solvers), and so does the other refinement `(6,5,5) + (5,4,5) + (5,3,6)`
(`--parts "5,5;4,5;3,6"`, 14 + 7 + 4).  On every other sample L1(5,6) splits, and L2 then
follows wherever L1(5,5) splits the `(6,5,5)` part (never seen to fail).  Confidence ~50%: the
coarser L1 also looked clean on its first 60 samples. -/
def pascalSplit3_5_6 : Prop := PascalSplit3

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
  ⟨"the two-part Pascal split L1(5,6)", false⟩]

/-- refuted: gon-free colourings at `a = 5` have joins of `(b-1)`-cups, cup starts right of cup
ends, and 7 mutually interweaved laced 5-cups.  refuted: right ends of red 4-paths number 16 >
`N(6,5,5)`.  closed (engineering): the annealer failed its 25-vertex control.
Round 2: refuted: the strong-gon Pascal split fails at `(4,7)` by counting (a proof of L1 must
use weakness, globally); refuted: none of the four junction splits is valid on a 7-vertex
`(5,4,5)`-free colouring; refuted: the Pascal-strip rule, exact on all `(4,5)` colourings and
on every `(4,6)` sample, fails at `(4,7)` and `(5,5)` (the other rules of the table in
`docs/HUMAN-P756.md` §6 have stored first failures in `data/split-rules-2026-10-06.jsonl`);
refuted: L1(5,6) itself, by 49 unsplittable colourings on 23-25 vertices, none of which
extends to 26 (so `P(7,5,6)` survives them); the route reopens as L2 (`PascalSplit3`). -/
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
    [``Open.pascalSplit3_5_6, ``absP_7_5_6_of_pascalSplit3]⟩]

def legacy : List String := []

#maze_audit rows, links, legacy

end Maze

end ES7Ladder.Abstract.Human
