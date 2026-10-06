/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Ladder.Ladder

/-!
# The locality spectrum: how much of the signotope axiom does each rung use?

An x-sorted point set induces a 2-colouring `χ` of the triples of its index set (`true` = blue =
cup triple, `false` = red = cap triple; Baek–Balko §2.2).  Caps and cups are red and blue
monotone paths, and a convex `k`-gon is a red `α`-path and a blue `β`-path sharing both end
vertices with `α + β = k + 2` (a *weak* `k`-gon, [BB] §2.3; for signotopes weak = strong).

The **signotope axiom** says every quadruple `p < q < r < t` has a monotone sign sequence
`χ(pqr), χ(pqt), χ(prt), χ(qrt)`.  `SigLocal s χ` imposes it only on quadruples of *span*
`t - p ≤ s`:
* `s ≤ 2`: no quadruple, i.e. an arbitrary 2-colouring (`AbsP 0`);
* `s = 3`: consecutive quadruples only;
* `s ≥ n - 1`: the full signotope axiom.

`AbsP s k a b n` is the ETV statement for `s`-local signotopes on `n` vertices.  It is monotone
in `s` (`AbsP.mono_span`), and for a rung `(k,a,b)` at its threshold the least `s` that makes it
true is the rung's **locality** `s*`.  Measurements: `docs/LOCALITY.md`, raw runs in
`data/locality-2026-10-06.jsonl` (`analysis/locality.py`, driving `./es7 solve --sig none |
--sig-span S`).

**Finding.**  Every solved rung with a gon clause, `k ≤ 6` (except `(6,6,6)`, beyond the caps)
and Baek's `(7,4,7)`, holds for **arbitrary** 2-colourings: `s* = none`.  The axiom is first
needed at `k = 7`: `ES(7)` fails for 3-local signotopes on 33 vertices (`not_absP_3_7_7_7_33`,
our witness, strengthening [BB] Thm 7 from `s = 0` to `s = 3`).  Whether `P(7,5,6)` needs it
is open (`Open.absP_7_5_6_twoColouring`).
-/

namespace ES7Ladder.Abstract

open ES7Ladder

/-- A 2-colouring of the triples of `Fin n` (`true` = blue = cup triple), read on `i < j < k`. -/
abbrev Colouring (n : ℕ) := Fin n → Fin n → Fin n → Bool

/-- The sequence `c₁ c₂ c₃ c₄` changes value at most once. -/
def MonotoneSeq (c₁ c₂ c₃ c₄ : Bool) : Prop :=
  ((if c₁ = c₂ then 0 else 1) + (if c₂ = c₃ then 0 else 1) + (if c₃ = c₄ then 0 else 1) : ℕ) ≤ 1

/-- The signotope axiom on the quadruples of span `≤ s` only. -/
def SigLocal {n : ℕ} (s : ℕ) (χ : Colouring n) : Prop :=
  ∀ p q r t : Fin n, p < q → q < r → r < t → (t : ℕ) - p ≤ s →
    MonotoneSeq (χ p q r) (χ p q t) (χ p r t) (χ q r t)

/-- A monotone path of colour `c`: strictly increasing, all consecutive triples coloured `c`. -/
def IsPath {n : ℕ} (χ : Colouring n) (c : Bool) (l : List (Fin n)) : Prop :=
  l.Pairwise (· < ·) ∧ ∀ i (h : i + 2 < l.length), χ l[i] l[i + 1] l[i + 2] = c

/-- A red (cap) path on `a` vertices. -/
def HasRed {n : ℕ} (χ : Colouring n) (a : ℕ) : Prop := ∃ l, l.length = a ∧ IsPath χ false l

/-- A blue (cup) path on `b` vertices. -/
def HasBlue {n : ℕ} (χ : Colouring n) (b : ℕ) : Prop := ∃ l, l.length = b ∧ IsPath χ true l

/-- A weak `k`-gon ([BB] §2.3): a red and a blue path sharing **both** end vertices, with
`α + β = k + 2` vertices.  For point sets this is `k` points in convex position. -/
def HasWeakGon {n : ℕ} (χ : Colouring n) (k : ℕ) : Prop :=
  ∃ l₁ l₂ : List (Fin n), IsPath χ false l₁ ∧ IsPath χ true l₂ ∧ 2 ≤ l₁.length ∧
    2 ≤ l₂.length ∧ l₁.length + l₂.length = k + 2 ∧ l₁.head? = l₂.head? ∧
    l₁.getLast? = l₂.getLast?

/-- An abstract split `k`-gon ([BB] §2.2): as `HasWeakGon` but sharing only the **rightmost**
vertex. -/
def HasSplitGon {n : ℕ} (χ : Colouring n) (k : ℕ) : Prop :=
  ∃ l₁ l₂ : List (Fin n), IsPath χ false l₁ ∧ IsPath χ true l₂ ∧ 2 ≤ l₁.length ∧
    2 ≤ l₂.length ∧ l₁.length + l₂.length = k + 2 ∧ l₁.getLast? = l₂.getLast?

/-- **ETV for `s`-local signotopes**: every `s`-local signotope on `n` vertices has a red
`a`-path, a blue `b`-path or a weak `k`-gon.  `AbsP 0` = arbitrary 2-colourings;
`AbsP n` = signotopes. -/
def AbsP (s k a b n : ℕ) : Prop :=
  ∀ χ : Colouring n, SigLocal s χ → HasRed χ a ∨ HasBlue χ b ∨ HasWeakGon χ k

/-- **Split ETV for 2-colourings** (no axiom at all). -/
def AbsSplit (k a b n : ℕ) : Prop :=
  ∀ χ : Colouring n, HasRed χ a ∨ HasBlue χ b ∨ HasSplitGon χ k

/-- More axioms, fewer colourings: `SigLocal s'` implies `SigLocal s` for `s ≤ s'`. -/
theorem SigLocal.mono {n s s' : ℕ} {χ : Colouring n} (h : SigLocal s' χ) (hs : s ≤ s') :
    SigLocal s χ := fun p q r t h1 h2 h3 h4 => h p q r t h1 h2 h3 (h4.trans hs)

/-- Locality is monotone: a rung that holds for `s`-local signotopes holds for `s'`-local ones,
`s ≤ s'`.  (The SAT counterpart: the CNF at `s'` contains the CNF at `s`.) -/
theorem AbsP.mono_span {s s' k a b n : ℕ} (h : AbsP s k a b n) (hs : s ≤ s') :
    AbsP s' k a b n := fun χ hχ => h χ (hχ.mono hs)

/-- Every quadruple of `Fin n` has span `≤ n - 1`, so `SigLocal (n-1)` is already the full
axiom and the spectrum saturates there. -/
theorem SigLocal.of_le {n s : ℕ} {χ : Colouring n} (h : SigLocal (n - 1) χ) :
    SigLocal s χ := fun p q r t h1 h2 h3 _ => h p q r t h1 h2 h3 (by have := t.isLt; omega)

/-- `SigLocal 0` (indeed `SigLocal 2`) is no condition: every quadruple has span `≥ 3`. -/
theorem sigLocal_two {n : ℕ} (χ : Colouring n) : SigLocal 2 χ := by
  intro p q r t h1 h2 h3 h4
  have := Fin.lt_def.1 h1
  have := Fin.lt_def.1 h2
  have := Fin.lt_def.1 h3
  omega

/-- `AbsP 0` and `AbsP 2` are the same statement (arbitrary 2-colourings). -/
theorem absP_zero_iff_two {k a b n : ℕ} : AbsP 0 k a b n ↔ AbsP 2 k a b n :=
  ⟨fun h => h.mono_span (by norm_num), fun h χ _ => h χ (sigLocal_two χ)⟩

/-- A weak gon is a split gon, so the split statement is the weaker one. -/
theorem HasWeakGon.split {n k : ℕ} {χ : Colouring n} (h : HasWeakGon χ k) : HasSplitGon χ k := by
  obtain ⟨l₁, l₂, h1, h2, h3, h4, h5, _, h7⟩ := h
  exact ⟨l₁, l₂, h1, h2, h3, h4, h5, h7⟩

/-! ### Literature inputs (cited `Prop`s, never axioms) -/

namespace Literature

/-- **Moshkovitz–Shapira / Erdős–Szekeres cups-caps for 2-colourings** ([BB] Thm 5): every
2-colouring of the triples of `C(a+b-4, a-2) + 1` vertices has a red `a`-path or a blue
`b`-path. -/
def capCupAbstract : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ χ : Colouring ((a + b - 4).choose (a - 2) + 1),
    HasRed χ a ∨ HasBlue χ b

/-- **Baek–Balko Theorem 6** (SoCG 2025, p. 13:4): for every `(a,u,k) ∈ T`,
`C_split(a,u,k) = 1 + Σ_{i=k-a+2}^{u} C(k-2, i-2)`, which is `etvThreshold k a u`
(substitute `j = i - 2`, then `j ↦ k - 2 - j`; `docs/SPLIT-ETV.md`).  The upper-bound half: -/
def baekBalkoSplit : Prop :=
  ∀ k a b : ℕ, IsTriplet k a b → AbsSplit k a b (etvThreshold k a b)

/-- **Baek–Balko Theorem 7** (SoCG 2025, p. 13:5): `C_weak(7) > 33`, i.e. some 2-colouring of
the triples of 33 vertices has no weak 7-gon (a red 7-path or blue 7-path contains one, so it
has neither of those either). -/
def baekBalkoWeak7 : Prop := ¬ AbsP 0 7 7 7 33

/-- **Baek's `P(m,4,m)` for 2-colourings** ([Baek] Thm 1.6; **machine-checked** in lean-pool,
`LeanPool/ErdosTuzaValtr/Main/Main.lean`, `ErdosTuzaValtr.main`, commit `2fdbac7`, Lean
v4.35.0-rc3): for an arbitrary decidable ternary relation `Cup3` on a linear order (lean-pool's
`Config`, no axiom), every `C(m-1, 2) + 2` elements contain a 4-cap or a weak `m`-gon
(lean-pool's `Gon`: cap and cup sharing first and last vertices).  Stated here on our
`Colouring`; the transfer (lean-pool requires a different toolchain) is not done. -/
def baekAbstract : Prop :=
  ∀ m n : ℕ, 3 ≤ m → n = (m - 1).choose 2 + 2 → ∀ χ : Colouring n, HasRed χ 4 ∨ HasWeakGon χ m

/-- **The signotope reduction** (Heule–Scheucher §3.3; [BB] §2.2): an `n`-point set in general
position with distinct `x` induces (sort by `x`) a colouring satisfying the full signotope
axiom whose red/blue paths are caps/cups and whose weak `k`-gons are convex `k`-gons.  This is
the reduction every `es7` UNSAT relies on (`docs/PLAN.md` §1, §6). -/
def signotopeReduction : Prop :=
  ∀ (k a b n : ℕ) (S : Finset (ℝ × ℝ)), S.card = n → GeneralPosition S → DistinctX S →
    ∃ χ : Colouring n, SigLocal (n - 1) χ ∧ (HasRed χ a → HasCap S a) ∧
      (HasBlue χ b → HasCup S b) ∧ (HasWeakGon χ k → HasConvexGon S k)

end Literature

open Literature

/-- **Wiring**: a rung that holds for `s`-local signotopes (any `s`) holds for point sets. -/
theorem P_of_absP (hr : signotopeReduction) {s k a b n : ℕ} (h : AbsP s k a b n) :
    P k a b n := by
  intro S hS hgp hx
  obtain ⟨χ, hχ, hr1, hr2, hr3⟩ := hr k a b n S hS hgp hx
  rcases h χ hχ.of_le with h | h | h
  · exact Or.inr (Or.inl (hr1 h))
  · exact Or.inr (Or.inr (hr2 h))
  · exact Or.inl (hr3 h)

/-- The cups-caps rungs (no gon clause) need no axiom: `s* = none` for every `k`. -/
theorem absP_of_capCupAbstract (h : capCupAbstract) {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (k : ℕ) : AbsP 0 k a b ((a + b - 4).choose (a - 2) + 1) := fun χ _ =>
  (h a b ha hb χ).elim (fun h => Or.inl h) (fun h => Or.inr (Or.inl h))

/-! ### Measured locality of the solved rungs (`s* = none`)

Each is a `sorry` backed by an `es7` UNSAT under `--sig none` (no signotope clause at all;
`data/locality-2026-10-06.jsonl`, cadical, mirror lex-leader, which is sound for every span,
`docs/LOCALITY.md` §2).  Confidence ~95% each: the residual doubt is encoder bugs, since no
proof was logged; the same encoder reproduces every literature control (`tests/`). -/

/-- `P(4,4,4)` at 5 for arbitrary 2-colourings (`--sig none`: UNSAT, 0.02 s). -/
theorem absP_4_4_4 : AbsP 0 4 4 4 5 := by
  sorry

/-- `P(5,4,5)` at 8 for arbitrary 2-colourings (UNSAT under `--sig none`). -/
theorem absP_5_4_5 : AbsP 0 5 4 5 8 := by
  sorry

/-- `P(5,5,5)` at 9, i.e. `C_weak(5) = 9` (UNSAT under `--sig none`; the lower bound is the
`ES(5) ≥ 9` construction). -/
theorem absP_5_5_5 : AbsP 0 5 5 5 9 := by
  sorry

/-- `P(6,4,6)` at 12 for 2-colourings: Baek's theorem, which lean-pool proves for arbitrary
2-colourings (`baekAbstract`).  Our `--sig none` UNSAT agrees (a known-answer control for the
locality encoder). -/
theorem absP_6_4_6 (h : baekAbstract) : AbsP 0 6 4 6 12 := fun χ _ =>
  (h 6 12 (by norm_num) (by decide) χ).elim Or.inl (fun g => Or.inr (Or.inr g))

/-- `P(6,5,5)` at 15 for 2-colourings (UNSAT under `--sig none`, 0.5 s). -/
theorem absP_6_5_5 : AbsP 0 6 5 5 15 := by
  sorry

/-- `P(6,5,6)` at 16 for 2-colourings (UNSAT under `--sig none`, 531 s; at span 3, 269 s; with
the full axiom 18 s, `docs/PLAN.md` §3).  The axiom is not needed, only fast. -/
theorem absP_6_5_6 : AbsP 0 6 5 6 16 := by
  sorry

/-- `P(7,4,7)` at 17 for 2-colourings, from `baekAbstract`; our `--sig none` UNSAT (1.3 s)
agrees. -/
theorem absP_7_4_7 (h : baekAbstract) : AbsP 0 7 4 7 17 := fun χ _ =>
  (h 7 17 (by norm_num) (by decide) χ).elim Or.inl (fun g => Or.inr (Or.inr g))

/-- `P(7,5,6)` at 26 for full signotopes: Run 1 (`runs/run1-P756-n26`, all 49,582 subcubes
UNSAT, 82 CPU h).  Confidence ~97%, as `ES7Ladder.P_7_5_6`. -/
theorem absP_7_5_6_signotope : AbsP 25 7 5 6 26 := by
  sorry

/-! ### The axiom is needed at `k = 7` -/

/-- **`ES(7)` fails for 3-local signotopes on 33 vertices**: the colouring in
`data/witness-P777-n33-signone.json` has no red 7-path, no blue 7-path and no weak 7-gon
(`./es7 check`: `witness_ok`), and every quadruple of span `≤ 3` is monotone (its first
non-monotone quadruple has span 4).  This strengthens [BB] Thm 7 (`baekBalkoWeak7`, span 0).
Found by `analysis/locality.py --extend --base-sig none --keep 10 --seed 4` (88 s).
Proof: by the witness; a verified Lean checker for it is not written (confidence ~97%: two
independent Python checks agree). -/
theorem not_absP_3_7_7_7_33 : ¬ AbsP 3 7 7 7 33 := by
  sorry

/-- [BB] Thm 7 follows from our 3-local witness by monotonicity. -/
theorem baekBalkoWeak7_of_local (h : ¬ AbsP 3 7 7 7 33) : baekBalkoWeak7 :=
  fun h0 => h (h0.mono_span (by norm_num))

/-! ### Open nodes -/

namespace Open

/-- **Does `P(7,5,6)` hold for arbitrary 2-colourings?**  Belief ~50%.  For: every SAT hunt
failed: cadical 300 s, kissat `--sat` 600 s, 8 cubes × 40 s, 156 one-point extensions of six
25-vertex extremal colourings (all UNSAT, so those are saturated even with no axiom), and 10
partial extensions keeping 6-12 of the 25 base vertices (keep 12: UNSAT 3/3; keep 10: UNSAT
1/2; keep 8 and 6: TIMEOUT).  Against reading much into that: at the known-SAT control
`ES(7)@33` (`baekBalkoWeak7`) the direct solves and full extensions failed too, and only a
keep-10 partial extension found the counterexample (keep 22 and 26 were UNSAT there as well).  If it is, the signotope axiom enters the `k = 7` ladder strictly above
`P(7,5,6)` and a purely combinatorial proof of `P(7,5,6)` exists. -/
def absP_7_5_6_twoColouring : Prop := AbsP 0 7 5 6 26

/-- The first `k = 7` rung whose 2-colouring version fails.  Known: `(7,4,7)` holds
(`absP_7_4_7`, Baek / lean-pool), `(7,7,7)` fails (`baekBalkoWeak7`). -/
def firstAbstractFailure (a b : ℕ) : Prop :=
  ¬ AbsP 0 7 a b (etvThreshold 7 a b) ∧
    ∀ a' b', a' ≤ a → b' ≤ b → (a', b') ≠ (a, b) → IsTriplet 7 a' b' →
      AbsP 0 7 a' b' (etvThreshold 7 a' b')

end Open

/-! ### Split ETV (`docs/SPLIT-ETV.md`): known, [BB] Thm 6

The split refinement of ETV for all `(k,a,b)` is exactly [BB] Theorem 6 (2-colourings) and
Theorem 4 (point sets).  Not new.  Our encoder's `--gon split --sig none` reproduces it at
`N` (SAT) and `N + 1` (UNSAT) for `(4,4,4)`, `(5,5,5)`, `(6,5,6)`, `(6,6,6)`
(`tests/test_locality.py`). -/

/-- Split ETV for every triplet, from [BB] Thm 6. -/
theorem splitETV (h : baekBalkoSplit) {k a b : ℕ} (ht : IsTriplet k a b) :
    AbsSplit k a b (etvThreshold k a b) := h k a b ht

/-- Weak (convex) ETV implies split ETV at the same `n`; [BB] Thm 7 shows the converse fails
for 2-colourings at `k = 7`. -/
theorem absSplit_of_absP {k a b n : ℕ} (h : AbsP 0 k a b n) : AbsSplit k a b n := fun χ => by
  rcases h χ ((sigLocal_two χ).mono (by norm_num)) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h.split)

end ES7Ladder.Abstract
