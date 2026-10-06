/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Ladder.Basic

/-!
# Literature inputs, as cited hypothesis `Prop`s

Each is a `def … : Prop`, never an `axiom`; a theorem that uses one takes it as a hypothesis.
Every statement is faithful to its source or weaker (we always add the `DistinctX` hypothesis,
which the sources assume as part of general position).

Sources (PDFs in `~/personal/papers/`):
* [Baek] J. Baek, *On the Erdős–Tuza–Valtr conjecture*, arXiv 2206.04260v2 (2022).
* [BB] J. Baek, M. Balko, *The Erdős–Szekeres conjecture revisited*, SoCG 2025, LIPIcs 13.
* [ETV] P. Erdős, Zs. Tuza, P. Valtr, *Ramsey-remainder*, European J. Combin. 17 (1996)
  (read through [Baek] Thm 1.5 and [BB] §1-2; the original PDF is not on file).
-/

namespace ES7Ladder.Literature

open ES7Ladder

/-- **Erdős–Szekeres cups-caps theorem (1935)**: every `C(a+b-4, a-2) + 1` points in general
position contain an `a`-cap or a `b`-cup.  [Baek] Thm 1.7, p. 2; [BB] Thm 1, p. 13:2. -/
def capCup : Prop :=
  ∀ a b : ℕ, 2 ≤ a → 2 ≤ b → ∀ S : Finset (ℝ × ℝ), S.card = (a + b - 4).choose (a - 2) + 1 →
    GeneralPosition S → DistinctX S → HasCap S a ∨ HasCup S b

/-- **Baek's theorem `P(n,4,n)`**: every `C(n-1, 2) + 2` points in general position with
distinct `x`-coordinates contain a 4-cap or a convex `n`-gon.  [Baek] Thm 1.6, p. 2 (and the
abstract).  `C(n-1,2) + 2 = etvThreshold n 4 n`. -/
def baek2022 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ S : Finset (ℝ × ℝ), S.card = (n - 1).choose 2 + 2 →
    GeneralPosition S → DistinctX S → HasCap S 4 ∨ HasConvexGon S n

/-- **ETV lower bound**: for every triplet there are `etvThreshold k a b - 1` points in general
position with distinct `x` and no convex `k`-gon, `a`-cap or `b`-cup.  [ETV]; the construction
("Valtr's construction", generalising Erdős–Szekeres') is described in [BB] §4, p. 13:7, and
[Baek] p. 1 calls the conjectured value the maximum, i.e. this side is known. -/
def etvLowerBound : Prop :=
  ∀ k a b : ℕ, IsTriplet k a b → ∃ S : Finset (ℝ × ℝ), S.card = etvThreshold k a b - 1 ∧
    GeneralPosition S ∧ DistinctX S ∧ ¬ HasConvexGon S k ∧ ¬ HasCap S a ∧ ¬ HasCup S b

/-- **ETV Theorem 1.5** (as quoted in [Baek] Thm 1.5, p. 2): for triplets `(k,a,b)`,
`(k,a',b')` with `a ≥ a'`, `b ≥ b'`, the ETV statement for `(k,a,b)` implies it for
`(k,a',b')`.  [Baek]'s `P(n,a,b)` is the equality `N(n,a,b) = ∑…`; given `etvLowerBound` that
equality is equivalent to our `P k a b (etvThreshold k a b)`, which is the form stated here. -/
def etvMonotone : Prop :=
  ∀ k a b a' b' : ℕ, IsTriplet k a b → IsTriplet k a' b' → a' ≤ a → b' ≤ b →
    P k a b (etvThreshold k a b) → P k a' b' (etvThreshold k a' b')

/-- **Erdős–Szekeres lower bound (1960/61)**: for every `n ≥ 3` there are `2^(n-2)` points in
general position with distinct `x`-coordinates and no `n` points in convex position, i.e.
`f(n) ≥ 2^(n-2) + 1`.  P. Erdős, G. Szekeres, *On some extremum problems in elementary
geometry*, Ann. Univ. Sci. Budapest. Eötvös Sect. Math. 3-4 (1960/61), 53-62, §2 (explicit
coordinates; read from the Rényi archive scan `p_erdos/1960-09.pdf`); inaccuracies corrected by
Kalbfleisch–Stanton, Utilitas Math. 47 (1995) (per Morris–Soltan, Bull. AMS 37 (2000), §2.3).
The `a = b = k = n` case of `etvLowerBound` (`LowerBound.esLowerBound_of_etvLowerBound`).
Pricing of a Lean proof: `docs/LOWER-BOUND.md`. -/
def esLowerBound : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∃ S : Finset (ℝ × ℝ), S.card = 2 ^ (n - 2) ∧
    GeneralPosition S ∧ DistinctX S ∧ ¬ HasConvexGon S n

/-- **Szekeres–Peters (2006)**: every 17 points in general position contain a convex hexagon,
i.e. `ES(6) = 17`.  [BB] p. 13:2.  Stated as `P 6 6 6 17` (a 6-cap or 6-cup is a hexagon). -/
def szekeresPeters2006 : Prop :=
  P 6 6 6 17

end ES7Ladder.Literature
