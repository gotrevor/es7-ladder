/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/

/-!
# Colouring checkers (computation only)

Core-only, so the `ES7Compute` library can be precompiled (`precompileModules`) and
`native_decide` runs these as native code rather than in the IR interpreter.  What each checker
means is proved in `ES7Ladder/Checker.lean`:

* `sigCheck s χ = true ↔ SigLocal s χ` (a loop over all quadruples);
* `noPathCheck χ c a = true → ¬ ∃ l, l.length = a ∧ IsPath χ c l` (`2 ≤ a`);
* `noGonCheck χ k = true → ¬ HasWeakGon χ k`.

The path and gon checkers are a reachability DP over **pairs**: a pair table `T` marks the last
two vertices `(j, k)` of the `c`-paths found so far, and `step χ c T` extends each by one vertex
(`(i, j) ∈ T`, `i < j < k`, `χ i j k = c` gives `(j, k)`).  Tables are arrays (`Tab`), so
evaluation is `O(n³)` per step; the proofs see them only through `Tab.get_ofFn`.
-/

namespace ES7Ladder.Abstract.Check

variable {n : Nat}

/-- A table of pairs, stored as an array (a `structure`, so compiled code cannot eta-expand a
table-valued definition into a recomputation on every lookup). -/
structure Tab (n : Nat) where
  arr : Array (Array Bool)

/-- Tabulate a pair predicate. -/
def Tab.ofFn (f : Fin n → Fin n → Bool) : Tab n :=
  ⟨Array.ofFn fun j : Fin n => Array.ofFn fun k : Fin n => f j k⟩

/-- Look up `(j, k)`. -/
def Tab.get (T : Tab n) (j k : Fin n) : Bool := (T.arr.getD j #[]).getD k false

/-- Extend every pair of `T` by one vertex along a triple of colour `c`. -/
def step (χ : Fin n → Fin n → Fin n → Bool) (c : Bool) (T : Tab n) : Tab n :=
  Tab.ofFn fun j k => decide (j < k) &&
    (List.finRange n).any fun i => T.get i j && decide (i < j) && χ i j k == c

/-- `f` applied `k` times (`Nat.iterate`, which is not in core). -/
def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | k + 1, a => iter f k (f a)

/-- `T` is empty. -/
def allFalse (T : Tab n) : Bool :=
  (List.finRange n).all fun j => (List.finRange n).all fun k => !T.get j k

/-- No `c`-path on `a` vertices: start from all increasing pairs, extend `a - 2` times. -/
def noPathCheck (χ : Fin n → Fin n → Fin n → Bool) (c : Bool) (a : Nat) : Bool :=
  allFalse (iter (step χ c) (a - 2) (Tab.ofFn fun j k => decide (j < k)))

attribute [local instance high] instBEqOfDecidableEq in
/-- The pairs `(h, k)`, `h < k`: first pairs of paths starting at `h`. -/
def startAt (h : Fin n) : Tab n := Tab.ofFn fun j k => j == h && decide (j < k)

/-- Some pair of `T` ends at `e`. -/
def ends (T : Tab n) (e : Fin n) : Bool := (List.finRange n).any fun j => T.get j e

/-- `[ends T, ends (step T), …, ends (step^[M] T)]`, sharing the iterates. -/
def endsList (χ : Fin n → Fin n → Fin n → Bool) (c : Bool) :
    Nat → Tab n → List (Fin n → Bool)
  | 0, T => [ends T]
  | M + 1, T => ends T :: endsList χ c M (step χ c T)

/-- No weak `k`-gon: for each start `h` and split `α + β = k + 2` (`α = m + 2`), no end vertex
`e` is reached both by a red `α`-path and a blue `β`-path from `h`. -/
def noGonCheck (χ : Fin n → Fin n → Fin n → Bool) (k : Nat) : Bool :=
  (List.finRange n).all fun h =>
    let R := endsList χ false (k - 2) (startAt h)
    let B := endsList χ true (k - 2) (startAt h)
    (List.range (k - 1)).all fun m =>
      match R[m]?, B[k - 2 - m]? with
      | some r, some b => (List.finRange n).all fun e => !(r e && b e)
      | _, _ => false

/-- `c₁ c₂ c₃ c₄` changes value at most once (`MonotoneSeq`, as a `Bool`). -/
def monoB (c₁ c₂ c₃ c₄ : Bool) : Bool :=
  decide (((if c₁ = c₂ then 0 else 1) + (if c₂ = c₃ then 0 else 1) +
    (if c₃ = c₄ then 0 else 1) : Nat) ≤ 1)

/-- Every quadruple of span `≤ s` is monotone. -/
def sigCheck (s : Nat) (χ : Fin n → Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun p => (List.finRange n).all fun q =>
    (List.finRange n).all fun r => (List.finRange n).all fun t =>
      !decide (p < q ∧ q < r ∧ r < t ∧ (t : Nat) - p ≤ s) ||
        monoB (χ p q r) (χ p q t) (χ p r t) (χ q r t)

end ES7Ladder.Abstract.Check
