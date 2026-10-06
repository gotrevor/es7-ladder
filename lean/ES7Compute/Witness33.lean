/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Compute.Check
import ES7Compute.Witness33Data

/-!
# The 33-vertex witness, decoded

`witness33Signs` (generated, `Witness33Data.lean`) lists one sign per triple `i < j < k` of
`Fin 33` in lexicographic (`itertools.combinations`) order.  `tripleRank n i j k` is the
closed-form position of `(i, j, k)` in that order; `ES7Ladder.Abstract.rank_enum` checks that it
enumerates `0, 1, …, C(33,3) - 1` in order, so the decode reads every sign exactly once.
-/

namespace ES7Ladder.Abstract

open Check

/-- `C(x, 3)`. -/
def c3 (x : Nat) : Nat := x * (x - 1) * (x - 2) / 6

/-- `C(x, 2)`. -/
def c2 (x : Nat) : Nat := x * (x - 1) / 2

/-- Position of `i < j < k` among the triples of `range n` in lexicographic order. -/
def tripleRank (n i j k : Nat) : Nat :=
  (c3 n - c3 (n - i)) + (c2 (n - i - 1) - c2 (n - j)) + (k - j - 1)

/-- The signs as bits (`'+'` = `true`). -/
def witness33Bits : Array Bool := witness33Signs.toList.toArray.map (· == '+')

/-- The witness as a `33 × 33 × 33` array (`false` off increasing triples, which no predicate
reads); a closed term, so it is built once. -/
def witness33Arr : Array (Array (Array Bool)) :=
  Array.ofFn fun i : Fin 33 => Array.ofFn fun j : Fin 33 => Array.ofFn fun k : Fin 33 =>
    if i < j ∧ j < k then witness33Bits.getD (tripleRank 33 i j k) false else false

/-- The colouring of `data/witness-P777-n33-signone.json`. -/
def witness33 (i j k : Fin 33) : Bool := ((witness33Arr.getD i #[]).getD j #[]).getD k false

/-- The ranks of the increasing triples, in lexicographic order. -/
def rankEnum (n : Nat) : List Nat :=
  (List.finRange n).flatMap fun i => (List.finRange n).flatMap fun j =>
    ((List.finRange n).filter fun k => decide (i < j ∧ j < k)).map fun k =>
      tripleRank n i j k.val

end ES7Ladder.Abstract
