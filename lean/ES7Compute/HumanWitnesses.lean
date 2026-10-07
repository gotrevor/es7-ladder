/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Compute.Witness33
import ES7Compute.HumanW14Data
import ES7Compute.HumanW25Data
import ES7Compute.L1W25Data
import ES7Compute.L2bW25Data
import ES7Compute.L1W21Data
import ES7Compute.Strip2W25Data
import ES7Compute.BaekT7Data

/-!
# The HUMAN-P756 witnesses `w14` and `w25`, decoded

Same decode as `Witness33.lean` (`tripleRank`, lexicographic triple order, `'+'` = blue), for
`data/human-p756-w14.json` and `data/human-p756-w25.json`.  `pathB` is a Boolean path test along
an explicit vertex list; its soundness (`isPath_of_pathB`) is proved in `ES7Ladder/HumanP756.lean`.
-/

namespace ES7Ladder.Abstract

/-- Decode a sign string on `Fin n` into a cube array (`false` off increasing triples). -/
def decodeArr (n : Nat) (s : String) : Array (Array (Array Bool)) :=
  let bits : Array Bool := s.toList.toArray.map (· == '+')
  Array.ofFn fun i : Fin n => Array.ofFn fun j : Fin n => Array.ofFn fun k : Fin n =>
    if i < j ∧ j < k then bits.getD (tripleRank n i j k) false else false

/-- `w14` as an array (a closed term, built once). -/
def humanW14Arr : Array (Array (Array Bool)) := decodeArr 14 humanW14Signs

/-- `w25` as an array. -/
def humanW25Arr : Array (Array (Array Bool)) := decodeArr 25 humanW25Signs

/-- The colouring of `data/human-p756-w14.json`. -/
def humanW14 (i j k : Fin 14) : Bool := ((humanW14Arr.getD i #[]).getD j #[]).getD k false

/-- The colouring of `data/human-p756-w25.json`. -/
def humanW25 (i j k : Fin 25) : Bool := ((humanW25Arr.getD i #[]).getD j #[]).getD k false

/-! Rounds 3-4 witnesses (`data/l1-56-nosplit-1.json`, `data/l2b-56-nopartition-1.json`,
`data/l1-56-nosplit-m21.json`, `data/l2-strip2-fail-1.json`,
`data/baek-column-T7-anyfail-s31.json`), decoded the same way. -/

/-- `data/l1-56-nosplit-1.json` as an array. -/
def l1W25Arr : Array (Array (Array Bool)) := decodeArr 25 l1W25Signs
/-- `data/l2b-56-nopartition-1.json` as an array. -/
def l2bW25Arr : Array (Array (Array Bool)) := decodeArr 25 l2bW25Signs
/-- `data/l1-56-nosplit-m21.json` as an array. -/
def l1W21Arr : Array (Array (Array Bool)) := decodeArr 21 l1W21Signs
/-- `data/l2-strip2-fail-1.json` as an array. -/
def strip2W25Arr : Array (Array (Array Bool)) := decodeArr 25 strip2W25Signs
/-- `data/baek-column-T7-anyfail-s31.json` as an array. -/
def baekT7Arr : Array (Array (Array Bool)) := decodeArr 16 baekT7Signs

/-- The first L1(5,6) counterexample. -/
def l1W25 (i j k : Fin 25) : Bool := ((l1W25Arr.getD i #[]).getD j #[]).getD k false
/-- The B-side refinement counterexample. -/
def l2bW25 (i j k : Fin 25) : Bool := ((l2bW25Arr.getD i #[]).getD j #[]).getD k false
/-- The 21-vertex minimal L1(5,6) counterexample. -/
def l1W21 (i j k : Fin 21) : Bool := ((l1W21Arr.getD i #[]).getD j #[]).getD k false
/-- The strip-of-strip failure for L2. -/
def strip2W25 (i j k : Fin 25) : Bool := ((strip2W25Arr.getD i #[]).getD j #[]).getD k false
/-- The 16-vertex `(7,4,7)`-free colouring that defeats every two-step rule family. -/
def baekT7 (i j k : Fin 16) : Bool := ((baekT7Arr.getD i #[]).getD j #[]).getD k false

/-- Boolean path test: strictly increasing and every consecutive triple coloured `c`. -/
def pathB {n : Nat} (χ : Fin n → Fin n → Fin n → Bool) (c : Bool) : List (Fin n) → Bool
  | x :: y :: z :: t => decide (x < y) && χ x y z == c && pathB χ c (y :: z :: t)
  | [x, y] => decide (x < y)
  | _ => true

end ES7Ladder.Abstract
