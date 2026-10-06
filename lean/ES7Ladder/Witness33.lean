/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Ladder.Checker
import ES7Compute.Witness33

/-!
# `ES(7)` fails for 3-local signotopes on 33 vertices

`witness33` is the colouring of `data/witness-P777-n33-signone.json` (found by
`analysis/locality.py --extend --base-sig none --keep 10 --seed 4`), decoded verbatim from its
sign string (`ES7Compute/Witness33.lean`, `rank_enum`).  The verified checkers of
`Checker.lean`, run by `native_decide` on precompiled code, show that it

* is a **3-local signotope**: every quadruple of span `≤ 3` is monotone (`witness33_sigLocal`),
  and not a 4-local one (`witness33_not_sigLocal_four`), so `3` is sharp for this witness;
* has no red 7-path, no blue 7-path and no weak 7-gon (while the checkers do fire at 6,
  `witness33_checks_six`).

Hence `¬ AbsP 3 7 7 7 33` (`not_absP_3_7_7_7_33`), which by `AbsP.mono_span` proves
Baek–Balko Thm 7 (`baekBalkoWeak7_holds`, there a cited hypothesis).
-/

namespace ES7Ladder.Abstract

open Check

/-- The decode reads the sign string once, in lexicographic triple order. -/
theorem rank_enum : rankEnum 33 = List.range 5456 := by native_decide

/-- The sign string has one sign per triple. -/
theorem witness33Signs_length : witness33Signs.length = Nat.choose 33 3 := by native_decide

theorem witness33_sigLocal : SigLocal 3 witness33 := sigLocal_of_check (by native_decide)

/-- Sharpness: a span-4 quadruple of the witness is not monotone. -/
theorem witness33_not_sigLocal_four : ¬ SigLocal 4 witness33 :=
  not_sigLocal_of_check (by native_decide)

theorem witness33_noRed : ¬ HasRed witness33 7 :=
  not_hasRed_of_check (by native_decide) (by norm_num)

theorem witness33_noBlue : ¬ HasBlue witness33 7 :=
  not_hasBlue_of_check (by native_decide) (by norm_num)

theorem witness33_noGon : ¬ HasWeakGon witness33 7 :=
  not_hasWeakGon_of_check (by native_decide)

/-- Known-answer control: the path checker does fire on this witness, whose longest red and
blue paths have 6 vertices (`noPath_of_check` cannot conclude anything at 6). -/
theorem witness33_checks_six : noPathCheck witness33 false 6 = false ∧
    noPathCheck witness33 true 6 = false ∧ noGonCheck witness33 6 = false := by native_decide

/-- **`ES(7)` fails for 3-local signotopes on 33 vertices**: `witness33` is 3-local and has no
red 7-path, no blue 7-path and no weak 7-gon.  Strengthens [BB] Thm 7 from span 0 to span 3. -/
theorem not_absP_3_7_7_7_33 : ¬ AbsP 3 7 7 7 33 := fun h =>
  (h witness33 witness33_sigLocal).elim witness33_noRed
    (·.elim witness33_noBlue witness33_noGon)

/-- **Baek–Balko Thm 7, proved**: `C_weak(7) > 33` for 2-colourings. -/
theorem baekBalkoWeak7_holds : Literature.baekBalkoWeak7 :=
  baekBalkoWeak7_of_local not_absP_3_7_7_7_33

end ES7Ladder.Abstract
