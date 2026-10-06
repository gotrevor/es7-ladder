/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import ES7Ladder.Witness33
import LeanLedger.MazeLinks

/-!
# Maze: closed routes toward the next rungs

One row per walked hall.  `#maze_audit` (LeanLedger) fails the build unless every row cites a
declaration, and every `wall` row names the `def … : Prop` that would reopen it.

* `refuted`: a theorem or literature Prop shows the route proves something false.
* `wall`: mathematically blocked until the named Prop is settled.
* `closed`: an engineering route measured not worth it on this hardware.  It cites the rungs it
  was meant to settle; its reopen condition is engineering, stated in the reason.
-/

namespace ES7Ladder.Maze

open LeanLedger

inductive Verdict
  | refuted
  | wall
  | closed
  deriving DecidableEq, Repr

structure Hall where
  name : String
  verdict : Verdict
  reason : String

def register : List Hall := [
  ⟨"GPU solver (Metal DPLL / bit-parallel lockstep)", .closed,
    "GPU ≈ 0.5-2 cadical cores at n = 26 and worse higher up: no clause learning (≈10× at " ++
    "n = 26).  docs/GPU.md.  Reopen only with a learning GPU solver."⟩,
  ⟨"finer cube splitting", .closed,
    "Extra splits sit on a cost plateau (pooled ×0.93-1.10): they redistribute work, no " ++
    "super-linear gain.  docs/PLAN.md §10.  Reopen only with a new splitting predictor."⟩,
  ⟨"2-colouring-only induction for ETV", .refuted,
    "Any argument using only caps/cups/gons of a 2-colouring proves AbsP 0, which is false " ++
    "at ES(7) ([BB] Thm 7), even for 3-local signotopes (our witness; both proved in Lean by " ++
    "a verified checker, Witness33.lean).  Narrow reopen: for " ++
    "the rung P(7,5,6) alone the 2-colouring statement is open (Open.absP_7_5_6_twoColouring)."⟩,
  ⟨"next-rung compute: P(7,5,7)@27, P(7,6,6)@31 by SAT on one Mac", .wall,
    "Priced ≥ 811 and ≥ 17,000 CPU h (censored lower bounds, docs/PLAN.md §10); no cloud.  " ++
    "Reopen if a stronger symmetry break or encoding lands, or if the rung holds for " ++
    "2-colourings (then the signotope clauses can be dropped and the search changes)."⟩
]

def mazeRows : List RowInfo :=
  register.map fun h => ⟨h.name, decide (h.verdict = .wall)⟩

def mazeLinks : List Link := [
  ⟨"GPU solver (Metal DPLL / bit-parallel lockstep)", [``P_7_5_7, ``P_7_6_6], []⟩,
  ⟨"finer cube splitting", [``P_7_5_7, ``P_7_6_6], []⟩,
  ⟨"2-colouring-only induction for ETV",
    [``Abstract.Literature.baekBalkoWeak7, ``Abstract.not_absP_3_7_7_7_33,
      ``Abstract.baekBalkoWeak7_of_local, ``Abstract.baekBalkoWeak7_holds],
    [``Abstract.Open.absP_7_5_6_twoColouring]⟩,
  ⟨"next-rung compute: P(7,5,7)@27, P(7,6,6)@31 by SAT on one Mac", [``P_7_5_7, ``P_7_6_6],
    [``Abstract.Open.firstAbstractFailure]⟩
]

def mazeLegacy : List String := []

#maze_audit mazeRows, mazeLinks, mazeLegacy

end ES7Ladder.Maze
