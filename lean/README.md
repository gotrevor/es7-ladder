# ES7Ladder (Lean)

The ETV statements `P k a b n` for finite point sets in ℝ² (general position, distinct
x-coordinates; caps/cups as graphs of concave/convex functions; convex position via
`convexHull`), the threshold `etvThreshold`, the k = 7 rungs, and the literature inputs as cited
hypothesis `Prop`s (`ES7Ladder.Literature`, never `axiom`).

- `ES7Ladder/Basic.lean`: definitions, sanity `example`s, `P.mono_n`, `P.anti_ab`, `P_symm` (mirror a ↔ b, proved).
- `ES7Ladder/Literature.lean`: cups-caps, Baek's P(n,4,n), ETV lower bound, ETV Thm 1.5, ES(6).
- `ES7Ladder/LowerBound.lean`: the Erdős–Szekeres lower bound as the diagonal of the ETV lower bound; formal-conjectures' `Erdos107.f` transcribed (`esNumber`) with the conditional adapter.  Pricing: `docs/LOWER-BOUND.md`.
- `ES7Ladder/Abstract.lean`: the ETV statements for `s`-local signotopes and 2-colourings (`AbsP`, `AbsSplit`), the measured localities, Baek–Balko and lean-pool literature Props, open nodes.  `docs/LOCALITY.md`, `docs/SPLIT-ETV.md`.
- `ES7Ladder/Maze.lean`: closed routes, each citing declarations (`#maze_audit` from LeanLedger).
- `ES7Ladder/Ladder.lean`: k = 7 table; known rungs proved from the literature Props; the open
  rungs `P_7_5_6` (Run 1), `P_7_5_7`, `P_7_6_6` as `sorry` with confidence + evidence; wiring.

Build (mathlib comes CoW from `~/.lake-base/4.34.0`, linked with `lake-base`):

```sh
LEAN_NUM_THREADS=2 lake build
```

License: Apache-2.0 (repo root `LICENSE`).
