# Locality: how much of the signotope axiom does each rung use?

**Question.**  The signotope axiom says every quadruple p<q<r<t has a monotone sign sequence o(pqr), o(pqt), o(prt), o(qrt).  Impose it only on quadruples of span t−p ≤ s ("s-local signotopes").  s ≤ 2 imposes nothing: an arbitrary 2-colouring of triples.  s ≥ n−1 is the full axiom.  For a rung P(k,a,b) at its threshold n = N+1, its **locality** s\* is the least s for which the rung holds.  Baek–Balko Thm 7 (C_weak(7) > 33) says s\*(7,7,7) > none, so some proof of ES(7) must use the axiom.  This document measures where the axiom first matters.

Lean: `lean/ES7Ladder/Abstract.lean` (`SigLocal`, `AbsP s k a b n`, `AbsP.mono_span`, the findings below as statements).  Raw runs: `data/locality-2026-10-06.jsonl`.  Driver: `analysis/locality.py`.

## 1. Results (2026-10-06, ≤ 2 cores, every call ≤ 10 min, machine load 40+)

| Rung @ n | Gon types | s\* | Evidence |
|---|---|---|---|
| all rungs with no gon type (cups-caps: (4,3,3)…(7,5,5), 14 rungs) | none | **none** | UNSAT under `--sig none` in < 1 s each.  Control: Baek–Balko Thm 5 (cups-caps holds for every 2-colouring) |
| P(4,4,4) @ 5 | (3,3) | **none** | UNSAT 0.02 s |
| P(5,4,5) @ 8 | (3,4) | **none** | UNSAT |
| P(5,5,5) @ 9 | (3,4), (4,3) | **none** | UNSAT (so C_weak(5) = 9) |
| P(6,4,6) @ 12 | (3,5) | **none** | UNSAT.  Control: Baek's P(m,4,m) is machine-checked for arbitrary 2-colourings in lean-pool (`ErdosTuzaValtr.main`, an axiom-free `Config`; Lean `Literature.baekAbstract`) |
| P(6,5,5) @ 15 | (4,4) | **none** | UNSAT 0.5 s |
| P(6,5,6) @ 16 | (3,5), (4,4) | **none** | none: UNSAT 531 s; span 3: UNSAT 269 s; full: 18 s (PLAN §3).  The axiom buys speed, not truth |
| P(6,6,6) @ 17 | 3 types | not measured | the full theory already times out x-sorted (PLAN §3).  Literature hint: Peters–Szekeres' computation and their conjecture refuted by Balko–Valtr are about 2-colourings, which suggests none (unverified, ~70%) |
| P(7,4,7) @ 17 | (3,6) | **none** | UNSAT 1.3 s.  Same lean-pool control (proved: `absP_7_4_7` from `baekAbstract`) |
| P(7,5,6) @ 26 | (4,5) | **open: none ≤ s\* ≤ full** | full: UNSAT (Run 1, 82 CPU h).  none: no SAT found (§3) |
| P(7,7,7) @ 33 | 4 types | **s\* ≥ 4** | our 33-vertex colouring with no 7-cap, 7-cup or weak 7-gon is **3-local** (`data/witness-P777-n33-signone.json`; least non-monotone quadruple span = 4).  **Proved in Lean** by verified checkers (`not_absP_3_7_7_7_33`, `witness33_not_sigLocal_four`, `lean/ES7Ladder/Witness33.lean`).  Strengthens BB Thm 7 from none to s = 3, and proves it (`baekBalkoWeak7_holds`).  Spans 4, 5: 4 extension tries, all TIMEOUT at 120 s |

Readings:
- **The spectrum is degenerate below k = 7.**  Every rung we could solve with a gon clause, k ≤ 6 and Baek's (7,4,7), holds for arbitrary 2-colourings.  The span parameter carried no information there.  The signotope axiom is a speed-up for those rungs, not a necessity.
- **The axiom becomes necessary somewhere in the k = 7 ladder**, strictly above (7,4,7) and at or below (7,7,7), and ES(7) needs at least 4-local geometry.  Lean: `Open.firstAbstractFailure a b` is the node "the first k = 7 rung whose 2-colouring version fails".
- **Consequence for proof mechanisms.**  A cups-caps or Pascal-recursion induction that uses only the 2-colouring is not refuted for P(7,5,6) by Baek–Balko.  It is refuted for ES(7), and our witness shows that adding only consecutive-quadruple (3-local) axioms does not rescue it.  Any proof of ES(7) must use quadruples of span ≥ 4.

## 2. Encoding and soundness

`./es7 solve|encode|cubes|probe K A B N --sig none | --sig-span S` (S ≥ 3; S ≥ n−1 is the full theory).  Also `--gon split` (docs/SPLIT-ETV.md).
- **UNSAT is monotone in s.**  The CNF at s' > s contains the CNF at s.  So UNSAT at s proves the rung for every s' ≥ s (Lean `AbsP.mono_span`).
- **The rest of the reduction is axiom-free.**  Caps and cups are monochromatic consecutive-triple paths, gons are a red and a blue path between the same endpoints, and all auxiliaries are one-way definitions (PLAN §1).  None of this uses the axiom.  So the CNF at span s says exactly: "an s-local signotope with no a-cap, b-cup or **weak** k-gon" (Baek–Balko §2.3; for signotopes weak = strong).
- **The symmetry breaks stay valid.**  The mirror maps a quadruple of span d to one of span d with its sign sequence reversed.  The y-flip (a = b) negates all signs.  Both preserve s-locality, caps/cups/gons, so the mirror lex-leader is sound at every span.  `--sym hs` (projective) is refused below the full theory.
- **SAT models** are re-checked by the independent checker under the same span (`witness_ok`), and `full_signotope` reports whether the model happens to be a genuine signotope.
- **The 33-vertex witness is also checked in Lean.**  `lean/ES7Compute/Check.lean` holds the checkers (a reachability DP over vertex pairs for monotone paths and for weak gons, a loop over quadruples for the span condition).  `lean/ES7Ladder/Checker.lean` proves them sound for `SigLocal`, `HasRed`/`HasBlue` and `HasWeakGon`.  `native_decide` runs them on the decoded sign string (`analysis/witness_to_lean.py` generates the data file).
- Tests (`tests/test_locality.py`, 13): clause counts per span by the hand formula (n−d)·C(d−1,2); a hand-built cube whose only obstruction is a span-4 quadruple (SAT at span 3, UNSAT at 4 and full); cups-caps rungs UNSAT with no axiom (BB Thm 5); split ETV at N/N+1 (BB Thm 6); the 33-vertex witness passes `check`, and the test recomputes its least violating span (4); the driver.

## 3. P(7,5,6) without the axiom: what was tried

All with `--sig none`.  Every hunt is calibrated against the known-SAT control P(7,7,7)@33 (BB Thm 7).

| Hunt | P(7,5,6) @ 26 | Control P(7,7,7) @ 33 |
|---|---|---|
| direct solve, cadical (HS options) | TIMEOUT 300 s | TIMEOUT 300 s |
| direct solve, kissat `--sat` | TIMEOUT 600 s | TIMEOUT 600 s |
| 8 random L=12 cubes, 40 s each | 8 TIMEOUT | not run |
| one-point extension: fix a solver-found N-vertex model (full or no-axiom, 6 bases), insert one vertex at every position | 156 tries, **all UNSAT** (≤ 0.25 s each) | 66 tries, all UNSAT |
| partial extension: keep the triples of a random M-subset of the base only | keep 12: UNSAT 3/3; keep 10: UNSAT 1, TIMEOUT 1; keep 8, 6: TIMEOUT | keep 26, 22: UNSAT 8/8; keep 16: TIMEOUT 2/2; **keep 10: SAT 1/3 (88 s)** |

So the instrument can see an abstract k = 7 counterexample (control found), but only through the loose keep-10 extension.  At P(7,5,6) the comparable keep levels came back UNSAT more often than at the control.  That is weak evidence for "P(7,5,6) holds for 2-colourings", not a result.  Belief ~50% (`Open.absP_7_5_6_twoColouring`).

The solver-found extremal configurations are **saturated even without the axiom**: no 25-vertex model of P(7,5,6) (6 bases, from cadical, kissat, cadical-default, with and without the axiom) extends by one vertex as a 2-colouring.  The same holds at ES(7)'s 32-vertex models.  The abstract counterexample at 33 is not one-point-near the geometric extremal set.

## 4. Conjectures

1. **(k ≤ 6) s\* = none for every ETV triplet with k ≤ 6.**  Measured for all but (6,6,6).  Confidence 85%; the remaining risk is (6,6,6) (`C_weak(6) = 17`).
2. **The k = 7 transition.**  The 2-colouring ETV statement holds at (7,a,b) for a or b = 4 (all m: Baek's theorem, machine-checked for 2-colourings in lean-pool) and fails at (7,7,7) even 3-locally.  I guess the first failure sits at (7,6,6) or above, not at (7,5,6) or (7,5,7) (40%; nothing sharper is supported).
3. **Locality of ES(7).**  s\*(7,7,7) is at least 4.  If ES(7) is true, its locality is a quantitative necessary condition on any proof.  Nothing here bounds it from above below the full theory.

## 5. What would move this

- **P(7,5,6) abstract UNSAT** is a Run-1-sized job without the axiom, likely larger (P(6,5,6): 18 s → 531 s, ×30).  Not affordable on this budget.
- **Cheaper SAT hunts**: the keep-M extension is the only instrument that found the control.  More tries at keep 8-10 (2-3 min each) are the next step for P(7,5,6), and the same tool on P(7,5,7)@27 and P(7,6,6)@31 locates the first abstract failure.
