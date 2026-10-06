# P(7,5,6) for 2-colourings: counterexample hunt and a human-proof attempt

**Question.**  Does P(7,5,6) at 26 hold for *arbitrary* 2-colourings of triples (no signotope axiom, `AbsP 0 7 5 6 26`, Lean `Abstract.Open.absP_7_5_6_twoColouring`)?  If so, a purely combinatorial proof may exist.

**Answer so far.**
- No counterexample: every hunt below came back empty, including structured ones (§1).  Weak evidence, but stronger than before.
- No human proof.  Baek's `a = 4` argument breaks at its first structural lemmas when `a = 5` (§3).
- Reduction found and proved in Lean: P(7,5,6) for 2-colourings follows from Baek's theorem plus a decomposition conjecture **L1** at (5,5) and (5,6) (`Human.absP_7_5_6_of_pascalSplit`).  L1 is computer-checked exhaustively on small sets, sampled on large ones, and not proved by hand for any `a`, not even Baek's `a = 4` (§4).

Lean record: `lean/ES7Ladder/HumanP756.lean`.  Tests: `tests/test_human_p756.py` (12).  Tools: `analysis/subset_hunt.py`, `analysis/pascal_split.py`, `analysis/l1_verify.py`.

## 1. Counterexample hunts (≤ 2 cores, ~45 min of solver time)

A hit would be a 2-colouring of the triples of 26 vertices with no red 5-path, no blue 6-path and no weak 7-gon.  The only gon type is (4,5).

| Hunt | Result at P(7,5,6)@26 | Control |
|---|---|---|
| keep-M partial extension (`analysis/locality.py --extend --base-sig none`), keep 10 × 4, keep 11 × 3 | 5 TIMEOUT (120-150 s), 2 UNSAT | this instrument found the P(7,7,7)@33 witness at keep 10 |
| **subset hunt** inside 40 Baek–Balko colourings χ_{5,6}(δ, ≤_E) (35 vertices, cups-caps-extremal, seeded random δ and linear extension; [BB] Lemma 11) | **40/40: no 26-subset avoids weak (4,5)-gons** (exact: CEGAR hitting set, ≤ 12 s each) | every one has a clean 25-subset (positive control, test) |
| subset hunt inside 11 random 5-cap/6-cup-free SAT colourings on 30, 32 and 35 vertices | 11/11 none | — |
| subset hunt inside our 33-vertex P(7,7,7) witness | none at 26; its largest (7,5,6)-free subset has **23** vertices | — |
| simulated annealing on path/gon counts (C, single-flip, exact incremental cost) | not used at 26 | **failed its control**: found P(6,5,6)@15, but at P(7,5,6)@25, where cadical needs 0.2 s, best cost 21-1022 after 30-60 s (random start or 24-vertex seed).  Dropped |

Data: `data/hunt-P756-n26-2026-10-06.jsonl`.

Reading: the cups-caps-extremal colourings are where a counterexample would most naturally live (every 5-cap/6-cup-free colouring has ≤ 35 vertices), and none of the 51 sampled contains one.  The subset hunt is exact per colouring but samples colourings, so this is evidence, not proof.  Belief that P(7,5,6) holds for 2-colourings: ~50% → **~65%**.

## 2. Where P(7,5,6) sits: the first diagonal

Write `N(k,a,b) = Σ_{i=k-b}^{a-2} C(k-2,i)` (ETV).  P(7,5,6) is on the **first diagonal** `k = a + b - 4`, the same diagonal as Baek's P(m,4,m) and Baek's own next row P(n,5,n-1) ([Baek] Fig. 2).  On it:
- **One gon type.**  `α ≤ a-1`, `β ≤ b-1`, `α + β = k + 2` force `(α, β) = (a-1, b-1)`: (4,5) here, (3, m-1) for Baek.  Lean `firstDiagonal_gonType`.
- **Pascal stays on the diagonal.**  `N(k,a,b) = N(k-1,a,b-1) + N(k-1,a-1,b)`: 25 = 14 + 11, i.e. P(7,5,6) ← P(6,5,5) + P(6,4,6); and 14 = 7 + 7, P(6,5,5) ← P(5,5,4) + P(5,4,5).  The leaves are Baek's theorem (and its colour flip).  Lean `d1N_5_6`, `d1N_5_5`.
- **Holes.**  Cups-caps allows `C(a+b-4, a-2)` vertices; the diagonal value is exactly `C(a+b-6, a-3)` fewer.  At (5,6): 35 − 25 = 10 = C(5,2).  For Baek's (4,b): b − 2.  Lean `holes`.
- **The false sibling is off the diagonal.**  ES(7) = P(7,7,7) has `k = a + b - 7` and four gon types.  So a first-diagonal argument does not reach it at all, and the question is only whether such an argument exists.

The split version (BB Thm 6) has the same threshold 26 and is true for 2-colourings: a red 4-path and a blue 5-path that share only the right end exist at 26.  In the 25-vertex extremal colourings, up to 9 vertices end both a red 4-path and a blue 5-path, so Moshkovitz–Shapira's down-set injection (BB Lemma 10) carries no information about the weak version.

## 3. Baek's proof, and what does not transfer to a = 5

Baek ([Baek] arXiv 2206.04260, machine-checked for arbitrary `Config`s in lean-pool `LeanPool/ErdosTuzaValtr`):
1. **Slope labels** (Moshkovitz–Shapira): `s(xy) = (longest cap starting with xy) − 1 ∈ {1, …, a−2}`, and `s(xy) ≤ s(yz)` ⇒ `xyz` is a cup.  With `a = 4` the labels are {1, 2}: label 1 extends every cup leftward, label 2 every cup rightward.  lean-pool's `Cap4FreeSlope` is exactly this dichotomy.
2. **α-statistic**: `α_i(p)` = longest cup ending at `p` with last label ≤ `i`, injective into `T_{a,b}` (size `C(a+b-4, a-2)`).
3. **Lemma 5.1** (Balko–Valtr): a vertex ending one (b−1)-cup and starting another forces a (3, b−1)-gon.  **Lemma 5.6**: every (b−1)-cup start lies weakly left of every (b−1)-cup end (`p_S ≤ q_S`).  **Lemma 5.2**: two interweaved laced (b−1)-cups force a (3, b−1)-gon.
4. **Induction**: delete Δ = the leftmost point of each row β = i ≤ b−2 (a cup of b−2 points).  The rest is (b−1)-cup-free, and the inductive pair of interweaved laced cups extends through Δ.  Mirror symmetry is used for one WLOG.

Steps 1-2 hold for every `a`.  Step 3 fails at `a = 5`, **even granting gon-freeness**, on solver-found colourings stored with path certificates.  The tests re-verify every certificate by direct triple lookup, and `./es7 check` re-verifies the colourings.

| Baek's lemma, `a = 5` analog | Verdict | Witness |
|---|---|---|
| 5.1: join of two (b−1)-cups ⇒ (4, b−1)-gon | **false** at b = 5 and 6 | w14: vertex 3 ends `0 1 2 3`, starts `3 4 6 7`; w25: vertex 18 ends `0 1 3 9 18`, starts `18 20 21 22 23` |
| 5.6: `p_S ≤ q_S` | **false** at b = 5 and 6 | w14: 4 > 3; w25: 18 > 10 |
| 5.2: `j` mutually interweaved laced (b−1)-cups ⇒ (4, b−1)-gon | **false for every j ≤ 7** at b = 6 | w25 carries 7 (starts 0 1 2 3 5 6 9, ends 10 15 18 19 20 21 24) |
| Corollary 4.3: equal β ⇒ label 1 | weakens: an edge of label `i` strictly raises `α_i`, so equal α₃ only excludes label 3, and "label 1" needs equal (α₂, α₃) | (from the definition) |

Lean `Human.Refuted.*` (`not_baekJoin5_5/6`, `not_baekSeparation5_5/6`, `not_interweavedLacedForcesGon`).  The witness existence theorems are `sorry` "by the witness".  The other session's verified checker (`Checker.lean`) could discharge them by evaluation once it lands.

**Why it breaks.**  With two labels, every edge extends cups on one side, so joins and crossings of long cups immediately make a b-cup or a 3-cap.  With three labels a middle-label edge extends neither side unconditionally.  Long cups can then meet and cross freely, and the gon needs a 4-cap, which interweaving cups do not supply.  The structure that forces a (4, b−1)-gon must involve caps, and I did not find it.

**Naive Pascal splits also fail.**  `A` = right ends of red 4-paths (`B = S − A` is then 4-cap-free, and `A` is 5-cup-free by the junction argument) has |A| = 16 > N(6,5,5) = 14 in w25 (`Refuted.witness25_red4Ends`); in another model |S − A| = 14 > 11.  Left ends fail the same way, as do `B` = ends of (b−1)-cups and a Baek-style Δ.

## 4. The Pascal split conjecture L1 (the reduction)

**L1(a, b).**  Every 2-colouring with no red a-path, no blue b-path and no weak (a+b−4)-gon has a vertex split `A ⊔ B` with
- `A` free for the rung (k−1, a, b−1): no red a, no blue b−1, no weak (a−1, b−2)-gon;
- `B` free for the rung (k−1, a−1, b): no red a−1, no blue b, no weak (a−2, b−1)-gon.

**Reduction (proved in Lean, `absP_7_5_6_of_pascalSplit`):** `Literature.baekOn` (lean-pool's theorem, set form) + `PascalSplit 5 5` + `PascalSplit 5 6` ⇒ `AbsP 0 7 5 6 26`.  The proof goes through D1(4,5), D1(4,6) (Baek), D1(5,4) (colour flip, proved), D1(5,5) = 7 + 7, then D1(5,6) = 14 + 11.  L1 for all (a, b) with the cups-caps bases would give the whole first diagonal for 2-colourings (`Open.firstDiagonal`).

**Evidence.**

| L1 | Exhaustive (every colouring, 2QBF refinement `l1_verify.py`) | Sampled (`pascal_split.py`, solver-drawn colourings) |
|---|---|---|
| (4,5) | every m ≤ 7, so all of it (Baek bounds the rung at 7) | — |
| (4,6) | every m ≤ 11, so all of it | 11 at m = 11, all split |
| (4,7), (4,8) | — | 12 at m = 16, 7 at m = 22, all split |
| (5,5) | every m ≤ 11 (m = 11: 498 rounds, 264 s) | 10 at m = 12, 26 at m = 14, all split |
| (5,6) | — | 10 at m = 18, 10 at 22, 20 at 25, all split |

The verifier has teeth (`--teeth` demands the impossible `B` and returns COUNTEREXAMPLE, test).  Splits are far from unique: at P(7,4,7)@16, 99 and 15 valid splits in two colourings.  At `a = 4`, `B` is a cup of ≤ b−2 points meeting every (b−1)-cup and every (3, b−2)-gon, a "transversal cup".  Baek's Δ has the same shape, but he avoids claiming that `S − Δ` is gon-free.

**Difficulty check.**
- *Proved implications*: L1(5,5) ∧ L1(5,6) ∧ Baek ⇒ P(7,5,6) for 2-colourings (Lean, no sorry).
- *Unproved premise*: L1, for every size of colouring.  It is strictly stronger than the theorem, because it asserts structure below the threshold, which is what makes it an induction hypothesis.
- *Mechanism to prove it*: none known, not even at `a = 4`.  No canonical split rule works: neither ends of (b−1)-cups (fails in 8 of 12 P(7,4,7) colourings) nor their trims.
- *Sibling test*: the same decomposition off the diagonal, at (7,7,7) → (6,7,6) + (6,6,7), is **false**.  Both parts would have ≤ 16 vertices (Peters–Szekeres: strong-6-gon-free 2-colourings have ≤ 16 points, and weak-free implies strong-free), and 16 + 16 < 33 = our witness.  So L1 must use the single gon type of the diagonal.  The strong-gon version should also fail somewhere on the `a = 4` column (Balko–Valtr's strong counterexamples for (n, 4, n)); not tested.

## 5. Verdict

- **Counterexample**: none found.  P(7,5,6) for 2-colourings: ~65%.
- **Human proof**: not found.  Baek's skeleton breaks at Lemmas 5.1, 5.6 and 5.2 (§3, witnesses).  The problem reduces, with a Lean-checked reduction, to **L1(5,5) and L1(5,6)**.  L1(5,5) is computer-verified up to 11 vertices and L1(5,6) only sampled.  Confidence: L1(5,5) ~85%, L1(5,6) ~55%, a hand proof of L1 within reach of the methods here ~15%.
- **Novelty** (literature checked: [BB] SoCG 2025, [Baek] 2206.04260 only): the first-diagonal framing is implicit in Baek's Fig. 2.  The Pascal-split conjecture L1 and the a = 5 failures of Baek's lemmas are not in either paper (~50% they are new).
- **Next**: exhaust L1(5,5) at m = 12-14 (needs a stronger 2QBF, or symmetry breaking in `l1_verify.py`), then look for a hand proof of L1 at `a = 4`, the transversal cup.  A hand proof there would be a second proof of Baek's theorem with an induction that might lift to a = 5.

[Baek] J. Baek, On the Erdős–Tuza–Valtr conjecture, arXiv 2206.04260.  [BB] J. Baek, M. Balko, The Erdős–Szekeres conjecture revisited, SoCG 2025 (`~/personal/papers/baek-balko-2025-erdos-szekeres-signotopes.pdf`).
