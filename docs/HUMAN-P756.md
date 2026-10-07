# P(7,5,6) for 2-colourings: counterexample hunt and a human-proof attempt

**Question.**  Does P(7,5,6) at 26 hold for *arbitrary* 2-colourings of triples (no signotope axiom, `AbsP 0 7 5 6 26`, Lean `Abstract.Open.absP_7_5_6_twoColouring`)?  If so, a purely combinatorial proof may exist.

**Round numbering.**  Round 1 is the initial hunt and reduction (§1-§5).  Rounds 2, 3 and 4 are campaign rounds 1, 2 and 3 under the standing mandate (pursue a hand proof until its probability falls below 1%).

**Verdict** (round 4 = campaign round 3, 2026-10-06; probability log in §9; closing in §15).  **The Pascal-split family is closed as a route to a hand proof: estimate 0.5% (was 3%).**  On Baek's own column, where the theorem is known and the two-step split holds on every sample, no definable split rule works from b = 7 on, and Baek's proof is not a Pascal split (§14).

**Answer so far** (rounds 1-3).
- No counterexample to P(7,5,6) for 2-colourings: every hunt came back empty (§1), and the 17 least splittable colourings found in round 2 do not extend to 26 vertices at any placement (§8).
- **L1(5,6) is false** (§8): 49 colourings on 23-25 vertices with no Pascal split, and vertex-minimal ones on 21-24 vertices (§11).
- **L2(5,6) survives a targeted 2QBF** (§10): no L2 counterexample agrees with any known L1 failure on a random 20-70% of its triples (352 neighbourhoods certified clean), while the same instrument refuted the other one-step refinement, 14 + 7 + 4.
- **Why L1 fails** (§11): globally, with no template.  Every structure type is essential, the unsatisfiable cores use 253-380 structures on all vertices, and the 49 vertex-minimal failures are pairwise non-isomorphic.
- No split rule: 24 rules for L1 (§6), and the level and strip-of-strip rules for L2 (§13), all fail somewhere.  A proof must use weak gons globally (§7).
- **The Pascal family is a lattice, not a single statement** (§10): refining a leaf weakens the statement, so L2 is not the weakest Pascal-type statement with hand-provable leaves, and the bottom of the lattice is about as strong as P(7,5,6) itself.

Lean record: `lean/ES7Ladder/HumanP756.lean`.  Tests: `tests/test_human_p756.py` (26), `tests/test_baek_column.py` (8).  Tools: `analysis/subset_hunt.py`, `analysis/pascal_split.py`, `analysis/l1_verify.py` (now with `--sym`), and from round 2 `analysis/split_rules.py`, `analysis/strong_sibling.py`, `analysis/l1_nosplit_check.py`, `analysis/extend_witness.py`, and from round 3 `analysis/l2_cegar.py`, `analysis/l1_obstruction.py`, `analysis/l2_rules.py`, `analysis/alpha_holes.py`, and from round 4 `analysis/baek_column.py`.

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

## 5. Verdict (round 1; superseded by §8-§9)

- **Counterexample**: none found.  P(7,5,6) for 2-colourings: ~65%.
- **Human proof**: not found.  Baek's skeleton breaks at Lemmas 5.1, 5.6 and 5.2 (§3, witnesses).  The problem reduces, with a Lean-checked reduction, to **L1(5,5) and L1(5,6)**.  L1(5,5) is computer-verified up to 11 vertices and L1(5,6) only sampled.  Confidence: L1(5,5) ~85%, L1(5,6) ~55%, a hand proof of L1 within reach of the methods here ~15%.
- **Novelty** (literature checked: [BB] SoCG 2025, [Baek] 2206.04260 only): the first-diagonal framing is implicit in Baek's Fig. 2.  The Pascal-split conjecture L1 and the a = 5 failures of Baek's lemmas are not in either paper (~50% they are new).
- **Next**: exhaust L1(5,5) at m = 12-14 (needs a stronger 2QBF, or symmetry breaking in `l1_verify.py`), then look for a hand proof of L1 at `a = 4`, the transversal cup.  A hand proof there would be a second proof of Baek's theorem with an induction that might lift to a = 5.

[Baek] J. Baek, On the Erdős–Tuza–Valtr conjecture, arXiv 2206.04260.  [BB] J. Baek, M. Balko, The Erdős–Szekeres conjecture revisited, SoCG 2025 (`~/personal/papers/baek-balko-2025-erdos-szekeres-signotopes.pdf`).

---

# Round 2 (2026-10-06)

Solver wall ≈ 55 min on ≤ 2 cores (machine load 40).  Data: `data/split-rules-2026-10-06.jsonl`, `data/strong-sibling-2026-10-06.jsonl`, `data/l1-round2-2026-10-06.jsonl`, `data/l1-verify-2026-10-06.jsonl`, witnesses `data/strong-P747-n17.json` and `data/l1-56-nosplit-{1..17}.json`.

## 6. Split rules: twenty-four tried, none survives

A *rule* is a definable choice of `B`.  A rule that survives every small case is a proof skeleton.  `analysis/split_rules.py rules A B --m M (--all | --samples N | --bb | --signotope | --witness F)` evaluates them, and `--out` stores each first failure's colouring.  Failure counts are below.  "all" means every colouring (enumerated with blocking clauses); otherwise the colourings are in-process SAT samples (random assumption cubes).

| Rule (B = …) | (4,5) m=7, all 2052 | (4,6) m=11, 200 | (5,5) m=14, 100 | (5,6) m=25, 20 BB |
|---|---|---|---|---|
| R: right ends of (b−1)-cups | 1838 | 183 | 92 | 19 |
| L: left ends of (b−1)-cups | 1838 | 190 | 96 | 19 |
| A = right ends of (a−1)-caps | 1498 | 169 | 92 | 20 |
| A = left ends of (a−1)-caps | 1498 | 160 | 93 | 19 |
| whichever of those four is valid | 656 | 108 | 76 | 17 |
| R or L | 1624 | 173 | 88 | 18 |
| Baek's Δ (leftmost of β-rows 1..b−2) | 672 | 118 | (a=4 only) | |
| Δ with Baek's mirror choice | 682 | 112 | | |
| Δ or mirror-Δ | 288 | 69 | | |
| right / left ends of all weak (b−1)-gons | 756 / 756 | 108 / 122 | | |
| R ∪ ends of leftover (3,b−2)-gons (3 variants) | 521-708 | 99-110 | | |
| cut: left gon-ends before c, right gon-ends after (any c) | 312 | 74 | | |
| greedy, A first or B first, left-right or right-left (4 rules) | 360-566 | 78-110 | 60-68 | 14-16 |
| **Pascal strip** of the α-statistic, `S` only | 0 | 12 / 300 | 20 | |
| strip of `S` or of its mirror | 0 | 0 / 300 | 14 | |
| **strip4**: both slope labellings (cap-start, cap-end) × `S`, mirror | 0 | 0 / 300 | 8 | 0 |
| strip4 with ≤ 2 vertices flipped | 0 | 0 | 0 | (see below) |

**The Pascal strip** is the one principled rule.  Baek's α-statistic (Moshkovitz–Shapira labels, [Baek] §3) maps an a-cap-free set injectively into `T_{a,b}`, i.e. into the (a−2)-subsets `{α_i + i − 1}` of `[a+b−4]`.  Pascal's rule for `|T_{a,b}|` is "subsets containing `k`, or not", and the rule takes `B` = the points whose subset contains `k`.  For `a = 4` this is the hook `{α = k} ∪ {β = k−1, α < k}`.  It is a cup set by Baek's Cor. 4.3: equal α gives label 2, equal β gives label 1, and a row point always precedes a column point.  Results for strip4:
- exact on **every** (4,5) colouring (m = 5, 6, 7: 65 + 484 + 2052; none exist at 8);
- every (4,6) sample: 1189 at m = 8..11, including 89 Baek–Balko subsets;
- fails at (4,7): 6 of 200 at m = 16;
- fails at (4,8): 2 of 60 at m = 22;
- fails at (5,5): 8 of 100 at m = 14;
- not exact at (5,6) on 6 of 20 in-process samples at m = 25.  Counting the flips needed to reach a valid split from the nearest strip: 14 need none, 1 needs one, 4 need two, and 1 needs ≥ 4 (it is an L1 counterexample, §8).

On realizable-type colourings it does better.  On signotopes (`--signotope`, `./es7 solve` with the full axiom) it failed only once in 140: 0/30 at (4,7), 0/40 at (5,5), 0/20 at (4,8), 1/50 at (5,6).  On Baek–Balko subsets it never failed: 0/20 at (5,6), 0/89 at (4,7).  So the strip is the right *first approximation* for point sets, and the corrections grow with the rung.  It is not a proof skeleton.

Lean: `Refuted.junctionSplits_fail_4_5` (the four junction splits, defined in Lean, all fail on one 7-vertex colouring); the strip rule is defined (`stripOf`, `stripCandidates`, `alphaStat`, `capStartLabel`, `capEndLabel`), with `Open.strip_4_5` and `Open.strip_4_6` and refutations `Refuted.strip_fails_4_7` and `Refuted.strip_fails_5_5`.

**Hand-proof attempt at a = 4 (L1(4,b), the transversal cup).**  Reformulated, L1(4,n) says: a 4-cap-free, n-cup-free, (3,n−1)-gon-free colouring has a cup set `B` of ≤ n−2 points hitting every weak (n−1)-gon, of type (2,n−1) (an (n−1)-cup) or (3,n−2).  What I can prove:
- `R(S)` (right ends of (n−1)-cups) and `L(S)` are cup sets of size ≤ n−2.  The cup-set part is the junction argument.  If |R| = n−1, R is itself an (n−1)-cup whose start also starts one, and Baek's Lemma 5.1 then gives a (3,n−1)-gon.  So **R is a valid B unless S∖R has a (3,n−2)-gon**.
- For the strips `H_1` (column α = 1) and `H_n` (top row = R), `S ∖ H_k` is (n−1)-cup-free.  For `H_1`: a cup in `{α ≥ 2}` starts at a point with a label-1 edge into it, which extends the cup leftward (Baek's (**)).
- Weak-gon-freeness at type (3,n−1) is a *chord* property: every (n−1)-cup from x to z has every chord xwz blue, w on the cup or not.  The strong version drops "on the cup", which is exactly what §7 shows cannot be dropped.

What I cannot prove is that some strip leaves no (3,n−2)-gon.  That is false from b = 7 on anyway: the surviving gons are repaired by swapping one or two strip vertices for top-row points.  An example at (4,7): `H_1 = {0,1,2,3,7}`, and the gon 5..14 with chord 10 is killed by swapping 7 for 14.  No hand proof of L1(4,b) for any b ≥ 5.

## 7. The strong-gon sibling: a proof must use weakness, globally

A *strong* gon's cap and cup share only their ends.  For point sets weak = strong.  For 2-colourings strong-freeness is the weaker hypothesis.  `analysis/strong_sibling.py` uses a CEGAR: a cups-caps CNF, with strong gons excluded lazily.

| Strong rung (2-colourings) | At the weak threshold | Control below |
|---|---|---|
| (5,4,5) | UNSAT at 8 | SAT at 7 |
| (6,4,6) | UNSAT at 12 (578 rounds; the generic checker agrees, 586) | SAT at 11 |
| (6,5,5) | UNSAT at 15 (16577 rounds) | SAT at 14 |
| **(7,4,7)** | **SAT at 17**: `data/strong-P747-n17.json` | — |
| (7,5,6) | TIMEOUT at 26 (300 s, 40441 rounds) | — |

The 17-vertex witness has no 4-cap, no 7-cup and no strong (3,6)-gon.  The tests re-check this by brute force over vertex subsets.  It does have weak (3,6)-gons, as Baek's theorem forces, and `./es7 check` reports one.  Consequences, all in Lean:
- `Refuted.not_d1OnStrong_4_7`: the strong (7,4,7) is false for 2-colourings.  This is consistent with Balko–Valtr's strong counterexamples, which Baek's intro cites.
- `Refuted.not_pascalSplitStrong_4_7`: the strong split L1-strong(4,7) is false.  The strong (6,4,6) bound (11, computed) and the (6,3,7) bound (5, cups-caps) would cap strong-free sets at 16.
- L1-strong(4,7) nevertheless held on all 20 sampled 16-vertex strong-free colourings.  It fails only where the count does.

**Mechanism verdict.**  Any argument for L1 on Baek's column that would also work for strong gons is dead at b = 7.  That covers junction arguments, Baek's Lemma 5.1 (whose gon is strong) and every path-length/label rule whose correctness uses only path endpoints.  Since the strong split survives at 16 vertices, the weakness has to enter globally, near the extremal size.  Locally the strong and weak worlds look alike.  In Baek's own proof the weak gon enters at Lemma 5.2: the cup `C1` may pass through the cap's middle vertex `q`.  That is the lemma whose a = 5 analog round 1 refuted.  The strip rule failing first at (4,7), the same rung where the strong sibling first diverges, fits this picture but proves nothing.

## 8. L1(5,6) is false; L2(5,6)

`analysis/split_rules.py l1 5 6 --m M --samples N --seed S` draws colourings in-process (random assumption cubes on the `l1_verify` CNF) and decides L1 on each by CEGAR.  Round 1 had 40 es7-drawn samples, all of which split.  Round 2:

| m | samples | L1 fails |
|---|---|---|
| 25 | 20 + 60 + 200 + 300 + 600 (in-process); 109 Baek–Balko subsets; 40 signotopes | 0 + 3 + 4 + 11 + 12; 0; 0 |
| 24 | 200 + 300 + 400 | 4 + 4 + 5 |
| 23 | 400 | 6 |
| 22, 20, 18 | 300 each | 0 |
| ≤ 11 | **exhaustive** (`l1_verify.py --sym`, m = 3..11; m = 12 TIMEOUT at 400 s) | 0 |

That is about 3% at m = 25, with failures also at 24 and 23 where the count leaves one or two vertices of slack.  So the failure is structural, not just tightness.  Each stored counterexample (`data/l1-56-nosplit-{1..17}.json`) is checked three ways:
- `./es7 check`: (7,5,6)-free, no axiom;
- no split by the CEGAR;
- no split by `analysis/l1_nosplit_check.py`, which enumerates every forbidden structure by brute force over subsets and path interiors, then asks one SAT question to two solvers (cadical, glucose).  Its positive control: w25 splits 14 + 11, re-verified by brute force in the tests.

Lean: `Refuted.l1Witness25`, `Refuted.not_pascalSplit_5_6`.

**P(7,5,6) survives them.**  `analysis/extend_witness.py` fixes every old triple and tries every placement of the new vertices: 26 placements per 25-vertex witness, 325 per 24, 2600 per 23.  All 17 are UNSAT at 26.  Its control: w25 with a vertex deleted extends back, SAT.  Lean: `Refuted.l1Witness25_noExtension`.

**L2(5,6)** (`PascalSplit3`) refines the split once on the (6,5,5) part, so every leaf is Baek's theorem or its flip (round-3 correction: this makes L2 the *coarsest* all-Baek cut, not the weakest, §10): `V = A₁ ⊔ A₂ ⊔ B` with A₁ (5,5,4)-free (≤ 7), A₂ (5,4,5)-free (≤ 7) and B (6,4,6)-free (≤ 11).  The reduction is proved: `absP_7_5_6_of_pascalSplit3`, from `Literature.baekOn` and L2, with no use of L1(5,5) or of the SAT result for P(6,5,5).  Evidence: on all 49 L1 counterexamples (17 stored + 32 in the m = 24/25 `l2` runs) the partition exists (`--parts "5,4;4,5;4,6"`, 7 + 7 + 11 at m = 25, classes re-verified by brute force in the tests).  So does the other one-step refinement (6,5,5) + (5,4,5) + (5,3,6), 14 + 7 + 4, on these 49 (not everywhere: round 3 found a counterexample, §10).  On every other sample L1 splits, and L2 follows wherever L1(5,5) splits the (6,5,5) part.  L1(5,5) has never been seen to fail: 685 new samples at m = 13, 14.

**Difficulty check for L2.**
- *Proved implication*: L2(5,6) ∧ Baek ⇒ P(7,5,6) for 2-colourings (Lean, no sorry).
- *Unproved premise*: L2 for every size of colouring.
- *Mechanism*: none.  The strip rule's leaves would be strips of strips, which inherit its failures.  The strong-sibling constraint (§7) applies one column over.
- *Sibling*: L2 cannot be tested against the off-diagonal ES(7) sibling, because the Pascal recursion is diagonal-only.

## 9. Probability log

| Date | Quantity | Value | Moved by |
|---|---|---|---|
| 2026-10-06 r1 | P(7,5,6) holds for 2-colourings | 65% | 51 cups-caps-extremal colourings, none contains a counterexample |
| 2026-10-06 r1 | L1(5,6) true | 55% | 40 samples split |
| 2026-10-06 r1 | hand proof of L1 within reach | 15% | reduction found, no mechanism even at a = 4 |
| 2026-10-06 r2 | **L1(5,6) true** | **0%** (−55) | 49 counterexamples at m = 23-25, two independent no-split checks (§8) |
| 2026-10-06 r2 | L1(5,5) true | 80% (−5) | 685 more clean samples, but its sibling failed at ~3%, a rate 60 samples could not see, and m = 12 exhaustive timed out |
| 2026-10-06 r2 | L2(5,6) true | 50% (new) | holds on all 49 L1 failures in both refinements; the same "clean on first samples" caution that L1 deserved |
| 2026-10-06 r2 | **hand proof via a Pascal-type split within reach** | **4%** (−11) | L1 dead; L2 has three parts and no rule; the best rule (strip) fails from (4,7)/(5,5) on; the strong sibling (§7) shows a proof must use weak gons globally, near the extremal size, which is the hard part of Baek's own proof; not even L1(4,b) has a hand proof.  ≈ P(L2) × P(a mechanism exists and is findable) ≈ 0.5 × 0.08 |
| 2026-10-06 r2 | P(7,5,6) holds for 2-colourings | 67% (+2) | the least splittable colourings found, presumably the most irregular, do not extend to 26 at any placement; the strong version is undecided (TIMEOUT), so it gives no evidence either way |
| 2026-10-06 r3 | **L2(5,6) true** | **70%** (+20) | the targeted 2QBF certified 352 neighbourhoods of all known L1 failures clean (any L2 counterexample is an L1 counterexample unless L1(5,5) fails), and the same instrument refuted the sibling refinement 14 + 7 + 4, so it can see this kind of failure; the seven L1 failures counted carry 255-2705 L2 partitions each.  Held back from higher: the unrestricted 2QBF at m = 25 did not finish (739 rounds) |
| 2026-10-06 r3 | B-side refinement (14 + 7 + 4) true | **0%** (new) | counterexample at m = 25, two independent checks (§10) |
| 2026-10-06 r3 | L1(5,5) true | 80% (0) | no new evidence |
| 2026-10-06 r3 | **hand proof via a Pascal-type split within reach** | **3%** (−1) | ≈ P(L2) × P(a rule exists and is findable here) ≈ 0.7 × 0.04.  Up: L2 is likelier true.  Down: the L1 obstruction is global and template-free (§11), both L2 rules fail, and the strip family needs more repairs as the split is refined (§13); the hole route died in two forms (§12) |
| 2026-10-06 r3 | P(7,5,6) holds for 2-colourings | 67% (0) | L2 on m ≤ 25 is silent about m = 26, where L2 is equivalent to the theorem |
| 2026-10-06 r4 | two-step split T(b) on Baek's column true | 90% (new) | held on all 18,339 samples at b = 6-9 (§14); implied by L1(4,b) ∧ L1(4,b−1) |
| 2026-10-06 r4 | a definable rule for T(b) exists | 3% (new) | four families and their union fail from b = 7 at rates rising with b; at b = 6 they pass only by searching ~100 members, the best single member 57% (§14) |
| 2026-10-06 r4 | **hand proof via a Pascal-type split within reach** | **0.5%** (−2.5) | the decisive test failed: no rule where the theorem is known, and the known proof is not of Pascal type.  ≈ P(L2) × P(a rule exists and is findable) ≈ 0.7 × 0.007.  **Below 1%: route closed (§15)** |
| 2026-10-06 r4 | hand proof by any route in view | 0.7% | the Pascal family (0.5%) plus a Baek-type invariant route, whose a = 4 invariant already fails at a = 5 (§3) and has no replacement candidate (§15) |
| 2026-10-06 r4 | P(7,5,6) holds for 2-colourings | 67% (0) | nothing this round bears on m = 26 |

Round 2's recommended step, the targeted 2QBF on L2, was carried out in round 3 (§10).  Round 3's recommended step, below, was carried out in round 4 (§14), and it closed the route.

**Next step (round 4).**  Look for a rule where the answer is known: the two-step split on Baek's column, (4,b) → (4,b−2) + (3,b−1) + (3,b), i.e. a Baek part and two cup sets.  It is exhaustively checkable at b = 5, 6 and samplable at 7, 8, and the strong sibling (§7) tests any candidate at (4,7).  Candidates: strips of strips, Δ-type cups (Baek's own deletion set is exactly a (3,b) part).  If no definable rule is exact on the a = 4 two-step split through b = 7, a rule at (5,6) is not credible: close at < 1% with the Maze row for the whole route.

---

# Round 3 (2026-10-06)

Solver wall ≈ 45 min on ≤ 2 cores.  Data: `data/l2-cegar-2026-10-06.jsonl`, `data/l1-56-nosplit-all.jsonl` (all 49 L1 failures, regenerated from their seeds), `data/l1-obstruction-2026-10-06.jsonl`, `data/l1-minimal-2026-10-06.jsonl`, `data/l2-rules-2026-10-06.jsonl`, `data/alpha-holes-2026-10-06.jsonl`; witnesses `data/l2b-56-nopartition-1.json`, `data/l1-56-nosplit-m21.json`, `data/l2-strip2-fail-1.json`, `data/alpha-holes-4-5-examples.jsonl`, `data/alpha-two-labellings-4-5.json`.

## 10. The targeted 2QBF, and the refinement lattice

`analysis/l2_cegar.py cegar 5 6 --m M --parts P` is a 2QBF for "every (7,5,6)-free colouring on M vertices has a partition into parts free for the rungs P".  The outer solver proposes a colouring.  The inner CEGAR (`partition`) finds a partition or proves there is none.  Each partition found is refuted for every later colouring by one clause ("some class contains a structure forbidden for it"), which holds for every counterexample, so clauses are kept across neighbourhoods.  A neighbourhood is the set of colourings agreeing with a seed on a random fraction of its triples, imposed as assumptions; UNSAT under them certifies that neighbourhood clean.  Known answers (tests): aimed at L1 next to a known failure it returns a counterexample, which the brute-force enumerator confirms; at m = 6 it VERIFIES L2 (2 + 2 + 2 always works).

| Parts | m | Seeds, agreement | Result |
|---|---|---|---|
| L2: 7 + 7 + 11 | 25, 24, 23 | the 49 L1 failures, 35-70% | 245 neighbourhoods, all clean (≤ 95 s per run) |
| L2 | 22, 21 | the vertex-minimal failures (§11), 20-35% | 87 clean; one run hit its cap with 24 clean, none open |
| L2 | 25 | the B-side counterexample (below), 20-35% | 20 clean |
| L2 | 25 | none (full 2QBF) | TIMEOUT, 739 rounds in 10 min, no counterexample |
| L2 | 23, 24 | random 25-literal cubes | TIMEOUT, 902 and 635 rounds, no counterexample |
| **B-side: 14 + 7 + 4** | 25 | the 49, 35% | **COUNTEREXAMPLE** after 18 clean neighbourhoods |
| B-side | 24, 23 | the 49, 35% | 19 clean |

**The B-side refinement (6,5,5) + (5,4,5) + (5,3,6) is false.**  `data/l2b-56-nopartition-1.json` is (7,5,6)-free (`./es7 check`, brute force) and has no such partition (explicit structures, two solvers).  It does have an L2 partition, re-verified by brute force, but only 255 of them; six other L1 failures counted carry 686-2705 (it is an L1 failure too).  It is the hardest colouring for L2 that we know, and its neighbourhoods are clean.  Lean: `Refuted.l2bWitness25`, `Refuted.not_pascalSplit3B`.

**The refinement lattice.**  Splitting a leaf once more gives a *weaker* statement whenever L1 holds at that leaf, and L1(4,5), L1(4,6) are verified exhaustively.  So L1 ⇒ B-side (`pascalSplit3B_of_pascalSplit`) and L2 ⇒ the four-part split 7 + 7 + 7 + 4 (`pascalSplit4_of_pascalSplit3`), both proved in Lean.  Round 2 called L2 the weakest Pascal statement whose leaves are Baek.  That was wrong: L2 is the coarsest.  Refining all the way down to cups-caps leaves gives statements whose parts of ≤ 2 points carry no condition at all, so the bottom of the lattice is about as strong as P(7,5,6) itself.  A counterexample to L2 alone would therefore not have closed the family.  What the family offers a human proof is a *rule*: a definable partition at some level of the lattice.  Truth at some level is nearly free.

## 11. Why L1 fails: a global obstruction, not a template

`analysis/l1_obstruction.py` on all 49 failures:
- **Every structure type is essential.**  Only four types can occur, since there are no red 5-paths or blue 6-paths at all: A-side blue 5-paths and (4,4)-gons, B-side red 4-paths and (3,5)-gons.  Dropping any one of them makes all 49 split (`--drop`).  The relaxed splits are lopsided: drop the A-side gons and |A| = 19; drop the B-side gons and |A| = 10.  The gon conditions are what force the 14 / 11 balance.
- **Cores are big.**  A minimal unsatisfiable set of structures has 253-380 members and touches every vertex.
- **Counting is not the reason.**  At m = 25 the bounds are tight both ways: the smallest B hitting every A-structure has 11 vertices, and so does the largest (6,4,6)-free B (likewise 14 for A).  Yet no single B does both.  At m = 23-24 there is slack in the hitting numbers.
- **No template.**  Greedy vertex deletion (two random orders each, every step re-decided) leaves vertex-minimal unsplittable sub-colourings of **21** (3), 22 (16), 23 (25) and 24 (5) vertices.  All 49 are pairwise non-isomorphic, even up to mirror.  The 21-vertex one, `data/l1-56-nosplit-m21.json`, lies 4 below the extremal size, where round 2's 300 samples at m = 22 had found nothing.

Lean: `Refuted.l1Witness25_everyTypeNeeded`, `Refuted.l1Witness21`.  **Reading.**  Nothing recurring can be scaled up into a counterexample to anything bigger.  What a correct split rule must handle is the coupling of both gon types with both path types on the whole set, which is the same global use of weak gons that §7 demanded.

## 12. The α-statistic holes (a non-Pascal attempt)

On the first diagonal, cups-caps exceeds the ETV value by exactly the cups-caps count of the gon type: `C(a+b−4, a−2) − N = C(a+b−6, a−3) = |T_{a−1,b−1}|`.  This is Vandermonde: the diagonal value is `C(n,j) + C(n,j+1) + C(n,j+2)` with `n = a+b−6`, `j = a−4`, and `C(n+2, j+2)` counts the middle term twice.  Lean: `d1N_add_holes`, proved for all a, b ≥ 4.  It suggests a proof that injects a copy of `T_{a−1,b−1}` into the slots the α-statistic misses.  `analysis/alpha_holes.py` kills the simple forms:
- **No fixed shape.**  Over all 2052 (5,4,5)-free colourings on 7 vertices, the plain view shows 26 hole patterns.  Only one is an up-set and none is a down-set of the Gale order.  At (5,6), 60 colourings show 235 patterns over the four views.  Lean: `Refuted.alphaHoles_wander`.
- **No joint bound from the two slope labellings.**  On one 7-vertex colouring the cap-start and cap-end images together cover all 10 slots.  Lean: `Refuted.alphaTwoLabellings_cover`.

Sibling check: any surviving hole argument must fail for strong gons at (4,7), where 17 strong-free points leave only 4 holes in `T_{4,7}`, one fewer than the weak bound needs.  A colouring-dependent injection is still possible, but it would be a rule in disguise, with the same burden as §13.

## 13. Split rules for L2

`analysis/l2_rules.py`, two rules:
- **Levels** (B = ends of blue 5-paths, A₂ = ends of 4-paths but not 5-paths, A₁ = the rest, or the same with starts): the path conditions hold by the junction argument, but the rule is valid on only 2 of 100 sampled colourings at m = 25 and on 0 of the 30 L1 failures there.  Lean: `levelSplits`, `Refuted.levelSplits_fail`.
- **Strip of strip** (B a Pascal strip of the (5,6) α-statistic, then A₂ a strip of the (5,5) statistic of the rest; all k, both labellings, S or mirror): valid on 91 of 100 samples and on 22 of the 30 L1 failures.  Moving one vertex afterwards repairs 5 of the other 8, and 3 need two or more.  Lean: `stripCandidatesOn`, `Refuted.strip2_fails` (its witness is itself an L1 failure).

So refinement helps the strip rule (L1 strip at (5,6): 14 of 20 exact; strip of strip: 91 of 100), but it does not make it exact, and the repairs are still needed exactly on the colourings where L1 fails.

**Round 3 verdict.**  L2 survives the targeted attack and is probably true (70%).  But the reason a split exists looks global and accidental rather than structural, and no rule is in sight.  Hand proof via a Pascal-type split: **3%**.  Not yet below 1%: the a = 4 two-step test (§9, next step) is the cheap decisive experiment, because a rule that cannot be found where the theorem is known will not be found at (5,6).


---

# Round 4 = campaign round 3 (2026-10-06)

Solver wall ≈ 10 min on ≤ 2 cores (in-process SAT sampling and CEGAR partitions, each run ≤ 10 min).  Data: `data/baek-column-2026-10-06.jsonl`; witnesses `data/baek-column-T7-anyfail-s31.json`, `data/baek-column-T8-anyfail-s{81,91}.json`, `data/baek-column-T9-anyfail-s101.json` (each with a valid partition where computed).  Tool: `analysis/baek_column.py`.

## 14. The decisive test: a split rule on Baek's column

**The statement.**  Refine the a = 4 Pascal split once more on its A side:

    T(b):  a (b,4,b)-free set = A1 + A2 + B,  A1 (b−2,4,b−2)-free,  A2 (b−2,3,b−1)-free,  B (b−1,3,b)-free.

By hand from the ETV sum: N(b,4,b) = C(b−1,2) + 1 = [C(b−3,2) + 1] + (b−3) + (b−2).  A2 and B are cup sets (all triples blue) of at most b−3 and b−2 points; A1 is Baek's rung two below.  At b = 5 the leaves are "any two points", "any two points" and "a blue triple", so T(5) is trivial and the first real case is b = 6 (4 + 3 + 4).  Lean: `PascalSplitTwo4`, `d1N_twoStep`, `pascalSplitTwo4_of_pascalSplit` (L1 on two rungs implies it) and `d1On_of_pascalSplitTwo4` (it gives Baek's bound by counting), all proved.

**Exhaustive at b = 6 is out of reach by enumeration.**  The (6,4,6)-free colourings number over 182,000 at m = 7 and over 116,000 at m = 11 after two minutes of enumeration each.  So b = 6 is sampled, like b = 7, 8, 9.

**Rule families** (each a definable family; a family passes on a colouring if some member gives a valid partition):
- *fixed2*: one α-statistic of S (cap-start or cap-end labels, S or its mirror), σ(p) = {α(p), β(p)+1}; B = {k₁ ∈ σ}, A2 = {k₂ ∈ σ} − B, all k₁ ≠ k₂ (168 members).
- *strip2*: B a Pascal strip of S, then A2 a strip of the rest's own statistic (any view, any k at each step).
- *delta2*: Baek's Δ (the leftmost point of each β-row 1..b−2) of S, then Δ of the rest, either side at each step; *baek2* is the member with Baek's own mirror choice.
- *ends2*: right or left ends of (b−1)-cups, then of (b−2)-cups in the rest.

| b | m | samples | exists | fixed2 | strip2 | delta2 | baek2 | ends2 | **any** |
|---|---|---|---|---|---|---|---|---|---|
| 6 | 7, 8, 9, 10, 11 | 1000 each | all | all | all | 70-88% | 35-64% | 12-67% | **all** |
| 7 | 13, 14, 15 | 2000 each | all | all | all | 38-52% | 17-29% | 7-16% | **all** |
| 7 | 16 | 6100 | all | 6087 | 6099 | 3818 | 2302 | 344 | **6099** |
| 7 | 16, Baek–Balko subsets | 89 | all | all | all | all | 82 | 8 | **all** |
| 8 | 22 | 1000 | all | 986 | 994 | 431 | 220 | 24 | **994** |
| 9 | 29 | 150 | all | 142 | 148 | 58 | 30 | 0 | **148** |

- **Every family fails from b = 7 on, and so does their union**, at a rate that rises with b: 1 in 6100, 6 in 1000, 2 in 150.  The statement itself held on all 18,339 samples.  Lean: `Refuted.not_twoStepRuleFamilies_7`, from the 16-vertex witness `baekT7` (its (7,4,7)-freeness is proved by the verified checker, `baekT7_free`; the rule evaluation is "by the witness", `Refuted.baekT7_rulesFail`).
- **At b = 6 the families pass only by search.**  No single member of fixed2 is valid on more than 57% of the m = 11 samples (best: cap-end labels, k₁ = 4, k₂ = 3), or 47% at b = 7, m = 16.  So even where a family is exact on samples, the "rule" is a search over about a hundred candidates, not a construction.
- **Every failure is one vertex move from valid** (the b = 7 witness and both b = 8 witnesses; `--repair`).  Same pattern as the strip rule at L1 (§6) and L2 (§13): near-misses that need ad-hoc repair, never an exact rule.
- **The strong sibling does not separate the families.**  Judged with strong gons, strip2 is valid on all 30 sampled strong-free 16-vertex colourings and on all 17 one-vertex deletions of the strong 17-vertex witness (fixed2: 30 and 15).  The families see weak and strong inputs alike below the count, so nothing in them uses weakness (§7).

**Baek's proof, read as an algorithm.**  It does produce a partition: iterating his deletion set Δ peels S into cups of sizes b−2, b−3, …, 2 plus two points, the bottom of the Pascal lattice.  But it is not a Pascal split, and the audit (`--delta-audit`) shows why:

| b | m | Δ a cup set | S − Δ has no (b−1)-cup | S − Δ has no (3,b−2)-gon | valid L1 split |
|---|---|---|---|---|---|
| 5 | 7 | 895 / 1000 | **1000** | 793 | 730 |
| 6 | 11 | 788 | **1000** | 477 | 422 |
| 7 | 16 | 660 | **1000** | 328 | 267 |

The deletion certifies exactly the cup half of the A condition (Baek's (∗∗), recorded as `Literature.baekDeltaCupFree`; 100% on every gon-free sample).  The control has teeth: with no gon condition, at full occupancy (m = 15, b = 6), S − Δ keeps the top row, a 5-cup, on 300 of 300 samples, as Cor. 4.3 predicts.  The gon half fails on 21-67% of these samples, and Δ is not even a cup set on 10-34%.  On `baekT7` both sides of Δ leave a weak (3,5)-gon (`Refuted.baekT7_deltaKeepsGon`).

This is by design.  Baek's induction hypothesis is not P(b−1,4,b−1) but his Theorem 5.10: a cups-only statement (no gon hypothesis) that a 4-cap, b-cup-free set of C(b−1,2) + 2 points contains two interweaved laced (b−1)-cups.  Gon-freeness enters exactly once, at the top, through Lemma 5.2 (two such cups force a weak gon).  So the known proof of Baek's column is not of Pascal type at all, and there is no rule in it to lift to a = 5.  Its invariant does not lift either: round 1 found a gon-free (7,5,6) colouring with seven mutually interweaved laced 5-cups (§3).

**Decision rule (set in round 3):** no definable rule on Baek's column, so the Pascal family is closed as a proof strategy, and the a = 5 lift was not attempted.

## 15. Closing: what a future hand proof would need

**Closed: the Pascal-split family as a route to a hand proof of P(7,5,6) for 2-colourings** (Maze row "the Pascal-split family as the route to a human proof of P(7,5,6)", `HumanP756.lean`).  Its truth is cheap, since the bottom of the refinement lattice is about as strong as the theorem (§10).  What it could offer a human proof is a rule, and four rounds found none: not at L1 (24 rules, §6), not at L2 (§13), and not on Baek's column where the theorem is known (§14).  The failures look the same at every level: definable partitions that nearly work, plus one or two vertex moves on rare colourings, with no recurring template behind them (§11).  Estimate 0.5%.

A future proof would need:
1. **A positive structure X in the gon-agnostic world that forces a weak (4, b−1)-gon**, the role Baek's interweaved laced cups play through Lemma 5.2.  X must involve caps, since interweaved laced cups alone do not force the gon at a = 5 (§3).  It must also use weakness, with the cap and cup sharing interior vertices, because the strong (7,4,7) is false (§7).
2. **An induction that finds X above the bound**, by a deletion that preserves it (the role of Δ and Theorem 5.10).  The deletion need not leave a gon-free set, and Baek's does not.
3. **The global coupling of §11**: every structure type is essential and the obstructions to splitting use all vertices, so X has to tie together both path types and the single gon type across the whole set.  No partition rule tested in four rounds does this.

Baek's own Conjecture 5 (k mutually interweaved laced cups at C(b−1,2) + k points) is the a = 4 version of item 2.  No candidate for X at a = 5 is in view, so the overall hand-proof estimate is 0.7% (§9), below the mandate's 1% threshold.  P(7,5,6) for 2-colourings itself stays at 67%, and the SAT result for point sets (Run 1) is unaffected.
