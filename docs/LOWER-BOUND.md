# Pricing: the Erdős–Szekeres lower bound in Lean

**Target.**  For every n ≥ 3 there are 2^(n-2) points in ℝ², no three collinear, with no n points in convex position, so f(n) ≥ 2^(n-2) + 1 (Erdős–Szekeres 1960/61).  Lean statement: `ES7Ladder.Literature.esLowerBound` (`lean/ES7Ladder/Literature.lean`).  Wiring and the formal-conjectures shape: `lean/ES7Ladder/LowerBound.lean`.  Pricing only, nothing proved about the construction yet.

**Verdict.**  Not formalized anywhere I can see.  It is elementary: an explicit construction plus slope inequalities plus one easy convex-hull lemma.  **About 1,300-2,000 lines, 8-14 Opus/low laps, 2-4 treadmill days** by either route below (50% confidence in the range; nothing here needs missing mathlib theory).  The riskiest step is the inter-cluster slope bounds, which is exactly where the 1961 proof had errors.  ⚠️ Against formal-conjectures' definitions the lower half of `ersz_bounds` **also needs an upper bound**, because their `f` is a `Nat` `sInf` and `sInf ∅ = 0` (`LowerBound.nonempty_of_le_esNumber`).  So the natural package is lower bound + the 1935 cups-caps upper bound, about +4-7 laps, and much of that floor already exists combinatorially in lean-pool (below).

## 1. Prior art (searched 2026-10-06)

| Where | Instrument | Control (known answer the instrument must see) | Result |
|---|---|---|---|
| mathlib | known | `Theorems100.erdos_szekeres` is the monotone-subsequence theorem | not this |
| formal-conjectures `origin/main` (fetched today) | `git show`, `git grep` | `ErdosProblems/107.lean` found | `variants.ersz_bounds` is `sorry`; `nonempty_cardSet` (the 1935 existence) is `sorry` too.  `Wikipedia/HappyEndingProblem.lean` only points at 107 |
| formal-conjectures open PRs | `gh pr list --state open --limit 500 --json files`, filtered on paths matching 107 | the filter returns the chore PRs that touch every file | Only **#5282** (Scheucher, open since 2026-09-05) touches 107: it redefines `ConvexIndep` as the d-generic `ConvexPos (d := 2)` (equivalent, but an adapter that unfolds the old def would break).  No proof of either bound.  Closed #2651/#3173 were loophole non-proofs (per caller) |
| Lean package mirror `~/src/reservoir` | `rg` for happy-ending / `HasConvexNGon` / `ConvexIndep` / cups-caps / `NCup` | finds formal-conjectures' `HasConvexNGon` | **lean-pool** `LeanPool/ErdosTuzaValtr/` (Jineon Baek, Lean v4.35.0-rc3, ~3,000 lines): Baek's P(n,4,n) theorem `ErdosTuzaValtr.main` and the **cups-caps theorem `Config.cap_cup`**, both on an abstract `Config` (a decidable ternary "cup" relation on a linear order).  No ℝ² bridge and no lower-bound construction.  Nothing else |
| EmptyHexagonLean (clone, v4.7.0) | read | | `gon_lower_bound`: a verified checker (`holeCheck` + `native_decide`) that an explicit integer point list has no convex k-gon.  Used for f(3..6) only, per instance, never for general n |
| Isabelle AFP (mirror-afp-devel, 1,040 entry abstracts) | grep of `metadata/entries/*.toml` for Szekeres / happy ending / convex polygon / convex position / cups | `Diagonal_Ramsey` abstract cites "Erdős and Szekeres … R(k) ≤ 4^k": found | no hit.  Abstract-tier only, not full text |
| Isabelle outside AFP | web | Marić, JAR 62 (2019) found | upper bound f(6) ≤ 17 via a verified SAT encoding; per its abstract no lower-bound construction and no general n |
| Coq/Rocq, HOL | web search | monotone ES in Coq (arXiv 1703.10977) found | no convex-position ES |
| Lean Zulip | `zulip-ro search/grep` "happy ending", "Erdős–Szekeres", "Szekeres", "convex position", "convex polygon" | Mehta's monotone-ES file is found | no hit.  ⚠️ The mirror keeps about a year: "empty hexagon" does **not** find the 2024 EmptyHexagon thread, so silence here is weak evidence |

## 2. The construction

Sources: the original (`~/personal/papers/erdos-szekeres-1961-extremum-problems-elementary-geometry.pdf`, Rényi archive scan, §2, pp. 54-57), Morris–Soltan's survey §2.3 (`~/personal/papers/morris-soltan-2000-erdos-szekeres-survey.pdf`), and Baek–Balko §4 (`baek-balko-2025-erdos-szekeres-signotopes.pdf`).  Morris–Soltan: the 1961 proof had "some inaccuracies" corrected by Kalbfleisch–Stanton, Utilitas Math. 47 (1995) 235-245 (not read; Trevor's Cornell access, or MR 96b:52016).

In vertex counts (an a-cap has a points):

1. **Cups-caps extremal sets T(a,b)**: C(a+b-4, a-2) points, distinct x, no a-cap, no b-cup.  If a = 2 or b = 2, a single point.  Otherwise T(a,b) = T(a-1,b) ∪ (T(a,b-1) placed to its right and **"deep above"** it): every point of the right part lies above every line through two left points, and every left point lies below every line through two right points.  A cap meeting both parts has only one left point; a cup meeting both has only one right point; induct.  **1961 is explicit**: S_kl = {(x, g_kl(x)) : x = 1..C(k+l-2,k-1)} with g_kl defined by recursion (a), (b) and an explicit shift c_kl = max of two products, all integers and all slopes positive (1961 counts chain *length* in edges, so S_kl = T(k+1, l+1)).
2. **Clusters.**  For i = 0..n-2 take T_i = T(i+2, n-i), with C(n-2, i) points, so 2^(n-2) in total.  Place the clusters along a "cap-shaped" chain of far-apart positions, each cluster with internal slopes in one sign/range and every chord between clusters in a different range.  1961: S_1 = S_{1,n-1} = {(1,0)}, then each next cluster is the next S translated by (Σ (n-i)a_i, -Σ a_i) with explicit integers a_k.  Internal slopes are positive; chords between clusters k < l have slope in (-1/(n-l+½), -1/(n-k+½)), so the cluster chain is a cap.  Morris–Soltan do the same with small copies near the unit circle at angles π/4 - iπ/(2(n-2)).  Baek–Balko sort clusters by y with each "deep below" the next.
3. **No n-gon.**  Let Y be in convex position, and let k ≤ l be the first and last clusters it meets.  If k < l: Y ∩ T_k is a cap (≤ k+1 points), Y ∩ T_l is a cup (≤ n-l-1), and each middle cluster holds at most 1 point, so |Y| ≤ n-1.  If k = l: convex Y splits into a cap and a cup sharing both ends, so |Y| ≤ (k+1) + (n-k-1) - 2 = n-2.

**What I noticed reading the 1961 text** (relevant because a Lean proof must pick an exact version):

- The printed recursion is "S_{k+1} = S_{k,n-k} + (…)".  The a_k formula (it uses g_{k,n-k} and g_{k+1,n-k-1}) and the final count k_1 + (k_r - k_1 - 1) + (n - k_r) = n - 1 both fit S_{k+1,n-k-1}.  I read it as a misprint (85%).  Both readings have 2^(n-2) points.
- The single-cluster case (k = l above) is not argued in the text as I read it; Morris–Soltan treat it.
- "P_1 must form a concave sequence" is asserted in one sentence.  That sentence is the whole geometric content of step 3.

**Every claim in step 3 is one lemma.**  For x-sorted points, if m lies vertically between segment [p₁,p₂] and segment [q₁,q₂] and both segments span x(m), then m ∈ conv{p₁,p₂,q₁,q₂}; triangles are the case p₁ = q₁.  Instances:

- two points a < b in a middle cluster plus p, q in outer clusters: a lies above pq (the cluster chain is a cap) and below pb (pa has slope < 0 < slope ab), so a ∈ conv{p,b,q};
- a cup a<b<c in T_k plus a later point q: b ∈ conv{a,c,q};
- symmetrically for a cap in T_l;
- k = l: a point of the upper part that breaks the cap lies between [L,R] and a chord.

Only this **easy** direction (a point in a triangle or quadrilateral is in the hull, so not convex position) is needed.  The hard direction (no point in any triangle ⇒ convex position, Carathéodory) is needed only for upper bounds.

**The "sufficiently" steps (the cost drivers):**

1. "Deep above" placement of T(a,b-1) relative to T(a-1,b): explicit in 1961 via c_kl.
2. Clusters "small enough / far enough", so that every chord between clusters is steeper (or of opposite sign) than every slope inside a cluster, and every middle cluster lies strictly above every chord joining an earlier cluster to a later one.  1961 does this with a_k and the two displayed slope inequalities on p. 56.  **This is the risky arithmetic**, and the likely site of the 1961 inaccuracies.
3. General position: a no-op here.  Every orientation is a strict slope comparison already forced by 1-2, so there is no perturbation step.
4. Distinct x: free, since we choose the coordinates.

## 3. Price

Lines are proof-bearing Lean.  Laps assume Opus/low at roughly 150-250 lines per lap for convex-hull geometry and 250-400 for slope arithmetic and list combinatorics (calibration: a 521-line Weyl-criterion file in one lap, `normal-numbers`, 2026-09-19).

### Route E: explicit coordinates (the 1961 route, with our own constants)

Every point has explicit rational (or integer) coordinates and every orientation is a slope comparison, so there are no limits.  Use 1961's *shape* and pick constants we can prove (e.g. a_k a large power of a bound M that dominates the cluster diameter and max slope), not the printed ones.

| # | Lemma group | Lines | Laps |
|---|---|---|---|
| E1 | slope API on x-sorted triples: `det3 > 0 ↔ slope pq < slope qr`, translation/positive-scaling invariance, general position from strict slope gaps | 150 | 0.5 |
| E2 | cap/cup as x-sorted lists with monotone consecutive slopes (lean-pool `Config` style), sublist/append API | 200 | 1 |
| E3 | **vertical-segment hull lemma** ⇒ `¬ ConvexPosition` | 120 | 0.5-1 |
| E4 | T(a,b): explicit recursion (`g`, `c`), distinct x, positive slopes, the deep-above property, no a-cap/b-cup by induction | 350-450 | 1.5-2 |
| E5 | clusters: the a_k constants, disjoint x-ranges, the chord-slope bounds, "middle above chord" | 300-500 | 2-3 |
| E6 | no n-gon: case split k < l / k = l, the cap-and-cup split for k = l, counting via Σ |Y ∩ T_i| | 300-400 | 1.5-2 |
| E7 | card = 2^(n-2) (`Nat.sum_range_choose`), injectivity, assembly into `esLowerBound` | 80 | 0.5 |
| | **total** | **1,500-1,900** | **8-11 (+2 slack)** |

Known-answer control before any Lean: a Python exact-rational generator + checker for n ≤ 8 (2^(n-2) ≤ 64 points; brute-force convex-position test).  It catches wrong constants in an hour instead of a lap.  This is the cheap insurance against the 1961-errata risk.

### Route L: abstract order type + limit realization

1. **Combinatorics**: define the construction's orientation pattern on an abstract index set (a `Config` à la lean-pool, or Baek–Balko's down-set colouring χ from Lemma 11) and prove "no abstract n-gon" purely combinatorially.  Decidable, so `decide` on n ≤ 6 is a free control.
2. **Realization**: one gluing lemma, "if A and B realize their patterns, then ∀ᶠ ε in 𝓝[>] 0 the ε-scaled copies placed at u, v realize the glued pattern".  Each mixed-triple orientation tends to a nonzero limit (`Filter.eventually_all_finset`, continuity of `det3`).
3. Bridge: the same easy hull lemma (E3).

About 600-900 (combinatorics) + 400-600 (Filter realization) + 150 (bridge) + 80 (assembly) = **1,300-1,750 lines, 8-12 laps**.  Risk: Filter bookkeeping over recursively built Finsets; the combinatorial half is low-risk.  Advantage: the realization lemma is reusable for any cluster construction (Valtr's, the ETV lower bound), and the combinatorial half can be checked by machine for small n.

**Recommendation: Route E** (60%).  It is closer to the source, has no Filter layer, and is testable in Python first.  Switch to L if the E5 inequalities fight back for more than 2 laps.  Either way, the ETV lower bound (`Literature.etvLowerBound`) is the same construction restricted to a contiguous sub-range of the clusters (Valtr's construction, Baek–Balko §4) plus a cap/cup count, guessed at +2-3 laps (50%).

### Route 0: per-n by checker (control, not the target)

For fixed n, an explicit integer list plus a verified "no convex k-gon" checker gives f(n) ≥ 2^(n-2)+1 by `native_decide`.  EmptyHexagonLean already does this for f(6) ≥ 17 (`gon_lower_bound`), and its soundness needs only the easy hull direction.  Porting it from v4.7.0, or writing a small checker on E1-E3, is 2-4 laps.  It would then also certify the k = 7 ETV **lower** bounds per rung (P(7,5,6) needs a 25-point set), which makes `Ladder.lean`'s known rungs less conditional.

### Which definitions

State the core against **ours** (`ES7Ladder`: `ℝ × ℝ`, `det3`, `DistinctX`, `ConvexPosition`), which fits the ETV generalization and `Basic.lean`'s API.  Bridge to formal-conjectures' `Erdos107.f` (`EuclideanSpace ℝ (Fin 2)`, `Collinear`, `ConvexIndep`) in a thin adapter: a linear equiv `ℝ × ℝ ≃ ℝ²` (convexHull commutes), plus `Collinear ℝ {p,q,r} ↔ det3 = 0`.  About 150-250 lines, 1 lap.  `LowerBound.esNumber` already transcribes their `f` to `ℝ × ℝ` and proves the conditional adapter `le_esNumber`.  Caveats:

- formal-conjectures is on v4.33.1 and we are on v4.34.0, so a direct `require` needs a pin bump on one side;
- #5282 would change their `ConvexIndep` unfolding;
- there are no formal-conjectures PRs per standing rules, so the adapter's value is that the statement *matches* theirs, not upstreaming.

## 4. Upper-bound lens (Trevor: "keep an eye on how the formalization of 6 might hint toward n on the upper bound")

f(n) ≤ 2^(n-2)+1 for all n **is** the open Erdős–Szekeres conjecture.  The formalizable general upper bounds are: ES 1935 cups-caps C(2n-4,n-2)+1; Tóth–Valtr C(2n-5,n-3)+2 (a projective map plus cups-caps, Morris–Soltan Thm 2.4); and the asymptotic Suk 2017 2^(n+o(n)) and HMPT 2020 2^(n+O(√(n log n))).

**(a) What in EmptyHexagonLean is k-generic.**
- Generic in k: `gonNumber`, `HasConvexKGon`, `σHasConvexKGon_iff_HasConvexKGon` (convex position ⇔ "no point in an orientation-defined triangle", for any k, general position), `symmetry_breaking` (canonical form for any point list), the verified encoder `gonCNF k rlen`, `gon_theorem` (UNSAT of `gonCNF k (r+2)` ⇒ `gonNumber k ≤ r+3`), and `gon_lower_bound` (checker, any r).
- Hexagon- or instance-specific: `hexagonCNF`, `hole_6_theorem'` (the empty-hexagon encoding and its lemmas), and the per-instance `axiom unsat_kgon_cnf` facts.  Their `gonNumber` is an `ENat` `sInf`, so their lower bounds never need nonemptiness, unlike formal-conjectures' `Nat` version.

**(b) Synergy with the lower bound: the main payoff.**  Shared infrastructure: E1 slopes/orientation, E2 cap/cup chains, and the ℝ×ℝ ↔ ℝ² adapter.

- Cups-caps 1935 is a 2-colouring argument, and lean-pool's `Config.cap_cup` already proves it abstractly (~160 lines).
- What is missing is the geometric bridge:
  - (i) the `Config` of an x-sorted point set (`Cup3 := det3 > 0`);
  - (ii) "a cap (or cup) is in convex position": the **other** direction from the lower bound's lemma, by a supporting line with all other points strictly on one side, ~150-250 lines;
  - (iii) for formal-conjectures' defs, no distinct-x hypothesis: rotate by a generic direction, or use lex order, ~150-300 lines;
  - (iv) for our `IsCap` (graph of a concave function), the piecewise-linear interpolation, ~150-250 lines.
- So: **lower + 1935 upper = all of `ersz_bounds` + `nonempty_cardSet`, about 12-20 laps total.**  The same bridge also discharges our `Literature.capCup`; `Literature.baek2022` additionally needs (v) "cap and cup sharing both ends ⇒ convex position" to read lean-pool's combinatorial `NGon` geometrically (~200 lines).
- Dependency note: lean-pool is v4.35.0-rc3 and a monolithic pool; per the never-vendor rule, either `require` a fork at a SHA (version alignment first) or re-prove `cap_cup` on our own chains (~200-300 lines; short enough that re-proving beats the dependency, 65%).

**(c) Does the k=6 route suggest a non-SAT route for general n?  Honestly, no.**

- SAT is per-k by nature.  Symmetry breaking and the canonical form shrink the search; they are not arguments.
- What the k=6 work does fix is the right *level of abstraction*.  Cups-caps is valid for arbitrary 2-colourings of triples, which is exactly why it stops at C(2n-4,n-2): Balko–Valtr (C_strong(7) > 33) and Baek–Balko (C_weak(7) > 33) show the 2-colouring version of the conjecture is false at n = 7.  So any proof reaching 2^(n-2)+1 must use at least signotope (pseudoline) axioms, and EHL's σ layer (signotope clauses + `σHasConvexKGon_iff`) is that interface.
- Whether signotopes suffice is the open Goodman–Pollack-type question (Baek–Balko found no counterexample).
- Speculation (20%): Baek–Balko prove ES for "decomposable" sets, a class containing the extremal constructions.  A Lean development of that theorem would be a genuinely new-to-Lean general-n upper bound on a structured class, sitting on the same cap/cup/deep-below infrastructure.
- Suk/HMPT are much heavier: positive-fraction ES, Dilworth, cups-caps, and a partition argument.  Unpriced; guessed at an order of magnitude above this document (25%).
