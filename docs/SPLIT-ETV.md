# Split ETV for all (k,a,b): already a theorem (Baek–Balko Thm 4/6)

**Question (2026-10-06).**  Baek–Balko prove ES_split(k) = 2^(k−2)+1 for every k.  Does their method give the ETV refinement for split gons: every N(k,a,b)+1 points contain a split k-gon, an a-cap or a b-cup, for every triplet?

**Verdict: yes, and they state it.**  Baek–Balko (SoCG 2025, `~/personal/papers/baek-balko-2025-erdos-szekeres-signotopes.pdf`), Theorem 4 (point sets) and Theorem 6 (arbitrary 2-colourings of triples) give, for every (a,u,k) ∈ T = {a,u ≥ 2, max(a,u) ≤ k ≤ a+u−2}:

  ES_split(a,u,k) = C_split(a,u,k) = 1 + Σ_{i=k−a+2}^{u} C(k−2, i−2).

Theorem 3 (ES_split(k) = 2^(k−2)+1) is the corollary a = u = k.  Novelty of the split-ETV statement: **none**.

## 1. Their sum is our threshold

Put j = i−2: Σ_{j=k−a}^{u−2} C(k−2, j).  Then j ↦ k−2−j (symmetry of C(k−2,·)) gives Σ_{i=k−u}^{a−2} C(k−2, i) = N(k,a,u), the ETV value with b = u (`es7 threshold`, Lean `etvThreshold`).  Their set T is our `IsTriplet`.  Lean: `Abstract.Literature.baekBalkoSplit`, `Abstract.splitETV`.

## 2. The proof (Lemma 10), and why it is split-only

A split k-gon is a red (cap) path and a blue (cup) path sharing their **rightmost** vertex, with α + β = k+2 vertices.

1. For u < v let D(u,v) = (n_r−1, n_b−1), where n_r and n_b are the longest red and blue paths ending in the pair (u,v).  With no a-cap and no b-cup, D(u,v) ∈ [a−2]×[b−2].
2. D(v) is the down-closure of {D(u,v) : u < v}, a down-set in [a−2]×[b−2].  Its bounding box r×s has r+s ≤ k−1.  Otherwise a red path with r+1 vertices and a blue path with s+1 vertices both end at v, and r+s+2 ≥ k+2, which is a split k-gon after trimming from the left.
3. v ↦ D(v) is injective.  If D(u) = D(v) for u < v, then D(u,v) ⪯ D(t,u) for some t < u.  The triple (t,u,v) extends a path, so it strictly increases one coordinate: a contradiction.
4. So N ≤ #{down-sets in [a−2]×[b−2] with bounding box r+s ≤ k−1}, and Lemma 9 says that count is the ETV sum (its proof is omitted in the SoCG version.  Hand check at (4,4,4): of the 6 partitions in a 2×2 box, (0,0), (1,0), (1,1), (2,0) have r+s ≤ 3, giving 4 = N(4,4,4)).

Every step uses only path statistics **ending at v**.  This is where the method stops short of convex gons.  A convex (weak) k-gon needs the cap and the cup to share their *left* endpoint too.  No per-vertex invariant of right-ending paths sees the left endpoint.  Indexing by (start, end) pairs multiplies the domain, and the injection count no longer closes.  Baek–Balko Thm 7 shows that no repair of this kind can work for 2-colourings (C_weak(7) > 33).  Our 33-vertex witness (`docs/LOCALITY.md`) shows that adding the consecutive-quadruple (3-local) signotope axioms does not help either.  So the break is at step 2 with "rightmost" replaced by "both endpoints", and it is a real break, not a gap in the write-up.

## 3. Known-answer checks with the encoder

`./es7 solve K A B N --gon split --sym none --sig none` forbids split gons (end-indexed chain aggregates A_t(e), clause ¬Acap_α(e) ∨ ¬Acup_β(e) for each type).  The mirror turns a shared right end into a shared left end, so `--gon split` refuses the mirror break.  The checker tests "longest red path ending at e + longest blue path ending at e ≥ k+2".

| Rung | n = N (expect SAT, Thm 6 lower bound) | n = N+1 (expect UNSAT, Thm 6) |
|---|---|---|
| (4,4,4) | 4: SAT ✔ | 5: UNSAT ✔ |
| (5,4,5) | 7: SAT ✔ | 8: UNSAT ✔ |
| (5,5,5) | 8: SAT ✔ | 9: UNSAT ✔ |
| (6,4,6) | 11: SAT ✔ | 12: UNSAT ✔ |
| (6,5,6) | 15: SAT ✔ | 16: UNSAT 3.4 s ✔ |
| (6,6,6) | 16: SAT ✔ | 17: UNSAT 120 s ✔ (not in the suite: too slow) |

All in `tests/test_locality.py` except (6,6,6).  CDCL needs 120 s for what Lemma 10 proves in a paragraph.

## 4. Prior-art check

- The statement is in the source itself (Thm 4/6, p. 13:3-4).
- `papers followups` on the SoCG DOI and on the JCTA version (doi:10.1016/j.jcta.2026.106195): 0 citing papers.  On Baek 2206.04260: only BB's JCTA version and Damásdi–Dong–Scheucher 2023 (saturation).

## 5. What is left that might be new

The split side is closed.  The open content is entirely the shared left endpoint, i.e. the weak/convex statement.  That splits into two Lean nodes:
- `Abstract.Open.absP_7_5_6_twoColouring`: does P(7,5,6) hold for arbitrary 2-colourings?  If yes, a Lemma-10-style argument for convex gons might exist at that rung;
- `Abstract.Open.firstAbstractFailure`: the first k = 7 rung whose 2-colouring version fails.  Above it, any proof must use span-≥4 signotope axioms.
