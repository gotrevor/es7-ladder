/-
Copyright (c) 2026 Trevor Morris. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Trevor Morris
-/
import Mathlib

/-!
# The Erdős–Tuza–Valtr statements `P k a b n`

Points are elements of `ℝ × ℝ` (first coordinate = `x`).  Following Erdős–Tuza–Valtr and
Baek (arXiv 2206.04260, Def. 1.2-1.4) and Baek–Balko (SoCG 2025, §1), a finite point set is
in *general position* if no three of its points are collinear, and the ETV statements are made
for point sets whose `x`-coordinates are pairwise distinct (Baek, p. 1 and footnote 1; caps and
cups are direction-dependent, so this hypothesis is part of the statement, not a normalisation).

* an `a`-cap is `a` points on the graph of a concave function `ℝ → ℝ`;
* a `b`-cup is `b` points on the graph of a convex function `ℝ → ℝ`;
* a convex `k`-gon is `k` points in convex position (none lies in the convex hull of the others).

`P k a b n` says that every such set of `n` points contains a convex `k`-gon, an `a`-cap or a
`b`-cup.  The ETV conjecture says the least such `n` is `etvThreshold k a b`.
-/

namespace ES7Ladder

/-- Twice the signed area of the triangle `p q r`; zero iff the three points are collinear. -/
def det3 (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

/-- No three distinct points of `S` are collinear. -/
def GeneralPosition (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → det3 p q r ≠ 0

/-- The points of `S` have pairwise distinct `x`-coordinates. -/
def DistinctX (S : Finset (ℝ × ℝ)) : Prop :=
  Set.InjOn Prod.fst (S : Set (ℝ × ℝ))

/-- `C` lies on the graph of a concave function (a cap). -/
def IsCap (C : Finset (ℝ × ℝ)) : Prop :=
  ∃ f : ℝ → ℝ, ConcaveOn ℝ Set.univ f ∧ ∀ p ∈ C, p.2 = f p.1

/-- `C` lies on the graph of a convex function (a cup). -/
def IsCup (C : Finset (ℝ × ℝ)) : Prop :=
  ∃ f : ℝ → ℝ, ConvexOn ℝ Set.univ f ∧ ∀ p ∈ C, p.2 = f p.1

/-- `Q` is in convex position: no point of `Q` lies in the convex hull of the others. -/
def ConvexPosition (Q : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ Q, p ∉ convexHull ℝ ((Q.erase p : Finset (ℝ × ℝ)) : Set (ℝ × ℝ))

/-- `S` contains an `a`-cap. -/
def HasCap (S : Finset (ℝ × ℝ)) (a : ℕ) : Prop :=
  ∃ C ⊆ S, C.card = a ∧ IsCap C

/-- `S` contains a `b`-cup. -/
def HasCup (S : Finset (ℝ × ℝ)) (b : ℕ) : Prop :=
  ∃ C ⊆ S, C.card = b ∧ IsCup C

/-- `S` contains `k` points in convex position (a convex `k`-gon). -/
def HasConvexGon (S : Finset (ℝ × ℝ)) (k : ℕ) : Prop :=
  ∃ Q ⊆ S, Q.card = k ∧ ConvexPosition Q

/-- **`P k a b n`**: every set of `n` points in general position with distinct `x`-coordinates
contains a convex `k`-gon, an `a`-cap or a `b`-cup.  (Baek writes `P(n,a,b)` for the full
equality `N(n,a,b) = ∑ …`; since the matching lower-bound constructions are known, see
`Literature.etv_lowerBound`, the content of that equality is `P k a b (etvThreshold k a b)`.) -/
def P (k a b n : ℕ) : Prop :=
  ∀ S : Finset (ℝ × ℝ), S.card = n → GeneralPosition S → DistinctX S →
    HasConvexGon S k ∨ HasCap S a ∨ HasCup S b

/-- The conjectured ETV threshold `N(k,a,b) + 1`, where
`N(k,a,b) = ∑_{i = k-b}^{a-2} C(k-2, i)` (Baek, Conjecture 2; equivalently Baek–Balko (2) after
`i ↦ k-2-i`).  Meaningful for ETV *triplets* `2 ≤ a, b ≤ k ≤ a + b - 2`. -/
def etvThreshold (k a b : ℕ) : ℕ :=
  (∑ i ∈ Finset.Icc (k - b) (a - 2), (k - 2).choose i) + 1

/-- An ETV triplet (Baek, Def. 1.3; Baek–Balko's set `T`). -/
def IsTriplet (k a b : ℕ) : Prop :=
  2 ≤ a ∧ 2 ≤ b ∧ a ≤ k ∧ b ≤ k ∧ k ≤ a + b - 2

/-! ### Sanity checks of the threshold function (values worked by hand in `docs/PLAN.md` §9) -/

-- k = 7: C(5, i) = 1, 5, 10, 10, 5, 1 for i = 0..5.
example : etvThreshold 7 5 6 = 26 := by decide   -- 5 + 10 + 10 + 1
example : etvThreshold 7 6 5 = 26 := by decide   -- 10 + 10 + 5 + 1
example : etvThreshold 7 5 7 = 27 := by decide   -- 1 + 5 + 10 + 10 + 1
example : etvThreshold 7 6 6 = 31 := by decide   -- 5 + 10 + 10 + 5 + 1
example : etvThreshold 7 6 7 = 32 := by decide
example : etvThreshold 7 7 7 = 33 := by decide   -- 2^5 + 1, Erdős–Szekeres for k = 7
example : etvThreshold 7 4 7 = 17 := by decide   -- Baek's P(n,4,n) at n = 7
example : etvThreshold 7 5 5 = 21 := by decide   -- = C(6,3) + 1, cups-caps
example : etvThreshold 7 4 5 = 11 := by decide   -- = C(5,2) + 1, cups-caps
example : etvThreshold 7 5 4 = 11 := by decide
example : etvThreshold 7 4 6 = 16 := by decide   -- = C(6,2) + 1, cups-caps
example : etvThreshold 7 6 4 = 16 := by decide
example : etvThreshold 7 7 4 = 17 := by decide
example : etvThreshold 7 7 5 = 27 := by decide
example : etvThreshold 7 7 6 = 32 := by decide
example : etvThreshold 6 6 6 = 17 := by decide   -- Szekeres–Peters
example : etvThreshold 6 5 6 = 16 := by decide

/-! ### Sanity checks of the geometric definitions on three points -/

/-- The tent `(0,0), (1,1), (2,0)` is a 3-cap: it lies on the concave `x ↦ 2x - x²`. -/
example : HasCap {((0 : ℝ), (0 : ℝ)), (1, 1), (2, 0)} 3 := by
  refine ⟨_, subset_rfl, ?_, fun x => 2 * x - x ^ 2, ?_, ?_⟩
  · rw [Finset.card_eq_three]
    exact ⟨_, _, _, by norm_num, by norm_num, by norm_num, rfl⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num

/-- The valley `(0,0), (1,-1), (2,0)` is a 3-cup: it lies on the convex `x ↦ x² - 2x`. -/
example : HasCup {((0 : ℝ), (0 : ℝ)), (1, -1), (2, 0)} 3 := by
  refine ⟨_, subset_rfl, ?_, fun x => x ^ 2 - 2 * x, ?_, ?_⟩
  · rw [Finset.card_eq_three]
    exact ⟨_, _, _, by norm_num, by norm_num, by norm_num, rfl⟩
  · refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> norm_num

/-- Teeth for `IsCap`: the valley is not a cap (a concave `f` with `f 0 = f 2 = 0` has
`f 1 ≥ 0 > -1`). -/
example : ¬ IsCap {((0 : ℝ), (0 : ℝ)), (1, -1), (2, 0)} := by
  rintro ⟨f, hf, hC⟩
  have h0 := hC (0, 0) (by simp)
  have h1 := hC (1, -1) (by simp)
  have h2 := hC (2, 0) (by simp)
  have := hf.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 : ℝ)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at this h0 h1 h2
  norm_num at this
  linarith

/-- The tent is in general position (its three points are not collinear). -/
example : GeneralPosition {((0 : ℝ), (0 : ℝ)), (1, 1), (2, 0)} := by
  intro p hp q hq r hr hpq hpr hqr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;> simp_all [det3]

/-- Three collinear points are *not* in general position (teeth for `GeneralPosition`). -/
example : ¬ GeneralPosition {((0 : ℝ), (0 : ℝ)), (1, 1), (2, 2)} := by
  intro h
  exact h (0, 0) (by simp) (1, 1) (by simp) (2, 2) (by simp) (by simp) (by simp) (by simp)
    (by simp [det3])

/-! ### Elementary structure of `P` -/

/-- More points only help: `P` at `n` gives `P` at every `m ≥ n` (pass to an `n`-subset;
general position and distinct `x` are inherited). -/
theorem P.mono_n {k a b n m : ℕ} (h : P k a b n) (hnm : n ≤ m) : P k a b m := by
  intro S hS hgp hx
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (s := S) (hS ▸ hnm)
  have hgpT : GeneralPosition T := fun p hp q hq r hr => hgp p (hTS hp) q (hTS hq) r (hTS hr)
  have hxT : DistinctX T := hx.mono (by exact_mod_cast hTS)
  rcases h T hT hgpT hxT with ⟨Q, hQ, h1, h2⟩ | ⟨C, hC, h1, h2⟩ | ⟨C, hC, h1, h2⟩
  · exact Or.inl ⟨Q, hQ.trans hTS, h1, h2⟩
  · exact Or.inr (Or.inl ⟨C, hC.trans hTS, h1, h2⟩)
  · exact Or.inr (Or.inr ⟨C, hC.trans hTS, h1, h2⟩)

/-- A subset of a cap is a cap. -/
theorem IsCap.mono {C D : Finset (ℝ × ℝ)} (h : IsCap C) (hDC : D ⊆ C) : IsCap D := by
  obtain ⟨f, hf, hC⟩ := h
  exact ⟨f, hf, fun p hp => hC p (hDC hp)⟩

/-- A subset of a cup is a cup. -/
theorem IsCup.mono {C D : Finset (ℝ × ℝ)} (h : IsCup C) (hDC : D ⊆ C) : IsCup D := by
  obtain ⟨f, hf, hC⟩ := h
  exact ⟨f, hf, fun p hp => hC p (hDC hp)⟩

theorem HasCap.mono {S : Finset (ℝ × ℝ)} {a a' : ℕ} (h : HasCap S a') (ha : a ≤ a') :
    HasCap S a := by
  obtain ⟨C, hCS, hC, hcap⟩ := h
  obtain ⟨D, hDC, hD⟩ := Finset.exists_subset_card_eq (s := C) (hC ▸ ha)
  exact ⟨D, hDC.trans hCS, hD, hcap.mono hDC⟩

theorem HasCup.mono {S : Finset (ℝ × ℝ)} {b b' : ℕ} (h : HasCup S b') (hb : b ≤ b') :
    HasCup S b := by
  obtain ⟨C, hCS, hC, hcup⟩ := h
  obtain ⟨D, hDC, hD⟩ := Finset.exists_subset_card_eq (s := C) (hC ▸ hb)
  exact ⟨D, hDC.trans hCS, hD, hcup.mono hDC⟩

/-- The trivial direction at a FIXED `n`: forbidding longer caps/cups is the stronger
statement, `P k a' b' n → P k a b n` for `a ≤ a'`, `b ≤ b'`.  ETV's Theorem 1.5 is the
non-trivial companion that moves the threshold down as well (`Literature.etv_monotone`). -/
theorem P.anti_ab {k a b a' b' n : ℕ} (h : P k a' b' n) (ha : a ≤ a') (hb : b ≤ b') :
    P k a b n := by
  intro S hS hgp hx
  rcases h S hS hgp hx with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (h.mono ha))
  · exact Or.inr (Or.inr (h.mono hb))

/-- The reflection `(x, y) ↦ (x, -y)` as a linear map. -/
def flipL : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1, -p.2)
  map_add' p q := by ext <;> simp [add_comm]
  map_smul' c p := by ext <;> simp

@[simp] lemma flipL_apply (p : ℝ × ℝ) : flipL p = (p.1, -p.2) := rfl

lemma flipL_flipL (p : ℝ × ℝ) : flipL (flipL p) = p := by simp

lemma flipL_injective : Function.Injective flipL := fun p q h => by
  simpa using congrArg flipL h

lemma subset_image_flipL {Q S : Finset (ℝ × ℝ)} (h : Q ⊆ S.image flipL) : Q.image flipL ⊆ S := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (h hq)
  simpa using hr

lemma GeneralPosition.image_flipL {S : Finset (ℝ × ℝ)} (h : GeneralPosition S) :
    GeneralPosition (S.image flipL) := by
  intro p hp q hq r hr hpq hpr hqr
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hq
  obtain ⟨r', hr', rfl⟩ := Finset.mem_image.1 hr
  have := h p' hp' q' hq' r' hr' (fun e => hpq (by rw [e])) (fun e => hpr (by rw [e]))
    (fun e => hqr (by rw [e]))
  simp only [det3, flipL_apply] at this ⊢
  intro e
  exact this (by linarith)

lemma DistinctX.image_flipL {S : Finset (ℝ × ℝ)} (h : DistinctX S) :
    DistinctX (S.image flipL) := by
  intro p hp q hq e
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
  have : p' = q' := h (Finset.mem_coe.2 hp') (Finset.mem_coe.2 hq') (by simpa using e)
  rw [this]

lemma ConvexPosition.image_flipL {Q : Finset (ℝ × ℝ)} (h : ConvexPosition Q) :
    ConvexPosition (Q.image flipL) := by
  intro p hp hmem
  obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
  rw [← Finset.image_erase flipL_injective, Finset.coe_image,
    ← LinearMap.image_convexHull] at hmem
  obtain ⟨q, hq, hqp⟩ := hmem
  rw [flipL_injective hqp] at hq
  exact h p' hp' hq

lemma IsCap.image_flipL {C : Finset (ℝ × ℝ)} (h : IsCap C) : IsCup (C.image flipL) := by
  obtain ⟨f, hf, hC⟩ := h
  refine ⟨-f, neg_convexOn_iff.2 hf, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  simp [hC q hq]

lemma IsCup.image_flipL {C : Finset (ℝ × ℝ)} (h : IsCup C) : IsCap (C.image flipL) := by
  obtain ⟨f, hf, hC⟩ := h
  refine ⟨-f, neg_concaveOn_iff.2 hf, fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
  simp [hC q hq]

lemma P.swap {k a b n : ℕ} (h : P k a b n) : P k b a n := by
  intro S hS hgp hx
  have hT : (S.image flipL).card = n := by
    rw [Finset.card_image_of_injective _ flipL_injective, hS]
  rcases h _ hT hgp.image_flipL hx.image_flipL with
    ⟨Q, hQ, hc, hcp⟩ | ⟨C, hC, hc, hcap⟩ | ⟨C, hC, hc, hcup⟩
  · exact Or.inl ⟨_, subset_image_flipL hQ,
      by rw [Finset.card_image_of_injective _ flipL_injective, hc], hcp.image_flipL⟩
  · exact Or.inr (Or.inr ⟨_, subset_image_flipL hC,
      by rw [Finset.card_image_of_injective _ flipL_injective, hc], hcap.image_flipL⟩)
  · exact Or.inr (Or.inl ⟨_, subset_image_flipL hC,
      by rw [Finset.card_image_of_injective _ flipL_injective, hc], hcup.image_flipL⟩)

/-- **Mirror symmetry `a ↔ b`.**  The reflection `(x, y) ↦ (x, -y)` preserves cardinality,
general position (it negates `det3`), distinct `x`-coordinates and convex position (it is a
linear isomorphism, so it commutes with `convexHull`), and it swaps caps and cups
(`f ↦ -f` swaps concave and convex).  So `P(7,6,5) ≡ P(7,5,6)` etc. -/
theorem P_symm (k a b n : ℕ) : P k a b n ↔ P k b a n :=
  ⟨P.swap, P.swap⟩

end ES7Ladder
