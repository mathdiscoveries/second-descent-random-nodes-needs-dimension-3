/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Defs
public import RandomNodeTrigonometricInterpolationHasSecond.LinearAlgebra
public import RandomNodeTrigonometricInterpolationHasSecond.Lattice
public import RandomNodeTrigonometricInterpolationHasSecond.Residual
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Trigonometric polynomials on the torus as a Hilbert space of evaluations

For a finite frequency set `Q ⊆ ℤ^d`, a trigonometric polynomial with frequencies in `Q` is a
vector `g` of `HQ Q = ℓ²(Q)`, with value `ev g x = |Q|^{-1/2} ∑_k g_k χ_k(x)` at `x`. The vector
`kv Q x` represents evaluation at `x` and has norm one for nonempty `Q`, and `wT Q S y` is the
squared distance of `kv Q y` to the span of the `kv Q s`, `s ∈ S`. All lengths are maximum distances
on the unit torus. The band `θ` of the written proof at scale `R` corresponds to `Q = Qf Ω (θ R)`.
Maximum distances in its rescaled coordinate are `R` times the distances here, and the Euclidean
distances that it uses are comparable to them.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate ComplexOrder
  Matrix

noncomputable section

/-- The unit torus `𝕋^d` with its maximum-norm distance. -/
abbrev Tor (d : ℕ) : Type := Fin d → UnitAddCircle

variable {d : ℕ}

/-- The hypotheses on the frequency body. -/
structure IsBody (Ω : Set (Fin d → ℝ)) : Prop where
  compact : IsCompact Ω
  convex : Convex ℝ Ω
  int : (interior Ω).Nonempty
  symm : ∀ w ∈ Ω, -w ∈ Ω

/-- The character `χ_k(x) = exp(2πi k·x)`. -/
def chr (k : Fin d → ℤ) (x : Tor d) : ℂ := ∏ a, (fourier (k a) (x a) : ℂ)

lemma norm_chr (k : Fin d → ℤ) (x : Tor d) : ‖chr k x‖ = 1 := by
  rw [chr, norm_prod]
  exact Finset.prod_eq_one fun a _ => Circle.norm_coe _

lemma continuous_chr (k : Fin d → ℤ) : Continuous (chr k : Tor d → ℂ) := by
  unfold chr; fun_prop

lemma chr_zero_freq (x : Tor d) : chr 0 x = 1 := by simp [chr]

lemma chr_zero (k : Fin d → ℤ) : chr k (0 : Tor d) = 1 := by simp [chr]

lemma chr_add (k : Fin d → ℤ) (x y : Tor d) : chr k (x + y) = chr k x * chr k y := by
  simp [chr, fourier_apply, smul_add, Finset.prod_mul_distrib, AddCircle.toCircle_add]

lemma chr_add_freq (k l : Fin d → ℤ) (x : Tor d) : chr (k + l) x = chr k x * chr l x := by
  simp [chr, Finset.prod_mul_distrib]

lemma conj_chr (k : Fin d → ℤ) (x : Tor d) : conj (chr k x) = chr (-k) x := by
  simp [chr, map_prod]

lemma chr_neg (k : Fin d → ℤ) (x : Tor d) : chr k (-x) = conj (chr k x) := by
  simp only [chr, map_prod, fourier_apply, Pi.neg_apply, smul_neg, AddCircle.toCircle_neg,
    Circle.coe_inv_eq_conj]

lemma chr_sub (k : Fin d → ℤ) (x y : Tor d) : chr k (x - y) = chr k x * conj (chr k y) := by
  rw [sub_eq_add_neg, chr_add, chr_neg]

lemma chr_nsmul (K : ℕ) (k : Fin d → ℤ) (x : Tor d) : chr k (K • x) = chr ((K : ℤ) • k) x := by
  simp only [chr, fourier_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 2
  rw [mul_comm, mul_smul, natCast_zsmul]

lemma integral_chr (k : Fin d → ℤ) : ∫ x : Tor d, chr k x = if k = 0 then 1 else 0 :=
  integral_prod_fourier k

lemma integral_chr_mul_conj (k l : Fin d → ℤ) :
    ∫ x : Tor d, chr k x * conj (chr l x) = if k = l then 1 else 0 := by
  have := integral_prod_fourier_mul_star k l
  simpa [chr] using this

/-! ## Frequency sets -/

/-- `Q_ρ = ρ Ω ∩ ℤ^d` as a finite set (empty in the case, excluded for bodies, that it is
infinite). -/
def Qf (Ω : Set (Fin d → ℝ)) (ρ : ℝ) : Finset (Fin d → ℤ) :=
  if h : (freq Ω ρ).Finite then h.toFinset else ∅

/-- `p(ρ) = |Q_ρ|`. -/
def pc (Ω : Set (Fin d → ℝ)) (ρ : ℝ) : ℕ := (Qf Ω ρ).card

variable {Ω : Set (Fin d → ℝ)}

lemma mem_Qf (hΩ : IsBody Ω) {ρ : ℝ} {k : Fin d → ℤ} : k ∈ Qf Ω ρ ↔ k ∈ freq Ω ρ := by
  simp [Qf, freq_finite hΩ.compact ρ]

lemma coe_Qf (hΩ : IsBody Ω) (ρ : ℝ) : (Qf Ω ρ : Set (Fin d → ℤ)) = freq Ω ρ := by
  ext k; exact mem_Qf hΩ

lemma pc_eq_ncard (hΩ : IsBody Ω) (ρ : ℝ) : pc Ω ρ = (freq Ω ρ).ncard := by
  rw [pc, ← coe_Qf hΩ, Set.ncard_coe_finset]

lemma body_zero_mem (hΩ : IsBody Ω) : (0 : Fin d → ℝ) ∈ Ω :=
  interior_subset (zero_mem_interior_of_body hΩ.convex hΩ.int hΩ.symm)

lemma smul_body_mono (hΩ : IsBody Ω) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') : ρ • Ω ⊆ ρ' • Ω := by
  rcases h0.eq_or_lt with h0 | h0
  · rintro _ ⟨w, _, rfl⟩
    exact ⟨0, body_zero_mem hΩ, by simp [← h0]⟩
  · rintro _ ⟨w, hw, rfl⟩
    have hρ' : 0 < ρ' := h0.trans_le h
    refine ⟨(ρ / ρ') • w, hΩ.convex.smul_mem_of_zero_mem (body_zero_mem hΩ) hw
      ⟨by positivity, (div_le_one hρ').2 h⟩, ?_⟩
    simp only [smul_smul]
    rw [mul_div_cancel₀ _ hρ'.ne']

lemma Qf_mono (hΩ : IsBody Ω) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') : Qf Ω ρ ⊆ Qf Ω ρ' :=
  fun _ hk => (mem_Qf hΩ).2 (smul_body_mono hΩ h0 h ((mem_Qf hΩ).1 hk))

lemma zero_mem_Qf (hΩ : IsBody Ω) (ρ : ℝ) : (0 : Fin d → ℤ) ∈ Qf Ω ρ :=
  (mem_Qf hΩ).2 ⟨0, body_zero_mem hΩ, by ext; simp⟩

lemma pc_pos (hΩ : IsBody Ω) (ρ : ℝ) : 0 < pc Ω ρ := Finset.card_pos.2 ⟨0, zero_mem_Qf hΩ ρ⟩

/-- Sums of frequencies: `Q_a + Q_b ⊆ Q_{a+b}`. -/
lemma add_mem_Qf (hΩ : IsBody Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k l : Fin d → ℤ}
    (hk : k ∈ Qf Ω a) (hl : l ∈ Qf Ω b) : k + l ∈ Qf Ω (a + b) := by
  rw [mem_Qf hΩ] at *
  have h1 : (fun i => ((k + l) i : ℝ)) = (fun i => (k i : ℝ)) + fun i => (l i : ℝ) := by
    ext i; simp
  change (fun i => ((k + l) i : ℝ)) ∈ (a + b) • Ω
  rw [h1, hΩ.convex.add_smul ha hb]
  exact Set.add_mem_add hk hl

lemma neg_mem_Qf (hΩ : IsBody Ω) {a : ℝ} {k : Fin d → ℤ} (hk : k ∈ Qf Ω a) : -k ∈ Qf Ω a := by
  rw [mem_Qf hΩ] at *
  obtain ⟨w, hw, h⟩ := hk
  exact ⟨-w, hΩ.symm w hw, by ext i; have := congrFun h i; simp at this ⊢; linarith⟩

/-- Dilation of frequencies: `K Q_ρ ⊆ Q_{Kρ}`. -/
lemma smul_mem_Qf (hΩ : IsBody Ω) {a : ℝ} (K : ℕ) {k : Fin d → ℤ} (hk : k ∈ Qf Ω a) :
    (K : ℤ) • k ∈ Qf Ω (K * a) := by
  rw [mem_Qf hΩ] at *
  obtain ⟨w, hw, h⟩ := hk
  exact ⟨w, hw, by ext i; have := congrFun h i; simp at this ⊢; rw [← this]; ring⟩

/-- `p(ρ) = |Ω| ρ^d + O(ρ^{d-1})`. -/
lemma pc_asymptotic (hΩ : IsBody Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 1 ≤ ρ →
      |(pc Ω ρ : ℝ) - (volume Ω).toReal * ρ ^ d| ≤ C * ρ ^ (d - 1) := by
  simp_rw [pc_eq_ncard hΩ]
  exact ncard_freq_asymptotic hΩ.compact hΩ.convex hΩ.int hΩ.symm

/-! ## The Hilbert space and the evaluation vectors -/

/-- Coefficient space of the trigonometric polynomials with frequencies in `Q`. -/
abbrev HQ (Q : Finset (Fin d → ℤ)) : Type := EuclideanSpace ℂ Q

/-- The vector that represents evaluation at `x`. -/
def kv (Q : Finset (Fin d → ℤ)) (x : Tor d) : HQ Q :=
  WithLp.toLp 2 fun k => ((√(Q.card : ℝ))⁻¹ : ℂ) * conj (chr k x)

/-- Value at `x` of the trigonometric polynomial with coefficient vector `g`. -/
def ev {Q : Finset (Fin d → ℤ)} (g : HQ Q) (x : Tor d) : ℂ :=
  ((√(Q.card : ℝ))⁻¹ : ℂ) * ∑ k : Q, g k * chr k x

/-- The vector that represents the derivative along `u` at `x`, in the coordinate rescaled by
`ρ`. -/
def dv (Q : Finset (Fin d → ℤ)) (ρ : ℝ) (x : Tor d) (u : Fin d → ℝ) : HQ Q :=
  WithLp.toLp 2 fun k => ((√(Q.card : ℝ))⁻¹ : ℂ) *
    conj (2 * Real.pi * Complex.I * ((∑ a, (k.1 a : ℝ) * u a / ρ : ℝ) : ℂ) * chr k x)

/-- Squared distance of evaluation at `y` to the span of the evaluations at `S`. -/
def wT (Q : Finset (Fin d → ℤ)) (S : Set (Tor d)) (y : Tor d) : ℝ := resid (kv Q '' S) (kv Q y)

variable {Q : Finset (Fin d → ℤ)}

lemma inner_kv (g : HQ Q) (x : Tor d) : ⟪kv Q x, g⟫_ℂ = ev g x := by
  simp only [PiLp.inner_apply, kv, ev, RCLike.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.conj_ofReal]
  ring

lemma ev_add (g h : HQ Q) (x : Tor d) : ev (g + h) x = ev g x + ev h x := by
  simp only [← inner_kv, inner_add_right]

lemma ev_sub (g h : HQ Q) (x : Tor d) : ev (g - h) x = ev g x - ev h x := by
  simp only [← inner_kv, inner_sub_right]

lemma ev_smul (c : ℂ) (g : HQ Q) (x : Tor d) : ev (c • g) x = c * ev g x := by
  simp only [← inner_kv, inner_smul_right]

lemma ev_sum {ι : Type*} (s : Finset ι) (g : ι → HQ Q) (x : Tor d) :
    ev (∑ i ∈ s, g i) x = ∑ i ∈ s, ev (g i) x := by
  simp only [← inner_kv, inner_sum]

lemma continuous_kv (Q : Finset (Fin d → ℤ)) : Continuous (kv Q) := by
  unfold kv
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  exact continuous_const.mul (Complex.continuous_conj.comp (continuous_chr _))

lemma continuous_ev (g : HQ Q) : Continuous (ev g) := by
  simp_rw [← funext fun x => inner_kv g x]
  exact (continuous_kv Q).inner continuous_const

lemma norm_kv (hQ : Q.Nonempty) (x : Tor d) : ‖kv Q x‖ = 1 := by
  have hc : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ.card_pos
  have h : ‖kv Q x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [kv, norm_mul, mul_pow, RCLike.norm_conj, norm_chr, one_pow, mul_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc.le,
      mul_inv_cancel₀ hc.ne']
  nlinarith [norm_nonneg (kv Q x)]

/-- `|f| ≤ ‖f‖`. -/
lemma norm_ev_le (hQ : Q.Nonempty) (g : HQ Q) (x : Tor d) : ‖ev g x‖ ≤ ‖g‖ := by
  rw [← inner_kv]
  exact (norm_inner_le_norm _ _).trans (by rw [norm_kv hQ, one_mul])

lemma inner_kv_kv (x y : Tor d) :
    ⟪kv Q x, kv Q y⟫_ℂ = (Q.card : ℂ)⁻¹ * ∑ k ∈ Q, chr k (x - y) := by
  rw [inner_kv, ev]
  have h : ∀ k : Q, (kv Q y) k * chr k x = ((√(Q.card : ℝ))⁻¹ : ℂ) * chr k (x - y) := fun k => by
    rw [chr_sub]; simp only [kv]; ring
  simp_rw [h]
  rw [← Finset.mul_sum, ← mul_assoc, Finset.sum_coe_sort Q fun k => chr k (x - y)]
  congr 1
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

lemma mem_van_kv {S : Set (Tor d)} {g : HQ Q} : g ∈ van (kv Q '' S) ↔ ∀ s ∈ S, ev g s = 0 := by
  simp [mem_van, inner_kv]

lemma wT_nonneg (Q : Finset (Fin d → ℤ)) (S : Set (Tor d)) (y : Tor d) : 0 ≤ wT Q S y :=
  resid_nonneg _ _

lemma wT_le_one (Q : Finset (Fin d → ℤ)) (S : Set (Tor d)) (y : Tor d) : wT Q S y ≤ 1 := by
  rcases Q.eq_empty_or_nonempty with rfl | hQ
  · have : kv (∅ : Finset (Fin d → ℤ)) y = 0 := Subsingleton.elim _ _
    simp [wT, resid, this]
  · refine (resid_le _ _).trans ?_
    rw [norm_kv hQ, one_pow]

/-- (F1). -/
lemma wT_anti {S S' : Set (Tor d)} (h : S ⊆ S') (y : Tor d) : wT Q S' y ≤ wT Q S y :=
  resid_anti (image_mono h) _

lemma wT_empty (hQ : Q.Nonempty) (y : Tor d) : wT Q ∅ y = 1 := by
  have h : van (kv Q '' ∅) = ⊤ := by simp [van]
  have h2 : (van (kv Q '' ∅)).starProjection (kv Q y) = kv Q y :=
    Submodule.starProjection_eq_self_iff.2 (by rw [h]; trivial)
  rw [wT, resid, h2, norm_kv hQ, one_pow]

lemma wT_eq_zero_of_mem {S : Set (Tor d)} {y : Tor d} (h : y ∈ S) : wT Q S y = 0 := by
  have := resid_le_norm_sub_sq (kv Q y) (Submodule.subset_span (mem_image_of_mem (kv Q) h))
  rw [sub_self, norm_zero, zero_pow two_ne_zero] at this
  exact le_antisymm this (wT_nonneg _ _ _)

/-- A trigonometric polynomial that vanishes on `S` bounds `wT` from below. -/
lemma norm_ev_sq_le {S : Set (Tor d)} {g : HQ Q} (hg : ∀ s ∈ S, ev g s = 0) (y : Tor d) :
    ‖ev g y‖ ^ 2 ≤ ‖g‖ ^ 2 * wT Q S y := by
  rw [← inner_kv]; exact norm_inner_sq_le_resid (mem_van_kv.2 hg) _

/-- The extremal trigonometric polynomial. -/
lemma exists_extremal_ev (Q : Finset (Fin d → ℤ)) (S : Set (Tor d)) (y : Tor d) :
    ∃ g : HQ Q, (∀ s ∈ S, ev g s = 0) ∧ ‖g‖ ≤ 1 ∧ ev g y = (√(wT Q S y) : ℂ) := by
  rcases (wT_nonneg Q S y).eq_or_lt with h0 | h0
  · exact ⟨0, by simp [← inner_kv], by simp, by simp [← inner_kv, ← h0]⟩
  · obtain ⟨g, hg, h1, h2⟩ := exists_extremal (kv Q '' S) (kv Q y)
    change ‖g‖ ^ 2 = wT Q S y at h1
    change _ = (wT Q S y : ℂ) at h2
    have hs : 0 < √(wT Q S y) := Real.sqrt_pos.2 h0
    have hn : ‖g‖ = √(wT Q S y) := by rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨((√(wT Q S y))⁻¹ : ℂ) • g, fun s hs => ?_, ?_, ?_⟩
    · rw [ev_smul, mem_van_kv.1 hg s hs, mul_zero]
    · rw [norm_smul, hn, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le,
        inv_mul_cancel₀ hs.ne']
    · rw [ev_smul, ← inner_kv, h2]
      have h3 : (wT Q S y : ℂ) = (√(wT Q S y) : ℂ) * (√(wT Q S y) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0.le]
      have h4 : (√(wT Q S y) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      rw [h3, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]

/-- Normalised extremal: value `1` at `y`, squared norm `1 / wT`. -/
lemma exists_normalized_ev {S : Set (Tor d)} {y : Tor d} (h : 0 < wT Q S y) :
    ∃ g : HQ Q, (∀ s ∈ S, ev g s = 0) ∧ ev g y = 1 ∧ ‖g‖ ^ 2 = (wT Q S y)⁻¹ := by
  obtain ⟨g, hg, h1, h2⟩ := exists_normalized h
  exact ⟨g, mem_van_kv.1 hg, by rw [← inner_kv, h1], h2⟩

/-- Isometry of `HQ Q` that carries evaluation at `x` to evaluation at `x - z`. -/
def shiftIso (Q : Finset (Fin d → ℤ)) (z : Tor d) : HQ Q →ₗᵢ[ℂ] HQ Q where
  toFun g := WithLp.toLp 2 fun k => chr k z * g k
  map_add' g h := by ext k; simp [mul_add]
  map_smul' c g := by ext k; simp; ring
  norm_map' g := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.norm_eq, norm_mul, norm_chr,
      one_mul]

lemma shiftIso_kv (Q : Finset (Fin d → ℤ)) (z x : Tor d) :
    shiftIso Q z (kv Q x) = kv Q (x - z) := by
  ext k
  simp only [shiftIso, kv, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [chr_sub, map_mul, Complex.conj_conj]
  ring

lemma wT_sub_le (Q : Finset (Fin d → ℤ)) (S : Set (Tor d)) (y z : Tor d) :
    wT Q ((fun x => x - z) '' S) (y - z) ≤ wT Q S y := by
  refine le_of_forall_gt fun t ht => ?_
  obtain ⟨u, hu, hlt⟩ := exists_span_of_resid_lt ht
  refine (resid_le_norm_sub_sq (u := shiftIso Q z u) _ ?_).trans_lt ?_
  · have := Submodule.mem_map_of_mem (f := (shiftIso Q z).toLinearMap) hu
    rw [Submodule.map_span] at this
    convert this using 2
    rw [image_image, image_image]
    exact image_congr fun a _ => (shiftIso_kv Q z a).symm
  · rw [← shiftIso_kv, ← map_sub, LinearIsometry.norm_map]; exact hlt

/-- Translation invariance. -/
lemma wT_sub_right (Q : Finset (Fin d → ℤ)) (S : Set (Tor d)) (y z : Tor d) :
    wT Q ((fun x => x - z) '' S) (y - z) = wT Q S y := by
  refine le_antisymm (wT_sub_le Q S y z) ?_
  have h := wT_sub_le Q ((fun x => x - z) '' S) (y - z) (-z)
  rw [image_image] at h
  simpa using h

/-! ## Measurability -/

lemma measurable_wT_range {ι X : Type*} [Fintype ι] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x : X → ι → Tor d} {y : X → Tor d}
    (hx : ∀ i, Continuous fun a => x a i) (hy : Continuous y) :
    Measurable fun a => wT Q (range (x a)) (y a) := by
  have h : ∀ a, wT Q (range (x a)) (y a) = resid (range fun i => kv Q (x a i)) (kv Q (y a)) :=
    fun a => by rw [wT, ← range_comp]; rfl
  simp_rw [h]
  exact measurable_resid_range (fun i => (continuous_kv Q).comp (hx i)) ((continuous_kv Q).comp hy)

lemma measurable_wT_image {ι X : Type*} [Fintype ι] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x : X → ι → Tor d} {y : X → Tor d}
    (hx : ∀ i, Continuous fun a => x a i) (hy : Continuous y) (I : Set ι) :
    Measurable fun a => wT Q (x a '' I) (y a) := by
  have h : ∀ a, wT Q (x a '' I) (y a) = wT Q (range fun i : I => x a i) (y a) := fun a => by
    rw [image_eq_range]
  simp_rw [h]
  exact measurable_wT_range (fun i => hx i) hy

lemma continuous_wT (Q : Finset (Fin d → ℤ)) (S : Set (Tor d)) : Continuous (wT Q S) :=
  (continuous_resid _).comp (continuous_kv Q)

lemma integrable_wT (Q : Finset (Fin d → ℤ)) (S : Set (Tor d)) : Integrable (wT Q S) :=
  Integrable.of_bound (C := 1) (continuous_wT Q S).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (wT_nonneg _ _ _)]; exact wT_le_one _ _ _)

/-! ## (F2): the mean of `wT` counts dimensions -/

/-- `∫ |f|² = ‖f‖² / |Q|`. -/
lemma integral_norm_ev_sq (g : HQ Q) : ∫ x : Tor d, ‖ev g x‖ ^ 2 = (Q.card : ℝ)⁻¹ * ‖g‖ ^ 2 := by
  let b : (Fin d → ℤ) → ℂ := fun k => if h : k ∈ Q then g ⟨k, h⟩ else 0
  have h1 : ∀ x, ∑ k : Q, g k * chr k x =
      ∑ k ∈ Q, b k * ∏ a, (fourier (k a) (x a) : ℂ) := fun x => by
    rw [← Finset.sum_coe_sort Q]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [b, chr]
  have h2 : ∀ x : Tor d, ‖ev g x‖ ^ 2 =
      (Q.card : ℝ)⁻¹ * ‖∑ k ∈ Q, b k * ∏ a, (fourier (k a) (x a) : ℂ)‖ ^ 2 := fun x => by
    rw [ev, h1, norm_mul, mul_pow, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [h2]
  rw [integral_const_mul, integral_norm_sq_trigSum, EuclideanSpace.norm_sq_eq]
  congr 1
  rw [← Finset.sum_coe_sort Q]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [b]

lemma wT_eq_sum_basis (S : Set (Tor d)) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (van (kv Q '' S))) (y : Tor d) :
    wT Q S y = ∑ i, ‖ev (b i : HQ Q) y‖ ^ 2 := by
  have h := b.sum_sq_norm_inner_right (⟨(van (kv Q '' S)).starProjection (kv Q y),
    Submodule.starProjection_apply_mem _ _⟩ : van (kv Q '' S))
  rw [wT, resid]
  change _ = ‖(van (kv Q '' S)).starProjection (kv Q y)‖ ^ 2 at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Submodule.coe_inner, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (b i).2, ← inner_kv, norm_inner_symm]

/-- (F2), exact form. -/
lemma integral_wT (S : Set (Tor d)) :
    ∫ y, wT Q S y = (Module.finrank ℂ (van (kv Q '' S)) : ℝ) / Q.card := by
  let b := stdOrthonormalBasis ℂ (van (kv Q '' S))
  simp_rw [wT_eq_sum_basis S b]
  rw [integral_finsetSum _ fun i _ => ?_]
  · simp_rw [integral_norm_ev_sq]
    have : ∀ i, ‖(b i : HQ Q)‖ = 1 := fun i => b.orthonormal.1 i
    simp [this, div_eq_mul_inv]
  · refine Integrable.of_bound (C := ‖(b i : HQ Q)‖ ^ 2)
      ((continuous_ev _).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    rcases Q.eq_empty_or_nonempty with rfl | hQ
    · simp [ev]
    · rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_ev_le hQ _ _) 2

lemma finrank_van_add (S : Set (Tor d)) :
    Module.finrank ℂ (Submodule.span ℂ (kv Q '' S)) + Module.finrank ℂ (van (kv Q '' S)) =
      Q.card := by
  have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ (kv Q '' S))
  rwa [finrank_euclideanSpace, Fintype.card_coe] at this

/-- (F2): `n` conditions cost at most `n / p` in the mean. -/
lemma one_sub_le_integral_wT (hQ : Q.Nonempty) (S : Finset (Tor d)) :
    1 - (S.card : ℝ) / Q.card ≤ ∫ y, wT Q (S : Set (Tor d)) y := by
  have hc : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ.card_pos
  rw [integral_wT, ← div_self hc.ne', ← sub_div]
  gcongr
  have h1 := finrank_van_add (Q := Q) (S : Set (Tor d))
  have h2 : Module.finrank ℂ (Submodule.span ℂ (kv Q '' (S : Set (Tor d)))) ≤ S.card := by
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  rw [sub_le_iff_le_add]
  have h3 : Q.card ≤ Module.finrank ℂ (van (kv Q '' (S : Set (Tor d)))) + S.card := by omega
  exact_mod_cast h3

/-- (F2) for two sets: removing points raises the mean by at most `|T| / p`. -/
lemma integral_wT_sub_le (hQ : Q.Nonempty) (S : Set (Tor d)) (T : Finset (Tor d)) :
    ∫ y, (wT Q S y - wT Q (S ∪ T) y) ≤ (T.card : ℝ) / Q.card := by
  have hc : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ.card_pos
  rw [integral_sub (integrable_wT _ _) (integrable_wT _ _), integral_wT, integral_wT, ← sub_div]
  gcongr
  have h1 := finrank_van_add (Q := Q) S
  have h2 := finrank_van_add (Q := Q) (S ∪ T)
  have h3 : Module.finrank ℂ (Submodule.span ℂ (kv Q '' (S ∪ T))) ≤
      Module.finrank ℂ (Submodule.span ℂ (kv Q '' S)) + T.card := by
    rw [image_union, Submodule.span_union]
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    gcongr
    rw [← Finset.coe_image]
    exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  rw [sub_le_iff_le_add]
  have : Module.finrank ℂ (van (kv Q '' S)) ≤
    T.card + Module.finrank ℂ (van (kv Q '' (S ∪ T))) := by omega
  exact_mod_cast this

/-! ## (F4): interpolation with a norm bound -/

/-- Every data vector `a` on `S` is interpolated by some `g` with `‖g‖² ≤ A ∑ |a_s|²`. For
nonempty `S` and `A > 0` this is equivalent to the smallest eigenvalue of the normalised Gram matrix
being at least `1 / A`. -/
def WellCond (Q : Finset (Fin d → ℤ)) (S : Finset (Tor d)) (A : ℝ) : Prop :=
  ∀ a : Tor d → ℂ, ∃ g : HQ Q, (∀ s ∈ S, ev g s = a s) ∧ ‖g‖ ^ 2 ≤ A * ∑ s ∈ S, ‖a s‖ ^ 2

lemma WellCond.mono {S : Finset (Tor d)} {A B : ℝ} (h : WellCond Q S A) (hAB : A ≤ B) :
    WellCond Q S B := fun a => by
  obtain ⟨g, h1, h2⟩ := h a
  exact ⟨g, h1, h2.trans (mul_le_mul_of_nonneg_right hAB (by positivity))⟩

lemma WellCond.subset {S T : Finset (Tor d)} {A : ℝ} (h : WellCond Q S A) (hT : T ⊆ S) :
    WellCond Q T A := fun a => by
  obtain ⟨g, h1, h2⟩ := h fun s => if s ∈ T then a s else 0
  refine ⟨g, fun s hs => by rw [h1 s (hT hs), if_pos hs], h2.trans_eq ?_⟩
  congr 1
  rw [← Finset.sum_subset hT fun s _ hs => by simp [hs]]
  exact Finset.sum_congr rfl fun s hs => by simp [hs]

/-- (F3) and (F4): positive residuals at the points of `S` bound the conditioning. -/
lemma wellCond_of_wT {S : Finset (Tor d)}
    (h : ∀ s ∈ S, 0 < wT Q ((S : Set (Tor d)) \ {s}) s) :
    WellCond Q S (∑ s ∈ S, (wT Q ((S : Set (Tor d)) \ {s}) s)⁻¹) := by
  intro a
  choose! f hf0 hf1 hfn using fun s (hs : s ∈ S) => exists_normalized_ev (h s hs)
  refine ⟨∑ s ∈ S, a s • f s, fun t ht => ?_, ?_⟩
  · rw [ev_sum, Finset.sum_eq_single t]
    · rw [ev_smul, hf1 t ht, mul_one]
    · intro s hs hst
      rw [ev_smul, hf0 s hs t ⟨ht, fun h => hst (mem_singleton_iff.1 h).symm⟩, mul_zero]
    · exact fun h => absurd ht h
  · have h1 : ‖∑ s ∈ S, a s • f s‖ ≤ ∑ s ∈ S, ‖f s‖ * ‖a s‖ :=
      (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s _ => by rw [norm_smul, mul_comm])
    calc ‖∑ s ∈ S, a s • f s‖ ^ 2 ≤ (∑ s ∈ S, ‖f s‖ * ‖a s‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ (∑ s ∈ S, ‖f s‖ ^ 2) * ∑ s ∈ S, ‖a s‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = _ := by rw [Finset.sum_congr rfl hfn]

/-! ## Bridges to the statement's quantities -/

lemma gram_apply_eq (hΩ : IsBody Ω) (R : ℝ) {n : ℕ} (x : Fin n → Tor d) (i j : Fin n) :
    gram Ω R x i j = (pc Ω R : ℂ) * ⟪kv (Qf Ω R) (x i), kv (Qf Ω R) (x j)⟫_ℂ := by
  have hc : (pc Ω R : ℂ) ≠ 0 := by exact_mod_cast (pc_pos hΩ R).ne'
  rw [inner_kv_kv]
  rw [show ((Qf Ω R).card : ℂ) = (pc Ω R : ℂ) from rfl, mul_inv_cancel_left₀ hc, gram, ← coe_Qf hΩ, finsum_mem_coe_finset]
  rfl

/-- (F3): the diagonal entries of the inverse Gram matrix. -/
lemma gram_inv_diag (hΩ : IsBody Ω) (R : ℝ) {n : ℕ} (x : Fin n → Tor d)
    (hdet : (gram Ω R x).det ≠ 0) (j : Fin n) :
    0 < wT (Qf Ω R) (x '' {j}ᶜ) (x j) ∧
    ((gram Ω R x)⁻¹ j j).re = (pc Ω R : ℝ)⁻¹ * (wT (Qf Ω R) (x '' {j}ᶜ) (x j))⁻¹ := by
  set G := gram Ω R x with hG
  set p : ℝ := (pc Ω R : ℝ) with hp
  have hp0 : 0 < p := Nat.cast_pos.2 (pc_pos hΩ R)
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hGij : ∀ i l, G i l = (p : ℂ) * ⟪kv (Qf Ω R) (x i), kv (Qf Ω R) (x l)⟫_ℂ := fun i l => by
    rw [hG, gram_apply_eq hΩ]; simp [hp]
  let c : Fin n → ℂ := fun l => G⁻¹ l j
  have hpos := (gram_posDef_of_det_ne_zero hΩ.compact R x hdet).inv.diag_pos (i := j)
  obtain ⟨hre, him⟩ := Complex.lt_def.1 hpos
  change 0 < (c j).re at hre
  change (0 : ℂ).im = (c j).im at him
  have hcj : c j = ((c j).re : ℂ) := Complex.ext rfl (by simpa using him.symm)
  have hcj0 : c j ≠ 0 := fun h => by rw [h] at hre; simp at hre
  let u : HQ (Qf Ω R) := ∑ l, c l • kv (Qf Ω R) (x l)
  have hu : ∀ i, ⟪kv (Qf Ω R) (x i), u⟫_ℂ = (p : ℂ)⁻¹ * if i = j then 1 else 0 := fun i => by
    have h1 : (G * G⁻¹) i j = if i = j then 1 else 0 := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_apply]
    rw [← h1, Matrix.mul_apply, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [inner_smul_right, hGij]
    simp only [c]
    field_simp
  have hproj : (van (kv (Qf Ω R) '' (x '' {j}ᶜ))).starProjection (kv (Qf Ω R) (x j)) =
      (c j)⁻¹ • u := by
    refine Submodule.eq_starProjection_of_mem_orthogonal'
      (K := van (kv (Qf Ω R) '' (x '' {j}ᶜ))) (z := kv (Qf Ω R) (x j) - (c j)⁻¹ • u)
      ?_ ?_ (add_sub_cancel _ _).symm
    · refine Submodule.smul_mem _ _ (mem_van.2 ?_)
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      rw [hu, if_neg (show ¬ i = j from hi), mul_zero]
    · refine Submodule.le_orthogonal_orthogonal _ ?_
      have h1 : kv (Qf Ω R) (x j) - (c j)⁻¹ • u =
          -∑ l ∈ Finset.univ.erase j, ((c j)⁻¹ * c l) • kv (Qf Ω R) (x l) := by
        have h2 : u = c j • kv (Qf Ω R) (x j) +
            ∑ l ∈ Finset.univ.erase j, c l • kv (Qf Ω R) (x l) :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
        rw [h2, smul_add, smul_smul, inv_mul_cancel₀ hcj0, one_smul, Finset.smul_sum]
        simp only [smul_smul]
        abel
      rw [h1]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨x l, ⟨l, Finset.ne_of_mem_erase hl, rfl⟩, rfl⟩))
  have hun : ‖u‖ ^ 2 = p⁻¹ * (c j).re := by
    have h1 : ⟪u, u⟫_ℂ = (p : ℂ)⁻¹ * c j := by
      conv_lhs => rw [show u = ∑ l, c l • kv (Qf Ω R) (x l) from rfl, sum_inner]
      simp_rw [inner_smul_left]
      rw [Finset.sum_eq_single j (fun l _ hl => by rw [hu, if_neg hl, mul_zero, mul_zero])
        (fun h => absurd (Finset.mem_univ j) h), hu, if_pos rfl, hcj]
      simp [mul_comm]
    rw [inner_self_eq_norm_sq_to_K, hcj] at h1
    have h2 : ((‖u‖ ^ 2 : ℝ) : ℂ) = ((p⁻¹ * (c j).re : ℝ) : ℂ) := by push_cast; exact h1
    exact Complex.ofReal_injective h2
  have hW : wT (Qf Ω R) (x '' {j}ᶜ) (x j) = p⁻¹ * (c j).re⁻¹ := by
    have hcn : ‖c j‖ = (c j).re := by
      conv_lhs => rw [hcj]
      rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
    rw [wT, resid, hproj, norm_smul, mul_pow, hun, norm_inv, hcn]
    field_simp
  refine ⟨by rw [hW]; positivity, ?_⟩
  change (c j).re = _
  rw [hW, mul_inv, inv_inv, inv_inv, inv_mul_cancel_left₀ hp0.ne']

/-- Identity (1.1): `V = p⁻¹ ∑_j 1 / W_{S \ {u_j}}(u_j)`. -/
lemma noiseV_eq (hΩ : IsBody Ω) (R : ℝ) {n : ℕ} (x : Fin n → Tor d)
    (hdet : (gram Ω R x).det ≠ 0) :
    noiseV Ω R x = (pc Ω R : ℝ)⁻¹ * ∑ j, (wT (Qf Ω R) (x '' {j}ᶜ) (x j))⁻¹ := by
  rw [noiseV, Matrix.trace, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => (gram_inv_diag hΩ R x hdet j).2

/-- Almost surely the Gram matrix is nonsingular. -/
lemma ae_gram_det_ne_zero (hΩ : IsBody Ω) (R : ℝ) {n : ℕ} (hn : n ≤ pc Ω R) :
    ∀ᵐ x : Fin n → Tor d, (gram Ω R x).det ≠ 0 := by
  have h := volume_gram_det_zero hΩ.compact R (hn.trans_eq (pc_eq_ncard hΩ R))
  rw [ae_iff]; simpa using h

/-- The two bounds of the smallest eigenvalue by `V` and by one node. -/
lemma gramMinEig_bounds (hΩ : IsBody Ω) (R : ℝ) {n : ℕ} (hn : 1 ≤ n) (x : Fin n → Tor d)
    (hdet : (gram Ω R x).det ≠ 0) :
    0 < gramMinEig Ω R x ∧
    (∀ j, (pc Ω R : ℝ)⁻¹ * (wT (Qf Ω R) (x '' {j}ᶜ) (x j))⁻¹ ≤ (gramMinEig Ω R x)⁻¹) ∧
    (gramMinEig Ω R x)⁻¹ ≤ noiseV Ω R x := by
  set G := gram Ω R x with hG
  have hGp : G.PosDef := gram_posDef_of_det_ne_zero hΩ.compact R x hdet
  have hH := hGp.isHermitian
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let lam : Fin n → ℝ := hH.eigenvalues
  have hlam : ∀ i, 0 < lam i := hGp.eigenvalues_pos
  have hset : {r : ℝ | ∃ v : Fin n → ℂ, v ≠ 0 ∧ G.mulVec v = (r : ℂ) • v} = range lam := by
    ext r
    constructor
    · rintro ⟨v, hv, h⟩
      have h1 : r ∈ spectrum ℝ G := by
        intro hu
        have h2 : IsUnit (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) r - G) := hu
        have h3 := Matrix.mulVec_injective_of_isUnit h2
        refine hv (h3 ?_)
        rw [Matrix.mulVec_zero, Matrix.sub_mulVec, h, sub_eq_zero]
        ext i
        simp [Matrix.algebraMap_eq_diagonal, Matrix.mulVec_diagonal]
      rwa [hH.spectrum_real_eq_range_eigenvalues] at h1
    · rintro ⟨i, rfl⟩
      refine ⟨(hH.eigenvectorBasis i).ofLp, fun h => ?_, ?_⟩
      · have h1 := hH.eigenvectorBasis.orthonormal.ne_zero i
        exact h1 (by ext l; exact congrFun h l)
      · have := hH.mulVec_eigenvectorBasis i
        rw [this]; ext l; simp [lam]
  have hmin : ∃ i, gramMinEig Ω R x = lam i ∧ ∀ l, lam i ≤ lam l := by
    obtain ⟨i, hi⟩ := Finite.exists_min lam
    refine ⟨i, ?_, hi⟩
    rw [gramMinEig, ← hG, hset]
    exact le_antisymm (csInf_le ⟨lam i, by rintro _ ⟨l, rfl⟩; exact hi l⟩ ⟨i, rfl⟩)
      (le_csInf (range_nonempty _) (by rintro _ ⟨l, rfl⟩; exact hi l))
  obtain ⟨i, hi, hle⟩ := hmin
  rw [hi]
  refine ⟨hlam i, fun j => ?_, ?_⟩
  · rw [← (gram_inv_diag hΩ R x hdet j).2, ← hG]
    set b := hH.eigenvectorBasis
    let c : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 fun l => G⁻¹ l j
    let e : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (Pi.single j 1)
    have he : ‖e‖ = 1 := by simp [e]
    have hGc : G.mulVec c.ofLp = e.ofLp := by
      ext i
      have h1 : (G * G⁻¹) i j = (1 : Matrix (Fin n) (Fin n) ℂ) i j := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)]
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      simpa [Matrix.mulVec, dotProduct, c, e, Pi.single_apply] using h1
    have hcj : ⟪c, e⟫_ℂ = conj (G⁻¹ j j) := by
      simp [c, e, EuclideanSpace.inner_single_right]
    have hbl : ∀ l, ⟪b l, e⟫_ℂ = (lam l : ℂ) * ⟪b l, c⟫_ℂ := fun l => by
      have h1 : ⟪b l, e⟫_ℂ = star (b l).ofLp ⬝ᵥ G.mulVec c.ofLp := by
        rw [hGc]; simp [PiLp.inner_apply, dotProduct, mul_comm]
      have h2 : star (b l).ofLp ᵥ* G = (lam l : ℂ) • star (b l).ofLp := by
        have h3 := congrArg star (hH.mulVec_eigenvectorBasis l)
        rw [Matrix.star_mulVec, hH.eq] at h3
        rw [h3]; ext i; simp [lam, b]
      rw [h1, Matrix.dotProduct_mulVec, h2, smul_dotProduct, smul_eq_mul]
      congr 1
      simp [PiLp.inner_apply, dotProduct, mul_comm]
    have hquad : lam i * ‖c‖ ^ 2 ≤ (⟪c, e⟫_ℂ).re := by
      rw [← b.sum_inner_mul_inner c e, Complex.re_sum, ← b.sum_sq_norm_inner_right c,
        Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      rw [hbl, ← inner_conj_symm c (b l)]
      have h1 : (conj ⟪b l, c⟫_ℂ * ((lam l : ℂ) * ⟪b l, c⟫_ℂ)) =
          ((lam l * ‖⟪b l, c⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_left_comm, Complex.conj_mul']; push_cast; ring
      rw [h1, Complex.ofReal_re]
      exact mul_le_mul_of_nonneg_right (hle l) (sq_nonneg _)
    have hle2 : (⟪c, e⟫_ℂ).re ≤ ‖c‖ :=
      ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans_eq (by rw [he, mul_one])
    have hre : (G⁻¹ j j).re = (⟪c, e⟫_ℂ).re := by rw [hcj, Complex.conj_re]
    rw [hre]
    refine hle2.trans ?_
    rcases (norm_nonneg c).eq_or_lt with h0 | h0
    · rw [← h0]; exact (inv_pos.2 (hlam i)).le
    · rw [← one_div, le_div_iff₀ (hlam i)]
      have := hquad.trans hle2
      nlinarith
  · have h1 : ∑ l, ‖(hH.eigenvectorBasis i).ofLp l‖ ^ 2 = 1 := by
      have := hH.eigenvectorBasis.orthonormal.1 i
      rw [← EuclideanSpace.norm_sq_eq, this, one_pow]
    have h2 := trace_inv_ge_inv_quad hGp h1
    have h3 : (star (hH.eigenvectorBasis i).ofLp ⬝ᵥ G.mulVec (hH.eigenvectorBasis i).ofLp).re =
        lam i := by
      rw [hH.mulVec_eigenvectorBasis i, dotProduct_smul]
      have h4 : star (hH.eigenvectorBasis i).ofLp ⬝ᵥ (hH.eigenvectorBasis i).ofLp = 1 := by
        rw [dotProduct]
        have : ∀ l, star ((hH.eigenvectorBasis i).ofLp l) * (hH.eigenvectorBasis i).ofLp l =
            ((‖(hH.eigenvectorBasis i).ofLp l‖ ^ 2 : ℝ) : ℂ) := fun l => by
          rw [Complex.star_def, Complex.conj_mul']; norm_cast
        simp only [Pi.star_apply, this]
        rw [← Complex.ofReal_sum, h1, Complex.ofReal_one]
      rw [h4]; simp [lam]
    rwa [h3] at h2

end

end RandomNodeTrigonometricInterpolationHasSecond
