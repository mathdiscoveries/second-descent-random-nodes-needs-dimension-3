/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Defs
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.Independence.Integration

/-!
# Linear Algebra, Almost-Sure Nonsingularity, Infinite Mean, and Bias–Variance Decomposition

Proves:
- Geometric properties of a compact convex origin-symmetric body `Ω ⊆ ℝ^d` with nonempty interior
  (`0 ∈ interior Ω`, `0 < |Ω| < ∞`, finiteness of `freq Ω R`).
- **C6** (`part_e_nonsingular_and_infinite_mean`): almost-sure nonsingularity of `Φ Φ*` for
  `1 ≤ n ≤ p(R)` and infinite mean of `V` for `d ∈ {1, 2}` and `2 ≤ n ≤ p(R)`.
- Deterministic algebraic part of **C5**, for `R > 0` and nonsingular `Φ Φ*`: minimum-`ℓ²`-norm
  interpolation property of `minNormCoeff` and, for a real trigonometric polynomial `f` with all
  frequencies in `freq Ω R` and unit noise, the exact bias–variance decomposition
  `condRisk = interpBias + σ² V` and `0 ≤ interpBias ≤ ∫ f² dμ`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise Matrix ComplexOrder

noncomputable section

/-! ## 1. Geometry of compact convex symmetric bodies `Ω ⊆ ℝ^d` -/

lemma zero_mem_interior_of_body {d : ℕ} {Ω : Set (Fin d → ℝ)}
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (0 : Fin d → ℝ) ∈ interior Ω := by
  obtain ⟨w, hw⟩ := hi
  have hneg : -w ∈ interior Ω := by
    have hpre : Neg.neg ⁻¹' interior Ω = interior (Neg.neg ⁻¹' Ω) :=
      (Homeomorph.neg (Fin d → ℝ)).preimage_interior Ω
    have hsub : Neg.neg ⁻¹' Ω = Ω := by
      ext x
      simp only [mem_preimage]
      exact ⟨fun hx => by simpa using hs (-x) hx, fun hx => hs x hx⟩
    rw [hsub] at hpre
    have : -w ∈ Neg.neg ⁻¹' interior Ω := by simpa using hw
    rwa [hpre] at this
  have hconv : Convex ℝ (interior Ω) := hv.interior
  have hmid := hconv hw hneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  simpa [smul_neg] using hmid

lemma exists_balls_of_body {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    ∃ r₀ r₁ : ℝ, 0 < r₀ ∧ r₀ ≤ r₁ ∧ Metric.closedBall 0 r₀ ⊆ Ω ∧ Ω ⊆ Metric.closedBall 0 r₁ := by
  have h0 : (0 : Fin d → ℝ) ∈ interior Ω := zero_mem_interior_of_body hv hi hs
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨ε / 2, max (ε / 2) R, by positivity, le_max_left _ _, ?_, ?_⟩
  · exact (Metric.closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
  · exact hR.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))

lemma volume_body_pos_and_ne_top {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (hi : (interior Ω).Nonempty) : 0 < volume Ω ∧ volume Ω ≠ ⊤ := by
  refine ⟨?_, hc.measure_lt_top.ne⟩
  exact lt_of_lt_of_le (isOpen_interior.measure_pos volume hi) (measure_mono interior_subset)

lemma volume_body_toReal_pos {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (hi : (interior Ω).Nonempty) : 0 < (volume Ω).toReal :=
  ENNReal.toReal_pos (volume_body_pos_and_ne_top hc hi).1.ne'
    (volume_body_pos_and_ne_top hc hi).2

lemma freq_finite {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω) (R : ℝ) :
    (freq Ω R).Finite := by
  obtain ⟨M, hM⟩ := (hc.smul R).isBounded.subset_closedBall (0 : Fin d → ℝ)
  let N : ℤ := Int.ceil (max M 0)
  have hsub : freq Ω R ⊆
      (Fintype.piFinset fun _ : Fin d => Finset.Icc (-N) N : Set (Fin d → ℤ)) := by
    intro k hk
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    have hball : (fun i => (k i : ℝ)) ∈ Metric.closedBall (0 : Fin d → ℝ) M := hM hk
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    intro i
    have hi : |(k i : ℝ)| ≤ M := (norm_le_pi_norm (fun j => (k j : ℝ)) i).trans hball
    have hN : M ≤ (N : ℝ) := (le_max_left M 0).trans (Int.le_ceil _)
    have hlo : (-(N : ℝ)) ≤ (k i : ℝ) := by linarith [(abs_le.1 hi).1]
    have hhi : (k i : ℝ) ≤ (N : ℝ) := by linarith [(abs_le.1 hi).2]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  exact (Finset.finite_toSet _).subset hsub

/-! ## 2. Orthonormality of multidimensional Fourier characters on `𝕋^d` -/

lemma volume_torus_univ_eq_one (d : ℕ) :
    volume (Set.univ : Set (Fin d → UnitAddCircle)) = 1 := by
  have h1 : volume (Set.univ : Set UnitAddCircle) = 1 := by simp [AddCircle.measure_univ]
  rw [show (Set.univ : Set (Fin d → UnitAddCircle)) = Set.pi Set.univ fun _ => Set.univ by
    ext x; simp]
  rw [MeasureTheory.volume_pi_pi]
  simp [h1]

lemma volume_nodes_univ_eq_one (n d : ℕ) :
    volume (Set.univ : Set (Fin n → Fin d → UnitAddCircle)) = 1 := by
  rw [show (Set.univ : Set (Fin n → Fin d → UnitAddCircle)) =
      Set.pi Set.univ fun _ => Set.univ by ext x; simp]
  rw [MeasureTheory.volume_pi_pi]
  simp [volume_torus_univ_eq_one]

lemma integral_fourier_unitAddCircle (m : ℤ) :
    ∫ t : UnitAddCircle, (fourier m t : ℂ) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm
    simp [integral_const, Measure.real, AddCircle.measure_univ]
  · have hvol := UnitAddCircle.intervalIntegral_preimage (0 : ℝ)
      (fun t : UnitAddCircle => (fourier m t : ℂ))
    rw [← hvol, zero_add]
    have hc : (2 : ℂ) * ↑Real.pi * Complex.I * (m : ℂ) ≠ 0 := by
      have hm' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.2 hm
      simp [Real.pi_ne_zero, Complex.I_ne_zero, hm']
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ =>
          Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ) * (s : ℂ)) /
            ((2 : ℂ) * ↑Real.pi * Complex.I * (m : ℂ)))
          (fourier m (r : UnitAddCircle) : ℂ) r := by
      intro r _
      have harg : HasDerivAt (fun s : ℝ => 2 * ↑Real.pi * Complex.I * (m : ℂ) * (s : ℂ))
          ((2 : ℂ) * ↑Real.pi * Complex.I * (m : ℂ)) r := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (2 * ↑Real.pi * Complex.I * (m : ℂ))
      have hdiv := harg.cexp.div_const ((2 : ℂ) * ↑Real.pi * Complex.I * (m : ℂ))
      rw [mul_div_cancel_right₀ _ hc] at hdiv
      convert hdiv using 1
      simp [fourier_coe_apply]
    have hint : IntervalIntegrable (fun r : ℝ => (fourier m (r : UnitAddCircle) : ℂ)) volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp1 : Complex.exp (2 * ↑Real.pi * Complex.I * (m : ℂ)) = 1 := by
      rw [show (2 : ℂ) * ↑Real.pi * Complex.I * (m : ℂ) = (m : ℂ) * (2 * ↑Real.pi * Complex.I) by ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hexp1]

lemma integral_prod_fourier {d : ℕ} (k : Fin d → ℤ) :
    ∫ t : Fin d → UnitAddCircle, (∏ a : Fin d, (fourier (k a) (t a) : ℂ)) =
      if k = 0 then 1 else 0 := by
  have hpi : (volume : Measure (Fin d → UnitAddCircle)) =
      Measure.pi fun _ : Fin d => (volume : Measure UnitAddCircle) := rfl
  rw [hpi, MeasureTheory.integral_fintype_prod_eq_prod]
  simp_rw [integral_fourier_unitAddCircle]
  split_ifs with hk
  · subst hk; simp
  · obtain ⟨a, ha⟩ : ∃ a, k a ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hk (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

lemma star_fourier_eq {m : ℤ} {t : UnitAddCircle} :
    star (fourier m t : ℂ) = (fourier (-m) t : ℂ) := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp only [fourier_coe_apply, Complex.ofReal_one, div_one, Complex.star_def, ← Complex.exp_conj,
    map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Int.cast_neg, map_intCast]
  congr 1
  ring

lemma integral_prod_fourier_mul_star {d : ℕ} (k l : Fin d → ℤ) :
    ∫ t : Fin d → UnitAddCircle,
      (∏ a : Fin d, (fourier (k a) (t a) : ℂ)) *
        star (∏ a : Fin d, (fourier (l a) (t a) : ℂ)) =
      if k = l then 1 else 0 := by
  have hfun : (fun t : Fin d → UnitAddCircle =>
      (∏ a : Fin d, (fourier (k a) (t a) : ℂ)) *
        star (∏ a : Fin d, (fourier (l a) (t a) : ℂ))) =
      fun t => ∏ a : Fin d, (fourier ((k - l) a) (t a) : ℂ) := by
    funext t
    rw [star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [star_fourier_eq, Pi.sub_apply, sub_eq_add_neg]
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (t a)
    rw [← hr]
    simp only [fourier_coe_apply, Complex.ofReal_one, div_one, ← Complex.exp_add, Int.cast_add,
      Int.cast_neg]
    congr 1; ring
  rw [hfun, integral_prod_fourier]
  simp [sub_eq_zero]

lemma integral_norm_sq_trigSum {d : ℕ} (S : Finset (Fin d → ℤ)) (b : (Fin d → ℤ) → ℂ) :
    ∫ t : Fin d → UnitAddCircle,
      ‖∑ k ∈ S, b k * ∏ a : Fin d, (fourier (k a) (t a) : ℂ)‖ ^ 2 =
      ∑ k ∈ S, ‖b k‖ ^ 2 := by
  have hcomplex :
      ((∫ t : Fin d → UnitAddCircle,
        ‖∑ k ∈ S, b k * ∏ a : Fin d, (fourier (k a) (t a) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      ∑ k ∈ S, ((‖b k‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((∫ t : Fin d → UnitAddCircle,
        ‖∑ k ∈ S, b k * ∏ a : Fin d, (fourier (k a) (t a) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∫ t : Fin d → UnitAddCircle,
          ((‖∑ k ∈ S, b k * ∏ a : Fin d, (fourier (k a) (t a) : ℂ)‖ ^ 2 : ℝ) : ℂ) from
      (Complex.ofRealCLM.integral_comp_comm
        (Continuous.integrable_of_hasCompactSupport (by fun_prop)
          (HasCompactSupport.of_compactSpace _))).symm]
    have hexpand : ∀ t : Fin d → UnitAddCircle,
        ((‖∑ k ∈ S, b k * ∏ a : Fin d, (fourier (k a) (t a) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ S, ∑ l ∈ S, b k * star (b l) *
          ((∏ a : Fin d, (fourier (k a) (t a) : ℂ)) *
            star (∏ a : Fin d, (fourier (l a) (t a) : ℂ))) := by
      intro t
      rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def,
        star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [star_mul']
      ring
    simp_rw [hexpand]
    have hint : ∀ k l : Fin d → ℤ,
        Integrable (fun t : Fin d → UnitAddCircle =>
          b k * star (b l) *
            ((∏ a : Fin d, (fourier (k a) (t a) : ℂ)) *
              star (∏ a : Fin d, (fourier (l a) (t a) : ℂ)))) := fun k l =>
      (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (HasCompactSupport.of_compactSpace _))
    rw [integral_finset_sum _ fun k _ =>
      integrable_finset_sum _ fun l _ => hint k l]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finset_sum _ fun l _ => hint k l]
    have hinner : ∀ l ∈ S,
        ∫ t : Fin d → UnitAddCircle,
          b k * star (b l) *
            ((∏ a : Fin d, (fourier (k a) (t a) : ℂ)) *
              star (∏ a : Fin d, (fourier (l a) (t a) : ℂ))) =
        if k = l then ((‖b k‖ ^ 2 : ℝ) : ℂ) else 0 := by
      intro l _
      rw [integral_const_mul, integral_prod_fourier_mul_star]
      split_ifs with hkl
      · subst hkl
        rw [mul_one, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      · simp
    rw [Finset.sum_congr rfl hinner]
    simp [hk]
  exact_mod_cast hcomplex

/-! ## 3. Gram matrix structure: Hermitian, PSD, and factorization `Φ Φᴴ` -/

/-- Design matrix `Φ` indexed by `Fin n` and the finite set `S = (freq Ω R).toFinset`. -/
def designMatrix {d n : ℕ} (S : Finset (Fin d → ℤ))
    (x : Fin n → Fin d → UnitAddCircle) : Matrix (Fin n) S ℂ :=
  fun i k => ∏ a : Fin d, (fourier (k.1 a) (x i a) : ℂ)

lemma gram_eq_design_mul_conjTranspose {d n : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (R : ℝ) (x : Fin n → Fin d → UnitAddCircle) :
    let S := (freq_finite hc R).toFinset
    gram Ω R x = designMatrix S x * (designMatrix S x)ᴴ := by
  intro S
  ext i j
  simp only [gram, Matrix.mul_apply, Matrix.conjTranspose_apply, designMatrix]
  rw [finsum_mem_eq_finite_toFinset_sum _ (freq_finite hc R)]
  rw [← Finset.sum_coe_sort S]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [star_fourier_eq]
  obtain ⟨r₁, hr₁⟩ := QuotientAddGroup.mk_surjective (x i a)
  obtain ⟨r₂, hr₂⟩ := QuotientAddGroup.mk_surjective (x j a)
  rw [← hr₁, ← hr₂, ← QuotientAddGroup.mk_sub]
  simp only [fourier_coe_apply, div_one, ← Complex.exp_add, Int.cast_neg]
  congr 1; push_cast; ring

lemma gram_posSemidef {d n : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (R : ℝ) (x : Fin n → Fin d → UnitAddCircle) :
    (gram Ω R x).PosSemidef := by
  rw [gram_eq_design_mul_conjTranspose hc R x]
  exact Matrix.posSemidef_self_mul_conjTranspose _

lemma gram_posDef_of_det_ne_zero {d n : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (R : ℝ) (x : Fin n → Fin d → UnitAddCircle) (hdet : (gram Ω R x).det ≠ 0) :
    (gram Ω R x).PosDef :=
  (gram_posSemidef hc R x).posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hdet.isUnit)

/-! ## 4. Almost-sure nonsingularity of `gram Ω R x` -/

/-- A nonzero univariate trigonometric polynomial has finitely many zeros on `UnitAddCircle`. -/
lemma finite_zeros_univariate_trig {S : Finset ℤ} {c : ℤ → ℂ} (hsupp : ∃ k ∈ S, c k ≠ 0) :
    {t : UnitAddCircle | ∑ k ∈ S, c k * (fourier k t : ℂ) = 0}.Finite := by
  obtain ⟨k₀, hk₀, hck₀⟩ := hsupp
  let m : ℤ := S.min' ⟨k₀, hk₀⟩
  let P : Polynomial ℂ := ∑ k ∈ S, Polynomial.C (c k) * Polynomial.X ^ (k - m).toNat
  have hP_ne : P ≠ 0 := by
    intro h0
    have hcoeff : P.coeff (k₀ - m).toNat = 0 := by rw [h0]; simp
    have hcalc : P.coeff (k₀ - m).toNat = c k₀ := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]
      rw [Finset.sum_eq_single k₀]
      · simp
      · intro k hk hne
        have hkm : 0 ≤ k - m := sub_nonneg.2 (Finset.min'_le S k hk)
        have hk₀m : 0 ≤ k₀ - m := sub_nonneg.2 (Finset.min'_le S k₀ hk₀)
        have hneq : (k - m).toNat ≠ (k₀ - m).toNat := by omega
        simp [hneq, hneq.symm]
      · intro h; exact absurd hk₀ h
    exact hck₀ (hcalc.symm.trans hcoeff)
  have hroots : (P.roots.toFinset : Set ℂ).Finite := Finset.finite_toSet _
  have hinj : Function.Injective (fun t : UnitAddCircle => (fourier 1 t : ℂ)) := by
    intro t₁ t₂ h
    obtain ⟨r₁, hr₁⟩ := QuotientAddGroup.mk_surjective t₁
    obtain ⟨r₂, hr₂⟩ := QuotientAddGroup.mk_surjective t₂
    rw [← hr₁, ← hr₂] at h ⊢
    simp only [fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_one, mul_one] at h
    have hcexp : Complex.exp (2 * Real.pi * Complex.I * ((r₁ - r₂ : ℝ) : ℂ)) = 1 := by
      have hdiv : Complex.exp (2 * Real.pi * Complex.I * (r₁ : ℂ)) /
          Complex.exp (2 * Real.pi * Complex.I * (r₂ : ℂ)) = 1 := by
        rw [h, div_self (Complex.exp_ne_zero _)]
      rw [← Complex.exp_sub] at hdiv
      convert hdiv using 2
      push_cast; ring
    rw [Complex.exp_eq_one_iff] at hcexp
    obtain ⟨n, hn⟩ := hcexp
    have hr : r₁ - r₂ = (n : ℝ) := by
      have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hc : ((r₁ - r₂ : ℝ) : ℂ) = (n : ℂ) := by
        apply mul_left_cancel₀ hne
        calc (2 * Real.pi * Complex.I : ℂ) * ((r₁ - r₂ : ℝ) : ℂ)
            = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
          _ = (2 * Real.pi * Complex.I) * (n : ℂ) := by ring
      exact_mod_cast hc
    have hzero : (((r₁ - r₂ : ℝ) : UnitAddCircle)) = 0 := by
      rw [hr]
      exact (QuotientAddGroup.eq_zero_iff (n : ℝ)).2 ⟨n, by simp⟩
    rw [QuotientAddGroup.mk_sub] at hzero
    exact sub_eq_zero.1 hzero
  refine (hroots.preimage (hinj.injOn)).subset ?_
  intro t ht
  simp only [mem_preimage, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne,
    Polynomial.IsRoot.def]
  have heval : P.eval (fourier 1 t : ℂ) =
      (fourier (-m) t : ℂ) * ∑ k ∈ S, c k * (fourier k t : ℂ) := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : 0 ≤ k - m := sub_nonneg.2 (Finset.min'_le S k hk)
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective t
    rw [← hr]
    simp only [fourier_coe_apply, Complex.ofReal_one, div_one, Int.cast_one, mul_one, Int.cast_neg,
      ← Complex.exp_nat_mul]
    symm
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    have hk_eq : ((k - m).toNat : ℤ) = k - m := Int.toNat_of_nonneg hkm
    have hk_c : (((k - m).toNat : ℕ) : ℂ) = ((k - m : ℤ) : ℂ) := by exact_mod_cast hk_eq
    rw [hk_c]; push_cast; ring
  rw [heval, ht, mul_zero]

lemma volume_singleton_unitAddCircle (x : UnitAddCircle) :
    volume ({x} : Set UnitAddCircle) = 0 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hmp := UnitAddCircle.measurePreserving_mk 0
  rw [← hmp.measure_preimage (MeasurableSet.singleton _).nullMeasurableSet]
  have hcount : (((↑) : ℝ → UnitAddCircle) ⁻¹' {(r : UnitAddCircle)}).Countable := by
    have heq : (((↑) : ℝ → UnitAddCircle) ⁻¹' {(r : UnitAddCircle)}) =
        Set.range (fun n : ℤ => r + (n : ℝ)) := by
      ext s
      simp only [mem_preimage, mem_singleton_iff, Set.mem_range]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
      constructor
      · rintro ⟨n, hn⟩
        refine ⟨-n, ?_⟩
        have : (n : ℝ) = -s + r := by simpa [zsmul_eq_mul] using hn
        push_cast; linarith
      · rintro ⟨n, rfl⟩
        refine ⟨-n, ?_⟩
        simp [zsmul_eq_mul]
    rw [heq]
    exact Set.countable_range _
  exact le_antisymm (le_trans (Measure.restrict_apply_le _ _) (le_of_eq (hcount.measure_zero volume)))
    bot_le

/-- A nonzero multivariate trigonometric polynomial on `𝕋^d` vanishes on a set of measure zero. -/
lemma volume_trig_zero_eq_zero : ∀ {d : ℕ} (S : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ),
    (∃ k ∈ S, c k ≠ 0) →
    volume {t : Fin d → UnitAddCircle |
      ∑ k ∈ S, c k * ∏ a : Fin d, (fourier (k a) (t a) : ℂ) = 0} = 0
  | 0, S, c, ⟨k₀, hk₀, hck₀⟩ => by
    have huniq : S = {k₀} := by
      ext k
      simp only [Finset.mem_singleton]
      exact ⟨fun _ => Subsingleton.elim _ _, fun h => h ▸ hk₀⟩
    subst huniq
    have hemp : {t : Fin 0 → UnitAddCircle |
        ∑ k ∈ ({k₀} : Finset (Fin 0 → ℤ)), c k * ∏ a : Fin 0, (fourier (k a) (t a) : ℂ) = 0} = ∅ := by
      ext t
      simp [hck₀]
    rw [hemp, measure_empty]
  | d + 1, S, c, ⟨k₀, hk₀, hck₀⟩ => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => UnitAddCircle) 0
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) => UnitAddCircle) 0
    let Z : Set (Fin (d + 1) → UnitAddCircle) :=
      {t | ∑ k ∈ S, c k * ∏ a : Fin (d + 1), (fourier (k a) (t a) : ℂ) = 0}
    have hZ_meas : MeasurableSet Z :=
      isClosed_eq (by fun_prop) continuous_const |>.measurableSet
    change volume Z = 0
    have hZ_eq : volume Z = (volume.prod volume) (e.symm ⁻¹' Z) :=
      (hmp.symm.measure_preimage hZ_meas.nullMeasurableSet).symm
    rw [hZ_eq, Measure.prod_apply_symm (e.symm.measurable hZ_meas)]
    -- Rewrite the sum by grouping on `k 0 : ℤ`
    let S0 : Finset ℤ := S.image (fun k => k 0)
    let Stail (m : ℤ) : Finset (Fin d → ℤ) :=
      (S.filter fun k => k 0 = m).image Fin.tail
    let Q (m : ℤ) (t' : Fin d → UnitAddCircle) : ℂ :=
      ∑ l ∈ Stail m, c (Fin.cons m l) * ∏ a : Fin d, (fourier (l a) (t' a) : ℂ)
    have hrewrite : ∀ (t0 : UnitAddCircle) (t' : Fin d → UnitAddCircle),
        e.symm (t0, t') ∈ Z ↔ ∑ m ∈ S0, Q m t' * (fourier m t0 : ℂ) = 0 := by
      intro t0 t'
      simp only [Z, mem_preimage, mem_setOf_eq]
      have hsum :
          ∑ k ∈ S, c k * ∏ a : Fin (d + 1), (fourier (k a) (e.symm (t0, t') a) : ℂ) =
          ∑ m ∈ S0, Q m t' * (fourier m t0 : ℂ) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := S) (g := fun k => k 0) (t := S0)
          (fun k hk => Finset.mem_image_of_mem _ hk)]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Q, Finset.sum_mul]
        rw [Finset.sum_image]
        · refine Finset.sum_congr rfl fun k hk => ?_
          have hkm : k 0 = m := (Finset.mem_filter.1 hk).2
          have hcons : Fin.cons m (Fin.tail k) = k := by
            ext i; refine Fin.cases ?_ ?_ i
            · simpa using hkm.symm
            · intro j; simp [Fin.tail]
          rw [hcons, Fin.prod_univ_succ]
          have h0 : e.symm (t0, t') 0 = t0 := by simp [e]
          have htail : ∀ j : Fin d, e.symm (t0, t') j.succ = t' j := by
            intro j; simp [e]
          simp only [h0, htail, hkm, Fin.tail]
          ring
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := (Finset.mem_filter.1 hk₁).2
          have h2 := (Finset.mem_filter.1 hk₂).2
          ext i
          refine Fin.cases ?_ ?_ i
          · exact h1.trans h2.symm
          · intro j; exact congrFun heq j
      rw [hsum]
    have hQ0_nz : volume {t' : Fin d → UnitAddCircle | Q (k₀ 0) t' = 0} = 0 := by
      refine volume_trig_zero_eq_zero (Stail (k₀ 0)) (fun l => c (Fin.cons (k₀ 0) l)) ?_
      refine ⟨Fin.tail k₀, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hk₀, rfl⟩), ?_⟩
      have : Fin.cons (k₀ 0) (Fin.tail k₀) = k₀ := Fin.cons_self_tail k₀
      rwa [this]
    have hae : ∀ᵐ t' : Fin d → UnitAddCircle,
        volume ((fun t0 : UnitAddCircle => (t0, t')) ⁻¹' (e.symm ⁻¹' Z)) = 0 := by
      filter_upwards [compl_mem_ae_iff.2 hQ0_nz] with t' ht'
      have hfin : ((fun t0 : UnitAddCircle => (t0, t')) ⁻¹' (e.symm ⁻¹' Z)).Finite := by
        have heq : ((fun t0 : UnitAddCircle => (t0, t')) ⁻¹' (e.symm ⁻¹' Z)) =
            {t0 : UnitAddCircle | ∑ m ∈ S0, Q m t' * (fourier m t0 : ℂ) = 0} := by
          ext t0; exact hrewrite t0 t'
        rw [heq]
        exact finite_zeros_univariate_trig
          ⟨k₀ 0, Finset.mem_image_of_mem _ hk₀, ht'⟩
      haveI : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨volume_singleton_unitAddCircle⟩
      exact hfin.measure_zero volume
    rw [lintegral_congr_ae hae, lintegral_zero]

/-- Almost-sure nonsingularity of any square submatrix of distinct Fourier characters. -/
lemma volume_square_fourier_det_zero {d : ℕ} :
    ∀ {n : ℕ} (k : Fin n ↪ (Fin d → ℤ)),
      volume {x : Fin n → Fin d → UnitAddCircle |
        (Matrix.of fun (i j : Fin n) => ∏ a : Fin d, (fourier (k j a) (x i a) : ℂ)).det = 0} = 0
  | 0, k => by
    have hemp : {x : Fin 0 → Fin d → UnitAddCircle |
        (Matrix.of fun (i j : Fin 0) => ∏ a : Fin d, (fourier (k j a) (x i a) : ℂ)).det = 0} = ∅ := by
      ext x; simp
    rw [hemp, measure_empty]
  | n + 1, k => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin d → UnitAddCircle) 0
    have hmp : MeasurePreserving e volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Fin d → UnitAddCircle) 0
    let M (x : Fin (n + 1) → Fin d → UnitAddCircle) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.of fun i j => ∏ a : Fin d, (fourier (k j a) (x i a) : ℂ)
    let Z : Set (Fin (n + 1) → Fin d → UnitAddCircle) := {x | (M x).det = 0}
    have hM_cont : Continuous (fun x => (M x).det) := by
      have heq : (fun x => (M x).det) = fun x =>
          ∑ σ : Equiv.Perm (Fin (n + 1)),
            (Equiv.Perm.sign σ : ℂ) * ∏ i : Fin (n + 1), M x (σ i) i := by
        funext x; rw [Matrix.det_apply]; simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      fun_prop
    have hZ_meas : MeasurableSet Z := (isClosed_eq hM_cont continuous_const).measurableSet
    change volume Z = 0
    have hZ_eq : volume Z = (volume.prod volume) (e.symm ⁻¹' Z) :=
      (hmp.symm.measure_preimage hZ_meas.nullMeasurableSet).symm
    rw [hZ_eq, Measure.prod_apply_symm (e.symm.measurable hZ_meas)]
    -- Cofactor expansion along row 0: `det (M (e.symm (t0, x'))) = ∑ j, c_j(x') * χ_{k j}(t0)`
    let k' : Fin n ↪ (Fin d → ℤ) :=
      ⟨fun j => k j.succ, fun _ _ h => Fin.succ_injective _ (k.injective h)⟩
    let M' (x' : Fin n → Fin d → UnitAddCircle) : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => ∏ a : Fin d, (fourier (k' j a) (x' i a) : ℂ)
    have hIH : volume {x' : Fin n → Fin d → UnitAddCircle | (M' x').det = 0} = 0 :=
      volume_square_fourier_det_zero k'
    have hae : ∀ᵐ x' : Fin n → Fin d → UnitAddCircle,
        volume ((fun t0 : Fin d → UnitAddCircle => (t0, x')) ⁻¹' (e.symm ⁻¹' Z)) = 0 := by
      filter_upwards [compl_mem_ae_iff.2 hIH] with x' hx'
      let S : Finset (Fin d → ℤ) := Finset.univ.image k
      let coeff (j : Fin (n + 1)) : ℂ :=
        (-1 : ℂ) ^ (j : ℕ) *
          ((M (e.symm (0, x'))).submatrix Fin.succ j.succAbove).det
      have hdet_eq : ∀ t0 : Fin d → UnitAddCircle,
          (M (e.symm (t0, x'))).det =
            ∑ j : Fin (n + 1), coeff j * ∏ a : Fin d, (fourier (k j a) (t0 a) : ℂ) := by
        intro t0
        rw [Matrix.det_succ_row_zero]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsub : (M (e.symm (t0, x'))).submatrix Fin.succ j.succAbove =
            (M (e.symm (0, x'))).submatrix Fin.succ j.succAbove := by
          ext i l
          simp [M, e]
        have h0 : M (e.symm (t0, x')) 0 j = ∏ a : Fin d, (fourier (k j a) (t0 a) : ℂ) := by
          simp [M, e]
        rw [hsub, h0]
        simp only [coeff]
        ring
      have hcoeff0 : coeff 0 ≠ 0 := by
        have hsub0 : (M (e.symm (0, x'))).submatrix Fin.succ (0 : Fin (n + 1)).succAbove = M' x' := by
          ext i l
          simp [M, M', k', e]
          rfl
        simp only [coeff, Fin.val_zero, pow_zero, one_mul, hsub0]
        exact hx'
      -- Rewrite `∑ j, coeff j * χ_{k j}(t0)` as `∑ f ∈ S, c f * χ_f(t0)`
      let c : (Fin d → ℤ) → ℂ := fun f =>
        if h : ∃ j : Fin (n + 1), k j = f then coeff h.choose else 0
      have hset_eq : ((fun t0 : Fin d → UnitAddCircle => (t0, x')) ⁻¹' (e.symm ⁻¹' Z)) =
          {t0 : Fin d → UnitAddCircle |
            ∑ f ∈ S, c f * ∏ a : Fin d, (fourier (f a) (t0 a) : ℂ) = 0} := by
        ext t0
        simp only [mem_preimage, Z, mem_setOf_eq, hdet_eq]
        have hsum : ∑ f ∈ S, c f * ∏ a : Fin d, (fourier (f a) (t0 a) : ℂ) =
            ∑ j : Fin (n + 1), coeff j * ∏ a : Fin d, (fourier (k j a) (t0 a) : ℂ) := by
          rw [Finset.sum_image (fun a _ b _ hab => k.injective hab)]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hex : ∃ j', k j' = k j := ⟨j, rfl⟩
          have hch : hex.choose = j := k.injective hex.choose_spec
          simp [c, hex, hch]
        rw [hsum]
      rw [hset_eq]
      refine volume_trig_zero_eq_zero S c ⟨k 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0), ?_⟩
      have hex : ∃ j', k j' = k 0 := ⟨0, rfl⟩
      have hch : hex.choose = 0 := k.injective hex.choose_spec
      simp [c, hex, hch, hcoeff0]
    rw [lintegral_congr_ae hae, lintegral_zero]

/-- Almost-sure nonsingularity of `gram Ω R x` whenever `1 ≤ n ≤ (freq Ω R).ncard`. -/
lemma volume_gram_det_zero {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (R : ℝ) {n : ℕ} (hn : n ≤ (freq Ω R).ncard) :
    volume {x : Fin n → Fin d → UnitAddCircle | (gram Ω R x).det = 0} = 0 := by
  let S := (freq_finite hc R).toFinset
  have hcard : n ≤ S.card := by
    rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hle : Fintype.card (Fin n) ≤ Fintype.card S := by simp [hcard]
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hle
  let k : Fin n ↪ (Fin d → ℤ) := emb.trans (Function.Embedding.subtype _)
  have hsub : {x : Fin n → Fin d → UnitAddCircle | (gram Ω R x).det = 0} ⊆
      {x : Fin n → Fin d → UnitAddCircle |
        (Matrix.of fun (i j : Fin n) => ∏ a : Fin d, (fourier (k j a) (x i a) : ℂ)).det = 0} := by
    intro x hx
    simp only [mem_setOf_eq] at hx ⊢
    by_contra hdet
    let Ψ : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => ∏ a : Fin d, (fourier (k j a) (x i a) : ℂ)
    have hG : gram Ω R x = designMatrix S x * (designMatrix S x)ᴴ :=
      gram_eq_design_mul_conjTranspose hc R x
    -- If `gram Ω R x` has det 0, there exists `v ≠ 0` with `(gram Ω R x).mulVec v = 0`,
    -- hence `(designMatrix S x)ᴴ.mulVec v = 0`, hence `Ψᴴ.mulVec v = 0`, contradicting `Ψ.det ≠ 0`.
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hx
    have hzero : ∀ s : S, ((designMatrix S x)ᴴ.mulVec v) s = 0 := by
      have hsum : ∑ s : S, ‖((designMatrix S x)ᴴ.mulVec v) s‖ ^ 2 = 0 := by
        have hre : (star v ⬝ᵥ (designMatrix S x).mulVec ((designMatrix S x)ᴴ.mulVec v)).re = 0 := by
          rw [Matrix.mulVec_mulVec, ← hG, hv0, dotProduct_zero, Complex.zero_re]
        have hcalc : star v ⬝ᵥ (designMatrix S x).mulVec ((designMatrix S x)ᴴ.mulVec v) =
            ∑ s : S, (((‖((designMatrix S x)ᴴ.mulVec v) s‖ ^ 2 : ℝ)) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum,
            Pi.star_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          have h1 : ∑ i : Fin n, ∑ j : Fin n,
              star (v i) * (designMatrix S x i s * (star (designMatrix S x j s) * v j)) =
              star (∑ i : Fin n, star (designMatrix S x i s) * v i) *
              (∑ j : Fin n, star (designMatrix S x j s) * v j) := by
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [star_mul', star_star]; ring
          rw [h1, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hcalc, ← Complex.ofReal_sum, Complex.ofReal_re] at hre
        exact hre
      intro s
      have hle0 := Finset.single_le_sum (f := fun s : S => ‖((designMatrix S x)ᴴ.mulVec v) s‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ s)
      rw [hsum] at hle0
      have hnorm0 : ‖((designMatrix S x)ᴴ.mulVec v) s‖ = 0 := by nlinarith [norm_nonneg (((designMatrix S x)ᴴ.mulVec v) s)]
      exact norm_eq_zero.1 hnorm0
    have hΨv : Ψᴴ.mulVec v = 0 := by
      ext j
      simpa [Ψ, k, designMatrix, Matrix.mulVec, Matrix.conjTranspose_apply] using hzero (emb j)
    have hdetH : Ψᴴ.det ≠ 0 := by
      rw [Matrix.det_conjTranspose]
      exact star_ne_zero.2 hdet
    exact hdetH (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv_ne, hΨv⟩)
  exact measure_mono_null hsub (volume_square_fourier_det_zero k)

/-! ## 5. Infinite expectation of `V` for `d ∈ {1, 2}` and `2 ≤ n ≤ p(R)` -/

/-- For a positive definite matrix `G` and unit vector `a`, `tr(G⁻¹) ≥ (aᴴ G a)⁻¹`. -/
lemma trace_inv_ge_inv_quad {n : ℕ} {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    {a : Fin n → ℂ} (ha : ∑ i, ‖a i‖ ^ 2 = 1) :
    (star a ⬝ᵥ G.mulVec a).re⁻¹ ≤ (G⁻¹).trace.re := by
  have hGinv : (G⁻¹).PosDef := hG.inv
  have hq_pos : 0 < (star a ⬝ᵥ G.mulVec a).re := by
    have ha0 : a ≠ 0 := by
      intro h0; simp [h0] at ha
    have h := hG.re_dotProduct_pos ha0
    simpa [Matrix.mulVec] using h
  -- Use Cauchy-Schwarz on the spectral basis of `G`!
  -- Let `U = hG.isHermitian.eigenvectorUnitary`, `λ = hG.isHermitian.eigenvalues`.
  -- Then `aᴴ G a = ∑ i, λ_i |b_i|²`, `tr(G⁻¹) = ∑ i, λ_i⁻¹`, and `∑ i, |b_i|² = 1`.
  -- Wait: `1 = ∑ |b_i|² ≤ (∑ λ_i |b_i|²) * (∑ λ_i⁻¹ |b_i|²) ≤ (aᴴ G a) * (∑ λ_i⁻¹)`!
  -- Even simpler: by Cauchy-Schwarz on `(G^{1/2} a)` and `(G^{-1/2} a)`:
  -- Let `b_i = (Uᴴ a)_i`. Then `∑ |b_i|² = ∑ |a_i|² = 1`, `aᴴ G a = ∑ λ_i |b_i|²`,
  -- and `tr(G⁻¹) = ∑ λ_i⁻¹`.
  have hH := hG.isHermitian
  let U : Matrix (Fin n) (Fin n) ℂ := (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)
  let lam : Fin n → ℝ := hH.eigenvalues
  have hlam_pos : ∀ i, 0 < lam i := hG.eigenvalues_pos
  have hspec : G = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ := hH.spectral_theorem
  have hU_mul : Uᴴ * U = 1 := by
    have := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hU_mul' : U * Uᴴ = 1 := by
    have := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose] using this
  have hspec_inv : G⁻¹ = U * Matrix.diagonal (fun i => ((lam i)⁻¹ : ℂ)) * Uᴴ := by
    apply Matrix.inv_eq_right_inv
    rw [hspec]
    calc (U * Matrix.diagonal (RCLike.ofReal ∘ lam) * Uᴴ) *
          (U * Matrix.diagonal (fun i => ((lam i)⁻¹ : ℂ)) * Uᴴ)
        = U * (Matrix.diagonal (RCLike.ofReal ∘ lam) * (Uᴴ * U) *
            Matrix.diagonal (fun i => ((lam i)⁻¹ : ℂ))) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (RCLike.ofReal ∘ lam) *
            Matrix.diagonal (fun i => ((lam i)⁻¹ : ℂ))) * Uᴴ := by rw [hU_mul, Matrix.mul_one]
      _ = U * 1 * Uᴴ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases hij : i = j
          · subst hij
            simp [Matrix.diagonal_apply_eq, (hlam_pos i).ne']
          · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
      _ = 1 := by rw [Matrix.mul_one, hU_mul']
  have htrace : (G⁻¹).trace.re = ∑ i : Fin n, (lam i)⁻¹ := by
    rw [hspec_inv, Matrix.trace_mul_cycle, hU_mul, Matrix.one_mul, Matrix.trace_diagonal]
    simp
  let b : Fin n → ℂ := Uᴴ.mulVec a
  have hb_norm : ∑ i : Fin n, ‖b i‖ ^ 2 = 1 := by
    have h1 : star b ⬝ᵥ b = star a ⬝ᵥ a := by
      simp only [b, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU_mul', Matrix.vecMul_one]
    have hre := congrArg Complex.re h1
    have hsq : ∀ v : Fin n → ℂ, (star v ⬝ᵥ v).re = ∑ i, ‖v i‖ ^ 2 := by
      intro v
      simp only [dotProduct, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [hsq b, hsq a] at hre
    linarith
  have hquad : (star a ⬝ᵥ G.mulVec a).re = ∑ i : Fin n, lam i * ‖b i‖ ^ 2 := by
    have h1 : star a ⬝ᵥ G.mulVec a =
        star b ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ lam)).mulVec b := by
      rw [hspec]
      simp only [b, ← Matrix.mulVec_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
        Matrix.dotProduct_mulVec]
    rw [h1]
    simp only [dotProduct, Matrix.mulVec_diagonal, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal]
    rw [mul_left_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [htrace, hquad]
  rw [inv_le_iff_one_le_mul₀' (by rwa [← hquad])]
  have hcs : (∑ i : Fin n, ‖b i‖ ^ 2) ^ 2 ≤
      (∑ i : Fin n, lam i * ‖b i‖ ^ 2) * (∑ i : Fin n, (lam i)⁻¹ * ‖b i‖ ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (lam i) * ‖b i‖) (fun i => Real.sqrt (lam i)⁻¹ * ‖b i‖)
    convert h using 2
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_mul_mul_comm, ← Real.sqrt_mul (hlam_pos i).le, mul_inv_cancel₀ (hlam_pos i).ne',
        Real.sqrt_one, one_mul, sq]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (hlam_pos i).le]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, Real.sq_sqrt (inv_nonneg.2 (hlam_pos i).le)]
  have hle : ∑ i : Fin n, (lam i)⁻¹ * ‖b i‖ ^ 2 ≤ ∑ i : Fin n, (lam i)⁻¹ := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hbi : ‖b i‖ ^ 2 ≤ 1 := by
      rw [← hb_norm]
      exact Finset.single_le_sum (f := fun j : Fin n => ‖b j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact mul_le_of_le_one_right (inv_nonneg.2 (hlam_pos i).le) hbi
  rw [hb_norm, one_pow] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hle (Finset.sum_nonneg fun i _ =>
    mul_nonneg (hlam_pos i).le (sq_nonneg _)))

lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have h1 : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
      Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) *
        (Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    · congr 1; push_cast; ring
    · have : (((θ / 2 : ℝ) : ℂ) * Complex.I + ((-(θ / 2) : ℝ) : ℂ) * Complex.I) = 0 := by
        push_cast; ring
      rw [this, Complex.exp_zero]
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : Complex.exp (((θ / 2 : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((-(θ / 2) : ℝ) : ℂ) * Complex.I) =
      (2 : ℂ) * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  rw [h2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs]
  have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hsin
  linarith

lemma lintegral_inv_sq_Ioc_eq_top :
    ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ 2)⁻¹ = ⊤ := by
  by_contra hne
  let M := (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ 2)⁻¹).toReal
  let a : ℝ := (M + 4)⁻¹
  have ha0 : 0 < a := inv_pos.2 (by positivity)
  have ha_lt : a < 1 / 2 := by
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)]
    have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
    linarith
  have hsub : Ioc a (1 / 2) ⊆ Ioc (0 : ℝ) (1 / 2) := fun t ht => ⟨lt_trans ha0 ht.1, ht.2⟩
  have hle : ∫⁻ t in Ioc a (1 / 2), ENNReal.ofReal (t ^ 2)⁻¹ ≤
      ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ 2)⁻¹ :=
    lintegral_mono_set hsub
  have hint : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹) volume a (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le ha_lt.le] at ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le ha0 ht.1).ne'
    exact ((continuous_pow 2).continuousAt.inv₀ (pow_ne_zero 2 ht0)).continuousWithinAt
  have hval : ∫ t in a..(1 / 2 : ℝ), (t ^ 2)⁻¹ = a⁻¹ - 2 := by
    have hderiv : ∀ t ∈ uIcc a (1 / 2 : ℝ), HasDerivAt (fun s => -s⁻¹) (t ^ 2)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le ha_lt.le] at ht
      have ht0 : t ≠ 0 := (lt_of_lt_of_le ha0 ht.1).ne'
      have h1 : HasDerivAt (fun s : ℝ => -(s⁻¹)) (-(-(t ^ 2)⁻¹)) t := (hasDerivAt_inv ht0).neg
      simpa using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hl_eq : ∫⁻ t in Ioc a (1 / 2), ENNReal.ofReal (t ^ 2)⁻¹ = ENNReal.ofReal (a⁻¹ - 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.1) (ae_of_all _ fun t => by positivity),
      ← intervalIntegral.integral_of_le ha_lt.le, hval]
  rw [hl_eq] at hle
  have hle_real : a⁻¹ - 2 ≤ M := by
    have := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_ofReal (by simp [a]; linarith [ENNReal.toReal_nonneg (a := ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (t ^ 2)⁻¹)])] at this
  simp only [a, inv_inv] at hle_real
  linarith

lemma lintegral_inv_Ioc_eq_top :
    ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal t⁻¹ = ⊤ := by
  by_contra hne
  let M := (∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal t⁻¹).toReal
  let a : ℝ := Real.exp (-(M + 4))
  have ha0 : 0 < a := Real.exp_pos _
  have ha_lt : a < 1 / 2 := by
    have h1 : Real.exp (-(M + 4)) < Real.exp (-1) :=
      Real.exp_lt_exp.2 (by linarith [ENNReal.toReal_nonneg (a := ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal t⁻¹)])
    have h2 : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg, inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)]
      linarith [Real.add_one_lt_exp (one_ne_zero)]
    exact lt_trans h1 h2
  have hsub : Ioc a (1 / 2) ⊆ Ioc (0 : ℝ) (1 / 2) := fun t ht => ⟨lt_trans ha0 ht.1, ht.2⟩
  have hle : ∫⁻ t in Ioc a (1 / 2), ENNReal.ofReal t⁻¹ ≤
      ∫⁻ t in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal t⁻¹ :=
    lintegral_mono_set hsub
  have hint : IntervalIntegrable (fun t : ℝ => t⁻¹) volume a (1 / 2) := by
    refine ContinuousOn.intervalIntegrable ?_
    intro t ht
    rw [Set.uIcc_of_le ha_lt.le] at ht
    exact (ContinuousAt.inv₀ continuousAt_id (lt_of_lt_of_le ha0 ht.1).ne').continuousWithinAt
  have hval : ∫ t in a..(1 / 2 : ℝ), t⁻¹ = Real.log (1 / 2) - Real.log a := by
    rw [integral_inv_of_pos ha0 (by norm_num), Real.log_div (by norm_num) ha0.ne']
  have hl_eq : ∫⁻ t in Ioc a (1 / 2), ENNReal.ofReal t⁻¹ =
      ENNReal.ofReal (Real.log (1 / 2) - Real.log a) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint.1 (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        exact inv_nonneg.2 (lt_trans ha0 ht.1).le),
      ← intervalIntegral.integral_of_le ha_lt.le, hval]
  rw [hl_eq] at hle
  have hlog_half : -1 < Real.log (1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
    have hlog2 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) h2e
    linarith
  have hlog_a : Real.log a = -(M + 4) := Real.log_exp _
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hle_real : Real.log (1 / 2) - Real.log a ≤ M := by
    have := ENNReal.toReal_mono hne hle
    rwa [ENNReal.toReal_ofReal (by linarith)] at this
  linarith

/-- Infinite expectation of `noiseV` and `noiseVTop` for `d ∈ {1, 2}` and `2 ≤ n ≤ p(R)`. -/
lemma infinite_mean_dim_le_two {d : ℕ} (hd : d = 1 ∨ d = 2) {Ω : Set (Fin d → ℝ)}
    (hc : IsCompact Ω) (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω)
    {R : ℝ} (hR : 0 < R) {n : ℕ} (hn2 : 2 ≤ n) (hnp : n ≤ (freq Ω R).ncard) :
    (∫⁻ x : Fin n → Fin d → UnitAddCircle, ENNReal.ofReal (noiseV Ω R x)) = ⊤ ∧
    (∫⁻ x : Fin n → Fin d → UnitAddCircle, noiseVTop Ω R x) = ⊤ := by
  have hmain : (∫⁻ x : Fin n → Fin d → UnitAddCircle, ENNReal.ofReal (noiseV Ω R x)) = ⊤ := by
    obtain ⟨r₀, r₁, hr₀, hr₀₁, _, hΩ_sub⟩ := exists_balls_of_body hc hv hi hs
    have hr₁ : 0 < r₁ := lt_of_lt_of_le hr₀ hr₀₁
    let S := (freq_finite hc R).toFinset
    let p : ℕ := S.card
    have hp_pos : 0 < p := by
      have : n ≤ S.card := by rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      change 0 < S.card; omega
    -- Construct the unit vector `a = (1/√2, -1/√2, 0, …, 0)`
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    have hi01 : i0 ≠ i1 := by simp [i0, i1]
    let a : Fin n → ℂ := fun i =>
      if i = i0 then ((Real.sqrt 2)⁻¹ : ℂ) else if i = i1 then -((Real.sqrt 2)⁻¹ : ℂ) else 0
    have ha_norm : ∑ i : Fin n, ‖a i‖ ^ 2 = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i1⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i0).erase i1, ‖a i‖ ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have h1 : i ≠ i1 := (Finset.mem_erase.1 hi).1
          have h0 : i ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
          simp [a, h0, h1]
      rw [hrest, add_zero]
      simp [a, hi01.symm, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    -- Constant `C > 0` such that for all `x` and all lifts `z ∈ ℝ^d` of `x i0 - x i1`,
    -- `(aᴴ G a).re ≤ C * ∑ a, (z a)²`.
    let C : ℝ := (p : ℝ) * (2 * Real.pi * r₁ * R) ^ 2 * (d : ℝ)
    have hd_pos : (0 : ℝ) < (d : ℝ) := by rcases hd with rfl | rfl <;> norm_num
    have hC_pos : 0 < C := by positivity
    have hquad_bound : ∀ (x : Fin n → Fin d → UnitAddCircle) (z : Fin d → ℝ),
        (∀ m : Fin d, x i0 m - x i1 m = (z m : UnitAddCircle)) →
        (star a ⬝ᵥ (gram Ω R x).mulVec a).re ≤ C * ∑ m : Fin d, (z m) ^ 2 := by
      intro x z hz
      have hG := gram_eq_design_mul_conjTranspose hc R x
      have hcalc : (star a ⬝ᵥ (gram Ω R x).mulVec a).re =
          (1 / 2 : ℝ) * ∑ k ∈ S,
            ‖(∏ m : Fin d, (fourier (k m) (x i0 m) : ℂ)) -
              (∏ m : Fin d, (fourier (k m) (x i1 m) : ℂ))‖ ^ 2 := by
        rw [hG]
        have hstep : star a ⬝ᵥ (designMatrix S x * (designMatrix S x)ᴴ).mulVec a =
            ∑ k : S, (((‖((designMatrix S x)ᴴ.mulVec a) k‖ ^ 2 : ℝ)) : ℂ) := by
          rw [← Matrix.mulVec_mulVec]
          simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Finset.mul_sum,
            Pi.star_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          have h1 : ∑ i : Fin n, ∑ j : Fin n,
              star (a i) * (designMatrix S x i k * (star (designMatrix S x j k) * a j)) =
              star (∑ i : Fin n, star (designMatrix S x i k) * a i) *
              (∑ j : Fin n, star (designMatrix S x j k) * a j) := by
            rw [star_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [star_mul', star_star]; ring
          rw [h1, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        rw [hstep, ← Complex.ofReal_sum, Complex.ofReal_re]
        have hcoe : ∑ k : S, ‖((designMatrix S x)ᴴ.mulVec a) k‖ ^ 2 =
            ∑ k ∈ S, ‖∑ j : Fin n, star (∏ m : Fin d, (fourier (k m) (x j m) : ℂ)) * a j‖ ^ 2 := by
          rw [← Finset.sum_coe_sort S]
          rfl
        rw [hcoe, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsum_j : ∑ j : Fin n, star (∏ m : Fin d, (fourier (k m) (x j m) : ℂ)) * a j =
            ((Real.sqrt 2)⁻¹ : ℂ) *
              star ((∏ m : Fin d, (fourier (k m) (x i0 m) : ℂ)) -
                (∏ m : Fin d, (fourier (k m) (x i1 m) : ℂ))) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
            ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hi01.symm, Finset.mem_univ i1⟩)]
          have hrest : ∑ j ∈ (Finset.univ.erase i0).erase i1,
              star (∏ m : Fin d, (fourier (k m) (x j m) : ℂ)) * a j = 0 :=
            Finset.sum_eq_zero fun j hj => by
              have h1 : j ≠ i1 := (Finset.mem_erase.1 hj).1
              have h0 : j ≠ i0 := (Finset.mem_erase.1 (Finset.mem_erase.1 hj).2).1
              simp [a, h0, h1]
          rw [hrest, add_zero]
          simp only [a, ↓reduceIte, hi01.symm, star_sub]
          ring
        rw [hsum_j, norm_mul, norm_star, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg 2), mul_pow, inv_pow,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
      rw [hcalc]
      have hterm : ∀ k ∈ S,
          ‖(∏ m : Fin d, (fourier (k m) (x i0 m) : ℂ)) -
            (∏ m : Fin d, (fourier (k m) (x i1 m) : ℂ))‖ ^ 2 ≤
            (2 * Real.pi * r₁ * R) ^ 2 * (d : ℝ) * ∑ m : Fin d, (z m) ^ 2 := by
        intro k hk
        have hk_mem : k ∈ freq Ω R := (Set.Finite.mem_toFinset _).1 hk
        obtain ⟨w, hw, hwk⟩ := hk_mem
        have hwnorm : ‖w‖ ≤ r₁ := by
          have := hΩ_sub hw
          rwa [Metric.mem_closedBall, dist_zero_right] at this
        have hknorm : ∀ m : Fin d, |(k m : ℝ)| ≤ r₁ * R := by
          intro m
          have hm : R * w m = (k m : ℝ) := congrFun hwk m
          rw [← hm, abs_mul, abs_of_pos hR]
          have hwm : |w m| ≤ r₁ := (norm_le_pi_norm w m).trans hwnorm
          nlinarith
        -- Factor out `∏ m, fourier (k m) (x i1 m)` (unit modulus):
        have hfac : ‖(∏ m : Fin d, (fourier (k m) (x i0 m) : ℂ)) -
            (∏ m : Fin d, (fourier (k m) (x i1 m) : ℂ))‖ =
            ‖(∏ m : Fin d, (fourier (k m) ((z m : UnitAddCircle)) : ℂ)) - 1‖ := by
          have hu : ‖∏ m : Fin d, (fourier (k m) (x i1 m) : ℂ)‖ = 1 := by
            rw [norm_prod]
            exact Finset.prod_eq_one fun m _ => Circle.norm_coe _
          calc ‖(∏ m : Fin d, (fourier (k m) (x i0 m) : ℂ)) -
                  (∏ m : Fin d, (fourier (k m) (x i1 m) : ℂ))‖
              = ‖((∏ m : Fin d, (fourier (k m) (z m : UnitAddCircle) : ℂ)) - 1) *
                  (∏ m : Fin d, (fourier (k m) (x i1 m) : ℂ))‖ := by
                congr 1
                rw [sub_mul, one_mul, ← Finset.prod_mul_distrib]
                congr 1
                refine Finset.prod_congr rfl fun m _ => ?_
                rw [← hz m]
                obtain ⟨r₁, hr₁⟩ := QuotientAddGroup.mk_surjective (x i0 m)
                obtain ⟨r₂, hr₂⟩ := QuotientAddGroup.mk_surjective (x i1 m)
                rw [← hr₁, ← hr₂, ← QuotientAddGroup.mk_sub]
                simp only [fourier_coe_apply, div_one, ← Complex.exp_add]
                congr 1; push_cast; ring
            _ = ‖(∏ m : Fin d, (fourier (k m) (z m : UnitAddCircle) : ℂ)) - 1‖ := by
                rw [norm_mul, hu, mul_one]
        rw [hfac]
        have hprod_eq : (∏ m : Fin d, (fourier (k m) (z m : UnitAddCircle) : ℂ)) =
            Complex.exp (((2 * Real.pi * ∑ m : Fin d, (k m : ℝ) * z m : ℝ) : ℂ) * Complex.I) := by
          simp only [fourier_coe_apply, div_one, ← Complex.exp_sum]
          congr 1
          push_cast
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
        rw [hprod_eq]
        have h1 := norm_exp_ofReal_mul_I_sub_one_le
          (2 * Real.pi * ∑ m : Fin d, (k m : ℝ) * z m)
        have h2 : |2 * Real.pi * ∑ m : Fin d, (k m : ℝ) * z m| ≤
            2 * Real.pi * r₁ * R * ∑ m : Fin d, |z m| := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
          have hsum_le : |∑ m : Fin d, (k m : ℝ) * z m| ≤ ∑ m : Fin d, r₁ * R * |z m| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ => ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hknorm m) (abs_nonneg _)
          rw [← Finset.mul_sum] at hsum_le
          nlinarith [Real.pi_pos]
        have hcs : (∑ m : Fin d, |z m|) ^ 2 ≤ (d : ℝ) * ∑ m : Fin d, (z m) ^ 2 := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d => (1 : ℝ))
            (fun m => |z m|)
          simpa [sq_abs] using h
        have h3 := h1.trans h2
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h3 2
        rw [mul_pow] at hsq
        exact hsq.trans (by nlinarith [sq_nonneg (2 * Real.pi * r₁ * R)])
      have hsum_le := Finset.sum_le_sum hterm
      rw [Finset.sum_const, nsmul_eq_mul] at hsum_le
      have : (1 / 2 : ℝ) * ((p : ℝ) * ((2 * Real.pi * r₁ * R) ^ 2 * (d : ℝ) * ∑ m, (z m) ^ 2)) ≤
          C * ∑ m, (z m) ^ 2 := by
        simp only [C]
        nlinarith [Finset.sum_nonneg (s := Finset.univ) fun (m : Fin d) _ => sq_nonneg (z m)]
      linarith
    -- Now lower bound the integral over `x : Fin n → Fin d → UnitAddCircle` using the region
    -- where `x i0 - x i1` has lift `z ∈ (0, 1/2]^d`.
    -- Change of variables: isolate coordinates `i0` and `i1` using `MeasurePreserving`!
    -- Even simpler: integrate over `x i0` first (fixing all other coordinates)!
    -- Actually, we have `e0 : (Fin n → T) ≃ᵐ T × (Fin (n-1) → T)` via `piFinSuccAbove 0`.
    let T := Fin d → UnitAddCircle
    cases n with
    | zero => omega
    | succ m_n =>
    let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m_n + 1) => T) i0
    have hmp0 : MeasurePreserving e0 volume volume :=
      MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m_n + 1) => T) i0
    -- On the full-measure set where `det ≠ 0`, `noiseV Ω R x ≥ (C * ∑ (z m)² )⁻¹`.
    have hae_ns : ∀ᵐ x : Fin (m_n + 1) → T, (gram Ω R x).det ≠ 0 :=
      compl_mem_ae_iff.2 (volume_gram_det_zero hc R hnp)
    -- Map `Ioc (0, 1/2]^d` injectively into `T` via `z ↦ (fun m => (z m : UnitAddCircle))`
    let box : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d => Ioc (0 : ℝ) (1 / 2)
    let liftCoord : UnitAddCircle → ℝ := fun u => (AddCircle.measurableEquivIoc (1 : ℝ) 0 u : ℝ)
    have hlift_meas : Measurable liftCoord :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable
    have hlift_coe_mem : ∀ r ∈ Ioc (0 : ℝ) (0 + 1), liftCoord (r : UnitAddCircle) = r := by
      intro r hr
      exact congrArg Subtype.val (AddCircle.equivIoc_coe_eq hr)
    have hcoe_lift : ∀ u : UnitAddCircle, ((liftCoord u : ℝ) : UnitAddCircle) = u := by
      intro u
      have hsymm := (AddCircle.measurableEquivIoc (1 : ℝ) 0).symm_apply_apply u
      exact hsymm
    have h_inner_top : ∀ y : T,
        ∫⁻ t : T, ENNReal.ofReal (C * ∑ m : Fin d, (liftCoord (t m - y m)) ^ 2)⁻¹ = ⊤ := by
      intro y
      have htrans : MeasurePreserving (fun t : T => t + y) volume volume :=
        measurePreserving_add_right volume y
      have heq_trans :
          (∫⁻ t : T, ENNReal.ofReal (C * ∑ m : Fin d, (liftCoord (t m - y m)) ^ 2)⁻¹) =
          ∫⁻ t : T, ENNReal.ofReal (C * ∑ m : Fin d, (liftCoord (t m)) ^ 2)⁻¹ := by
        rw [← htrans.lintegral_comp_emb (measurableEmbedding_addRight y)]
        refine lintegral_congr fun a => ?_
        congr 1; congr 1; congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Pi.add_apply, add_sub_cancel_right]
      rw [heq_trans]
      let φ : (Fin d → ℝ) → T := fun z m => (z m : UnitAddCircle)
      have hmp_coord : MeasurePreserving (fun r : ℝ => (r : UnitAddCircle))
          (volume.restrict (Ioc (0 : ℝ) 1)) volume := by
        simpa [zero_add] using UnitAddCircle.measurePreserving_mk 0
      have hmp_pi : MeasurePreserving φ (Measure.pi fun _ : Fin d => volume.restrict (Ioc (0 : ℝ) 1))
          volume := MeasureTheory.measurePreserving_pi _ _ fun _ => hmp_coord
      have hpi_eq : (Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) =
          (volume : Measure (Fin d → ℝ)).restrict (Set.pi Set.univ fun _ : Fin d => Ioc (0 : ℝ) 1) := by
        change (Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) =
          (Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict
            (Set.pi Set.univ fun _ : Fin d => Ioc (0 : ℝ) 1)
        rw [Measure.restrict_pi_pi]
      rw [← hmp_pi.lintegral_comp (by
        refine Measurable.ennreal_ofReal (Measurable.inv (Measurable.const_mul ?_ C))
        exact Finset.measurable_sum _ fun m _ =>
          (hlift_meas.comp (measurable_pi_apply m)).pow_const 2)]
      rw [hpi_eq]
      have hbox_sub : box ⊆ Set.pi Set.univ fun _ : Fin d => Ioc (0 : ℝ) 1 :=
        fun z hz m _ => ⟨(hz m (mem_univ m)).1, (hz m (mem_univ m)).2.trans (by norm_num)⟩
      have hge := lintegral_mono_set (μ := volume) hbox_sub
        (f := fun z : Fin d → ℝ =>
          ENNReal.ofReal (C * ∑ m : Fin d, (liftCoord (z m : UnitAddCircle)) ^ 2)⁻¹)
      refine eq_top_iff.2 (le_trans ?_ hge)
      have hcongr_box : ∀ z ∈ box,
          ENNReal.ofReal (C * ∑ m : Fin d, (liftCoord (z m : UnitAddCircle)) ^ 2)⁻¹ =
          ENNReal.ofReal C⁻¹ * ENNReal.ofReal (∑ m : Fin d, (z m) ^ 2)⁻¹ := by
        intro z hz
        have heq_m : ∀ m : Fin d, liftCoord (z m : UnitAddCircle) = z m := by
          intro m
          have hm : z m ∈ Ioc (0 : ℝ) (0 + 1) := by
            rw [zero_add]
            exact ⟨(hz m (mem_univ m)).1, (hz m (mem_univ m)).2.trans (by norm_num)⟩
          exact hlift_coe_mem (z m) hm
        simp_rw [heq_m, mul_inv]
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hC_pos.le)]
      rw [setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc) hcongr_box,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hCinv_pos : ENNReal.ofReal C⁻¹ ≠ 0 :=
        (ENNReal.ofReal_pos.2 (inv_pos.2 hC_pos)).ne'
      suffices hdiv : ∫⁻ z in box, ENNReal.ofReal (∑ m : Fin d, (z m) ^ 2)⁻¹ = ⊤ by
        rw [hdiv, ENNReal.mul_top hCinv_pos]
      rcases hd with rfl | rfl
      · -- `d = 1`
        have hmp1 := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
        have hpre : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' box = Ioc (0 : ℝ) (1 / 2) := by
          ext t; simp [box]
        have hset := hmp1.setLIntegral_comp_preimage_emb
          (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
          (fun z : Fin 1 → ℝ => ENNReal.ofReal (∑ m : Fin 1, (z m) ^ 2)⁻¹) box
        rw [hpre] at hset
        refine hset.symm.trans ?_
        simpa [Fin.sum_univ_one] using lintegral_inv_sq_Ioc_eq_top
      · -- `d = 2`: lower bound on the triangle `0 < y ≤ x ≤ 1/2` where `x^2 + y^2 ≤ 2 x^2`
        let e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
        have hmp2 : MeasurePreserving e2.symm volume volume :=
          (MeasureTheory.volume_preserving_finTwoArrow ℝ).symm
        have hpre : e2.symm ⁻¹' box = Ioc (0 : ℝ) (1 / 2) ×ˢ Ioc (0 : ℝ) (1 / 2) := by
          ext ⟨x, y⟩
          simp only [mem_preimage, box, Set.mem_pi, mem_univ, true_implies, mem_prod, Fin.forall_fin_two]
          simp [e2, MeasurableEquiv.finTwoArrow]
        have hset := hmp2.setLIntegral_comp_preimage_emb e2.symm.measurableEmbedding
          (fun z : Fin 2 → ℝ => ENNReal.ofReal (∑ m : Fin 2, (z m) ^ 2)⁻¹) box
        rw [hpre] at hset
        refine hset.symm.trans ?_
        have hprod_eq :
            ∫⁻ p in Ioc (0 : ℝ) (1 / 2) ×ˢ Ioc (0 : ℝ) (1 / 2),
              ENNReal.ofReal (∑ m : Fin 2, (e2.symm p m) ^ 2)⁻¹ =
            ∫⁻ x in Ioc (0 : ℝ) (1 / 2), ∫⁻ y in Ioc (0 : ℝ) (1 / 2),
              ENNReal.ofReal (x ^ 2 + y ^ 2)⁻¹ := by
          change ∫⁻ p in Ioc (0 : ℝ) (1 / 2) ×ˢ Ioc (0 : ℝ) (1 / 2),
              ENNReal.ofReal (∑ m : Fin 2, (e2.symm p m) ^ 2)⁻¹ ∂(volume.prod volume) = _
          rw [← Measure.prod_restrict, lintegral_prod]
          · refine lintegral_congr fun x => lintegral_congr fun y => ?_
            simp [e2, MeasurableEquiv.finTwoArrow, Fin.sum_univ_two]
          · exact (Measurable.ennreal_ofReal (Measurable.inv
              (Finset.measurable_sum _ fun m _ =>
                ((measurable_pi_apply m).comp e2.symm.measurable).pow_const 2))).aemeasurable
        rw [hprod_eq]
        have hrow : ∀ x ∈ Ioc (0 : ℝ) (1 / 2),
            ENNReal.ofReal (2⁻¹) * ENNReal.ofReal x⁻¹ ≤
              ∫⁻ y in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ 2 + y ^ 2)⁻¹ := by
          intro x hx
          have hsub_y : Ioc (0 : ℝ) x ⊆ Ioc (0 : ℝ) (1 / 2) :=
            fun y hy => ⟨hy.1, hy.2.trans hx.2⟩
          calc ENNReal.ofReal (2⁻¹) * ENNReal.ofReal x⁻¹
              = ENNReal.ofReal ((2 * x ^ 2)⁻¹) * volume (Ioc (0 : ℝ) x) := by
                rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
                  ← ENNReal.ofReal_mul (by positivity)]
                congr 1
                field_simp [hx.1.ne']
            _ = ∫⁻ _ in Ioc (0 : ℝ) x, ENNReal.ofReal ((2 * x ^ 2)⁻¹) := by
                rw [setLIntegral_const]
            _ ≤ ∫⁻ y in Ioc (0 : ℝ) x, ENNReal.ofReal (x ^ 2 + y ^ 2)⁻¹ := by
                refine setLIntegral_mono' measurableSet_Ioc fun y hy => ?_
                refine ENNReal.ofReal_le_ofReal (inv_anti₀ (by nlinarith [hx.1, hy.1]) ?_)
                nlinarith [hy.1, hy.2]
            _ ≤ ∫⁻ y in Ioc (0 : ℝ) (1 / 2), ENNReal.ofReal (x ^ 2 + y ^ 2)⁻¹ :=
                lintegral_mono_set hsub_y
        have hle := setLIntegral_mono_ae' (μ := volume) measurableSet_Ioc (ae_of_all volume hrow)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_Ioc_eq_top,
          ENNReal.mul_top (by simp)] at hle
        exact top_unique hle
    -- Now combine the pointwise lower bound with Fubini on `e0`!
    have hae_lb : ∀ᵐ x : Fin (m_n + 1) → T,
        ENNReal.ofReal (C * ∑ m : Fin d, (liftCoord (x i0 m - x i1 m)) ^ 2)⁻¹ ≤
        ENNReal.ofReal (noiseV Ω R x) := by
      filter_upwards [hae_ns] with x hx
      let z : Fin d → ℝ := fun m => liftCoord (x i0 m - x i1 m)
      have hz : ∀ m : Fin d, x i0 m - x i1 m = (z m : UnitAddCircle) := fun m =>
        (hcoe_lift (x i0 m - x i1 m)).symm
      have hG := gram_posDef_of_det_ne_zero hc R x hx
      have h1 := trace_inv_ge_inv_quad hG ha_norm
      have h2 := hquad_bound x z hz
      have hq_pos : 0 < (star a ⬝ᵥ (gram Ω R x).mulVec a).re := by
        have ha0 : a ≠ 0 := by intro h0; simp [h0] at ha_norm
        simpa [Matrix.mulVec] using hG.re_dotProduct_pos ha0
      refine ENNReal.ofReal_le_ofReal ?_
      exact (inv_anti₀ hq_pos h2).trans h1
    refine eq_top_iff.2 (le_trans ?_ (lintegral_mono_ae hae_lb))
    -- Integrate the lower bound via `e0 : (Fin (m_n + 1) → T) ≃ᵐ T × (Fin m_n → T)`
    have hmeas_lb : Measurable (fun x : Fin (m_n + 1) → T =>
        ENNReal.ofReal (C * ∑ m : Fin d, (liftCoord (x i0 m - x i1 m)) ^ 2)⁻¹) := by
      refine Measurable.ennreal_ofReal (Measurable.inv (Measurable.const_mul ?_ C))
      refine Finset.measurable_sum _ fun m _ => ?_
      have hdiff : Measurable (fun x : Fin (m_n + 1) → T => x i0 m - x i1 m) :=
        Measurable.sub (f := fun x : Fin (m_n + 1) → T => x i0 m)
          (g := fun x : Fin (m_n + 1) → T => x i1 m)
          ((measurable_pi_apply m).comp (measurable_pi_apply i0))
          ((measurable_pi_apply m).comp (measurable_pi_apply i1))
      exact (hlift_meas.comp hdiff).pow_const 2
    rw [← hmp0.symm.lintegral_comp hmeas_lb]
    let F : T × (Fin m_n → T) → ℝ≥0∞ := fun p =>
      ENNReal.ofReal (C * ∑ m : Fin d, (liftCoord (e0.symm p i0 m - e0.symm p i1 m)) ^ 2)⁻¹
    change ⊤ ≤ ∫⁻ p : T × (Fin m_n → T), F p ∂(volume.prod volume)
    rw [lintegral_prod_symm F (hmeas_lb.comp e0.symm.measurable).aemeasurable]
    -- Find the index `j1 : Fin m_n` corresponding to `i1` under `i0.succAbove`
    obtain ⟨j1, hj1⟩ : ∃ j1 : Fin m_n, i0.succAbove j1 = i1 :=
      Fin.exists_succAbove_eq hi01.symm
    have hinner : ∀ x' : Fin m_n → T,
        ∫⁻ t : T, ENNReal.ofReal (C * ∑ m : Fin d,
          (liftCoord (e0.symm (t, x') i0 m - e0.symm (t, x') i1 m)) ^ 2)⁻¹ = ⊤ := by
      intro x'
      have h0 : ∀ t : T, e0.symm (t, x') i0 = t := fun t => by simp [e0]
      have h1 : ∀ t : T, e0.symm (t, x') i1 = x' j1 := fun t => by
        rw [← hj1]; simp [e0]
      simp_rw [h0, h1]
      exact h_inner_top (x' j1)
    simp_rw [F, hinner]
    rw [lintegral_const, volume_nodes_univ_eq_one, mul_one]
  refine ⟨hmain, ?_⟩
  refine eq_top_iff.2 (hmain ▸ lintegral_mono fun x => ?_)
  unfold noiseVTop
  split_ifs
  · exact le_top
  · exact le_rfl

/-- **C6 (Almost-sure nonsingularity and infinite expectation of `V` for `d ≤ 2`).** -/
theorem part_e_nonsingular_and_infinite_mean {d : ℕ} (_hd : 1 ≤ d) (Ω : Set (Fin d → ℝ))
    (hc : IsCompact Ω) (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (∀ R : ℝ, 0 < R → ∀ n : ℕ, 1 ≤ n → n ≤ (freq Ω R).ncard →
      volume {x : Fin n → Fin d → UnitAddCircle | (gram Ω R x).det = 0} = 0) ∧
    ((d = 1 ∨ d = 2) →
      ∀ R : ℝ, 0 < R → ∀ n : ℕ, 2 ≤ n → n ≤ (freq Ω R).ncard →
        (∫⁻ x : Fin n → Fin d → UnitAddCircle, ENNReal.ofReal (noiseV Ω R x)) = ⊤ ∧
        (∫⁻ x : Fin n → Fin d → UnitAddCircle, noiseVTop Ω R x) = ⊤) :=
  ⟨fun R _ _ _ hnp => volume_gram_det_zero hc R hnp,
   fun hd12 R hR _ hn2 hnp => infinite_mean_dim_le_two hd12 hc hv hi hs hR hn2 hnp⟩

/-! ## 6. Minimum-norm interpolation and exact bias–variance decomposition (algebraic part of C5) -/

lemma minNormInterpolant_eq_sum {d n : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω) (R : ℝ)
    (x : Fin n → Fin d → UnitAddCircle) (y : Fin n → ℂ) (t : Fin d → UnitAddCircle) :
    minNormInterpolant Ω R x y t =
      ∑ k ∈ (freq_finite hc R).toFinset,
        minNormCoeff Ω R x y k * ∏ a : Fin d, (fourier (k a) (t a) : ℂ) := by
  unfold minNormInterpolant
  rw [finsum_mem_eq_finite_toFinset_sum _ (freq_finite hc R)]

lemma minNormInterpolant_interpolates {d n : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (R : ℝ) (x : Fin n → Fin d → UnitAddCircle) (hdet : (gram Ω R x).det ≠ 0) (y : Fin n → ℂ)
    (j : Fin n) :
    minNormInterpolant Ω R x y (x j) = y j := by
  let S := (freq_finite hc R).toFinset
  rw [minNormInterpolant_eq_sum hc R x y (x j)]
  have hmem : ∀ k ∈ S, k ∈ freq Ω R := fun k hk => (Set.Finite.mem_toFinset _).1 hk
  have hstep1 :
      ∑ k ∈ S, minNormCoeff Ω R x y k * ∏ a : Fin d, (fourier (k a) (x j a) : ℂ) =
      ∑ i : Fin n, gram Ω R x j i * ∑ l : Fin n, (gram Ω R x)⁻¹ i l * y l := by
    calc ∑ k ∈ S, minNormCoeff Ω R x y k * ∏ a : Fin d, (fourier (k a) (x j a) : ℂ)
        = ∑ k ∈ S, ∑ i : Fin n, ∑ l : Fin n,
            (∏ a : Fin d, (fourier (k a) (x j a) : ℂ)) *
            (∏ a : Fin d, star (fourier (k a) (x i a) : ℂ)) *
            ((gram Ω R x)⁻¹ i l * y l) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          simp only [minNormCoeff, hmem k hk, ↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
      _ = ∑ i : Fin n, ∑ k ∈ S,
            ((∏ a : Fin d, (fourier (k a) (x j a) : ℂ)) *
              (∏ a : Fin d, star (fourier (k a) (x i a) : ℂ))) *
            ∑ l : Fin n, (gram Ω R x)⁻¹ i l * y l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
      _ = ∑ i : Fin n, gram Ω R x j i * ∑ l : Fin n, (gram Ω R x)⁻¹ i l * y l := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_mul]
          congr 1
          rw [gram_eq_design_mul_conjTranspose hc R x]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, designMatrix]
          rw [← Finset.sum_coe_sort S]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [star_prod]
  rw [hstep1]
  have hmul : (gram Ω R x) * (gram Ω R x)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet)
  have hvec : ((gram Ω R x) * (gram Ω R x)⁻¹).mulVec y j = y j := by
    rw [hmul, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec] at hvec
  simpa [Matrix.mulVec, dotProduct] using hvec

lemma minNormCoeff_minimal {d n : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (R : ℝ) (x : Fin n → Fin d → UnitAddCircle) (hdet : (gram Ω R x).det ≠ 0) (y : Fin n → ℂ)
    (b : (Fin d → ℤ) → ℂ)
    (hinterp : ∀ j : Fin n,
      (∑ᶠ k ∈ freq Ω R, b k * ∏ a : Fin d, (fourier (k a) (x j a) : ℂ)) = y j) :
    (∑ᶠ k ∈ freq Ω R, ‖minNormCoeff Ω R x y k‖ ^ 2) ≤
      ∑ᶠ k ∈ freq Ω R, ‖b k‖ ^ 2 := by
  let S := (freq_finite hc R).toFinset
  rw [finsum_mem_eq_finite_toFinset_sum _ (freq_finite hc R),
    finsum_mem_eq_finite_toFinset_sum _ (freq_finite hc R)]
  -- Orthogonality: `∑_{k ∈ S} (b k - ĉ k) * star (ĉ k) = 0`!
  let cHat := minNormCoeff Ω R x y
  have horth : ∑ k ∈ S, (b k - cHat k) * star (cHat k) = 0 := by
    have hmem : ∀ k ∈ S, k ∈ freq Ω R := fun k hk => (Set.Finite.mem_toFinset _).1 hk
    -- Expand `star (cHat k)`:
    have hstar : ∀ k ∈ S, star (cHat k) =
        ∑ i : Fin n, (∏ a : Fin d, (fourier (k a) (x i a) : ℂ)) *
          star (∑ j : Fin n, (gram Ω R x)⁻¹ i j * y j) := by
      intro k hk
      simp only [cHat, minNormCoeff, hmem k hk, ↓reduceIte]
      have hfac : ∑ i : Fin n, ∑ j : Fin n,
          (∏ a : Fin d, star (fourier (k a) (x i a) : ℂ)) * (gram Ω R x)⁻¹ i j * y j =
          ∑ i : Fin n, (∏ a : Fin d, star (fourier (k a) (x i a) : ℂ)) *
            ∑ j : Fin n, (gram Ω R x)⁻¹ i j * y j := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac, star_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul', star_prod]
      simp only [star_star]
    calc ∑ k ∈ S, (b k - cHat k) * star (cHat k)
        = ∑ i : Fin n,
            (∑ k ∈ S, (b k - cHat k) * ∏ a : Fin d, (fourier (k a) (x i a) : ℂ)) *
            star (∑ j : Fin n, (gram Ω R x)⁻¹ i j * y j) := by
          trans ∑ k ∈ S, ∑ i : Fin n,
            (b k - cHat k) * (∏ a : Fin d, (fourier (k a) (x i a) : ℂ)) *
            star (∑ j : Fin n, (gram Ω R x)⁻¹ i j * y j)
          · refine Finset.sum_congr rfl fun k hk => ?_
            rw [hstar k hk, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
      _ = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hb_i : ∑ k ∈ S, b k * ∏ a : Fin d, (fourier (k a) (x i a) : ℂ) = y i := by
            simpa [S, finsum_mem_eq_finite_toFinset_sum _ (freq_finite hc R)] using hinterp i
          have hc_i : ∑ k ∈ S, cHat k * ∏ a : Fin d, (fourier (k a) (x i a) : ℂ) = y i := by
            simpa [cHat, S, minNormInterpolant_eq_sum hc R x y (x i)] using
              minNormInterpolant_interpolates hc R x hdet y i
          have hsub : ∑ k ∈ S, (b k - cHat k) * ∏ a : Fin d, (fourier (k a) (x i a) : ℂ) = 0 := by
            simp_rw [sub_mul]
            rw [Finset.sum_sub_distrib, hb_i, hc_i, sub_self]
          rw [hsub, zero_mul]
  -- Pythagoras: `∑ ‖b k‖² = ∑ ‖cHat k‖² + ∑ ‖b k - cHat k‖²`
  have hpyth : ∑ k ∈ S, ‖b k‖ ^ 2 = ∑ k ∈ S, ‖cHat k‖ ^ 2 + ∑ k ∈ S, ‖b k - cHat k‖ ^ 2 := by
    have hc_eq : ∑ k ∈ S, ((‖b k‖ ^ 2 : ℝ) : ℂ) =
        ∑ k ∈ S, ((‖cHat k‖ ^ 2 : ℝ) : ℂ) + ∑ k ∈ S, ((‖b k - cHat k‖ ^ 2 : ℝ) : ℂ) +
        (∑ k ∈ S, (b k - cHat k) * star (cHat k)) +
        star (∑ k ∈ S, (b k - cHat k) * star (cHat k)) := by
      rw [star_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_mul', star_star,
        star_sub]
      ring
    rw [horth, star_zero, add_zero, add_zero] at hc_eq
    exact_mod_cast hc_eq
  linarith [Finset.sum_nonneg fun k (_ : k ∈ S) => sq_nonneg ‖b k - cHat k‖]

lemma minNormCoeff_norm_sq_eq_quad {d n : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (R : ℝ) (x : Fin n → Fin d → UnitAddCircle) (hdet : (gram Ω R x).det ≠ 0) (y : Fin n → ℂ) :
    ((∑ k ∈ (freq_finite hc R).toFinset, ‖minNormCoeff Ω R x y k‖ ^ 2 : ℝ) : ℂ) =
      star y ⬝ᵥ (gram Ω R x)⁻¹.mulVec y := by
  let S := (freq_finite hc R).toFinset
  let A := designMatrix S x
  have hG : gram Ω R x = A * Aᴴ := gram_eq_design_mul_conjTranspose hc R x
  have hGinvH : ((gram Ω R x)⁻¹)ᴴ = (gram Ω R x)⁻¹ :=
    (gram_posDef_of_det_ne_zero hc R x hdet).inv.isHermitian
  have hmul : (gram Ω R x)⁻¹ * gram Ω R x = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet)
  have hcoeff : ∀ k : S, minNormCoeff Ω R x y k.1 = (Aᴴ.mulVec ((gram Ω R x)⁻¹.mulVec y)) k := by
    intro k
    have hk : k.1 ∈ freq Ω R := (Set.Finite.mem_toFinset _).1 k.2
    simp only [minNormCoeff, hk, ↓reduceIte, A, designMatrix, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, star_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  let v := Aᴴ.mulVec ((gram Ω R x)⁻¹.mulVec y)
  calc ((∑ k ∈ S, ‖minNormCoeff Ω R x y k‖ ^ 2 : ℝ) : ℂ)
      = ∑ k : S, ((‖v k‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, ← Finset.sum_coe_sort S]
        refine Finset.sum_congr rfl fun k _ => by rw [hcoeff k]
    _ = star v ⬝ᵥ v := by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    _ = star ((gram Ω R x)⁻¹.mulVec y) ⬝ᵥ (A * Aᴴ).mulVec ((gram Ω R x)⁻¹.mulVec y) := by
        simp only [v, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
    _ = star y ⬝ᵥ (gram Ω R x)⁻¹.mulVec y := by
        rw [← hG, Matrix.star_mulVec, hGinvH, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one]

/-- Exact bias–variance decomposition and bias bounds (deterministic part of **C5**). -/
lemma condRisk_decomposition_and_bias_bounds {d n : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    {R : ℝ} {c : (Fin d → ℤ) →₀ ℂ} (hreal : IsRealTrigPoly c)
    (hsupp : (c.support : Set (Fin d → ℤ)) ⊆ freq Ω R)
    (x : Fin n → Fin d → UnitAddCircle) (hdet : (gram Ω R x).det ≠ 0)
    (σ : ℝ) {Ξ : Type} [MeasurableSpace Ξ] (μΞ : Measure Ξ) (ξ : Fin n → Ξ → ℝ)
    (hnoise : IsUnitNoise μΞ ξ) :
    condRisk Ω R c σ μΞ ξ x = interpBias Ω R c x + σ ^ 2 * noiseV Ω R x ∧
    0 ≤ interpBias Ω R c x ∧
    interpBias Ω R c x ≤ ∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2 := by
  let S := (freq_finite hc R).toFinset
  have hc_sub : c.support ⊆ S := fun k hk => (Set.Finite.mem_toFinset _).2 (hsupp hk)
  let y0 : Fin n → ℂ := fun j => trigPolyEval c (x j)
  have htrig_eq : ∀ t : Fin d → UnitAddCircle,
      trigPolyEval c t = ∑ k ∈ S, c k * ∏ a : Fin d, (fourier (k a) (t a) : ℂ) := by
    intro t
    unfold trigPolyEval
    rw [Finsupp.sum]
    exact Finset.sum_subset hc_sub fun k _ hk => by
      simp [Finsupp.notMem_support_iff.1 hk]
  -- First prove the two bias bounds
  have hbias_nonneg : 0 ≤ interpBias Ω R c x :=
    integral_nonneg fun _ => sq_nonneg _
  have hbias_le : interpBias Ω R c x ≤ ∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2 := by
    -- Express `interpBias` via Parseval on `S`
    have hdiff_eq : ∀ t : Fin d → UnitAddCircle,
        minNormInterpolant Ω R x y0 t - trigPolyEval c t =
          ∑ k ∈ S, (minNormCoeff Ω R x y0 k - c k) * ∏ a : Fin d, (fourier (k a) (t a) : ℂ) := by
      intro t
      rw [minNormInterpolant_eq_sum hc R x y0 t, htrig_eq t, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hbias_parseval : interpBias Ω R c x = ∑ k ∈ S, ‖minNormCoeff Ω R x y0 k - c k‖ ^ 2 := by
      change ∫ t : Fin d → UnitAddCircle, ‖minNormInterpolant Ω R x y0 t - trigPolyEval c t‖ ^ 2 = _
      simp_rw [hdiff_eq]
      exact integral_norm_sq_trigSum S _
    have hf_parseval : ∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2 =
        ∑ k ∈ S, ‖c k‖ ^ 2 := by
      have hre_sq : ∀ t : Fin d → UnitAddCircle,
          (trigPolyEval c t).re ^ 2 = ‖trigPolyEval c t‖ ^ 2 := by
        intro t
        have him := hreal t
        rw [Complex.sq_norm, Complex.normSq_apply, him]
        ring
      simp_rw [hre_sq, htrig_eq]
      exact integral_norm_sq_trigSum S _
    rw [hbias_parseval, hf_parseval]
    have horth : ∑ k ∈ S, (c k - minNormCoeff Ω R x y0 k) * star (minNormCoeff Ω R x y0 k) = 0 := by
      have hmem : ∀ k ∈ S, k ∈ freq Ω R := fun k hk => (Set.Finite.mem_toFinset _).1 hk
      have hstar : ∀ k ∈ S, star (minNormCoeff Ω R x y0 k) =
          ∑ i : Fin n, (∏ a : Fin d, (fourier (k a) (x i a) : ℂ)) *
            star (∑ j : Fin n, (gram Ω R x)⁻¹ i j * y0 j) := by
        intro k hk
        simp only [minNormCoeff, hmem k hk, ↓reduceIte]
        have hfac : ∑ i : Fin n, ∑ j : Fin n,
            (∏ a : Fin d, star (fourier (k a) (x i a) : ℂ)) * (gram Ω R x)⁻¹ i j * y0 j =
            ∑ i : Fin n, (∏ a : Fin d, star (fourier (k a) (x i a) : ℂ)) *
              ∑ j : Fin n, (gram Ω R x)⁻¹ i j * y0 j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hfac, star_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [star_mul', star_prod]; simp only [star_star]
      calc ∑ k ∈ S, (c k - minNormCoeff Ω R x y0 k) * star (minNormCoeff Ω R x y0 k)
          = ∑ i : Fin n,
              (∑ k ∈ S, (c k - minNormCoeff Ω R x y0 k) *
                ∏ a : Fin d, (fourier (k a) (x i a) : ℂ)) *
              star (∑ j : Fin n, (gram Ω R x)⁻¹ i j * y0 j) := by
            trans ∑ k ∈ S, ∑ i : Fin n,
              (c k - minNormCoeff Ω R x y0 k) * (∏ a : Fin d, (fourier (k a) (x i a) : ℂ)) *
              star (∑ j : Fin n, (gram Ω R x)⁻¹ i j * y0 j)
            · refine Finset.sum_congr rfl fun k hk => ?_
              rw [hstar k hk, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
        _ = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            have hc_i := (htrig_eq (x i)).symm
            have hhat_i : ∑ k ∈ S, minNormCoeff Ω R x y0 k *
                ∏ a : Fin d, (fourier (k a) (x i a) : ℂ) = y0 i := by
              simpa [S, minNormInterpolant_eq_sum hc R x y0 (x i)] using
                minNormInterpolant_interpolates hc R x hdet y0 i
            have hsub : ∑ k ∈ S, (c k - minNormCoeff Ω R x y0 k) *
                ∏ a : Fin d, (fourier (k a) (x i a) : ℂ) = 0 := by
              simp_rw [sub_mul]; rw [Finset.sum_sub_distrib, hc_i, hhat_i, sub_self]
            rw [hsub, zero_mul]
    have hpyth : ∑ k ∈ S, ‖c k‖ ^ 2 =
        ∑ k ∈ S, ‖minNormCoeff Ω R x y0 k‖ ^ 2 + ∑ k ∈ S, ‖c k - minNormCoeff Ω R x y0 k‖ ^ 2 := by
      have hc_eq : ∑ k ∈ S, ((‖c k‖ ^ 2 : ℝ) : ℂ) =
          ∑ k ∈ S, ((‖minNormCoeff Ω R x y0 k‖ ^ 2 : ℝ) : ℂ) +
          ∑ k ∈ S, ((‖c k - minNormCoeff Ω R x y0 k‖ ^ 2 : ℝ) : ℂ) +
          (∑ k ∈ S, (c k - minNormCoeff Ω R x y0 k) * star (minNormCoeff Ω R x y0 k)) +
          star (∑ k ∈ S, (c k - minNormCoeff Ω R x y0 k) * star (minNormCoeff Ω R x y0 k)) := by
        rw [star_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_mul',
          star_star, star_sub]
        ring
      rw [horth, star_zero, add_zero, add_zero] at hc_eq
      exact_mod_cast hc_eq
    have hsym : ∑ k ∈ S, ‖minNormCoeff Ω R x y0 k - c k‖ ^ 2 =
        ∑ k ∈ S, ‖c k - minNormCoeff Ω R x y0 k‖ ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [norm_sub_rev]
    rw [hsym]
    linarith [Finset.sum_nonneg fun k (_ : k ∈ S) => sq_nonneg ‖minNormCoeff Ω R x y0 k‖]
  -- Now prove the exact bias–variance decomposition `condRisk = interpBias + σ^2 * noiseV`
  have hrisk : condRisk Ω R c σ μΞ ξ x = interpBias Ω R c x + σ ^ 2 * noiseV Ω R x := by
    haveI : IsProbabilityMeasure μΞ := hnoise.prob
    -- For each fixed `ω`, evaluate the inner integral over `t ∈ 𝕋^d` by Parseval!
    have hinner : ∀ ω : Ξ,
        (∫ t : Fin d → UnitAddCircle,
          ‖minNormInterpolant Ω R x (fun j => y0 j + ((σ * ξ j ω : ℝ) : ℂ)) t -
            trigPolyEval c t‖ ^ 2) =
        interpBias Ω R c x +
          2 * ∑ j : Fin n,
            (∑ k ∈ S, ((minNormCoeff Ω R x y0 k - c k) *
              star (minNormCoeff Ω R x (fun l => if l = j then (1 : ℂ) else 0) k)).re) *
              (σ * ξ j ω) +
          σ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
            ((gram Ω R x)⁻¹ i j).re * (ξ i ω * ξ j ω) := by
      intro ω
      let eω : Fin n → ℂ := fun j => ((σ * ξ j ω : ℝ) : ℂ)
      have hlin : ∀ k, minNormCoeff Ω R x (fun j => y0 j + eω j) k =
          minNormCoeff Ω R x y0 k + minNormCoeff Ω R x eω k := by
        intro k
        unfold minNormCoeff
        split_ifs
        · simp_rw [mul_add, Finset.sum_add_distrib]
        · simp
      have hdiff : ∀ t : Fin d → UnitAddCircle,
          minNormInterpolant Ω R x (fun j => y0 j + eω j) t - trigPolyEval c t =
          ∑ k ∈ S, ((minNormCoeff Ω R x y0 k - c k) + minNormCoeff Ω R x eω k) *
            ∏ a : Fin d, (fourier (k a) (t a) : ℂ) := by
        intro t
        rw [minNormInterpolant_eq_sum hc R x _ t, htrig_eq t, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hlin k]; ring
      change ∫ t : Fin d → UnitAddCircle,
        ‖minNormInterpolant Ω R x (fun j => y0 j + eω j) t - trigPolyEval c t‖ ^ 2 = _
      simp_rw [hdiff]
      rw [integral_norm_sq_trigSum S]
      have hbias_p : interpBias Ω R c x = ∑ k ∈ S, ‖minNormCoeff Ω R x y0 k - c k‖ ^ 2 := by
        change ∫ t : Fin d → UnitAddCircle, ‖minNormInterpolant Ω R x y0 t - trigPolyEval c t‖ ^ 2 = _
        have hd : ∀ t : Fin d → UnitAddCircle,
            minNormInterpolant Ω R x y0 t - trigPolyEval c t =
            ∑ k ∈ S, (minNormCoeff Ω R x y0 k - c k) * ∏ a : Fin d, (fourier (k a) (t a) : ℂ) := by
          intro t
          rw [minNormInterpolant_eq_sum hc R x y0 t, htrig_eq t, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [hd]
        exact integral_norm_sq_trigSum S _
      have hexp : ∑ k ∈ S, ‖(minNormCoeff Ω R x y0 k - c k) + minNormCoeff Ω R x eω k‖ ^ 2 =
          ∑ k ∈ S, ‖minNormCoeff Ω R x y0 k - c k‖ ^ 2 +
          2 * ∑ k ∈ S, ((minNormCoeff Ω R x y0 k - c k) * star (minNormCoeff Ω R x eω k)).re +
          ∑ k ∈ S, ‖minNormCoeff Ω R x eω k‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : ∀ u v : ℂ, ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * (u * star v).re + ‖v‖ ^ 2 := by
          intro u v
          have hc' : ((‖u + v‖ ^ 2 : ℝ) : ℂ) =
              ((‖u‖ ^ 2 : ℝ) : ℂ) + (u * star v + star (u * star v)) + ((‖v‖ ^ 2 : ℝ) : ℂ) := by
            simp only [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def,
              star_add, star_mul', star_star]
            ring
          have hre := congrArg Complex.re hc'
          simpa [Complex.star_def, two_mul, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
        exact h1 _ _
      rw [hexp, ← hbias_p]
      -- Simplify the cross term (linear in `ξ j ω`)
      have hcross : ∑ k ∈ S, ((minNormCoeff Ω R x y0 k - c k) * star (minNormCoeff Ω R x eω k)).re =
          ∑ j : Fin n,
            (∑ k ∈ S, ((minNormCoeff Ω R x y0 k - c k) *
              star (minNormCoeff Ω R x (fun l => if l = j then (1 : ℂ) else 0) k)).re) *
              (σ * ξ j ω) := by
        have hbasis : ∀ k, minNormCoeff Ω R x eω k =
            ∑ j : Fin n, minNormCoeff Ω R x (fun l => if l = j then (1 : ℂ) else 0) k * eω j := by
          intro k
          unfold minNormCoeff
          split_ifs
          · symm
            calc ∑ j : Fin n, (∑ i : Fin n, ∑ l : Fin n,
                    (∏ a : Fin d, star (fourier (k a) (x i a) : ℂ)) * (gram Ω R x)⁻¹ i l *
                      (if l = j then (1 : ℂ) else 0)) * eω j
                = ∑ j : Fin n, ∑ i : Fin n,
                    ((∏ a : Fin d, star (fourier (k a) (x i a) : ℂ)) * (gram Ω R x)⁻¹ i j) * eω j := by
                  refine Finset.sum_congr rfl fun j _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  congr 1
                  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              _ = ∑ i : Fin n, ∑ j : Fin n,
                    (∏ a : Fin d, star (fourier (k a) (x i a) : ℂ)) * (gram Ω R x)⁻¹ i j * eω j :=
                  Finset.sum_comm
          · simp
        simp_rw [hbasis, star_sum, Finset.mul_sum, Complex.re_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [eω, star_mul', Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
          Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      -- Simplify the quadratic term via `minNormCoeff_norm_sq_eq_quad`
      have hquad : ∑ k ∈ S, ‖minNormCoeff Ω R x eω k‖ ^ 2 =
          σ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, ((gram Ω R x)⁻¹ i j).re * (ξ i ω * ξ j ω) := by
        have hq := congrArg Complex.re (minNormCoeff_norm_sq_eq_quad hc R x hdet eω)
        rw [Complex.ofReal_re] at hq
        rw [hq, Finset.mul_sum]
        simp only [dotProduct, Matrix.mulVec, eω, Pi.star_apply, Complex.star_def,
          Complex.conj_ofReal, Finset.mul_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmul_c : ((σ * ξ i ω : ℝ) : ℂ) * ((gram Ω R x)⁻¹ i j * ((σ * ξ j ω : ℝ) : ℂ)) =
            (gram Ω R x)⁻¹ i j * (((σ ^ 2 * (ξ i ω * ξ j ω) : ℝ) : ℂ)) := by
          push_cast; ring
        rw [hmul_c, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        ring
      rw [hcross, hquad]
    change ∫ ω : Ξ, (∫ t : Fin d → UnitAddCircle,
      ‖minNormInterpolant Ω R x (fun j => y0 j + ((σ * ξ j ω : ℝ) : ℂ)) t -
        trigPolyEval c t‖ ^ 2) ∂μΞ = _
    simp_rw [hinner]
    -- Integrability of each term under `μΞ`
    have hξ_int : ∀ j : Fin n, Integrable (ξ j) μΞ :=
      fun j => (hnoise.memLp j).integrable one_le_two
    have hξ_prod_int : ∀ i j : Fin n, Integrable (fun ω => ξ i ω * ξ j ω) μΞ :=
      fun i j => (hnoise.memLp i).integrable_mul (hnoise.memLp j)
    have hterm1 : Integrable (fun _ : Ξ => interpBias Ω R c x) μΞ := integrable_const _
    have hterm2 : Integrable (fun ω => 2 * ∑ j : Fin n,
        (∑ k ∈ S, ((minNormCoeff Ω R x y0 k - c k) *
          star (minNormCoeff Ω R x (fun l => if l = j then (1 : ℂ) else 0) k)).re) *
          (σ * ξ j ω)) μΞ := by
      refine Integrable.const_mul ?_ 2
      exact integrable_finset_sum _ fun j _ => ((hξ_int j).const_mul σ).const_mul _
    have hterm3 : Integrable (fun ω => σ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((gram Ω R x)⁻¹ i j).re * (ξ i ω * ξ j ω)) μΞ := by
      refine Integrable.const_mul ?_ (σ ^ 2)
      exact integrable_finset_sum _ fun i _ =>
        integrable_finset_sum _ fun j _ => (hξ_prod_int i j).const_mul _
    have hterm12 : Integrable (fun ω => interpBias Ω R c x + 2 * ∑ j : Fin n,
        (∑ k ∈ S, ((minNormCoeff Ω R x y0 k - c k) *
          star (minNormCoeff Ω R x (fun l => if l = j then (1 : ℂ) else 0) k)).re) *
          (σ * ξ j ω)) μΞ := hterm1.add hterm2
    rw [integral_add hterm12 hterm3, integral_add hterm1 hterm2]
    -- Term 1: constant
    have hI1 : ∫ _ : Ξ, interpBias Ω R c x ∂μΞ = interpBias Ω R c x := by
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    -- Term 2: mean zero
    have hI2 : ∫ ω : Ξ, 2 * ∑ j : Fin n,
        (∑ k ∈ S, ((minNormCoeff Ω R x y0 k - c k) *
          star (minNormCoeff Ω R x (fun l => if l = j then (1 : ℂ) else 0) k)).re) *
          (σ * ξ j ω) ∂μΞ = 0 := by
      rw [integral_const_mul, integral_finset_sum _ fun j _ => ((hξ_int j).const_mul σ).const_mul _]
      rw [Finset.sum_eq_zero]
      · simp
      · intro j _
        rw [integral_const_mul, integral_const_mul, hnoise.mean_zero j]
        ring
    -- Term 3: covariance is `δ_{ij}`
    have hI3 : ∫ ω : Ξ, σ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
        ((gram Ω R x)⁻¹ i j).re * (ξ i ω * ξ j ω) ∂μΞ = σ ^ 2 * noiseV Ω R x := by
      rw [integral_const_mul,
        integral_finset_sum _ fun i _ =>
          integrable_finset_sum _ fun j _ => (hξ_prod_int i j).const_mul _]
      congr 1
      unfold noiseV
      rw [Matrix.trace, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, integral_finset_sum _ fun j _ => (hξ_prod_int i j).const_mul _]
      rw [Finset.sum_eq_single i]
      · rw [integral_const_mul]
        have hv : ∫ ω, ξ i ω * ξ i ω ∂μΞ = 1 := by
          simpa [sq] using hnoise.var_one i
        rw [hv, mul_one]
      · intro j _ hji
        rw [integral_const_mul]
        have hind : ProbabilityTheory.IndepFun (ξ i) (ξ j) μΞ :=
          hnoise.indep.indepFun hji.symm
        have hmul_int : ∫ ω, ξ i ω * ξ j ω ∂μΞ = (∫ ω, ξ i ω ∂μΞ) * (∫ ω, ξ j ω ∂μΞ) :=
          hind.integral_mul_eq_mul_integral (hnoise.memLp i).aestronglyMeasurable
            (hnoise.memLp j).aestronglyMeasurable
        rw [hmul_int, hnoise.mean_zero i, zero_mul, mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hI1, hI2, add_zero, hI3]
  exact ⟨hrisk, hbias_nonneg, hbias_le⟩

end

end RandomNodeTrigonometricInterpolationHasSecond
