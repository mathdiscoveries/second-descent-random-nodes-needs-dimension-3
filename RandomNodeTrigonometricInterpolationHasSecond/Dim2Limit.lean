/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Meas
public import RandomNodeTrigonometricInterpolationHasSecond.KernelLimit

/-!
# Evaluation vectors and measurability in the limit space (Sections 11, 13 and 15)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-! ## Vectors of `L²(Ω)` -/

lemma vol_pos (hΩ : IsBody Ω) : 0 < (volume Ω).toReal := volume_body_toReal_pos hΩ.compact hΩ.int

lemma finite_restrict (hΩ : IsBody Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by simpa using hΩ.compact.measure_lt_top⟩

lemma memLp_cont (hΩ : IsBody Ω) {f : (Fin d → ℝ) → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) := by
  haveI := finite_restrict hΩ
  obtain ⟨C, hC⟩ := hΩ.compact.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C
    ((ae_restrict_iff' hΩ.compact.measurableSet).2 (ae_of_all _ hC))

lemma clP_eq (hΩ : IsBody Ω) {f : (Fin d → ℝ) → ℂ} (hf : Continuous f) :
    clP Ω f = (memLp_cont hΩ hf).toLp f := by rw [clP, dif_pos (memLp_cont hΩ hf)]

lemma clP_add (hΩ : IsBody Ω) {f g : (Fin d → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    clP Ω (fun w => f w + g w) = clP Ω f + clP Ω g := by
  rw [clP_eq hΩ (f := fun w => f w + g w) (hf.add hg), clP_eq hΩ hf, clP_eq hΩ hg]; rfl

lemma clP_sub (hΩ : IsBody Ω) {f g : (Fin d → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    clP Ω (fun w => f w - g w) = clP Ω f - clP Ω g := by
  rw [clP_eq hΩ (f := fun w => f w - g w) (hf.sub hg), clP_eq hΩ hf, clP_eq hΩ hg]; rfl

lemma clP_smul (hΩ : IsBody Ω) (c : ℂ) {f : (Fin d → ℝ) → ℂ} (hf : Continuous f) :
    clP Ω (fun w => c * f w) = c • clP Ω f := by
  rw [clP_eq hΩ (f := fun w => c * f w) (continuous_const.mul hf), clP_eq hΩ hf]; rfl

lemma norm_clP_le (hΩ : IsBody Ω) {f : (Fin d → ℝ) → ℂ} (hf : Continuous f) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w ∈ Ω, ‖f w‖ ≤ (√(volume Ω).toReal)⁻¹ * B) : ‖clP Ω f‖ ≤ B := by
  haveI := finite_restrict hΩ
  have hv := vol_pos hΩ
  rw [clP_eq hΩ hf]
  have h1 := Lp.norm_le_of_ae_bound (μ := volume.restrict Ω) (p := 2)
    (f := (memLp_cont hΩ hf).toLp f) (C := (√(volume Ω).toReal)⁻¹ * B) (by positivity) (by
      filter_upwards [(memLp_cont hΩ hf).coeFn_toLp, ae_restrict_mem hΩ.compact.measurableSet]
        with w hw hwΩ
      rw [hw]; exact h w hwΩ)
  refine h1.trans_eq ?_
  have h2 : ((measureUnivNNReal (volume.restrict Ω) : ℝ≥0) : ℝ) = (volume Ω).toReal := by
    rw [measureUnivNNReal, Measure.restrict_apply_univ]; rfl
  rw [show ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) by norm_num]
  push_cast
  rw [h2, ← Real.sqrt_eq_rpow, ← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 hv).ne', one_mul]

/-- Phases of the exponentials on `Ω`. -/
lemma phaseP_bound (hΩ : IsBody Ω) : ∃ C : ℝ, 0 < C ∧ ∀ w ∈ Ω, ∀ u : Fin d → ℝ,
    |2 * Real.pi * ∑ a, w a * u a| ≤ C * ‖u‖ := by
  obtain ⟨r, hr⟩ := hΩ.compact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨2 * Real.pi * (d * max r 0) + 1, by positivity, fun w hw u => ?_⟩
  have hwr : ∀ a, |w a| ≤ max r 0 := fun a =>
    ((norm_le_pi_norm w a).trans (mem_closedBall_zero_iff.1 (hr hw))).trans (le_max_left _ _)
  have h1 : |∑ a, w a * u a| ≤ d * max r 0 * ‖u‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _a : Fin d, max r 0 * ‖u‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hwr a) (norm_le_pi_norm u a) (abs_nonneg _) (le_max_right _ _)
      _ = _ := by simp; ring
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  have := mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le
  nlinarith [norm_nonneg u]

/-- Integrand of `kP`. -/
def kF (Ω : Set (Fin d → ℝ)) (x w : Fin d → ℝ) : ℂ := ((√(volume Ω).toReal)⁻¹ : ℂ) *
  conj (Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * x i : ℝ) : ℂ)))

/-- Integrand of `dP` at the origin. -/
def dF (Ω : Set (Fin d → ℝ)) (u w : Fin d → ℝ) : ℂ := ((√(volume Ω).toReal)⁻¹ : ℂ) *
  conj (2 * Real.pi * Complex.I * ((∑ i, w i * u i : ℝ) : ℂ))

lemma continuous_kF (Ω : Set (Fin d → ℝ)) (x : Fin d → ℝ) : Continuous (kF Ω x) := by
  unfold kF
  exact continuous_const.mul (Complex.continuous_conj.comp (by fun_prop))

lemma continuous_dF (Ω : Set (Fin d → ℝ)) (u : Fin d → ℝ) : Continuous (dF Ω u) := by
  unfold dF
  exact continuous_const.mul (Complex.continuous_conj.comp (by fun_prop))

lemma kP_eq (x : Fin d → ℝ) : kP Ω x = clP Ω (kF Ω x) := rfl

lemma dP_eq (u : Fin d → ℝ) : dP Ω 0 u = clP Ω (dF Ω u) := by
  unfold dP dF
  congr 1
  ext w
  simp

lemma exp_phase (θ : ℝ) : Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) =
    Complex.exp (Complex.I * ((2 * Real.pi * θ : ℝ) : ℂ)) := by
  congr 1; push_cast; ring

lemma norm_invsqrt (Ω : Set (Fin d → ℝ)) :
    ‖((√(volume Ω).toReal)⁻¹ : ℂ)‖ = (√(volume Ω).toReal)⁻¹ := by
  rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma norm_kP_le (hΩ : IsBody Ω) (x : Fin d → ℝ) : ‖kP Ω x‖ ≤ 1 := by
  rw [kP_eq]
  refine norm_clP_le hΩ (continuous_kF Ω x) zero_le_one fun w _ => ?_
  rw [kF, norm_mul, norm_invsqrt, RCLike.norm_conj, exp_phase, mul_comm Complex.I,
    Complex.norm_exp_ofReal_mul_I]

/-- Taylor expansion at the origin, and continuity, of the evaluation vectors of the limit. -/
lemma taylor_kP (hΩ : IsBody Ω) : ∃ C : ℝ, 0 < C ∧
    (∀ u : Fin d → ℝ, ‖dP Ω 0 u‖ ≤ C * ‖u‖) ∧
    (∀ x y : Fin d → ℝ, ‖kP Ω x - kP Ω y‖ ≤ C * ‖x - y‖) ∧
    ∀ u : Fin d → ℝ, ‖kP Ω u - kP Ω 0 - dP Ω 0 u‖ ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := phaseP_bound hΩ
  refine ⟨C + 2 * C ^ 2, by positivity, fun u => ?_, fun x y => ?_, fun u => ?_⟩
  · rw [dP_eq]
    refine (norm_clP_le hΩ (continuous_dF Ω u) (B := C * ‖u‖) (by positivity) fun w hw => ?_).trans
      (by have := norm_nonneg u; nlinarith [sq_nonneg C])
    rw [dF, norm_mul, norm_invsqrt, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := h w hw u
    rw [abs_mul, abs_mul, abs_two] at this
    simpa only [norm_mul, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat, mul_one,
      Real.norm_eq_abs] using this
  · rw [kP_eq, kP_eq, ← clP_sub hΩ (continuous_kF Ω x) (continuous_kF Ω y)]
    refine (norm_clP_le hΩ ((continuous_kF Ω x).sub (continuous_kF Ω y)) (B := C * ‖x - y‖)
      (by positivity) fun w hw => ?_).trans
      (by have := norm_nonneg (x - y); nlinarith [sq_nonneg C])
    change ‖kF Ω x w - kF Ω y w‖ ≤ _
    simp only [kF]
    rw [← mul_sub, ← map_sub, norm_mul, norm_invsqrt, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (h w hw (x - y))) (by positivity)
    have e : Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * x i : ℝ) : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * y i : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * y i : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi * ∑ i, w i * (x - y) i : ℝ) : ℂ)) - 1) := by
      rw [← exp_phase, mul_sub, ← Complex.exp_add, mul_one]
      congr 2
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      push_cast; ring
    rw [e, norm_mul, exp_phase, mul_comm Complex.I ((2 * Real.pi * ∑ i, w i * y i : ℝ) : ℂ),
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  · rw [dP_eq, kP_eq, kP_eq, ← clP_sub hΩ (continuous_kF Ω u) (continuous_kF Ω 0),
      ← clP_sub hΩ (f := fun w => kF Ω u w - kF Ω 0 w)
        ((continuous_kF Ω u).sub (continuous_kF Ω 0)) (continuous_dF Ω u)]
    refine (norm_clP_le hΩ (((continuous_kF Ω u).sub (continuous_kF Ω 0)).sub (continuous_dF Ω u))
      (B := 2 * (C * ‖u‖) ^ 2) (by positivity) fun w hw => ?_).trans
      (by have := norm_nonneg u; nlinarith [sq_nonneg ‖u‖])
    have e : kF Ω u w - kF Ω 0 w - dF Ω u w = ((√(volume Ω).toReal)⁻¹ : ℂ) *
        conj (Complex.exp (Complex.I * ((2 * Real.pi * ∑ i, w i * u i : ℝ) : ℂ)) - 1 -
          Complex.I * ((2 * Real.pi * ∑ i, w i * u i : ℝ) : ℂ)) := by
      have e2 : (2 * Real.pi * Complex.I * ((∑ i, w i * u i : ℝ) : ℂ) : ℂ) =
        Complex.I * ((2 * Real.pi * ∑ i, w i * u i : ℝ) : ℂ) := by push_cast; ring
      simp only [kF, dF, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Complex.ofReal_zero,
        Complex.exp_zero, map_one, e2, map_sub]
      ring
    change ‖kF Ω u w - kF Ω 0 w - dF Ω u w‖ ≤ _
    rw [e, norm_mul, norm_invsqrt, RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ((norm_exp_taylor _).trans ?_) (by positivity)
    have := pow_le_pow_left₀ (abs_nonneg _) (h w hw u) 2
    rw [sq_abs] at this
    linarith

lemma continuous_kP (hΩ : IsBody Ω) : Continuous (kP Ω) := by
  obtain ⟨C, hC, _, h, _⟩ := taylor_kP hΩ
  exact (LipschitzWith.of_dist_le_mul (K := ⟨C, hC.le⟩) fun x y => by
    rw [dist_eq_norm, dist_eq_norm]; exact h x y).continuous

lemma dP_add (hΩ : IsBody Ω) (u v : Fin d → ℝ) : dP Ω 0 (u + v) = dP Ω 0 u + dP Ω 0 v := by
  rw [dP_eq, dP_eq, dP_eq, ← clP_add hΩ (continuous_dF Ω u) (continuous_dF Ω v)]
  congr 1
  ext w
  simp only [dF, Pi.add_apply, mul_add, Finset.sum_add_distrib, Complex.ofReal_add, map_add]

lemma dP_smul (hΩ : IsBody Ω) (c : ℝ) (u : Fin d → ℝ) : dP Ω 0 (c • u) = (c : ℂ) • dP Ω 0 u := by
  rw [dP_eq, dP_eq, ← clP_smul hΩ _ (continuous_dF Ω u)]
  congr 1
  ext w
  have : ∑ i, w i * (c • u) i = c * ∑ i, w i * u i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp; ring
  simp only [dF, this, Complex.ofReal_mul, map_mul, Complex.conj_ofReal]
  ring

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
