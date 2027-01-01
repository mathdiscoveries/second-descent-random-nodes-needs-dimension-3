/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Kernel
public import RandomNodeTrigonometricInterpolationHasSecond.LinearAlgebra
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The key inequality of dimension one (Lemma 25)

The logarithmic potential `J_σ` is the real part, on the unit circle, of a function that is
holomorphic in the unit disc with imaginary part in an interval of length `π`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Strip

open MeasureTheory Filter Topology Set Dim1Kernel
open scoped Classical Real ENNReal ComplexConjugate

noncomputable section

/-- `exp(2πi x)`. -/
def ce (x : UnitAddCircle) : ℂ := (AddCircle.toCircle x : ℂ)

lemma norm_ce (x : UnitAddCircle) : ‖ce x‖ = 1 := Circle.norm_coe _

lemma continuous_ce : Continuous ce := by
  have h : ce = fun x => (fourier 1 x : ℂ) := by ext x; simp [ce, fourier_apply]
  rw [h]; exact (fourier 1).continuous

lemma ce_add (x y : UnitAddCircle) : ce (x + y) = ce x * ce y := by
  simp [ce, AddCircle.toCircle_add]

lemma ce_neg (x : UnitAddCircle) : ce (-x) = conj (ce x) := by
  rw [ce, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, ce]

lemma ce_sub (x y : UnitAddCircle) : ce (x - y) = ce x * conj (ce y) := by
  rw [sub_eq_add_neg, ce_add, ce_neg]

lemma ce_zero : ce 0 = 1 := by simp [ce]

lemma ce_coe (a : ℝ) : ce (a : UnitAddCircle) = Complex.exp (2 * π * a * Complex.I) := by
  rw [ce, AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 1; push_cast; ring

lemma ce_eq_one_iff {x : UnitAddCircle} : ce x = 1 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : AddCircle.toCircle x = AddCircle.toCircle (0 : UnitAddCircle) := by
      apply Subtype.ext
      rw [AddCircle.toCircle_zero]
      exact h
    exact AddCircle.injective_toCircle one_ne_zero h1
  · rintro rfl; exact ce_zero

lemma exists_ce_eq {z : ℂ} (hz : ‖z‖ = 1) : ∃ x, ce x = z := by
  refine ⟨((z.arg / (2 * π) : ℝ) : UnitAddCircle), ?_⟩
  rw [ce_coe]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h : 2 * (π : ℂ) * ((z.arg / (2 * π) : ℝ) : ℂ) * Complex.I = z.arg * Complex.I := by
    push_cast; field_simp
  rw [h]
  have := Complex.norm_mul_exp_arg_mul_I z
  rwa [hz, Complex.ofReal_one, one_mul] at this

lemma one_sub_re_pos {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z).re := by
  have := Complex.re_le_norm z
  simp; linarith

/-- Every map `z ↦ (1 - z w) / (1 - z)` sends the disc into a half plane without the origin. -/
lemma abs_arg_sub_lt {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    |(1 - z * w).arg - (1 - z).arg - (1 - w).arg| < π / 2 := by
  have hA : 0 < (1 - z * w).re := one_sub_re_pos (by
    rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg w])
  have hB := one_sub_re_pos hz
  have hD := one_sub_re_pos hw
  have a1 : |(1 - z * w).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hA)
  have a2 : |(1 - z).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hB)
  have a3 : |(1 - w).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hD)
  set a := (1 - z * w).arg
  set b := (1 - z).arg
  set c := (1 - w).arg
  have hcos : 0 < Real.cos (a - b - c) := by
    have h1 : ((‖1 - z * w‖ * ‖1 - z‖ * ‖1 - w‖ : ℝ) : ℂ) *
        Complex.exp ((a - b - c : ℝ) * Complex.I) =
        (1 - z * w) * conj (1 - z) * conj (1 - w) := by
      conv_rhs => rw [← Complex.norm_mul_exp_arg_mul_I (1 - z * w),
        ← Complex.norm_mul_exp_arg_mul_I (1 - z), ← Complex.norm_mul_exp_arg_mul_I (1 - w)]
      simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I]
      rw [show ((a - b - c : ℝ) : ℂ) * Complex.I =
        a * Complex.I + b * -Complex.I + c * -Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_add]
      push_cast; ring
    have h2 := congrArg Complex.re h1
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
    have h3 : 0 < ((1 - z * w) * conj (1 - z) * conj (1 - w)).re := by
      have e1 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      have e2 : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      rw [Complex.sq_norm, Complex.normSq_apply] at e1 e2
      simp only [Complex.sub_re, Complex.one_re] at hB hD
      have e3 : ((1 - z * w) * conj (1 - z) * conj (1 - w)).re =
          (1 - z.re) * ((1 - w.re) ^ 2 + w.im ^ 2) + (1 - w.re) * ((1 - z.re) ^ 2 + z.im ^ 2) -
            ((1 - z.re) ^ 2 + z.im ^ 2) * ((1 - w.re) ^ 2 + w.im ^ 2) := by
        simp [Complex.mul_re, Complex.mul_im]; ring
      rw [e3]
      have p1 : 0 < (1 - z.re) ^ 2 + z.im ^ 2 := by positivity
      have p2 : 0 < (1 - w.re) ^ 2 + w.im ^ 2 := by positivity
      have q1 : (1 - z.re) ^ 2 + z.im ^ 2 < 2 * (1 - z.re) := by nlinarith
      have q2 : (1 - w.re) ^ 2 + w.im ^ 2 < 2 * (1 - w.re) := by nlinarith
      nlinarith [mul_lt_mul_of_pos_right q1 p2, mul_lt_mul_of_pos_right q2 p1]
    rw [← h2] at h3
    exact (pos_iff_pos_of_mul_pos h3).1 (lt_of_le_of_ne (by positivity) fun h => by
      rw [← h, zero_mul] at h3; exact lt_irrefl _ h3)
  by_contra hge
  push Not at hge
  have hle : |a - b - c| ≤ π + π / 2 := by
    have := abs_lt.1 a1; have := abs_lt.1 a2; have := abs_lt.1 a3
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have := Real.cos_nonpos_of_pi_div_two_le_of_le hge hle
  rw [Real.cos_abs] at this
  linarith

variable {ι : Type*} [Fintype ι]

/-- The holomorphic function whose real part on the circle is `G_σ`. -/
def Psi (m : ℝ) (σ : ι → ℝ) (w : ι → ℂ) (z : ℂ) : ℂ :=
  m + ∑ i, σ i • (Complex.log (1 - z * w i) - Complex.log (1 - z) - ((1 - w i).arg : ℂ) * Complex.I)

/-- `G_σ` at the point `z` of the closed disc. -/
def Gz (m : ℝ) (σ : ι → ℝ) (w : ι → ℂ) (z : ℂ) : ℝ :=
  m + ∑ i, σ i * Real.log ‖1 - z * w i‖ - Real.log ‖1 - z‖

lemma norm_mul_lt {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ < 1) : ‖z * w‖ < 1 := by
  rw [norm_mul]; nlinarith [norm_nonneg z, norm_nonneg w]

lemma Psi_re {σ : ι → ℝ} (hσ : ∑ i, σ i = 1) (m : ℝ) (w : ι → ℂ) (z : ℂ) :
    (Psi m σ w z).re = Gz m σ w z := by
  simp only [Psi, Gz, Complex.add_re, Complex.ofReal_re, Complex.re_sum, Complex.smul_re,
    Complex.sub_re, Complex.log_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero,
    smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hσ, one_mul]
  ring

lemma Psi_im {σ : ι → ℝ} (hσ0 : ∀ i, 0 ≤ σ i) (hσ : ∑ i, σ i = 1) (m : ℝ) {w : ι → ℂ}
    (hw : ∀ i, ‖w i‖ < 1) {z : ℂ} (hz : ‖z‖ < 1) : |(Psi m σ w z).im| < π / 2 := by
  have h1 : (Psi m σ w z).im =
      ∑ i, σ i • ((1 - z * w i).arg - (1 - z).arg - (1 - w i).arg) := by
    simp [Psi, Complex.log_im]
  rw [h1, ← Real.norm_eq_abs, ← mem_ball_zero_iff]
  refine (convex_ball (0 : ℝ) (π / 2)).sum_mem (fun i _ => hσ0 i) hσ fun i _ => ?_
  rw [mem_ball_zero_iff, Real.norm_eq_abs]
  exact abs_arg_sub_lt hz (hw i)

lemma differentiableOn_Psi (m : ℝ) (σ : ι → ℝ) {w : ι → ℂ} (hw : ∀ i, ‖w i‖ < 1) :
    DifferentiableOn ℂ (Psi m σ w) (Metric.ball 0 1) := by
  unfold Psi
  refine (differentiableOn_const _).add (DifferentiableOn.fun_sum fun i _ => ?_)
  have h1 : DifferentiableOn ℂ (fun z => Complex.log (1 - z * w i)) (Metric.ball 0 1) :=
    DifferentiableOn.clog (by fun_prop) fun z hz =>
      Or.inl (one_sub_re_pos (norm_mul_lt (mem_ball_zero_iff.1 hz).le (hw i)))
  have h2 : DifferentiableOn ℂ (fun z => Complex.log (1 - z)) (Metric.ball 0 1) :=
    DifferentiableOn.clog (by fun_prop) fun z hz =>
      Or.inl (one_sub_re_pos (mem_ball_zero_iff.1 hz))
  exact ((h1.sub h2).sub (differentiableOn_const _)).const_smul (σ i)

/-- Maximum principle for `e^{-Ψ}`. -/
lemma Gz_nonneg {m : ℝ} {σ : ι → ℝ} {w : ι → ℂ} (hw : ∀ i, ‖w i‖ < 1)
    (hG : ∀ x : UnitAddCircle, x ≠ 0 → 0 ≤ Gz m σ w (ce x)) {z : ℂ} (hz : ‖z‖ < 1) :
    0 ≤ Gz m σ w z := by
  let f : ℂ → ℂ := fun z => (1 - z) * Complex.exp (-m - ∑ i, σ i • Complex.log (1 - z * w i))
  have hf : ∀ z, 1 - z ≠ 0 → ‖f z‖ = Real.exp (-Gz m σ w z) := fun z h => by
    simp only [f, norm_mul, Complex.norm_exp, Gz, Complex.sub_re, Complex.neg_re,
      Complex.ofReal_re, Complex.re_sum, Complex.smul_re, Complex.log_re, smul_eq_mul]
    conv_lhs => rw [← Real.exp_log (norm_pos_iff.2 h)]
    rw [← Real.exp_add]
    congr 1; ring
  have hd : DiffContOnCl ℂ f (Metric.ball 0 1) := by
    refine DifferentiableOn.diffContOnCl fun z hz => ?_
    have hz' : ‖z‖ ≤ 1 :=
      mem_closedBall_zero_iff.1 (Metric.closure_ball_subset_closedBall hz)
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.mul (by fun_prop) (DifferentiableAt.cexp ?_)
    refine DifferentiableAt.sub (by fun_prop) (DifferentiableAt.fun_sum fun i _ => ?_)
    have h1 : DifferentiableAt ℂ (fun z => Complex.log (1 - z * w i)) z :=
      DifferentiableAt.clog (by fun_prop) (Or.inl (one_sub_re_pos (norm_mul_lt hz' (hw i))))
    exact h1.const_smul (σ i)
  have hle : ‖f z‖ ≤ 1 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd (fun u hu => ?_)
      (subset_closure (mem_ball_zero_iff.2 hz))
    rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hu
    obtain ⟨x, rfl⟩ := exists_ce_eq hu
    by_cases hx : x = 0
    · simp [f, hx, ce_zero]
    · rw [hf _ (sub_ne_zero.2 fun h => hx (ce_eq_one_iff.1 h.symm)), Real.exp_le_one_iff,
        neg_nonpos]
      exact hG x hx
  have hne : 1 - z ≠ 0 := fun h => by
    have := one_sub_re_pos hz; rw [h] at this; simp at this
  rwa [hf z hne, Real.exp_le_one_iff, neg_nonpos] at hle

lemma integral_ce (g : ℂ → ℝ) (r : ℝ) :
    ∫ x : UnitAddCircle, g (r * ce x) = Real.circleAverage g 0 r := by
  rw [Real.circleAverage_def, ← UnitAddCircle.intervalIntegral_preimage 0, zero_add]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun α => g (circleMap 0 r α)) Real.two_pi_pos.ne'
  rw [mul_zero, mul_one] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun a _ => ?_
  simp only [ce_coe, circleMap, zero_add]
  push_cast; rfl

/-- **Lemma 25**, in the disc form: if `G ≥ 0` on the circle, then `m ≥ 0` and the exponential
moment of `G` is at most `1 + (2/π) I(θ) (e^{θm} - 1)`. -/
theorem lintegral_exp_Gz_le {m : ℝ} {σ : ι → ℝ} (hσ0 : ∀ i, 0 ≤ σ i) (hσ : ∑ i, σ i = 1)
    {w : ι → ℂ} (hw : ∀ i, ‖w i‖ < 1)
    (hG : ∀ x : UnitAddCircle, x ≠ 0 → 0 ≤ Gz m σ w (ce x)) :
    0 ≤ m ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
      ∫⁻ x : UnitAddCircle, ENNReal.ofReal (Real.exp (θ * Gz m σ w (ce x))) ≤
        ENNReal.ofReal (1 + 2 / π * d1Integral θ * (Real.exp (θ * m) - 1)) := by
  have h00 : Gz m σ w 0 = m := by simp [Gz]
  refine ⟨h00 ▸ Gz_nonneg hw hG (by simp), fun θ hθ0 hθ => ?_⟩
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hr0 : ∀ n, 0 ≤ r n := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    simp only [r]; linarith
  have hr1 : ∀ n, r n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    simp only [r]; linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [r] using this.const_sub 1
  have hnr : ∀ n x, ‖(r n : ℂ) * ce x‖ < 1 := fun n x => by
    rw [norm_mul, norm_ce, mul_one, Complex.norm_real, Real.norm_of_nonneg (hr0 n)]; exact hr1 n
  have hcont : ∀ n, Continuous fun x => Real.exp (θ * Gz m σ w (r n * ce x)) := fun n => by
    have h1 : Continuous fun x => Psi m σ w (r n * ce x) :=
      (differentiableOn_Psi m σ hw).continuousOn.comp_continuous
        (continuous_const.mul continuous_ce) fun x => mem_ball_zero_iff.2 (hnr n x)
    simp_rw [← Psi_re hσ]
    exact Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp h1))
  have hbd : ∀ n, ∫⁻ x : UnitAddCircle, ENNReal.ofReal (Real.exp (θ * Gz m σ w (r n * ce x))) ≤
      ENNReal.ofReal (1 + 2 / π * d1Integral θ * (Real.exp (θ * m) - 1)) := fun n => by
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hcont n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun x => Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_ce (fun z => Real.exp (θ * Gz m σ w z)) (r n)]
    have := circleAverage_exp_le (differentiableOn_Psi m σ hw)
      (fun z hz => by rw [Psi_re hσ]; exact Gz_nonneg hw hG (mem_ball_zero_iff.1 hz))
      (fun z hz => Psi_im hσ0 hσ m hw (mem_ball_zero_iff.1 hz)) hθ0 hθ (hr0 n) (hr1 n)
    simpa only [Psi_re hσ, h00] using this
  have hlim : ∀ᵐ x : UnitAddCircle,
      ENNReal.ofReal (Real.exp (θ * Gz m σ w (ce x))) =
        liminf (fun n => ENNReal.ofReal (Real.exp (θ * Gz m σ w (r n * ce x)))) atTop := by
    have h0 : ∀ᵐ x : UnitAddCircle, x ≠ 0 := by
      rw [ae_iff]; simpa using volume_singleton_unitAddCircle 0
    filter_upwards [h0] with x hx
    refine (Tendsto.liminf_eq ?_).symm
    have hz : Tendsto (fun n => (r n : ℂ) * ce x) atTop (𝓝 (ce x)) := by
      simpa using ((Complex.continuous_ofReal.tendsto 1).comp hrt).mul_const (ce x)
    refine (ENNReal.continuous_ofReal.tendsto _).comp
      ((Real.continuous_exp.tendsto _).comp (Tendsto.const_mul θ ?_))
    unfold Gz
    refine (tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ => ?_)).sub ?_
    · refine Tendsto.const_mul _ (Tendsto.log ((tendsto_const_nhds.sub (hz.mul_const _)).norm) ?_)
      refine norm_ne_zero_iff.2 fun h => ?_
      have := one_sub_re_pos (norm_mul_lt (norm_ce x).le (hw i))
      rw [h] at this; simp at this
    · refine Tendsto.log ((tendsto_const_nhds.sub hz).norm) ?_
      exact norm_ne_zero_iff.2 (sub_ne_zero.2 fun h => hx (ce_eq_one_iff.1 h.symm))
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le fun n => (hcont n).measurable.ennreal_ofReal).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hbd n)

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Strip
