/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.D1Analytic
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# The harmonic function in the strip (Section 16.4)

`pk q` is `π` times the density of `U_φ` with `q = sin φ`, and `bt θ` is the odd boundary function
`b₀`. The harmonic function `h₀` is the real part of `z ↦ ∫ b₀(s) / cosh (s - z) ds` divided by `π`,
on the strip `|Im z| < π / 2`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Kernel

open MeasureTheory Filter Topology Set
open scoped Classical Real

noncomputable section

/-- `q cosh u / (sinh² u + q²)`. -/
def pk (q u : ℝ) : ℝ := q * Real.cosh u / (Real.sinh u ^ 2 + q ^ 2)

/-- `sgn(x) (exp(θ|x|) - 1)`. -/
def bt (θ x : ℝ) : ℝ := if 0 ≤ x then Real.exp (θ * x) - 1 else 1 - Real.exp (-(θ * x))

lemma pk_den_pos {q : ℝ} (hq : 0 < q) (u : ℝ) : 0 < Real.sinh u ^ 2 + q ^ 2 := by positivity

lemma pk_nonneg {q : ℝ} (hq : 0 < q) (u : ℝ) : 0 ≤ pk q u :=
  div_nonneg (mul_nonneg hq.le (Real.cosh_pos u).le) (pk_den_pos hq u).le

lemma pk_neg (q u : ℝ) : pk q (-u) = pk q u := by simp [pk]

lemma continuous_pk {q : ℝ} (hq : 0 < q) : Continuous (pk q) := by
  unfold pk
  exact Continuous.div (by fun_prop) (by fun_prop) fun u => (pk_den_pos hq u).ne'

lemma pk_one (u : ℝ) : pk 1 u = (Real.cosh u)⁻¹ := by
  have h := Real.cosh_sq u
  have hc := Real.cosh_pos u
  rw [pk, one_mul, one_pow, ← h]
  field_simp

lemma pk_le {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) (u : ℝ) : pk q u ≤ q⁻¹ * (Real.cosh u)⁻¹ := by
  have hc := Real.cosh_pos u
  rw [pk, div_le_iff₀ (pk_den_pos hq u), ← mul_inv, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  have h := Real.cosh_sq u
  have : q ^ 2 ≤ 1 := pow_le_one₀ hq.le hq1
  nlinarith [sq_nonneg (Real.sinh u)]

/-! ## Integrals against the density -/

lemma integrable_exp_abs_div {θ : ℝ} (hθ : θ < 1) :
    Integrable fun u : ℝ => Real.exp (θ * |u|) * (Real.cosh u)⁻¹ := by
  have h0 : IntegrableOn (fun u : ℝ => Real.exp (θ * |u|) * (Real.cosh u)⁻¹) (Ioi 0) := by
    refine (d1Integral_integrable hθ).congr_fun (fun u hu => ?_) measurableSet_Ioi
    simp only [abs_of_pos hu.out, div_eq_mul_inv]
  have h1 : IntegrableOn (fun u : ℝ => Real.exp (θ * |u|) * (Real.cosh u)⁻¹) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
    rw [m.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, Real.cosh_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h0
  have := h1.union h0
  rwa [Iic_union_Ioi, integrableOn_univ] at this

lemma integral_exp_abs_div (θ : ℝ) :
    ∫ u : ℝ, Real.exp (θ * |u|) * (Real.cosh u)⁻¹ = 2 * d1Integral θ := by
  have h := integral_comp_abs (f := fun u : ℝ => Real.exp (θ * u) * (Real.cosh u)⁻¹)
  simp only [Real.cosh_abs] at h
  rw [h, d1Integral]
  simp only [div_eq_mul_inv]

lemma integrable_exp_abs_mul_pk {θ q : ℝ} (hθ : θ < 1) (hq : 0 < q) (hq1 : q ≤ 1) :
    Integrable fun u : ℝ => Real.exp (θ * |u|) * pk q u := by
  refine ((integrable_exp_abs_div hθ).const_mul q⁻¹).mono'
    (Continuous.aestronglyMeasurable (by have := continuous_pk hq; fun_prop))
    (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pk_nonneg hq u))]
  have := mul_le_mul_of_nonneg_left (pk_le hq hq1 u) (Real.exp_nonneg (θ * |u|))
  linarith

lemma integrable_pk {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) : Integrable (pk q) := by
  simpa using integrable_exp_abs_mul_pk (θ := 0) (by norm_num) hq hq1

lemma integral_pk {q : ℝ} (hq : 0 < q) (hq1 : q ≤ 1) : ∫ u, pk q u = π := by
  have hd : ∀ u, HasDerivAt (fun u => Real.arctan (Real.sinh u / q)) (pk q u) u := fun u => by
    have h := ((Real.hasDerivAt_sinh u).div_const q).arctan
    convert! h using 1
    rw [pk]
    have := pk_den_pos hq u
    field_simp
    ring
  have h1 : Tendsto (fun u => Real.sinh u / q) atTop atTop :=
    Filter.Tendsto.atTop_div_const hq (OrderIso.tendsto_atTop Real.sinhOrderIso)
  have h2 : Tendsto (fun u => Real.sinh u / q) atBot atBot :=
    Filter.Tendsto.atBot_div_const hq (OrderIso.tendsto_atBot Real.sinhOrderIso)
  rw [integral_of_hasDerivAt_of_tendsto hd (integrable_pk hq hq1)
    ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2)
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1)]
  ring

/-- For `0 < q < 1` the kernels `pk q` and `pk 1` cross once on the positive half-line, where
`sinh² u = q`. For `q = 1` they coincide. The densities are `pk q / π` and `pk 1 / π`. -/
lemma integral_exp_abs_mul_pk_le {θ q : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hq : 0 < q) (hq1 : q ≤ 1) :
    ∫ u, Real.exp (θ * |u|) * pk q u ≤ 2 * d1Integral θ := by
  rw [← integral_exp_abs_div]
  set u₀ := Real.arcosh √(1 + q) with hu₀
  have hs1 : 1 ≤ √(1 + q) := Real.one_le_sqrt.2 (by linarith)
  have hu0 : 0 ≤ u₀ := Real.arcosh_nonneg hs1
  have hc0 : Real.cosh u₀ ^ 2 = 1 + q := by
    rw [hu₀, Real.cosh_arcosh hs1, Real.sq_sqrt (by linarith)]
  have hpt : ∀ u, 0 ≤ (Real.exp (θ * |u|) - Real.exp (θ * u₀)) * (pk 1 u - pk q u) := fun u => by
    have hc := Real.cosh_pos u
    have hdiff : pk 1 u - pk q u =
        (1 - q) * (Real.cosh u ^ 2 - (1 + q)) / (Real.cosh u * (Real.sinh u ^ 2 + q ^ 2)) := by
      have := pk_den_pos hq u
      rw [pk_one, pk, eq_div_iff (by positivity), sub_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne']
      field_simp
      linear_combination -Real.cosh_sq u
    have hden : 0 < Real.cosh u * (Real.sinh u ^ 2 + q ^ 2) := mul_pos hc (pk_den_pos hq u)
    rw [hdiff]
    rcases le_total |u| u₀ with h | h
    · have h1 : Real.cosh u ≤ Real.cosh u₀ := Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hu0])
      have h2 : Real.cosh u ^ 2 ≤ 1 + q := hc0 ▸ pow_le_pow_left₀ hc.le h1 2
      refine mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hθ0)))
        (div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)) hden.le)
    · have h1 : Real.cosh u₀ ≤ Real.cosh u := Real.cosh_le_cosh.2 (by rwa [abs_of_nonneg hu0])
      have h2 : 1 + q ≤ Real.cosh u ^ 2 := hc0 ▸ pow_le_pow_left₀ (Real.cosh_pos _).le h1 2
      exact mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hθ0)))
        (div_nonneg (mul_nonneg (by linarith) (by linarith)) hden.le)
  have hi1 := integrable_exp_abs_mul_pk hθ one_pos le_rfl
  have hi2 := integrable_exp_abs_mul_pk hθ hq hq1
  have hp1 := integrable_pk one_pos le_rfl
  have hp2 := integrable_pk hq hq1
  have h : 0 ≤ ∫ u, (Real.exp (θ * |u|) - Real.exp (θ * u₀)) * (pk 1 u - pk q u) :=
    integral_nonneg fun u => hpt u
  have e : ∀ u, (Real.exp (θ * |u|) - Real.exp (θ * u₀)) * (pk 1 u - pk q u) =
      (Real.exp (θ * |u|) * pk 1 u - Real.exp (θ * |u|) * pk q u) -
        Real.exp (θ * u₀) * (pk 1 u - pk q u) := fun u => by ring
  simp_rw [e] at h
  have hd1 : Integrable fun u => Real.exp (θ * |u|) * pk 1 u - Real.exp (θ * |u|) * pk q u :=
    hi1.sub hi2
  have hd2 : Integrable fun u => pk 1 u - pk q u := hp1.sub hp2
  rw [integral_sub hd1 (hd2.const_mul _), integral_sub hi1 hi2,
    integral_const_mul, integral_sub hp1 hp2, integral_pk one_pos le_rfl, integral_pk hq hq1,
    sub_self, mul_zero, sub_zero] at h
  simp only [pk_one] at h
  linarith

/-! ## The boundary function -/

lemma continuous_bt (θ : ℝ) : Continuous (bt θ) := by
  unfold bt
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_const continuous_id fun x hx => ?_
  simp [← hx]

lemma abs_bt_le {θ : ℝ} (hθ0 : 0 ≤ θ) (x : ℝ) : |bt θ x| ≤ Real.exp (θ * |x|) := by
  unfold bt
  split_ifs with h
  · rw [abs_of_nonneg h, abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))]
    linarith
  · push Not at h
    have h1 : 0 ≤ -(θ * x) := by nlinarith
    rw [abs_of_neg h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Real.one_le_exp h1))]
    rw [mul_neg]; linarith

/-- The symmetrised form of (16.5) and of the slope bound for `h₀`. -/
lemma bt_add_bounds {θ : ℝ} (hθ0 : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    2 * (Real.exp (θ * t) - 1) ≤ bt θ (t + u) + bt θ (t - u) ∧
    bt θ (t + u) + bt θ (t - u) ≤ 2 * (Real.exp (θ * t) - 1) * Real.exp (θ * |u|) := by
  wlog hu : 0 ≤ u generalizing u
  · have := this (-u) (by linarith)
    rw [abs_neg, sub_neg_eq_add, ← sub_eq_add_neg, add_comm (bt θ (t - u))] at this
    exact this
  rw [abs_of_nonneg hu]
  set x := Real.exp (θ * t) with hx
  set y := Real.exp (θ * u) with hy
  have hx0 : 0 < x := Real.exp_pos _
  have hy0 : 0 < y := Real.exp_pos _
  have hx1 : 1 ≤ x := Real.one_le_exp (by positivity)
  have hy1 : 1 ≤ y := Real.one_le_exp (by positivity)
  have e1 : bt θ (t + u) = x * y - 1 := by
    rw [bt, if_pos (by linarith), mul_add, Real.exp_add]
  rw [e1]
  rcases le_or_gt u t with h | h
  · have hyx : y ≤ x := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h hθ0)
    have e2 : bt θ (t - u) = x / y - 1 := by
      rw [bt, if_pos (by linarith), mul_sub, Real.exp_sub]
    rw [e2]
    constructor
    · have : 2 * x ≤ x * y + x / y := by
        rw [← sub_nonneg]
        have : x * y + x / y - 2 * x = x * (y - 1) ^ 2 / y := by field_simp; ring
        rw [this]; positivity
      linarith
    · rw [← sub_nonneg]
      have : 2 * (x - 1) * y - (x * y - 1 + (x / y - 1)) =
          (y - 1) * (x * y + x - 2 * y) / y := by field_simp; ring
      rw [this]
      have : 0 ≤ x * y + x - 2 * y := by nlinarith
      exact div_nonneg (mul_nonneg (by linarith) this) hy0.le
  · have hyx : x ≤ y := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h.le hθ0)
    have e2 : bt θ (t - u) = 1 - y / x := by
      rw [bt, if_neg (by push Not; linarith), ← mul_neg, neg_sub, mul_sub, Real.exp_sub]
    rw [e2]
    constructor
    · rw [← sub_nonneg]
      have : x * y - 1 + (1 - y / x) - 2 * (x - 1) =
          (x - 1) * (x * y + y - 2 * x) / x := by field_simp; ring
      rw [this]
      have : 0 ≤ x * y + y - 2 * x := by nlinarith
      exact div_nonneg (mul_nonneg (by linarith) this) hx0.le
    · rw [← sub_nonneg]
      have : 2 * (x - 1) * y - (x * y - 1 + (1 - y / x)) = y * (x - 1) ^ 2 / x := by
        field_simp; ring
      rw [this]; positivity

lemma integrable_bt_mul_pk {θ q : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hq : 0 < q) (hq1 : q ≤ 1)
    (t : ℝ) : Integrable fun u => bt θ (t + u) * pk q u := by
  refine ((integrable_exp_abs_mul_pk hθ hq hq1).const_mul (Real.exp (θ * |t|))).mono'
    (Continuous.aestronglyMeasurable
      (by have := continuous_pk hq; have := continuous_bt θ; fun_prop))
    (ae_of_all _ fun u => ?_)
  rw [norm_mul, Real.norm_of_nonneg (pk_nonneg hq u), Real.norm_eq_abs, ← mul_assoc,
    ← Real.exp_add, ← mul_add]
  exact mul_le_mul_of_nonneg_right ((abs_bt_le hθ0 _).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_add_le _ _) hθ0))) (pk_nonneg hq u)

/-- (16.5) and the slope bound: `e^{θt} - 1 ≤ h₀(t, φ) ≤ (2/π) I(θ) (e^{θt} - 1)`. -/
lemma integral_bt_bounds {θ q : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hq : 0 < q) (hq1 : q ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) :
    π * (Real.exp (θ * t) - 1) ≤ ∫ s, bt θ s * pk q (s - t) ∧
    ∫ s, bt θ s * pk q (s - t) ≤ 2 * d1Integral θ * (Real.exp (θ * t) - 1) := by
  have hi := integrable_bt_mul_pk hθ0 hθ hq hq1 t
  have hi' : Integrable fun u => bt θ (t - u) * pk q u := by
    simpa [pk_neg, ← sub_eq_add_neg] using hi.comp_neg
  have h1 : ∫ s, bt θ s * pk q (s - t) = ∫ u, bt θ (t + u) * pk q u := by
    rw [← integral_add_right_eq_self _ t]
    exact integral_congr_ae (ae_of_all _ fun u => by simp [add_comm])
  have h2 : ∫ u, bt θ (t - u) * pk q u = ∫ u, bt θ (t + u) * pk q u := by
    rw [← integral_neg_eq_self]
    exact integral_congr_ae (ae_of_all _ fun u => by simp [pk_neg])
  have h3 : 2 * ∫ s, bt θ s * pk q (s - t) =
      ∫ u, (bt θ (t + u) + bt θ (t - u)) * pk q u := by
    simp_rw [add_mul]
    rw [integral_add hi hi', h2, h1]; ring
  have hi3 : Integrable fun u => (bt θ (t + u) + bt θ (t - u)) * pk q u := by
    simp_rw [add_mul]; exact hi.add hi'
  have hx : 0 ≤ Real.exp (θ * t) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
  constructor
  · have : ∫ u, 2 * (Real.exp (θ * t) - 1) * pk q u ≤
        ∫ u, (bt θ (t + u) + bt θ (t - u)) * pk q u :=
      integral_mono ((integrable_pk hq hq1).const_mul _) hi3 fun u =>
        mul_le_mul_of_nonneg_right (bt_add_bounds hθ0 ht u).1 (pk_nonneg hq u)
    rw [integral_const_mul, integral_pk hq hq1, ← h3] at this
    linarith
  · have : ∫ u, (bt θ (t + u) + bt θ (t - u)) * pk q u ≤
        ∫ u, 2 * (Real.exp (θ * t) - 1) * (Real.exp (θ * |u|) * pk q u) :=
      integral_mono hi3 ((integrable_exp_abs_mul_pk hθ hq hq1).const_mul _) fun u => by
        simp only
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (bt_add_bounds hθ0 ht u).2 (pk_nonneg hq u)
    rw [integral_const_mul, ← h3] at this
    have h4 := mul_le_mul_of_nonneg_left (integral_exp_abs_mul_pk_le hθ0 hθ hq hq1) hx
    linarith

/-! ## The complex kernel -/

lemma cosh_sub_eq (s : ℝ) (z : ℂ) : Complex.cosh (s - z) =
    ((Real.cosh (s - z.re) * Real.cos z.im : ℝ) : ℂ) -
      ((Real.sinh (s - z.re) * Real.sin z.im : ℝ) : ℂ) * Complex.I := by
  have : (s : ℂ) - z = ((s - z.re : ℝ) : ℂ) - (z.im : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im z]
    push_cast; ring
  rw [this, Complex.cosh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast; ring

lemma normSq_cosh_sub (s : ℝ) (z : ℂ) : Complex.normSq (Complex.cosh (s - z)) =
    Real.sinh (s - z.re) ^ 2 + Real.cos z.im ^ 2 := by
  rw [cosh_sub_eq, sub_eq_add_neg, ← neg_mul, ← Complex.ofReal_neg, Complex.normSq_add_mul_I]
  have h1 := Real.cosh_sq (s - z.re)
  have h2 := Real.sin_sq_add_cos_sq z.im
  linear_combination Real.cos z.im ^ 2 * h1 + Real.sinh (s - z.re) ^ 2 * h2

lemma re_inv_cosh (s : ℝ) (z : ℂ) :
    ((Complex.cosh (s - z))⁻¹).re = pk (Real.cos z.im) (s - z.re) := by
  rw [Complex.inv_re, normSq_cosh_sub, pk, cosh_sub_eq, Complex.sub_re, Complex.ofReal_re,
    Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero, mul_comm (Real.cosh _)]

lemma cos_im_pos {z : ℂ} (hz : |z.im| < π / 2) : 0 < Real.cos z.im :=
  Real.cos_pos_of_mem_Ioo ⟨(abs_lt.1 hz).1, (abs_lt.1 hz).2⟩

lemma cosh_sub_ne_zero {z : ℂ} (hz : |z.im| < π / 2) (s : ℝ) : Complex.cosh (s - z) ≠ 0 := by
  rw [← Complex.normSq_pos, normSq_cosh_sub]
  have := cos_im_pos hz
  positivity

/-- Decay of the complex kernel, uniform for `z` in a bounded part of the strip. -/
lemma norm_inv_cosh_le {z : ℂ} {q T : ℝ} (hq : 0 < q) (hz : q ≤ Real.cos z.im) (hT : |z.re| ≤ T)
    (s : ℝ) : ‖(Complex.cosh (s - z))⁻¹‖ ≤ q⁻¹ * Real.exp T * (Real.cosh s)⁻¹ := by
  have hc := Real.cosh_pos s
  have hc' := Real.cosh_pos (s - z.re)
  have hq1 : q ≤ 1 := hz.trans (Real.cos_le_one _)
  have h1 : q * Real.cosh (s - z.re) ≤ ‖Complex.cosh (s - z)‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [Complex.sq_norm, normSq_cosh_sub, mul_pow, Real.cosh_sq]
    have : q ^ 2 ≤ Real.cos z.im ^ 2 := pow_le_pow_left₀ hq.le hz 2
    have : q ^ 2 ≤ 1 := pow_le_one₀ hq.le hq1
    nlinarith [sq_nonneg (Real.sinh (s - z.re))]
  have h2 : Real.cosh s ≤ Real.exp T * Real.cosh (s - z.re) := by
    have a1 : Real.exp s ≤ Real.exp T * Real.exp (s - z.re) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hT).2])
    have a2 : Real.exp (-s) ≤ Real.exp T * Real.exp (-(s - z.re)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 hT).1])
    rw [Real.cosh_eq, Real.cosh_eq]; linarith
  rw [norm_inv]
  have h3 : q⁻¹ * Real.exp T * (Real.cosh s)⁻¹ = (q * (Real.exp T)⁻¹ * Real.cosh s)⁻¹ := by
    rw [mul_inv, mul_inv, inv_inv]
  rw [h3]
  have hE := Real.exp_pos T
  refine inv_anti₀ (by positivity) (le_trans ?_ h1)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [inv_mul_le_iff₀ hE]; exact h2) hq.le

/-- The comparison step of Lemma 25 on a circle of radius `r < 1`. -/
theorem circleAverage_exp_le {Ψ : ℂ → ℂ} (hd : DifferentiableOn ℂ Ψ (Metric.ball 0 1))
    (hre : ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (Ψ z).re)
    (him : ∀ z ∈ Metric.ball (0 : ℂ) 1, |(Ψ z).im| < π / 2) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) :
    Real.circleAverage (fun z => Real.exp (θ * (Ψ z).re)) 0 r ≤
      1 + 2 / π * d1Integral θ * (Real.exp (θ * (Ψ 0).re) - 1) := by
  have hmem : ∀ α : ℝ, circleMap 0 r α ∈ Metric.ball (0 : ℂ) 1 := fun α => by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_nonneg hr0]; exact hr
  have hcΨ : Continuous fun α : ℝ => Ψ (circleMap 0 r α) :=
    hd.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
  have hcre : Continuous fun α : ℝ => (Ψ (circleMap 0 r α)).re := Complex.continuous_re.comp hcΨ
  have hcexp : Continuous fun α : ℝ => Real.exp (θ * (Ψ (circleMap 0 r α)).re) :=
    Real.continuous_exp.comp (continuous_const.mul hcre)
  obtain ⟨q, hq, hqle⟩ : ∃ q > 0, ∀ α ∈ Icc (0 : ℝ) (2 * π),
      q ≤ Real.cos (Ψ (circleMap 0 r α)).im := by
    obtain ⟨α₀, -, h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 Real.two_pi_pos.le)
      (Continuous.continuousOn (f := fun α : ℝ => Real.cos (Ψ (circleMap 0 r α)).im)
        (Real.continuous_cos.comp (Complex.continuous_im.comp hcΨ)))
    exact ⟨_, cos_im_pos (him _ (hmem α₀)), fun α hα => h hα⟩
  obtain ⟨T, hT⟩ : ∃ T, ∀ α ∈ Icc (0 : ℝ) (2 * π), |(Ψ (circleMap 0 r α)).re| ≤ T := by
    obtain ⟨T, hT⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) (2 * π))
      (f := fun α : ℝ => (Ψ (circleMap 0 r α)).re) hcre.continuousOn
    exact ⟨T, hT⟩
  let F : ℝ → ℝ → ℂ := fun α s => (bt θ s : ℂ) * (Complex.cosh (s - Ψ (circleMap 0 r α)))⁻¹
  let μ := volume.restrict (Ioc (0 : ℝ) (2 * π))
  have hFc : Continuous (Function.uncurry F) := by
    have h1 := continuous_bt θ
    have h2 : Continuous fun p : ℝ × ℝ => Complex.cosh (p.2 - Ψ (circleMap 0 r p.1)) := by
      refine Complex.continuous_cosh.comp ((by fun_prop : Continuous fun p : ℝ × ℝ => (p.2 : ℂ)).sub
        (hcΨ.comp continuous_fst))
    exact (Complex.continuous_ofReal.comp (h1.comp continuous_snd)).mul
      (h2.inv₀ fun p => cosh_sub_ne_zero (him _ (hmem _)) _)
  have hbound : ∀ α ∈ Icc (0 : ℝ) (2 * π), ∀ s, ‖F α s‖ ≤
      q⁻¹ * Real.exp T * (Real.exp (θ * |s|) * (Real.cosh s)⁻¹) := fun α hα s => by
    simp only [F]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ Real.exp (θ * |s|) * (q⁻¹ * Real.exp T * (Real.cosh s)⁻¹) :=
          mul_le_mul (abs_bt_le hθ0 s) (norm_inv_cosh_le hq (hqle α hα) (hT α hα) s)
            (norm_nonneg _) (Real.exp_nonneg _)
      _ = _ := by ring
  have hFi : Integrable (Function.uncurry F) (μ.prod volume) := by
    have hg : Integrable (fun p : ℝ × ℝ => (1 : ℝ) *
        (q⁻¹ * Real.exp T * (Real.exp (θ * |p.2|) * (Real.cosh p.2)⁻¹))) (μ.prod volume) :=
      Integrable.mul_prod (f := fun _ : ℝ => (1 : ℝ)) (integrable_const _)
        ((integrable_exp_abs_div hθ).const_mul _)
    refine hg.mono' hFc.aestronglyMeasurable ?_
    have h1 : ∀ᵐ p ∂(μ.prod (volume : Measure ℝ)), p.1 ∈ Ioc (0 : ℝ) (2 * π) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [h1] with p hp
    rw [one_mul]
    exact hbound p.1 (Ioc_subset_Icc_self hp) p.2
  -- mean value property for each fixed boundary point
  have hmean : ∀ s : ℝ, ∫ α, F α s ∂μ =
      (2 * π : ℝ) • ((bt θ s : ℂ) * (Complex.cosh (s - Ψ 0))⁻¹) := fun s => by
    have hdc : DiffContOnCl ℂ (fun z => (bt θ s : ℂ) * (Complex.cosh (s - Ψ z))⁻¹)
        (Metric.ball 0 |r|) := by
      refine DifferentiableOn.diffContOnCl ?_
      have hsub : closure (Metric.ball (0 : ℂ) |r|) ⊆ Metric.ball 0 1 :=
        Metric.closure_ball_subset_closedBall.trans
          (Metric.closedBall_subset_ball (by rwa [abs_of_nonneg hr0]))
      refine DifferentiableOn.const_mul (DifferentiableOn.inv ?_ fun z hz =>
        cosh_sub_ne_zero (him z (hsub hz)) s) _
      exact Complex.differentiable_cosh.comp_differentiableOn
        ((differentiableOn_const _).sub (hd.mono hsub))
    have h := hdc.circleAverage
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le] at h
    rw [← h, smul_smul, mul_inv_cancel₀ Real.two_pi_pos.ne', one_smul]
  have hswap := integral_integral_swap hFi
  simp_rw [hmean] at hswap
  -- real parts
  have hre2 : ∀ z : ℂ, z ∈ Metric.ball (0 : ℂ) 1 →
      Integrable (fun s : ℝ => (bt θ s : ℂ) * (Complex.cosh (s - Ψ z))⁻¹) ∧
      (∫ s : ℝ, (bt θ s : ℂ) * (Complex.cosh (s - Ψ z))⁻¹).re =
        ∫ s, bt θ s * pk (Real.cos (Ψ z).im) (s - (Ψ z).re) := fun z hz => by
    have hi : Integrable (fun s : ℝ => (bt θ s : ℂ) * (Complex.cosh (s - Ψ z))⁻¹) := by
      refine ((integrable_exp_abs_div hθ).const_mul
        ((Real.cos (Ψ z).im)⁻¹ * Real.exp |(Ψ z).re|)).mono' ?_ (ae_of_all _ fun s => ?_)
      · have h1 := continuous_bt θ
        have h2 : Continuous fun s : ℝ => Complex.cosh (s - Ψ z) := by fun_prop
        exact ((Complex.continuous_ofReal.comp h1).mul
          (h2.inv₀ fun s => cosh_sub_ne_zero (him z hz) _)).aestronglyMeasurable
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        calc _ ≤ Real.exp (θ * |s|) *
              ((Real.cos (Ψ z).im)⁻¹ * Real.exp |(Ψ z).re| * (Real.cosh s)⁻¹) :=
              mul_le_mul (abs_bt_le hθ0 s)
                (norm_inv_cosh_le (cos_im_pos (him z hz)) le_rfl le_rfl s)
                (norm_nonneg _) (Real.exp_nonneg _)
          _ = _ := by ring
    refine ⟨hi, ?_⟩
    have := integral_re hi
    simp only [RCLike.re_eq_complex_re] at this
    rw [← this]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only [Complex.re_ofReal_mul, re_inv_cosh]
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by simp
  have hR : ∫ α, (∫ s, F α s).re ∂μ = 2 * π *
      ∫ s, bt θ s * pk (Real.cos (Ψ 0).im) (s - (Ψ 0).re) := by
    have := integral_re hFi.integral_prod_left
    simp only [RCLike.re_eq_complex_re, Function.uncurry] at this
    rw [this, hswap, integral_smul, ← (hre2 0 h0).2, Complex.smul_re, smul_eq_mul]
  have hup := (integral_bt_bounds hθ0 hθ (cos_im_pos (him 0 h0)) (Real.cos_le_one _) (hre 0 h0)).2
  have hlow : ∫ α, π * (Real.exp (θ * (Ψ (circleMap 0 r α)).re) - 1) ∂μ ≤
      ∫ α, (∫ s, F α s).re ∂μ := by
    refine integral_mono ?_ hFi.integral_prod_left.re fun α => ?_
    · exact (continuous_const.mul (hcexp.sub continuous_const)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · simp only [F]
      rw [(hre2 _ (hmem α)).2]
      exact (integral_bt_bounds hθ0 hθ (cos_im_pos (him _ (hmem α))) (Real.cos_le_one _)
        (hre _ (hmem α))).1
  have hint : Integrable (fun α => Real.exp (θ * (Ψ (circleMap 0 r α)).re)) μ :=
    hcexp.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_const_mul, integral_sub hint (integrable_const _), hR] at hlow
  have hone : ∫ _ : ℝ, (1 : ℝ) ∂μ = 2 * π := by
    simp [μ, Real.two_pi_pos.le]
  rw [hone] at hlow
  rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul]
  have hπ := Real.pi_pos
  set A := ∫ α, Real.exp (θ * (Ψ (circleMap 0 r α)).re) ∂μ
  change (2 * π)⁻¹ * A ≤ _
  have h5 : π * (A - 2 * π) ≤ 2 * π * (2 * d1Integral θ * (Real.exp (θ * (Ψ 0).re) - 1)) :=
    hlow.trans (mul_le_mul_of_nonneg_left hup (by positivity))
  have h6 : A - 2 * π ≤ 2 * (2 * d1Integral θ * (Real.exp (θ * (Ψ 0).re) - 1)) := by
    nlinarith
  rw [inv_mul_le_iff₀ (by positivity)]
  have h7 : 2 * π * (1 + 2 / π * d1Integral θ * (Real.exp (θ * (Ψ 0).re) - 1)) =
      2 * π + 2 * (2 * d1Integral θ * (Real.exp (θ * (Ψ 0).re) - 1)) := by
    field_simp
  linarith

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Kernel
