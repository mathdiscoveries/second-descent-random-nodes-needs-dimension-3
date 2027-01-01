/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Defs
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Dimension-One Integral, Exponent `τ(γ)`, and Catalan's Constant

Proves the analytic properties of `d1Integral`, `d1Theta`, `d1Tau`, and `catalanConstant`
from Section 16.1 of `sources/proof.md`, as well as the second identity of (16.1), which
relates `d1Integral θ` for `0 ≤ θ < 1` to `arccosh(1/x)`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical Real

noncomputable section

/-! ## Elementary exponential integrals on `(0, ∞)` -/

lemma integrableOn_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => Real.exp (-a * u)) (Ioi 0) := by
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -a⁻¹ * Real.exp (-a * t)) (Real.exp (-a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    have h2 := h1.exp.const_mul (-a⁻¹)
    convert h2 using 1
    field_simp [ha.ne']
  have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-a * u) := fun _ _ => Real.exp_nonneg _
  have htend : Tendsto (fun t : ℝ => -a⁻¹ * Real.exp (-a * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 ha) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-a⁻¹)
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend

lemma integral_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-a * u) = a⁻¹ := by
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -a⁻¹ * Real.exp (-a * t)) (Real.exp (-a * u)) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) u := by
      simpa using (hasDerivAt_id u).const_mul (-a)
    have h2 := h1.exp.const_mul (-a⁻¹)
    convert h2 using 1
    field_simp [ha.ne']
  have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (-a * u) := fun _ _ => Real.exp_nonneg _
  have htend : Tendsto (fun t : ℝ => -a⁻¹ * Real.exp (-a * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => -a * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 ha) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-a⁻¹)
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [h, mul_zero, Real.exp_zero]
  ring

lemma integrableOn_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-a * u)) (Ioi 0) := by
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(a⁻¹ * t + a⁻¹ ^ 2) * Real.exp (-a * t))
        (u * Real.exp (-a * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ => -(a⁻¹ * t + a⁻¹ ^ 2)) (-a⁻¹) u := by
      have h1 : HasDerivAt (fun t : ℝ => a⁻¹ * t) a⁻¹ u := by
        simpa using (hasDerivAt_id u).const_mul a⁻¹
      exact (h1.add_const (a⁻¹ ^ 2)).neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (-a * Real.exp (-a * u)) u := by
      have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) u := by
        simpa using (hasDerivAt_id u).const_mul (-a)
      simpa [mul_comm] using h1.exp
    have hprod := hlin.mul hexp
    convert hprod using 1
    field_simp [ha.ne']
    ring
  have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u * Real.exp (-a * u) :=
    fun u hu => mul_nonneg (le_of_lt hu) (Real.exp_nonneg _)
  have htend : Tendsto (fun t : ℝ => -(a⁻¹ * t + a⁻¹ ^ 2) * Real.exp (-a * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-a * t)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hc : Tendsto (fun t : ℝ => a * t) atTop atTop :=
        Tendsto.const_mul_atTop ha tendsto_id
      have hcomp := (h.comp hc).const_mul a⁻¹
      simpa [Function.comp_def, pow_one, mul_assoc, inv_mul_cancel_left₀ ha.ne',
        neg_mul] using hcomp
    have h2 : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 ha) tendsto_id)
    have hsum := (h1.const_mul (-a⁻¹)).add (h2.const_mul (-(a⁻¹ ^ 2)))
    convert hsum using 1
    · ext t; ring
    · simp
  exact integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend

lemma integral_mul_exp_neg_mul_Ioi {a : ℝ} (ha : 0 < a) :
    ∫ u in Ioi (0 : ℝ), u * Real.exp (-a * u) = a⁻¹ ^ 2 := by
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => -(a⁻¹ * t + a⁻¹ ^ 2) * Real.exp (-a * t))
        (u * Real.exp (-a * u)) u := by
    intro u _
    have hlin : HasDerivAt (fun t : ℝ => -(a⁻¹ * t + a⁻¹ ^ 2)) (-a⁻¹) u := by
      have h1 : HasDerivAt (fun t : ℝ => a⁻¹ * t) a⁻¹ u := by
        simpa using (hasDerivAt_id u).const_mul a⁻¹
      exact (h1.add_const (a⁻¹ ^ 2)).neg
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-a * t)) (-a * Real.exp (-a * u)) u := by
      have h1 : HasDerivAt (fun t : ℝ => -a * t) (-a) u := by
        simpa using (hasDerivAt_id u).const_mul (-a)
      simpa [mul_comm] using h1.exp
    have hprod := hlin.mul hexp
    convert hprod using 1
    field_simp [ha.ne']
    ring
  have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u * Real.exp (-a * u) :=
    fun u hu => mul_nonneg (le_of_lt hu) (Real.exp_nonneg _)
  have htend : Tendsto (fun t : ℝ => -(a⁻¹ * t + a⁻¹ ^ 2) * Real.exp (-a * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t * Real.exp (-a * t)) atTop (𝓝 0) := by
      have h := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have hc : Tendsto (fun t : ℝ => a * t) atTop atTop :=
        Tendsto.const_mul_atTop ha tendsto_id
      have hcomp := (h.comp hc).const_mul a⁻¹
      simpa [Function.comp_def, pow_one, mul_assoc, inv_mul_cancel_left₀ ha.ne',
        neg_mul] using hcomp
    have h2 : Tendsto (fun t : ℝ => Real.exp (-a * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 ha) tendsto_id)
    have hsum := (h1.const_mul (-a⁻¹)).add (h2.const_mul (-(a⁻¹ ^ 2)))
    convert hsum using 1
    · ext t; ring
    · simp
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [h]
  simp

/-! ## Properties of `d1Integral` -/

lemma exp_div_cosh_le {θ u : ℝ} (_hu : 0 ≤ u) :
    Real.exp (θ * u) / Real.cosh u ≤ 2 * Real.exp (-(1 - θ) * u) := by
  have hcosh : Real.exp u / 2 ≤ Real.cosh u := by
    rw [Real.cosh_eq]
    linarith [Real.exp_nonneg (-u)]
  have h1 : Real.exp (θ * u) / Real.cosh u ≤ Real.exp (θ * u) / (Real.exp u / 2) :=
    div_le_div_of_nonneg_left (Real.exp_nonneg (θ * u)) (by positivity) hcosh
  refine h1.trans_eq ?_
  rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]
  congr 2
  ring

lemma exp_div_cosh_ge {θ u : ℝ} (_hu : 0 ≤ u) :
    2 * Real.exp (-(1 - θ) * u) - 2 * Real.exp (-(3 - θ) * u) ≤
      Real.exp (θ * u) / Real.cosh u := by
  have hpos : 0 < Real.cosh u := Real.cosh_pos u
  rw [le_div_iff₀ hpos, Real.cosh_eq]
  have hprod :
      (2 * Real.exp (-(1 - θ) * u) - 2 * Real.exp (-(3 - θ) * u)) *
        ((Real.exp u + Real.exp (-u)) / 2) =
      Real.exp (θ * u) - Real.exp ((θ - 4) * u) := by
    have e1 : Real.exp (-(1 - θ) * u) * Real.exp u = Real.exp (θ * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(1 - θ) * u) * Real.exp (-u) = Real.exp ((θ - 2) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-(3 - θ) * u) * Real.exp u = Real.exp ((θ - 2) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    have e4 : Real.exp (-(3 - θ) * u) * Real.exp (-u) = Real.exp ((θ - 4) * u) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  rw [hprod]
  linarith [Real.exp_nonneg ((θ - 4) * u)]

lemma d1Integral_integrable {θ : ℝ} (hθ : θ < 1) :
    IntegrableOn (fun u : ℝ => Real.exp (θ * u) / Real.cosh u) (Ioi 0) := by
  have hc : Continuous (fun u : ℝ => Real.exp (θ * u) / Real.cosh u) :=
    Continuous.div (by fun_prop) (by fun_prop) fun u => (Real.cosh_pos u).ne'
  refine ((integrableOn_exp_neg_mul_Ioi (sub_pos.2 hθ)).const_mul 2).mono'
    hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (Real.cosh_pos u).le)]
  exact exp_div_cosh_le (le_of_lt hu)

lemma d1Integral_zero : d1Integral 0 = Real.pi / 2 := by
  unfold d1Integral
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => 2 * Real.arctan (Real.exp t))
        (Real.exp (0 * u) / Real.cosh u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => Real.arctan (Real.exp t))
        (1 / (1 + Real.exp u ^ 2) * Real.exp u) u :=
      (Real.hasDerivAt_arctan (Real.exp u)).comp u (Real.hasDerivAt_exp u)
    have h2 := h1.const_mul (2 : ℝ)
    convert h2 using 1
    rw [zero_mul, Real.exp_zero, Real.cosh_eq, Real.exp_neg]
    have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have hpos : 0 < 1 + Real.exp u ^ 2 := by positivity
    field_simp [hexp, hpos.ne']
    ring
  have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ Real.exp (0 * u) / Real.cosh u :=
    fun u _ => div_nonneg (Real.exp_nonneg _) (Real.cosh_pos u).le
  have htend : Tendsto (fun t : ℝ => 2 * Real.arctan (Real.exp t)) atTop (𝓝 Real.pi) := by
    have h1 : Tendsto (fun t : ℝ => Real.arctan (Real.exp t)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
    have h2 := h1.const_mul (2 : ℝ)
    rwa [mul_div_cancel₀ _ two_ne_zero] at h2
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [hint, Real.exp_zero, Real.arctan_one]
  ring

lemma d1Integral_bounds {θ : ℝ} (hθ : θ < 1) :
    2 / (1 - θ) - 1 ≤ d1Integral θ ∧ d1Integral θ ≤ 2 / (1 - θ) := by
  have h1 : 0 < 1 - θ := sub_pos.2 hθ
  have h3 : 0 < 3 - θ := by linarith
  have hint1 := (integrableOn_exp_neg_mul_Ioi h1).const_mul 2
  have hint3 := (integrableOn_exp_neg_mul_Ioi h3).const_mul 2
  have hint := d1Integral_integrable hθ
  constructor
  · have hlow :
        ∫ u in Ioi (0 : ℝ), (2 * Real.exp (-(1 - θ) * u) - 2 * Real.exp (-(3 - θ) * u)) ≤
          d1Integral θ :=
      setIntegral_mono_on (hint1.sub hint3) hint measurableSet_Ioi fun u hu =>
        exp_div_cosh_ge (le_of_lt hu)
    rw [integral_sub hint1 hint3, integral_const_mul, integral_const_mul,
      integral_exp_neg_mul_Ioi h1, integral_exp_neg_mul_Ioi h3] at hlow
    have hle1 : 2 * (3 - θ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h3]
      linarith
    rw [← div_eq_mul_inv] at hlow
    linarith
  · have hup :
        d1Integral θ ≤ ∫ u in Ioi (0 : ℝ), 2 * Real.exp (-(1 - θ) * u) :=
      setIntegral_mono_on hint hint1 measurableSet_Ioi fun u hu =>
        exp_div_cosh_le (le_of_lt hu)
    rw [integral_const_mul, integral_exp_neg_mul_Ioi h1, ← div_eq_mul_inv] at hup
    exact hup

lemma d1Integral_strictMonoOn : StrictMonoOn d1Integral (Iio 1) := by
  intro θ₁ hθ₁ θ₂ hθ₂ hlt
  have hint1 := d1Integral_integrable hθ₁
  have hint2 := d1Integral_integrable hθ₂
  have hdiff_pos : 0 < ∫ u in Ioi (0 : ℝ),
      (Real.exp (θ₂ * u) / Real.cosh u - Real.exp (θ₁ * u) / Real.cosh u) := by
    have hcont : ContinuousOn
        (fun u : ℝ => Real.exp (θ₂ * u) / Real.cosh u - Real.exp (θ₁ * u) / Real.cosh u)
        (Ioi 0) :=
      ((Continuous.div (by fun_prop) (by fun_prop) fun u => (Real.cosh_pos u).ne').sub
        (Continuous.div (by fun_prop) (by fun_prop) fun u => (Real.cosh_pos u).ne')).continuousOn
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint2.sub hint1)).2 ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hle : Real.exp (θ₁ * u) ≤ Real.exp (θ₂ * u) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlt.le (le_of_lt hu))
      exact sub_nonneg.2 (div_le_div_of_nonneg_right hle (Real.cosh_pos u).le)
    · have hsub : Ioi (0 : ℝ) ⊆ Function.support
          ((fun u : ℝ => Real.exp (θ₂ * u) / Real.cosh u) -
            fun u : ℝ => Real.exp (θ₁ * u) / Real.cosh u) := by
        intro u hu
        simp only [Function.mem_support, Pi.sub_apply, ne_eq, sub_eq_zero]
        have hlt' : Real.exp (θ₁ * u) < Real.exp (θ₂ * u) :=
          Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hlt hu)
        exact (div_lt_div_of_pos_right hlt' (Real.cosh_pos u)).ne'
      rw [Set.inter_eq_right.2 hsub]
      simp
  rw [integral_sub hint2 hint1] at hdiff_pos
  unfold d1Integral
  linarith

lemma d1Integral_continuousOn : ContinuousOn d1Integral (Iio 1) := by
  intro θ₀ hθ₀
  have hmem : Iio ((θ₀ + 1) / 2) ∈ 𝓝 θ₀ := Iio_mem_nhds (by linarith [hθ₀.out])
  have hcont_sub : ContinuousOn d1Integral (Iio ((θ₀ + 1) / 2)) := by
    have hpos : 0 < 1 - (θ₀ + 1) / 2 := by linarith [hθ₀.out]
    refine continuousOn_of_dominated
      (bound := fun u : ℝ => 2 * Real.exp (-(1 - (θ₀ + 1) / 2) * u)) ?_ ?_
      ((integrableOn_exp_neg_mul_Ioi hpos).const_mul 2) ?_
    · intro θ _
      exact (Continuous.div (by fun_prop) (by fun_prop)
        fun u => (Real.cosh_pos u).ne').aestronglyMeasurable
    · intro θ hθ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (Real.cosh_pos u).le)]
      refine (exp_div_cosh_le (le_of_lt hu)).trans ?_
      have hθle : θ ≤ (θ₀ + 1) / 2 := le_of_lt hθ
      gcongr
      nlinarith [hθle, hu.out]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact (Continuous.div (by fun_prop) (by fun_prop)
        fun _ => (Real.cosh_pos u).ne').continuousOn
  exact (hcont_sub.continuousAt hmem).continuousWithinAt

lemma d1Integral_tendsto_atTop : Tendsto d1Integral (𝓝[<] 1) atTop := by
  have hlim : Tendsto (fun θ : ℝ => 2 / (1 - θ) - 1) (𝓝[<] 1) atTop := by
    have hsub : Tendsto (fun θ : ℝ => 1 - θ) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun θ hθ => sub_pos.2 hθ⟩
      have h : Tendsto (fun θ : ℝ => (1 : ℝ) - θ) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hdiv : Tendsto (fun θ : ℝ => 2 * (1 - θ)⁻¹) (𝓝[<] 1) atTop :=
      (tendsto_inv_nhdsGT_zero.comp hsub).const_mul_atTop (by norm_num)
    have hadd : Tendsto (fun θ : ℝ => 2 * (1 - θ)⁻¹ + (-1 : ℝ)) (𝓝[<] 1) atTop :=
      hdiv.atTop_add tendsto_const_nhds
    exact hadd.congr fun θ => by ring
  refine tendsto_atTop_mono' _ ?_ hlim
  exact eventually_nhdsWithin_of_forall fun θ hθ => (d1Integral_bounds hθ).1

/-! ## Existence, uniqueness, monotonicity, and continuity of `d1Theta` and `d1Tau` -/

lemma existsUnique_d1Theta {γ : ℝ} (hγ : 1 < γ) :
    ∃! θ : ℝ, θ ∈ Ioo (0 : ℝ) 1 ∧ d1Integral θ = Real.pi * γ / 2 := by
  have hgt : d1Integral 0 < Real.pi * γ / 2 := by
    rw [d1Integral_zero]
    nlinarith [Real.pi_pos]
  obtain ⟨b, hbIoo, hb_ge⟩ : ∃ b ∈ Ioo (0 : ℝ) 1, Real.pi * γ / 2 < d1Integral b := by
    have hev := d1Integral_tendsto_atTop.eventually (eventually_gt_atTop (Real.pi * γ / 2))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, h⟩ := hev
    let b := 1 - min (δ / 2) (1 / 2)
    have hb1 : b < 1 := by
      have : 0 < min (δ / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
      linarith
    have hb0 : 0 < b := by
      have : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
      linarith
    have hdist : dist b 1 < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      have : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
      linarith
    exact ⟨b, ⟨hb0, hb1⟩, h hdist hb1⟩
  have hcont : ContinuousOn d1Integral (Icc 0 b) :=
    d1Integral_continuousOn.mono fun x hx => lt_of_le_of_lt hx.2 hbIoo.2
  obtain ⟨θ, hθIcc, hθeq⟩ :=
    intermediate_value_Icc (le_of_lt hbIoo.1) hcont ⟨hgt.le, hb_ge.le⟩
  have hθ0 : 0 < θ := by
    rcases eq_or_lt_of_le hθIcc.1 with rfl | hpos
    · linarith
    · exact hpos
  have hθ1 : θ < 1 := lt_of_le_of_lt hθIcc.2 hbIoo.2
  refine ⟨θ, ⟨⟨hθ0, hθ1⟩, hθeq⟩, ?_⟩
  rintro θ' ⟨hθ'Ioo, hθ'eq⟩
  exact d1Integral_strictMonoOn.injOn hθ'Ioo.2 hθ1 (hθ'eq.trans hθeq.symm)

lemma d1Theta_spec {γ : ℝ} (hγ : 1 < γ) :
    d1Theta γ ∈ Ioo (0 : ℝ) 1 ∧ d1Integral (d1Theta γ) = Real.pi * γ / 2 :=
  Classical.epsilon_spec (existsUnique_d1Theta hγ).exists

lemma d1Theta_eq_of_eq {γ θ : ℝ} (hγ : 1 < γ) (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (heq : d1Integral θ = Real.pi * γ / 2) : d1Theta γ = θ :=
  (existsUnique_d1Theta hγ).unique (d1Theta_spec hγ) ⟨hθ, heq⟩

lemma d1Tau_gt_one {γ : ℝ} (hγ : 1 < γ) : 1 < d1Tau γ := by
  unfold d1Tau
  have ⟨h0, h1⟩ := (d1Theta_spec hγ).1
  have : 2 < 2 / d1Theta γ := by rw [lt_div_iff₀ h0]; linarith
  linarith

lemma d1Theta_strictMonoOn : StrictMonoOn d1Theta (Ioi 1) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  have h1 := d1Theta_spec hγ₁
  have h2 := d1Theta_spec hγ₂
  by_contra hle
  push_neg at hle
  have hI : d1Integral (d1Theta γ₂) ≤ d1Integral (d1Theta γ₁) :=
    d1Integral_strictMonoOn.monotoneOn h2.1.2 h1.1.2 hle
  rw [h1.2, h2.2] at hI
  nlinarith [Real.pi_pos]

lemma d1Tau_strictAntiOn : StrictAntiOn d1Tau (Ioi 1) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt
  unfold d1Tau
  have hpos1 : 0 < d1Theta γ₁ := (d1Theta_spec hγ₁).1.1
  have hltθ : d1Theta γ₁ < d1Theta γ₂ := d1Theta_strictMonoOn hγ₁ hγ₂ hlt
  have hdiv : 2 / d1Theta γ₂ < 2 / d1Theta γ₁ := div_lt_div_of_pos_left (by norm_num) hpos1 hltθ
  linarith

lemma d1Theta_surjOn : SurjOn d1Theta (Ioi 1) (Ioo 0 1) := by
  intro θ hθ
  let γ := 2 * d1Integral θ / Real.pi
  have hγ : 1 < γ := by
    have hgt : d1Integral 0 < d1Integral θ :=
      d1Integral_strictMonoOn (by norm_num) hθ.2 hθ.1
    rw [d1Integral_zero] at hgt
    have : Real.pi < 2 * d1Integral θ := by linarith
    exact (one_lt_div Real.pi_pos).2 this
  refine ⟨γ, hγ, ?_⟩
  refine d1Theta_eq_of_eq hγ hθ ?_
  simp only [γ]
  field_simp [Real.pi_ne_zero]

lemma d1Theta_continuousOn : ContinuousOn d1Theta (Ioi 1) := by
  intro γ₀ hγ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hθ₀ := (d1Theta_spec hγ₀).1
  let θ_lo := max (d1Theta γ₀ - ε / 2) (d1Theta γ₀ / 2)
  let θ_hi := min (d1Theta γ₀ + ε / 2) ((d1Theta γ₀ + 1) / 2)
  have hlo_lt : θ_lo < d1Theta γ₀ := max_lt (by linarith) (by linarith [hθ₀.1])
  have hhi_gt : d1Theta γ₀ < θ_hi := lt_min (by linarith) (by linarith [hθ₀.2])
  have hlo_pos : 0 < θ_lo := lt_of_lt_of_le (by linarith [hθ₀.1]) (le_max_right _ _)
  have hhi_lt1 : θ_hi < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith [hθ₀.2])
  let γ_lo := 2 * d1Integral θ_lo / Real.pi
  let γ_hi := 2 * d1Integral θ_hi / Real.pi
  have hI_lo : d1Integral θ_lo < d1Integral (d1Theta γ₀) :=
    d1Integral_strictMonoOn (lt_trans hlo_lt hθ₀.2) hθ₀.2 hlo_lt
  have hI_hi : d1Integral (d1Theta γ₀) < d1Integral θ_hi :=
    d1Integral_strictMonoOn hθ₀.2 hhi_lt1 hhi_gt
  rw [(d1Theta_spec hγ₀).2] at hI_lo hI_hi
  have hγ_lo_lt : γ_lo < γ₀ := by
    simp only [γ_lo]
    rw [div_lt_iff₀ Real.pi_pos]
    linarith
  have hγ_hi_gt : γ₀ < γ_hi := by
    simp only [γ_hi]
    rw [lt_div_iff₀ Real.pi_pos]
    linarith
  have hγ_lo_gt1 : 1 < γ_lo := by
    have h0 : d1Integral 0 < d1Integral θ_lo :=
      d1Integral_strictMonoOn (by norm_num) (lt_trans hlo_lt hθ₀.2) hlo_pos
    rw [d1Integral_zero] at h0
    simp only [γ_lo]
    rw [one_lt_div Real.pi_pos]
    linarith
  have hγ_hi_gt1 : 1 < γ_hi := lt_trans hγ₀ hγ_hi_gt
  have hθ_lo_eq : d1Theta γ_lo = θ_lo :=
    d1Theta_eq_of_eq hγ_lo_gt1 ⟨hlo_pos, lt_trans hlo_lt hθ₀.2⟩
      (by simp only [γ_lo]; field_simp [Real.pi_ne_zero])
  have hθ_hi_eq : d1Theta γ_hi = θ_hi :=
    d1Theta_eq_of_eq hγ_hi_gt1 ⟨lt_trans hθ₀.1 hhi_gt, hhi_lt1⟩
      (by simp only [γ_hi]; field_simp [Real.pi_ne_zero])
  refine ⟨min (γ₀ - γ_lo) (γ_hi - γ₀), lt_min (by linarith) (by linarith), ?_⟩
  intro γ hγ hdist
  rw [Real.dist_eq] at hdist ⊢
  have h1 : γ_lo < γ := by
    have := (abs_lt.1 hdist).1
    have := min_le_left (γ₀ - γ_lo) (γ_hi - γ₀)
    linarith
  have h2 : γ < γ_hi := by
    have := (abs_lt.1 hdist).2
    have := min_le_right (γ₀ - γ_lo) (γ_hi - γ₀)
    linarith
  have hθ1 : θ_lo < d1Theta γ := by
    rw [← hθ_lo_eq]
    exact d1Theta_strictMonoOn hγ_lo_gt1 hγ h1
  have hθ2 : d1Theta γ < θ_hi := by
    rw [← hθ_hi_eq]
    exact d1Theta_strictMonoOn hγ hγ_hi_gt1 h2
  have hlo_ge : d1Theta γ₀ - ε / 2 ≤ θ_lo := le_max_left _ _
  have hhi_le : θ_hi ≤ d1Theta γ₀ + ε / 2 := min_le_left _ _
  rw [abs_lt]
  constructor <;> linarith

lemma d1Tau_continuousOn : ContinuousOn d1Tau (Ioi 1) := by
  unfold d1Tau
  refine ContinuousOn.sub (ContinuousOn.div continuousOn_const d1Theta_continuousOn ?_)
    continuousOn_const
  intro γ hγ
  exact (d1Theta_spec hγ).1.1.ne'

/-! ## Derivative at `0`, Catalan's constant, and asymptotics -/

lemma integral_u_div_cosh_eq_two_catalan :
    ∫ u in Ioi (0 : ℝ), u / Real.cosh u = 2 * catalanConstant := by
  let f : ℕ → ℝ → ℝ := fun k u => 2 * (-1 : ℝ) ^ k * u * Real.exp (-((2 * k + 1 : ℕ) : ℝ) * u)
  have hf_int : ∀ k : ℕ, IntegrableOn (f k) (Ioi 0) := by
    intro k
    have ha : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have hmul : Integrable (fun u : ℝ => (2 * (-1 : ℝ) ^ k) * (u * Real.exp (-((2 * k + 1 : ℕ) : ℝ) * u)))
        (volume.restrict (Ioi 0)) :=
      (integrableOn_mul_exp_neg_mul_Ioi ha).const_mul (2 * (-1 : ℝ) ^ k)
    refine hmul.congr (ae_of_all _ fun u => by simp only [f]; ring)
  have hf_norm_int : ∀ k : ℕ, ∫ u in Ioi (0 : ℝ), ‖f k u‖ = 2 / ((2 * k + 1 : ℕ) : ℝ) ^ 2 := by
    intro k
    have ha : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have hcongr : ∀ u ∈ Ioi (0 : ℝ), ‖f k u‖ = 2 * (u * Real.exp (-((2 * k + 1 : ℕ) : ℝ) * u)) := by
      intro u hu
      simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hu, abs_of_pos (Real.exp_pos _)]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_mul_exp_neg_mul_Ioi ha, inv_pow, div_eq_mul_inv]
  have hsum_norm : Summable (fun k : ℕ => ∫ u in Ioi (0 : ℝ), ‖f k u‖) := by
    simp_rw [hf_norm_int]
    have hp : Summable (fun k : ℕ => (2 : ℝ) / ((k : ℝ) ^ 2)) :=
      ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)).mul_left 2 |>.congr
        fun k => by ring
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (hp.comp_injective Nat.succ_injective)
    simp only [Function.comp_apply]
    have hge : ((k.succ : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : k.succ ≤ 2 * k + 1)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hge 2)
  have hpw : ∀ u ∈ Ioi (0 : ℝ), HasSum (fun k : ℕ => f k u) (u / Real.cosh u) := by
    intro u hu
    have hr : ‖-Real.exp (-2 * u)‖ < 1 := by
      rw [norm_neg, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_lt_one_iff]
      linarith [hu.out]
    have hgeom := hasSum_geometric_of_norm_lt_one hr
    have hmul := hgeom.mul_left (2 * u * Real.exp (-u))
    have hfun : (fun k : ℕ => 2 * u * Real.exp (-u) * (-Real.exp (-2 * u)) ^ k) =
        fun k : ℕ => f k u := by
      funext k
      have hpow : (-Real.exp (-2 * u)) ^ k = (-1 : ℝ) ^ k * Real.exp (-(2 * (k : ℝ)) * u) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← Real.exp_nat_mul]
        congr 2; ring
      rw [hpow]
      simp only [f]
      rw [show 2 * u * Real.exp (-u) * ((-1 : ℝ) ^ k * Real.exp (-(2 * (k : ℝ)) * u)) =
        2 * (-1 : ℝ) ^ k * u * (Real.exp (-u) * Real.exp (-(2 * (k : ℝ)) * u)) by ring]
      rw [← Real.exp_add]
      congr 2
      push_cast
      ring
    rw [hfun] at hmul
    convert hmul using 1
    rw [Real.cosh_eq, sub_neg_eq_add]
    have hpos : 0 < 1 + Real.exp (-2 * u) := by positivity
    have he1 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    have he2 : Real.exp (-u) * Real.exp (-u) = Real.exp (-(u * 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hcosh_ne : (Real.exp u + Real.exp (-u)) / 2 ≠ 0 := by
      rw [← Real.cosh_eq]; exact (Real.cosh_pos u).ne'
    field_simp [hcosh_ne, hpos.ne']
    calc u * (1 + Real.exp (-(u * 2)))
        = u * (Real.exp (-u) * Real.exp u + Real.exp (-u) * Real.exp (-u)) := by rw [he1, he2]
      _ = u * Real.exp (-u) * (Real.exp u + Real.exp (-u)) := by ring
  have htsum_eq : ∫ u in Ioi (0 : ℝ), u / Real.cosh u = ∫ u in Ioi (0 : ℝ), ∑' k, f k u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu => (hpw u hu).tsum_eq.symm
  rw [htsum_eq, integral_tsum (fun k => (hf_int k).aestronglyMeasurable)
    (by
      have hconv : ∀ k, (∫⁻ u in Ioi (0 : ℝ), ‖f k u‖ₑ) =
          ENNReal.ofReal (∫ u in Ioi (0 : ℝ), ‖f k u‖) := by
        intro k
        rw [← ofReal_integral_norm_eq_lintegral_enorm (hf_int k)]
      simp_rw [hconv]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => integral_nonneg fun _ => norm_nonneg _)
        hsum_norm]
      exact ENNReal.ofReal_ne_top)]
  have hterm : ∀ k : ℕ, ∫ u in Ioi (0 : ℝ), f k u =
      2 * ((-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ 2) := by
    intro k
    have ha : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by positivity
    have hf_eq : f k = fun u => (2 * (-1 : ℝ) ^ k) * (u * Real.exp (-((2 * k + 1 : ℕ) : ℝ) * u)) := by
      funext u; simp only [f]; ring
    rw [hf_eq, integral_const_mul, integral_mul_exp_neg_mul_Ioi ha, inv_pow]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  rfl

lemma d1Integral_hasDerivAt_zero : HasDerivAt d1Integral (2 * catalanConstant) 0 := by
  rw [← integral_u_div_cosh_eq_two_catalan]
  have hbound : IntegrableOn (fun u : ℝ => 2 * (u * Real.exp (-(1 / 2 : ℝ) * u))) (Ioi 0) :=
    (integrableOn_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ)))
    (F := fun θ u => Real.exp (θ * u) / Real.cosh u)
    (F' := fun θ u => u * (Real.exp (θ * u) / Real.cosh u))
    (x₀ := (0 : ℝ)) (s := Ioo (-(1 / 2 : ℝ)) (1 / 2))
    (bound := fun u : ℝ => 2 * (u * Real.exp (-(1 / 2 : ℝ) * u)))
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun θ =>
      (Continuous.div (by fun_prop) (by fun_prop) fun u => (Real.cosh_pos u).ne').aestronglyMeasurable)
    (d1Integral_integrable (by norm_num))
    ((Continuous.mul continuous_id
      (Continuous.div (by fun_prop) (by fun_prop) fun u => (Real.cosh_pos u).ne')).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu θ hθ
      rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt hu)
        (div_nonneg (Real.exp_nonneg _) (Real.cosh_pos u).le))]
      have h1 := exp_div_cosh_le (θ := θ) (le_of_lt hu)
      have h2 : Real.exp (-(1 - θ) * u) ≤ Real.exp (-(1 / 2 : ℝ) * u) :=
        Real.exp_le_exp.2 (by nlinarith [hθ.2, hu.out])
      have h1' : Real.exp (θ * u) / Real.cosh u ≤ 2 * Real.exp (-(1 / 2 : ℝ) * u) :=
        h1.trans (by linarith)
      have hu0 : 0 ≤ u := le_of_lt hu
      nlinarith [h1', hu0])
    hbound
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _ θ _
      have h1 : HasDerivAt (fun t : ℝ => t * u) u θ := by
        simpa using (hasDerivAt_id θ).mul_const u
      have h2 := h1.exp.div_const (Real.cosh u)
      convert h2 using 1
      ring)
  have heq_deriv : (∫ u in Ioi (0 : ℝ), u * (Real.exp (0 * u) / Real.cosh u)) =
      ∫ u in Ioi (0 : ℝ), u / Real.cosh u := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp [div_eq_mul_inv]
  rw [← heq_deriv]
  exact h.2

lemma tendsto_d1Theta_one : Tendsto d1Theta (𝓝[>] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let θ₁ := min (ε / 2) (1 / 2)
  have hθ₁_pos : 0 < θ₁ := lt_min (by positivity) (by norm_num)
  have hθ₁_lt1 : θ₁ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  let γ₁ := 2 * d1Integral θ₁ / Real.pi
  have hγ₁_gt1 : 1 < γ₁ := by
    have h0 : d1Integral 0 < d1Integral θ₁ :=
      d1Integral_strictMonoOn (by norm_num : (0 : ℝ) ∈ Iio 1) hθ₁_lt1 hθ₁_pos
    rw [d1Integral_zero] at h0
    simp only [γ₁]
    rw [one_lt_div Real.pi_pos]
    linarith
  have hθ₁_eq : d1Theta γ₁ = θ₁ :=
    d1Theta_eq_of_eq hγ₁_gt1 ⟨hθ₁_pos, hθ₁_lt1⟩
      (by simp only [γ₁]; field_simp [Real.pi_ne_zero])
  have hev : Ioo 1 γ₁ ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT hγ₁_gt1
  filter_upwards [hev] with γ hγ
  rw [Real.dist_eq, sub_zero, abs_of_pos (d1Theta_spec hγ.1).1.1]
  have hlt : d1Theta γ < θ₁ := by
    rw [← hθ₁_eq]
    exact d1Theta_strictMonoOn hγ.1 hγ₁_gt1 hγ.2
  have hle : θ₁ ≤ ε / 2 := min_le_left _ _
  linarith

lemma tendsto_sub_one_mul_d1Tau :
    Tendsto (fun γ => (γ - 1) * d1Tau γ) (𝓝[>] 1) (𝓝 (8 * catalanConstant / Real.pi)) := by
  have hslope : Tendsto (fun θ : ℝ => (d1Integral θ - d1Integral 0) / θ)
      (𝓝[≠] 0) (𝓝 (2 * catalanConstant)) := by
    have h := hasDerivAt_iff_tendsto_slope.1 d1Integral_hasDerivAt_zero
    exact h.congr fun θ => by simp [slope_def_field]
  have hθ_ne : Tendsto d1Theta (𝓝[>] 1) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_d1Theta_one
      (eventually_nhdsWithin_of_forall fun γ hγ => (d1Theta_spec hγ).1.1.ne')
  have hcomp := hslope.comp hθ_ne
  have hratio : Tendsto (fun γ : ℝ => (γ - 1) / d1Theta γ) (𝓝[>] 1)
      (𝓝 (4 * catalanConstant / Real.pi)) := by
    have hmul := (hcomp.const_mul (2 / Real.pi))
    have hlim : (2 / Real.pi) * (2 * catalanConstant) = 4 * catalanConstant / Real.pi := by ring
    rw [hlim] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with γ hγ
    simp only [Function.comp_apply]
    rw [(d1Theta_spec hγ).2, d1Integral_zero]
    field_simp [Real.pi_ne_zero]
  have hsub : Tendsto (fun γ : ℝ => γ - 1) (𝓝[>] 1) (𝓝 0) := by
    have h : Tendsto (fun γ : ℝ => γ - 1) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
      tendsto_id.sub tendsto_const_nhds
    rw [sub_self] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hcomb := (hratio.const_mul 2).sub hsub
  have hlim2 : 2 * (4 * catalanConstant / Real.pi) - 0 = 8 * catalanConstant / Real.pi := by ring
  rw [hlim2] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ _
  unfold d1Tau
  ring

lemma tendsto_d1Theta_atTop : Tendsto d1Theta atTop (𝓝 1) := by
  have hlo : ∀ᶠ γ : ℝ in atTop, 1 - 4 / (Real.pi * γ) ≤ d1Theta γ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
    have hsp := d1Theta_spec hγ
    have hb := (d1Integral_bounds hsp.1.2).2
    rw [hsp.2] at hb
    have h1m : 0 < 1 - d1Theta γ := sub_pos.2 hsp.1.2
    have hpi : 0 < Real.pi * γ := mul_pos Real.pi_pos (by linarith)
    have hmul : Real.pi * γ * (1 - d1Theta γ) ≤ 4 := by
      have := (le_div_iff₀ h1m).1 hb
      linarith
    have hdiv : 1 - d1Theta γ ≤ 4 / (Real.pi * γ) := (le_div_iff₀' hpi).2 hmul
    linarith
  have hhi : ∀ᶠ γ : ℝ in atTop, d1Theta γ ≤ 1 := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
    exact (d1Theta_spec hγ).1.2.le
  have hlim : Tendsto (fun γ : ℝ => 1 - 4 / (Real.pi * γ)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun γ : ℝ => 4 / (Real.pi * γ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop Real.pi_pos tendsto_id)
    simpa using tendsto_const_nhds.sub h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds hlo hhi

lemma tendsto_mul_d1Tau_sub_one :
    Tendsto (fun γ => γ * (d1Tau γ - 1)) atTop (𝓝 (8 / Real.pi)) := by
  have hprod : Tendsto (fun γ : ℝ => γ * (1 - d1Theta γ)) atTop (𝓝 (4 / Real.pi)) := by
    have hlo : ∀ᶠ γ : ℝ in atTop, 4 * γ / (Real.pi * γ + 2) ≤ γ * (1 - d1Theta γ) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
      have hsp := d1Theta_spec hγ
      have hb := (d1Integral_bounds hsp.1.2).1
      rw [hsp.2] at hb
      have h1m : 0 < 1 - d1Theta γ := sub_pos.2 hsp.1.2
      have hden : 0 < Real.pi * γ + 2 := by nlinarith [Real.pi_pos]
      have h1 : 4 ≤ (Real.pi * γ + 2) * (1 - d1Theta γ) := by
        have h2 : 2 / (1 - d1Theta γ) ≤ (Real.pi * γ + 2) / 2 := by linarith
        have h3 := (div_le_iff₀ h1m).1 h2
        linarith
      rw [div_le_iff₀ hden]
      nlinarith
    have hhi : ∀ᶠ γ : ℝ in atTop, γ * (1 - d1Theta γ) ≤ 4 / Real.pi := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
      have hsp := d1Theta_spec hγ
      have hb := (d1Integral_bounds hsp.1.2).2
      rw [hsp.2] at hb
      have h1m : 0 < 1 - d1Theta γ := sub_pos.2 hsp.1.2
      have hmul : Real.pi * (γ * (1 - d1Theta γ)) ≤ 4 := by
        have := (le_div_iff₀ h1m).1 hb
        linarith
      exact (le_div_iff₀' Real.pi_pos).2 hmul
    have hlim_lo : Tendsto (fun γ : ℝ => 4 * γ / (Real.pi * γ + 2)) atTop (𝓝 (4 / Real.pi)) := by
      have hinv : Tendsto (fun γ : ℝ => 2 / γ) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have hden : Tendsto (fun γ : ℝ => Real.pi + 2 / γ) atTop (𝓝 Real.pi) := by
        simpa using tendsto_const_nhds.add hinv
      have hdiv : Tendsto (fun γ : ℝ => (4 : ℝ) / (Real.pi + 2 / γ)) atTop (𝓝 (4 / Real.pi)) :=
        tendsto_const_nhds.div hden Real.pi_ne_zero
      refine hdiv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      field_simp [hγ.ne']
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo tendsto_const_nhds hlo hhi
  have hcomb : Tendsto (fun γ : ℝ => 2 * (γ * (1 - d1Theta γ)) / d1Theta γ) atTop
      (𝓝 (2 * (4 / Real.pi) / 1)) :=
    (hprod.const_mul 2).div tendsto_d1Theta_atTop one_ne_zero
  rw [show 2 * (4 / Real.pi) / 1 = 8 / Real.pi by ring] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
  have hθ0 : d1Theta γ ≠ 0 := (d1Theta_spec hγ).1.1.ne'
  unfold d1Tau
  field_simp [hθ0]
  ring

/-! ## Second identity of (16.1): `arccosh(1/x)` exponential moment -/

lemma d1_arcosh_mgf_identity {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    ∫ x in Ioo (0 : ℝ) 1, (Real.exp (θ * Real.arcosh (1 / x)) - 1) = θ * d1Integral θ := by
  rcases eq_or_lt_of_le hθ0 with rfl | hθpos
  · simp
  · let g : ℝ → ℝ := fun u => (Real.cosh u)⁻¹
    let g' : ℝ → ℝ := fun u => -(Real.sinh u / Real.cosh u ^ 2)
    have hderiv_g : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt g (g' u) (Ioi 0) u := by
      intro u _
      have h1 : HasDerivAt g (-(Real.sinh u) / Real.cosh u ^ 2) u :=
        (Real.hasDerivAt_cosh u).inv (Real.cosh_pos u).ne'
      have h2 : -(Real.sinh u) / Real.cosh u ^ 2 = g' u := by simp only [g', neg_div]
      rw [h2] at h1
      exact h1.hasDerivWithinAt
    have hinj : InjOn g (Ioi (0 : ℝ)) := by
      intro u hu v hv huv
      have hc : Real.cosh u = Real.cosh v := inv_injective huv
      have := congrArg Real.arcosh hc
      rwa [Real.arcosh_cosh (le_of_lt hu), Real.arcosh_cosh (le_of_lt hv)] at this
    have himg : g '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
      ext x
      simp only [mem_image, mem_Ioi, mem_Ioo, g]
      constructor
      · rintro ⟨u, hu, rfl⟩
        refine ⟨inv_pos.2 (Real.cosh_pos u), (inv_lt_one_iff₀.2 (Or.inr ?_))⟩
        have h1 : (1 : ℝ) < Real.cosh u := by
          have := Real.arcosh_cosh (le_of_lt hu)
          by_contra hle
          push Not at hle
          have hge : 1 ≤ Real.cosh u := Real.one_le_cosh u
          have heq1 : Real.cosh u = 1 := le_antisymm hle hge
          rw [heq1, Real.arcosh_zero] at this
          linarith
        exact h1
      · rintro ⟨hx0, hx1⟩
        refine ⟨Real.arcosh x⁻¹, ?_, ?_⟩
        · exact Real.arcosh_pos ((one_lt_inv₀ hx0).2 hx1)
        · rw [Real.cosh_arcosh ((one_le_inv₀ hx0).2 hx1.le), inv_inv]
    have hsub := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv_g hinj
      (fun x => Real.exp (θ * Real.arcosh (1 / x)) - 1)
    rw [himg] at hsub
    rw [hsub]
    have hcongr : ∀ u ∈ Ioi (0 : ℝ),
        |g' u| • (Real.exp (θ * Real.arcosh (1 / g u)) - 1) =
          (Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2) := by
      intro u hu
      have hs : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu
      have hc : 0 < Real.cosh u := Real.cosh_pos u
      have habs : |g' u| = Real.sinh u / Real.cosh u ^ 2 := by
        simp only [g', abs_neg, abs_of_pos (div_pos hs (sq_pos_of_pos hc))]
      have harc : Real.arcosh (1 / g u) = u := by
        simp only [g, one_div, inv_inv]
        exact Real.arcosh_cosh (le_of_lt hu)
      rw [habs, harc, smul_eq_mul, mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr]
    -- Now prove by FTC on `(0, ∞)` that
    -- `d/du (-(exp(θ u) - 1) / cosh u) = (exp(θ u) - 1) * sinh u / cosh^2 u - θ * exp(θ u) / cosh u`.
    have hftc :
        ∫ u in Ioi (0 : ℝ),
          ((Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2) -
            θ * (Real.exp (θ * u) / Real.cosh u)) = 0 := by
      let F : ℝ → ℝ := fun u => -(Real.exp (θ * u) - 1) / Real.cosh u
      have hFderiv : ∀ u ∈ Ioi (0 : ℝ),
          HasDerivAt F
            ((Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2) -
              θ * (Real.exp (θ * u) / Real.cosh u)) u := by
        intro u _
        have h1 : HasDerivAt (fun t => -(Real.exp (θ * t) - 1)) (-(θ * Real.exp (θ * u))) u := by
          have ha : HasDerivAt (fun t => θ * t) θ u := by
            simpa using (hasDerivAt_id u).const_mul θ
          have h2 : HasDerivAt (fun t => Real.exp (θ * t) - 1) (Real.exp (θ * u) * θ) u :=
            ha.exp.sub_const 1
          have h3 := h2.neg
          convert h3 using 1
          ring
        have h2 := h1.div (Real.hasDerivAt_cosh u) (Real.cosh_pos u).ne'
        convert h2 using 1
        have hc : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
        field_simp [hc]
        ring
      have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous F :=
          Continuous.div (by fun_prop) (by fun_prop) fun u => (Real.cosh_pos u).ne'
        have h0 : F 0 = 0 := by simp [F]
        have ht : Tendsto F (𝓝 (0 : ℝ)) (𝓝 (F 0)) := hc.continuousAt.tendsto
        rw [h0] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      have hFtop : Tendsto F atTop (𝓝 0) := by
        have hbound : ∀ u > 0, |F u| ≤ 2 * Real.exp (-(1 - θ) * u) := by
          intro u hu
          have he : 0 ≤ Real.exp (θ * u) - 1 := by
            linarith [Real.one_le_exp (mul_nonneg hθ0 (le_of_lt hu))]
          rw [show F u = -(Real.exp (θ * u) - 1) / Real.cosh u from rfl,
            neg_div, abs_neg, abs_of_nonneg (div_nonneg he (Real.cosh_pos u).le)]
          refine (div_le_div_of_nonneg_right (by linarith : Real.exp (θ * u) - 1 ≤ Real.exp (θ * u))
            (Real.cosh_pos u).le).trans (exp_div_cosh_le (le_of_lt hu))
        have h0 : Tendsto (fun u : ℝ => 2 * Real.exp (-(1 - θ) * u)) atTop (𝓝 0) := by
          have h1 := Real.tendsto_exp_atBot.comp
            (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.2 (sub_pos.2 hθ1)) tendsto_id)
          simpa using h1.const_mul 2
        refine squeeze_zero_norm' ?_ h0
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
        exact hbound u hu
      have hint_term1 : IntegrableOn
          (fun u : ℝ => (Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2)) (Ioi 0) := by
        have hc : Continuous (fun u : ℝ => (Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2)) :=
          Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
            fun u => pow_ne_zero 2 (Real.cosh_pos u).ne')
        refine ((integrableOn_exp_neg_mul_Ioi (sub_pos.2 hθ1)).const_mul 2).mono'
          hc.aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have he : 0 ≤ Real.exp (θ * u) - 1 := by
          linarith [Real.one_le_exp (mul_nonneg hθ0 (le_of_lt hu))]
        have hs : 0 ≤ Real.sinh u := (Real.sinh_pos_iff.2 hu).le
        have hsc : Real.sinh u ≤ Real.cosh u := by
          rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_nonneg (-u)]
        rw [Real.norm_of_nonneg (mul_nonneg he (div_nonneg hs (sq_nonneg _)))]
        have h1 : Real.sinh u / Real.cosh u ^ 2 ≤ 1 / Real.cosh u := by
          rw [div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos u)) (Real.cosh_pos u)]
          nlinarith [Real.cosh_pos u]
        have h2 : (Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2) ≤
            Real.exp (θ * u) / Real.cosh u := by
          calc (Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2)
              ≤ (Real.exp (θ * u) - 1) * (1 / Real.cosh u) :=
                mul_le_mul_of_nonneg_left h1 he
            _ ≤ Real.exp (θ * u) * (1 / Real.cosh u) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = Real.exp (θ * u) / Real.cosh u := by ring
        exact h2.trans (exp_div_cosh_le (le_of_lt hu))
      have hint_term2 : IntegrableOn (fun u : ℝ => θ * (Real.exp (θ * u) / Real.cosh u)) (Ioi 0) :=
        (d1Integral_integrable hθ1).const_mul θ
      have hFcont : ContinuousWithinAt F (Ici 0) 0 := by
        have hc : Continuous F :=
          Continuous.div (by fun_prop) (by fun_prop) fun u => (Real.cosh_pos u).ne'
        exact hc.continuousAt.continuousWithinAt
      have hres := integral_Ioi_of_hasDerivAt_of_tendsto hFcont hFderiv (hint_term1.sub hint_term2) hFtop
      have hF0_val : F 0 = 0 := by simp [F]
      rw [hF0_val] at hres
      simpa using hres
    have hint_term1 : IntegrableOn
        (fun u : ℝ => (Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2)) (Ioi 0) := by
      have hc : Continuous (fun u : ℝ => (Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2)) :=
        Continuous.mul (by fun_prop) (Continuous.div (by fun_prop) (by fun_prop)
          fun u => pow_ne_zero 2 (Real.cosh_pos u).ne')
      refine ((integrableOn_exp_neg_mul_Ioi (sub_pos.2 hθ1)).const_mul 2).mono'
        hc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have he : 0 ≤ Real.exp (θ * u) - 1 := by
        linarith [Real.one_le_exp (mul_nonneg hθ0 (le_of_lt hu))]
      have hs : 0 ≤ Real.sinh u := (Real.sinh_pos_iff.2 hu).le
      have hsc : Real.sinh u ≤ Real.cosh u := by
        rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_nonneg (-u)]
      rw [Real.norm_of_nonneg (mul_nonneg he (div_nonneg hs (sq_nonneg _)))]
      have h1 : Real.sinh u / Real.cosh u ^ 2 ≤ 1 / Real.cosh u := by
        rw [div_le_div_iff₀ (sq_pos_of_pos (Real.cosh_pos u)) (Real.cosh_pos u)]
        nlinarith [Real.cosh_pos u]
      have h2 : (Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2) ≤
          Real.exp (θ * u) / Real.cosh u := by
        calc (Real.exp (θ * u) - 1) * (Real.sinh u / Real.cosh u ^ 2)
            ≤ (Real.exp (θ * u) - 1) * (1 / Real.cosh u) :=
              mul_le_mul_of_nonneg_left h1 he
          _ ≤ Real.exp (θ * u) * (1 / Real.cosh u) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = Real.exp (θ * u) / Real.cosh u := by ring
      exact h2.trans (exp_div_cosh_le (le_of_lt hu))
    have hint_term2 : IntegrableOn (fun u : ℝ => θ * (Real.exp (θ * u) / Real.cosh u)) (Ioi 0) :=
      (d1Integral_integrable hθ1).const_mul θ
    rw [integral_sub hint_term1 hint_term2, integral_const_mul] at hftc
    unfold d1Integral
    linarith

end

end RandomNodeTrigonometricInterpolationHasSecond
