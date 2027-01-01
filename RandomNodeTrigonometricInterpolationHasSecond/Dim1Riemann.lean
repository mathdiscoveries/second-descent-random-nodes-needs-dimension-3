/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.D1Analytic
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dimension one: cost and gain of a count pattern

Riemann sums for the two integrals that replace Cramér's theorem in Section 16.2, and the choice of
the number of cells and of the size of the window.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Lower

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal

noncomputable section

lemma tendsto_div_succ (c : ℝ) : Tendsto (fun q : ℕ => c / ((q : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- Riemann sums of a decreasing function that may be unbounded at `0`; the first node is left
out. -/
lemma tendsto_riemann {f : ℝ → ℝ} (hf : AntitoneOn f (Ioc 0 1)) (h0 : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ f x)
    (hi : IntegrableOn f (Ioo 0 1)) :
    Tendsto (fun q : ℕ => (1 / ((q : ℝ) + 1)) *
      ∑ i ∈ Finset.range q, f (((i : ℝ) + 2) / ((q : ℝ) + 1))) atTop (𝓝 (∫ x in Ioo (0 : ℝ) 1, f x)) := by
  have hi' : IntegrableOn f (Ioc 0 1) := (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 hi
  have hI : ∫ x in Ioo (0 : ℝ) 1, f x = ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hanti : ∀ q : ℕ, ∀ a b : ℝ, 0 < a → b ≤ (q : ℝ) + 1 →
      AntitoneOn (fun x => f (x / ((q : ℝ) + 1))) (Icc a b) := fun q a b ha hb x hx y hy hxy => by
    have hN : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have : ∀ z ∈ Icc a b, z / ((q : ℝ) + 1) ∈ Ioc (0 : ℝ) 1 := fun z hz =>
      ⟨div_pos (ha.trans_le hz.1) hN, (div_le_one hN).2 (hz.2.trans hb)⟩
    exact hf (this x hx) (this y hy) (div_le_div_of_nonneg_right hxy hN.le)
  have hscale : ∀ q : ℕ, ∀ a : ℝ, ∫ x in a..((q : ℝ) + 1), f (x / ((q : ℝ) + 1)) =
      ((q : ℝ) + 1) * ∫ x in (a / ((q : ℝ) + 1))..1, f x := fun q a => by
    have hN : (q : ℝ) + 1 ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_div (fun x => f x) hN, div_self hN, smul_eq_mul]
  have hc : ContinuousOn (fun a : ℝ => ∫ x in a..1, f x) (uIcc 0 1) :=
    intervalIntegral.continuousOn_primitive_interval_left (by
      rw [uIcc_of_le zero_le_one]; exact (integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 hi')
  have hlow : Tendsto (fun q : ℕ => ∫ x in (2 / ((q : ℝ) + 1))..1, f x) atTop
      (𝓝 (∫ x in (0 : ℝ)..1, f x)) := by
    refine (hc 0 left_mem_uIcc).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_div_succ 2, ?_⟩)
    filter_upwards [eventually_ge_atTop 1] with q hq
    rw [uIcc_of_le zero_le_one]
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  rw [hI]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with q hq
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    have hN : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) + 1 := by positivity
    have he : (2 : ℝ) + (r : ℕ) = ((r + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    have h1 := AntitoneOn.integral_le_sum (x₀ := 2) (a := r)
      (f := fun x => f (x / (((r + 1 : ℕ) : ℝ) + 1))) (hanti (r + 1) _ _ two_pos he.le)
    rw [he, hscale] at h1
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hN, mul_comm]
    refine h1.trans ?_
    rw [Finset.sum_range_succ]
    have h2 : 0 ≤ f (((r : ℝ) + 2) / (((r + 1 : ℕ) : ℝ) + 1)) :=
      h0 _ ⟨by positivity, (div_le_one hN).2 (by push_cast; linarith)⟩
    refine (Finset.sum_le_sum fun i _ => ?_).trans (le_add_of_nonneg_right h2)
    rw [add_comm (2 : ℝ)]
  · refine Eventually.of_forall fun q => ?_
    have hN : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have he : (1 : ℝ) + (q : ℕ) = (q : ℝ) + 1 := by ring
    have h1 := AntitoneOn.sum_le_integral (x₀ := 1) (a := q)
      (f := fun x => f (x / ((q : ℝ) + 1))) (hanti q _ _ one_pos he.le)
    rw [he, hscale] at h1
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hN, mul_comm]
    refine (Finset.sum_le_sum fun i _ => ?_).trans (h1.trans
      (mul_le_mul_of_nonneg_left ?_ hN.le))
    · push_cast
      rw [show (1 : ℝ) + ((i : ℝ) + 1) = (i : ℝ) + 2 by ring]
    · have h3 : 1 / ((q : ℝ) + 1) ≤ 1 := (div_le_one hN).2 (by linarith [Nat.cast_nonneg (α := ℝ) q])
      rw [intervalIntegral.integral_of_le h3, intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_mono_set hi' ?_ (Ioc_subset_Ioc_left (by positivity)).eventuallyLE
      exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ h0)

/-! ## The two integrands -/

/-- `arccosh (1 / x)`. -/
def ach (x : ℝ) : ℝ := Real.arcosh (1 / x)

lemma ach_nonneg {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) : 0 ≤ ach x :=
  Real.arcosh_nonneg ((one_le_div hx.1).2 hx.2)

lemma ach_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < ach x :=
  Real.arcosh_pos ((one_lt_div hx.1).2 hx.2)

lemma ach_antitoneOn : AntitoneOn ach (Ioc 0 1) := fun x hx y hy hxy =>
  (Real.arcosh_le_arcosh (one_div_pos.2 hy.1) (one_div_pos.2 hx.1)).2
    (one_div_le_one_div_of_le hx.1 hxy)

lemma integrableOn_exp_ach {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    IntegrableOn (fun x => Real.exp (θ * ach x) - 1) (Ioo 0 1) := by
  by_contra h
  have h2 := d1_arcosh_mgf_identity h0.le h1
  rw [show (∫ x in Ioo (0 : ℝ) 1, (Real.exp (θ * Real.arcosh (1 / x)) - 1)) = 0 from
    integral_undef h] at h2
  have h3 : 0 < d1Integral θ := by
    have := d1Integral_strictMonoOn (by norm_num : (0 : ℝ) ∈ Iio 1) h1 h0
    rw [d1Integral_zero] at this
    linarith [Real.pi_pos]
  exact (mul_pos h0 h3).ne h2

lemma antitoneOn_mul_exp {θ : ℝ} (h0 : 0 < θ) :
    AntitoneOn (fun x => ach x * Real.exp (θ * ach x)) (Ioc 0 1) := fun x hx y hy hxy =>
  mul_le_mul (ach_antitoneOn hx hy hxy)
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (ach_antitoneOn hx hy hxy) h0.le))
    (Real.exp_pos _).le (ach_nonneg hx)

lemma integrableOn_mul_exp_ach {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    IntegrableOn (fun x => ach x * Real.exp (θ * ach x)) (Ioo 0 1) := by
  set θ' := (θ + 1) / 2
  have h2 : 0 < θ' - θ := by simp only [θ']; linarith
  have h3 := integrableOn_exp_ach (θ := θ') (by simp only [θ']; linarith)
    (by simp only [θ']; linarith)
  have h4 : IntegrableOn (fun x => (θ' - θ)⁻¹ * ((Real.exp (θ' * ach x) - 1) + 1)) (Ioo 0 1) :=
    (h3.add (integrableOn_const (by simp))).const_mul _
  have hm : AEStronglyMeasurable (fun x => ach x * Real.exp (θ * ach x))
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioo
      ((antitoneOn_mul_exp h0).mono Ioo_subset_Ioc_self)).aestronglyMeasurable
  refine h4.mono' hm ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_))
  have ha := ach_pos hx
  rw [Real.norm_of_nonneg (by positivity), sub_add_cancel,
    show θ' * ach x = (θ' - θ) * ach x + θ * ach x by ring, Real.exp_add, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [← div_eq_inv_mul, le_div_iff₀ h2]
  linarith [Real.add_one_le_exp ((θ' - θ) * ach x)]

/-- The cost density `u e^u - e^u + 1` is positive. -/
lemma cost_pos {u : ℝ} (hu : 0 < u) : 0 < u * Real.exp u - Real.exp u + 1 := by
  have h1 := Real.add_one_lt_exp (neg_ne_zero.2 hu.ne')
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos u]

/-- `∫ a e^{θ a} > I(θ)`, the strict convexity step `α > 0` of the written proof. -/
lemma lt_integral_mul_exp_ach {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    d1Integral θ < ∫ x in Ioo (0 : ℝ) 1, ach x * Real.exp (θ * ach x) := by
  have hi1 := integrableOn_exp_ach h0 h1
  have hi2 := (integrableOn_mul_exp_ach h0 h1).const_mul θ
  have h2 : 0 < ∫ x in Ioo (0 : ℝ) 1,
      (θ * (ach x * Real.exp (θ * ach x)) - (Real.exp (θ * ach x) - 1)) := by
    have hp : ∀ x ∈ Ioo (0 : ℝ) 1,
        0 < θ * (ach x * Real.exp (θ * ach x)) - (Real.exp (θ * ach x) - 1) := fun x hx => by
      have := cost_pos (mul_pos h0 (ach_pos hx))
      linarith
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => (hp x hx).le))
      (hi2.sub hi1)]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0 : ℝ) 1)
      fun x hx => ⟨(hp x hx).ne', hx⟩)
    simp
  rw [integral_sub hi2 hi1, integral_const_mul] at h2
  have h3 : ∫ x in Ioo (0 : ℝ) 1, (Real.exp (θ * ach x) - 1) = θ * d1Integral θ :=
    d1_arcosh_mgf_identity h0.le h1
  rw [h3, ← mul_sub] at h2
  exact sub_pos.1 (pos_of_mul_pos_right h2 h0.le)

/-- Choice of the pattern: `q` cells on each side of the central cell and a mean count `ℓ log n` for
each cell, such that the cost exponent is below `1` and the gain exponent above `2 / θ - η`. -/
lemma exists_pattern {γ η : ℝ} (hγ : 1 < γ) (hη : 0 < η) :
    ∃ (q : ℕ) (ℓ : ℝ), 0 < ℓ ∧
      ℓ * (1 + 2 * ∑ i ∈ Finset.range q,
        (Real.exp (d1Theta γ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) *
          (d1Theta γ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) -
          Real.exp (d1Theta γ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) + 1)) < 1 ∧
      2 / d1Theta γ - η < ℓ * (4 * ∑ i ∈ Finset.range q, ach (((i : ℝ) + 2) / ((q : ℝ) + 1)) *
          Real.exp (d1Theta γ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) -
        2 * Real.pi * γ * ((q : ℝ) + 1)) := by
  obtain ⟨⟨h0, h1⟩, hI⟩ := d1Theta_spec hγ
  set θ := d1Theta γ
  set D := ∫ x in Ioo (0 : ℝ) 1, ach x * Real.exp (θ * ach x) with hD
  have hDI : Real.pi * γ / 2 < D := hI ▸ lt_integral_mul_exp_ach h0 h1
  let S1 : ℕ → ℝ := fun q => (1 / ((q : ℝ) + 1)) * ∑ i ∈ Finset.range q,
    (Real.exp (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) - 1)
  let S2 : ℕ → ℝ := fun q => (1 / ((q : ℝ) + 1)) * ∑ i ∈ Finset.range q,
    (ach (((i : ℝ) + 2) / ((q : ℝ) + 1)) * Real.exp (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))))
  have hS1 : Tendsto S1 atTop (𝓝 (θ * (Real.pi * γ / 2))) := by
    have h3 : ∫ x in Ioo (0 : ℝ) 1, (Real.exp (θ * ach x) - 1) = θ * (Real.pi * γ / 2) := by
      rw [← hI]; exact d1_arcosh_mgf_identity h0.le h1
    rw [← h3]
    refine tendsto_riemann (f := fun x => Real.exp (θ * ach x) - 1)
      (fun x hx y hy hxy => ?_) (fun x hx => ?_) (integrableOn_exp_ach h0 h1)
    · exact sub_le_sub_right (Real.exp_le_exp.2
        (mul_le_mul_of_nonneg_left (ach_antitoneOn hx hy hxy) h0.le)) _
    · exact sub_nonneg.2 (Real.one_le_exp (mul_nonneg h0.le (ach_nonneg hx)))
  have hS2 : Tendsto S2 atTop (𝓝 D) :=
    tendsto_riemann (antitoneOn_mul_exp h0) (fun x hx => mul_nonneg (ach_nonneg hx)
      (Real.exp_pos _).le) (integrableOn_mul_exp_ach h0 h1)
  let A : ℕ → ℝ := fun q => 1 / ((q : ℝ) + 1) + 2 * (θ * S2 q - S1 q)
  let B : ℕ → ℝ := fun q => 4 * S2 q - 2 * Real.pi * γ
  have hA : Tendsto A atTop (𝓝 (0 + 2 * (θ * D - θ * (Real.pi * γ / 2)))) :=
    (tendsto_div_succ 1).add (((hS2.const_mul θ).sub hS1).const_mul 2)
  have hB : Tendsto B atTop (𝓝 (4 * D - 2 * Real.pi * γ)) := (hS2.const_mul 4).sub_const _
  set E := D - Real.pi * γ / 2 with hE
  have hE0 : 0 < E := sub_pos.2 hDI
  rw [show 0 + 2 * (θ * D - θ * (Real.pi * γ / 2)) = 2 * θ * E by rw [hE]; ring] at hA
  rw [show 4 * D - 2 * Real.pi * γ = 4 * E by rw [hE]; ring] at hB
  have hA0 : 0 < 2 * θ * E := by positivity
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 2 / θ - η < ρ * (2 / θ) := by
    have hc : Tendsto (fun ρ : ℝ => ρ * (2 / θ)) (𝓝[<] 1) (𝓝 (1 * (2 / θ))) :=
      ((continuous_id.mul continuous_const).tendsto 1).mono_left nhdsWithin_le_nhds
    have h3 := hc.eventually (lt_mem_nhds (by linarith : 2 / θ - η < 1 * (2 / θ)))
    obtain ⟨ρ, ⟨h4, h5⟩, h6⟩ := ((h3.and (nhdsWithin_le_nhds (lt_mem_nhds zero_lt_one))).and
      self_mem_nhdsWithin).exists
    exact ⟨ρ, h5, h6, h4⟩
  have hR : Tendsto (fun q => ρ / A q * B q) atTop (𝓝 (ρ * (2 / θ))) := by
    have := ((tendsto_const_nhds (x := ρ)).div hA hA0.ne').mul hB
    refine this.trans_eq (congrArg _ ?_)
    field_simp; ring
  obtain ⟨q, hq1, hq2⟩ := ((hA.eventually (lt_mem_nhds hA0)).and
    (hR.eventually (lt_mem_nhds hρ))).exists
  have hN : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  refine ⟨q, ρ / A q / ((q : ℝ) + 1), by positivity, ?_, ?_⟩
  · have h3 : (1 + 2 * ∑ i ∈ Finset.range q,
        (Real.exp (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) *
          (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) -
          Real.exp (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) + 1)) = ((q : ℝ) + 1) * A q := by
      have h4 : ∑ i ∈ Finset.range q,
          (Real.exp (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) *
            (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) -
            Real.exp (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) + 1) =
          ((q : ℝ) + 1) * (θ * S2 q - S1 q) := by
        simp only [S1, S2]
        rw [mul_sub, mul_left_comm _ θ, ← mul_assoc _ (1 / _), ← mul_assoc _ (1 / _),
          mul_one_div_cancel hN.ne', one_mul, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h4]; simp only [A]; field_simp
    rw [h3]
    refine lt_of_eq_of_lt ?_ hρ1
    field_simp
  · have h3 : 4 * ∑ i ∈ Finset.range q, ach (((i : ℝ) + 2) / ((q : ℝ) + 1)) *
          Real.exp (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) -
        2 * Real.pi * γ * ((q : ℝ) + 1) = ((q : ℝ) + 1) * B q := by
      have h4 : ∑ i ∈ Finset.range q, ach (((i : ℝ) + 2) / ((q : ℝ) + 1)) *
          Real.exp (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) = ((q : ℝ) + 1) * S2 q := by
        simp only [S2]; rw [← mul_assoc, mul_one_div_cancel hN.ne', one_mul]
      rw [h4]; simp only [B]; ring
    rw [h3]
    refine hq2.trans_eq ?_
    field_simp

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Lower
