/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Pois
public import RandomNodeTrigonometricInterpolationHasSecond.LimitMean
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Near nodes, differences of projections and square means (preparations for Lemma 22)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ}

/-! ## Number of nodes near the further point -/

/-- Number of nodes at distance at most `r` from the further point. -/
def cnt {m : ℕ} (r : ℝ) (z : Smp d m) : ℝ := ∑ i, if ‖z.1 i - z.2‖ ≤ r then (1 : ℝ) else 0

lemma cnt_nonneg {m : ℕ} (r : ℝ) (z : Smp d m) : 0 ≤ cnt r z :=
  Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num

lemma measurable_near (d m : ℕ) (r : ℝ) (i : Fin m) :
    Measurable fun z : Smp d m => if ‖z.1 i - z.2‖ ≤ r then (1 : ℝ) else 0 :=
  Measurable.ite (measurableSet_le (by fun_prop : Continuous fun z : Smp d m =>
    ‖z.1 i - z.2‖).measurable measurable_const) measurable_const measurable_const

lemma measurable_cnt (d m : ℕ) (r : ℝ) : Measurable (cnt r : Smp d m → ℝ) :=
  Finset.measurable_sum _ fun i _ => measurable_near d m r i

lemma cnt_le {m : ℕ} (r : ℝ) (z : Smp d m) : cnt r z ≤ m := by
  calc cnt r z ≤ ∑ _i : Fin m, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
    _ = m := by simp

lemma volume_ball_tor (r : ℝ) (hr : 0 ≤ r) :
    volume.real (Metric.closedBall (0 : Tor d) r) ≤ (2 * r) ^ d := by
  rw [closedBall_pi _ hr, Measure.real, volume_pi_pi]
  simp only [AddCircle.volume_closedBall, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ d
  rw [ENNReal.toReal_ofReal (by positivity)]
  exact min_le_right _ _

/-- Exponential moment of the number of near nodes. -/
lemma exp_cnt (d m : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z : Smp d m, Real.exp (2 * cnt r z) ≤ Real.exp (8 * (m * (2 * r) ^ d)) := by
  let g : Tor d → ℝ := fun t => 1 + (Real.exp 2 - 1) *
    (Metric.closedBall (0 : Tor d) r).indicator (fun _ => 1) t
  have hgm : Measurable g := measurable_const.add (measurable_const.mul
    (measurable_const.indicator measurableSet_closedBall))
  have h1 : ∀ z : Smp d m, Real.exp (2 * cnt r z) = ∏ i, g (z.1 i - z.2) := fun z => by
    rw [cnt, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [g, indicator, mem_closedBall_zero_iff]
    split_ifs <;> simp
  have hp := mp_center d m
  have h2 : ∫ z : Smp d m, Real.exp (2 * cnt r z) = ∫ x : Fin m → Tor d, ∏ i, g (x i) := by
    simp_rw [h1]
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable]
    exact (Finset.measurable_prod _ fun i _ =>
      hgm.comp (measurable_pi_apply i)).aestronglyMeasurable
  have h3 : ∫ t, g t = 1 + (Real.exp 2 - 1) * volume.real (Metric.closedBall (0 : Tor d) r) := by
    have hi : Integrable fun t : Tor d =>
        (Metric.closedBall (0 : Tor d) r).indicator (fun _ => (1 : ℝ)) t :=
      (integrable_const 1).indicator measurableSet_closedBall
    simp only [g]
    rw [integral_add (integrable_const _) (hi.const_mul _), integral_const_mul,
      integral_indicator_const _ measurableSet_closedBall]
    simp
  have he : Real.exp 2 - 1 ≤ 8 := by
    have := Real.exp_one_lt_d9
    have h : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [h]; nlinarith [Real.exp_pos 1]
  have he0 : 0 ≤ Real.exp 2 - 1 := by linarith [Real.one_le_exp (show (0 : ℝ) ≤ 2 by norm_num)]
  have h4 : ∫ t, g t ≤ Real.exp (8 * (2 * r) ^ d) := by
    rw [h3]
    have := volume_ball_tor (d := d) r hr
    have h5 := mul_le_mul he this measureReal_nonneg (by norm_num)
    linarith [Real.add_one_le_exp (8 * (2 * r) ^ d)]
  have h0 : 0 ≤ ∫ t, g t := by rw [h3]; positivity
  rw [h2, integral_fintype_prod_volume_eq_pow, Fintype.card_fin]
  refine (pow_le_pow_left₀ h0 h4 m).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

/-! ## Differences of projections -/

section proj

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma resid_sub_eq {A B : Set H} (h : A ⊆ B) (v : H) :
    resid A v - resid B v = ‖(van A).starProjection v - (van B).starProjection v‖ ^ 2 := by
  have h1 : (van B).starProjection v = (van B).starProjection ((van A).starProjection v) := by
    have := Submodule.starProjection_comp_starProjection_of_le (van_anti h)
    exact (DFunLike.congr_fun this v).symm
  have h2 := (van B).norm_sq_eq_add_norm_sq_starProjection ((van A).starProjection v)
  rw [resid, resid, h2, ← h1, Submodule.starProjection_orthogonal_val, ← h1]
  ring

lemma resid_sub_triangle {A B : Set H} (h : A ⊆ B) (v w : H) :
    resid A v - resid B v ≤ 2 * (resid A w - resid B w) + 2 * ‖w - v‖ ^ 2 := by
  have h3 : resid A (w - v) - resid B (w - v) ≤ ‖w - v‖ ^ 2 := by
    linarith [resid_le A (w - v), resid_nonneg B (w - v)]
  rw [resid_sub_eq h] at h3 ⊢
  rw [resid_sub_eq h]
  set a := (van A).starProjection v - (van B).starProjection v
  set b := (van A).starProjection w - (van B).starProjection w
  have h4 : (van A).starProjection (w - v) - (van B).starProjection (w - v) = b - a := by
    rw [map_sub, map_sub]; simp only [a, b]; abel
  rw [h4] at h3
  have h5 : ‖a‖ ≤ ‖b‖ + ‖b - a‖ := by
    calc ‖a‖ = ‖b - (b - a)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (b - a), sq_nonneg (‖b‖ - ‖b - a‖)]

end proj

/-! ## The mean over a small square -/

lemma integral_quad (A B C h : ℝ) :
    ∫ x in (-h)..h, (A + B * x + C * x ^ 2) = 2 * h * A + C * (2 * h ^ 3 / 3) := by
  have hd : ∀ x ∈ uIcc (-h) h, HasDerivAt
      (fun x : ℝ => A * x + B * (x ^ 2 / 2) + C * (x ^ 3 / 3)) (A + B * x + C * x ^ 2) x := by
    intro x _
    have h1 := ((hasDerivAt_id x).const_mul A).add
      ((((hasDerivAt_pow 2 x).div_const 2).const_mul B))
    have h2 := h1.add (((hasDerivAt_pow 3 x).div_const 3).const_mul C)
    exact h2.congr_deriv (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun x : ℝ => A + B * x + C * x ^ 2).intervalIntegrable _ _)]
  ring

lemma integral_square (a b c : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∫ u in Metric.closedBall (0 : Fin 2 → ℝ) h,
      (a * u 0 ^ 2 + 2 * b * u 0 * u 1 + c * u 1 ^ 2) = 4 * h ^ 4 / 3 * (a + c) := by
  have hp := volume_preserving_piFinTwo fun _ : Fin 2 => ℝ
  have hs : Metric.closedBall (0 : Fin 2 → ℝ) h =
      MeasurableEquiv.piFinTwo (fun _ => ℝ) ⁻¹' (Icc (-h) h ×ˢ Icc (-h) h) := by
    ext u
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hh]
    simp only [Fin.forall_fin_two, Real.norm_eq_abs, abs_le, MeasurableEquiv.piFinTwo_apply,
      mem_preimage, mem_prod, mem_Icc]
  have h1 : ∀ x : ℝ, ∫ y in Icc (-h) h, (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
      c * (2 * h ^ 3 / 3) + 0 * x + 2 * h * a * x ^ 2 := fun x => by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      integral_quad]
    ring
  have h2 : ∫ u in Metric.closedBall (0 : Fin 2 → ℝ) h,
      (a * u 0 ^ 2 + 2 * b * u 0 * u 1 + c * u 1 ^ 2) =
      ∫ p in Icc (-h) h ×ˢ Icc (-h) h,
        (a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2) ∂(volume : Measure (ℝ × ℝ)) := by
    rw [hs, ← hp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _)]
    rfl
  rw [h2, Measure.volume_eq_prod, setIntegral_prod]
  · simp_rw [h1]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      integral_quad]
    ring
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ => a * p.1 ^ 2 + 2 * b * p.1 * p.2 + c * p.2 ^ 2)
      |>.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

lemma integral_liftR {ρ h : ℝ} (hρ : 0 < ρ) (hh : 0 ≤ h) (hhρ : h < ρ / 2) (a b c : ℝ) :
    ∫ v : Tor 2, (if ρ * ‖v‖ ≤ h then a * liftR ρ v 0 ^ 2 + 2 * b * liftR ρ v 0 * liftR ρ v 1 +
      c * liftR ρ v 1 ^ 2 else 0) = (ρ ^ 2)⁻¹ * (4 * h ^ 4 / 3 * (a + c)) := by
  let f : (Fin 2 → ℝ) → ℝ := (Metric.closedBall (0 : Fin 2 → ℝ) h).indicator fun u =>
    a * u 0 ^ 2 + 2 * b * u 0 * u 1 + c * u 1 ^ 2
  have hf : Measurable f := (by fun_prop : Continuous fun u : Fin 2 → ℝ =>
    a * u 0 ^ 2 + 2 * b * u 0 * u 1 + c * u 1 ^ 2).measurable.indicator measurableSet_closedBall
  have h1 : ∀ v : Tor 2, (if ρ * ‖v‖ ≤ h then a * liftR ρ v 0 ^ 2 +
      2 * b * liftR ρ v 0 * liftR ρ v 1 + c * liftR ρ v 1 ^ 2 else 0) = f (liftR ρ v) := fun v => by
    simp only [f, indicator, mem_closedBall_zero_iff, norm_liftR hρ.le]
  simp_rw [h1]
  rw [← integral_map (measurable_liftR ρ).aemeasurable hf.aestronglyMeasurable, map_liftR hρ,
    integral_smul_measure, integral_indicator measurableSet_closedBall,
    Measure.restrict_restrict measurableSet_closedBall, inter_eq_left.2, integral_square a b c hh,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  exact fun u hu => mem_fbox_of_norm ((mem_closedBall_zero_iff.1 hu).trans_lt hhρ)

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
