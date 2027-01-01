/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import RandomNodeTrigonometricInterpolationHasSecond.PoissonProcess
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Riemann sums over the frequency set

Means over `Q_ρ` of a continuous function of `k / ρ` converge to its mean over `Ω` as `ρ → ∞`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

namespace KernelLimit

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- The cell of a point of `ℝ^d`. -/
def flr (w : Fin d → ℝ) : Fin d → ℤ := fun a => ⌊w a⌋

lemma mem_unitCell_iff {k : Fin d → ℤ} {w : Fin d → ℝ} : w ∈ unitCell k ↔ flr w = k := by
  simp only [unitCell, Set.mem_pi, mem_univ, true_implies, funext_iff, flr, Int.floor_eq_iff,
    mem_Ico]

/-- Step function with the value `c k` on the cell of `k`, for `k ∈ Q`. -/
def stp (Q : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (w : Fin d → ℝ) : ℂ :=
  ∑ k ∈ Q, (unitCell k).indicator (fun _ => c k) w

lemma stp_apply (Q : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (w : Fin d → ℝ) :
    stp Q c w = if flr w ∈ Q then c (flr w) else 0 := by
  simp only [stp, indicator_apply, mem_unitCell_iff]
  rw [Finset.sum_ite_eq]

lemma measurable_stp (Q : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) : Measurable (stp Q c) := by
  unfold stp
  exact Finset.measurable_fun_sum _ fun k _ => measurable_const.indicator (unitCell_measurable k)

lemma volume_unitCell (k : Fin d → ℤ) : volume (unitCell k) = 1 := by
  rw [unitCell, volume_pi_pi]; simp

lemma integral_stp (Q : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    ∫ w, stp Q c w = ∑ k ∈ Q, c k := by
  unfold stp
  rw [integral_finsetSum _ fun k _ => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_indicator (unitCell_measurable k), setIntegral_const, Measure.real,
      volume_unitCell]
    simp
  · refine (integrable_indicator_iff (unitCell_measurable k)).2 (integrableOn_const ?_)
    rw [volume_unitCell]; exact ENNReal.one_ne_top

lemma integral_stp_smul (Q : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫ w : Fin d → ℝ, stp Q c (ρ • w) = ((ρ ^ d)⁻¹ : ℝ) * ∑ k ∈ Q, c k := by
  rw [Measure.integral_comp_smul_of_nonneg volume (stp Q c) ρ (hR := hρ), integral_stp,
    Complex.real_smul]
  simp

lemma norm_flr_div_sub_le {ρ : ℝ} (hρ : 0 < ρ) (w : Fin d → ℝ) :
    ‖(fun a => (flr (ρ • w) a : ℝ) / ρ) - w‖ ≤ 1 / ρ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  have h1 := Int.floor_le (ρ * w a)
  have h2 := Int.lt_floor_add_one (ρ * w a)
  have h3 : (((flr (ρ • w) a : ℤ) : ℝ) / ρ) - w a = (⌊ρ * w a⌋ - ρ * w a) / ρ := by
    simp only [flr, Pi.smul_apply, smul_eq_mul]; field_simp
  rw [Pi.sub_apply, h3, Real.norm_eq_abs, abs_div, abs_of_pos hρ]
  gcongr
  rw [abs_le]; constructor <;> linarith

lemma tendsto_flr_div {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) (w : Fin d → ℝ) :
    Tendsto (fun j => fun a => (flr (ρ j • w) a : ℝ) / ρ j) atTop (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((hρ.eventually_gt_atTop 0).mono fun j hj => norm_flr_div_sub_le hj w) ?_
  exact hρ.inv_tendsto_atTop.congr fun j => (one_div _).symm

lemma mem_Qf_iff_div (hΩ : IsBody Ω) {ρ : ℝ} (hρ : 0 < ρ) {k : Fin d → ℤ} :
    k ∈ Qf Ω ρ ↔ (fun a => (k a : ℝ) / ρ) ∈ Ω := by
  rw [mem_Qf hΩ, freq, mem_ofPred_eq, mem_smul_set_iff_inv_smul_mem₀ hρ.ne']
  have : ρ⁻¹ • (fun i => (k i : ℝ)) = fun a => (k a : ℝ) / ρ := by
    ext a; simp [div_eq_inv_mul]
  rw [this]

lemma tendsto_sum_div (hΩ : IsBody Ω) {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun j => (((ρ j ^ d)⁻¹ : ℝ) : ℂ) * ∑ k ∈ Qf Ω (ρ j), F fun a => (k a : ℝ) / ρ j) atTop
      (𝓝 (∫ w in Ω, F w)) := by
  obtain ⟨r, hr⟩ := hΩ.compact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  obtain ⟨B, hB⟩ := hΩ.compact.exists_bound_of_continuousOn hF.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (body_zero_mem hΩ))
  have hmeasΩ := hΩ.compact.measurableSet
  rw [← integral_indicator hmeasΩ]
  let G : ℕ → (Fin d → ℝ) → ℂ := fun j w =>
    stp (Qf Ω (ρ j)) (fun k => F fun a => (k a : ℝ) / ρ j) (ρ j • w)
  have hG : ∀ j, 0 < ρ j → ∀ w, G j w = Ω.indicator F fun a => (flr (ρ j • w) a : ℝ) / ρ j :=
    fun j hj w => by simp only [G, stp_apply, indicator_apply, mem_Qf_iff_div hΩ hj]
  have hlim : Tendsto (fun j => ∫ w, G j w) atTop (𝓝 (∫ w, Ω.indicator F w)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      ((Metric.closedBall (0 : Fin d → ℝ) (r + 1)).indicator fun _ => B) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun j =>
        ((measurable_stp _ _).comp (measurable_const_smul (ρ j))).aestronglyMeasurable
    · filter_upwards [hρ.eventually_ge_atTop 1] with j hj
      refine ae_of_all _ fun w => ?_
      have hj0 : 0 < ρ j := by linarith
      rw [hG j hj0]
      by_cases h : (fun a => (flr (ρ j • w) a : ℝ) / ρ j) ∈ Ω
      · have h1 := norm_flr_div_sub_le hj0 w
        have h2 : ‖fun a => (flr (ρ j • w) a : ℝ) / ρ j‖ ≤ r := by simpa using hr h
        have h3 : 1 / ρ j ≤ 1 := (div_le_one hj0).2 hj
        have h4 : w ∈ Metric.closedBall (0 : Fin d → ℝ) (r + 1) := by
          rw [mem_closedBall_zero_iff]
          have := norm_sub_norm_le w (fun a => (flr (ρ j • w) a : ℝ) / ρ j)
          rw [norm_sub_rev] at this
          linarith
        rw [indicator_of_mem h, indicator_of_mem h4]
        exact hB _ h
      · rw [indicator_of_notMem h, norm_zero]
        exact indicator_nonneg (fun _ _ => hB0) _
    · refine (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
        (integrableOn_const ?_)
      exact (isCompact_closedBall _ _).measure_lt_top.ne
    · have hfr : volume (frontier Ω) = 0 := hΩ.convex.addHaar_frontier volume
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hfr] with w hw
      have ht := tendsto_flr_div hρ w
      refine Tendsto.congr' ((hρ.eventually_gt_atTop 0).mono fun j hj => (hG j hj w).symm) ?_
      have hc : ContinuousAt (Ω.indicator F) w := by
        by_cases h : w ∈ Ω
        · have hi : w ∈ interior Ω := by
            by_contra h'
            exact hw ⟨subset_closure h, h'⟩
          refine hF.continuousAt.congr ?_
          filter_upwards [isOpen_interior.mem_nhds hi] with z hz
          rw [indicator_of_mem (interior_subset hz)]
        · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
          filter_upwards [hΩ.compact.isClosed.isOpen_compl.mem_nhds h] with z hz
          rw [indicator_of_notMem hz]
      exact hc.tendsto.comp ht
  refine Tendsto.congr' ?_ hlim
  filter_upwards [hρ.eventually_ge_atTop 0] with j hj
  exact integral_stp_smul _ _ hj

/-- `p(ρ) / ρ^d → |Ω|`. -/
lemma tendsto_pc_div (hΩ : IsBody Ω) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun j => (pc Ω (ρ j) : ℝ) / ρ j ^ d) atTop (𝓝 (volume Ω).toReal) := by
  have h := tendsto_sum_div hΩ (continuous_const (y := (1 : ℂ))) hρ
  have h2 := (Complex.continuous_re.tendsto _).comp h
  refine (h2.congr fun j => ?_).trans_eq ?_
  · simp only [Function.comp_apply, Finset.sum_const, nsmul_eq_mul, mul_one,
      Complex.re_ofReal_mul, Complex.natCast_re]
    rw [div_eq_inv_mul]; rfl
  · rw [setIntegral_const]; simp [Measure.real]

/-- Means over `Q_ρ` converge to the mean over `Ω`. -/
lemma tendsto_mean_Qf (hΩ : IsBody Ω) {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun j => (pc Ω (ρ j) : ℂ)⁻¹ * ∑ k ∈ Qf Ω (ρ j), F fun a => (k a : ℝ) / ρ j) atTop
      (𝓝 (((volume Ω).toReal : ℂ)⁻¹ * ∫ w in Ω, F w)) := by
  have hv : 0 < (volume Ω).toReal := volume_body_toReal_pos hΩ.compact hΩ.int
  have h1 : Tendsto (fun j => (((pc Ω (ρ j) : ℝ) / ρ j ^ d : ℝ) : ℂ)) atTop
      (𝓝 ((volume Ω).toReal : ℂ)) := (Complex.continuous_ofReal.tendsto _).comp
        (tendsto_pc_div hΩ hρ)
  refine ((h1.inv₀ (by exact_mod_cast hv.ne')).mul (tendsto_sum_div hΩ hF hρ)).congr' ?_
  filter_upwards [hρ.eventually_gt_atTop 0] with j hj
  have h2 : (ρ j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have h3 : (pc Ω (ρ j) : ℂ) ≠ 0 := by exact_mod_cast (pc_pos hΩ _).ne'
  push_cast
  field_simp

end

end KernelLimit

end RandomNodeTrigonometricInterpolationHasSecond
