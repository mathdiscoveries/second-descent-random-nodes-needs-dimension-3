/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.TorusSpace
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# Elementary consequences of a proportional regime

In a regime `R_m → ∞`, `p(R_m) / n_m → γ > 1`, the number of nodes tends to infinity, is eventually
at most `p(R_m)`, and is comparable to it. Also: rules for convergence in probability.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

instance isProb_nodes (d n : ℕ) :
    IsProbabilityMeasure (volume : Measure (Fin n → Fin d → UnitAddCircle)) :=
  ⟨volume_nodes_univ_eq_one n d⟩

lemma tendsto_pc_atTop (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    Tendsto (fun ρ => (pc Ω ρ : ℝ)) atTop atTop := by
  obtain ⟨C, hC, h⟩ := pc_asymptotic hΩ
  have hv : 0 < (volume Ω).toReal := volume_body_toReal_pos hΩ.compact hΩ.int
  have h1 : Tendsto (fun ρ : ℝ => (volume Ω).toReal * ρ - C) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hv)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop (1 : ℝ), h1.eventually_ge_atTop 0] with ρ hρ h0
  have h2 := (abs_le.1 (h ρ hρ)).1
  have h3 : ρ ^ d = ρ * ρ ^ (d - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hd]
  have h4 : (1 : ℝ) ≤ ρ ^ (d - 1) := one_le_pow₀ hρ
  rw [h3] at h2
  nlinarith

namespace Regime

variable {γ : ℝ} {R : ℕ → ℝ} {n : ℕ → ℕ}

lemma ratio_pc (hΩ : IsBody Ω) (h : Regime Ω γ R n) :
    Tendsto (fun m => (pc Ω (R m) : ℝ) / n m) atTop (𝓝 γ) := by
  simp_rw [pc_eq_ncard hΩ]; exact h.ratio

lemma eventually_one_le (hγ : 1 < γ) (h : Regime Ω γ R n) : ∀ᶠ m in atTop, 1 ≤ n m := by
  filter_upwards [h.ratio.eventually (lt_mem_nhds (zero_lt_one.trans hγ))] with m hm
  by_contra h0
  have : n m = 0 := by omega
  simp [this] at hm

lemma eventually_le_pc (hΩ : IsBody Ω) (hγ : 1 < γ) (h : Regime Ω γ R n) :
    ∀ᶠ m in atTop, n m ≤ pc Ω (R m) := by
  filter_upwards [(h.ratio_pc hΩ).eventually (lt_mem_nhds hγ), h.eventually_one_le hγ]
    with m hm h1
  have h2 : (0 : ℝ) < n m := by exact_mod_cast h1
  rw [lt_div_iff₀ h2, one_mul] at hm
  exact_mod_cast hm.le

lemma eventually_pc_le (hΩ : IsBody Ω) (hγ : 1 < γ) (h : Regime Ω γ R n) :
    ∀ᶠ m in atTop, (pc Ω (R m) : ℝ) ≤ 2 * γ * n m := by
  filter_upwards [(h.ratio_pc hΩ).eventually (gt_mem_nhds (by linarith : γ < 2 * γ)),
    h.eventually_one_le hγ] with m hm h1
  have h2 : (0 : ℝ) < n m := by exact_mod_cast h1
  exact ((div_lt_iff₀ h2).1 hm).le

lemma tendsto_n (hd : 1 ≤ d) (hΩ : IsBody Ω) (hγ : 1 < γ) (h : Regime Ω γ R n) :
    Tendsto (fun m => (n m : ℝ)) atTop atTop := by
  have h1 := (tendsto_pc_atTop hd hΩ).comp h.R_top
  have h2 : Tendsto (fun m => (2 * γ)⁻¹ * (pc Ω (R m) : ℝ)) atTop atTop :=
    h1.const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [h.eventually_pc_le hΩ hγ] with m hm
  rw [inv_mul_le_iff₀ (by positivity)]
  exact hm

lemma tendsto_log_n (hd : 1 ≤ d) (hΩ : IsBody Ω) (hγ : 1 < γ) (h : Regime Ω γ R n) :
    Tendsto (fun m => Real.log (n m)) atTop atTop :=
  Real.tendsto_log_atTop.comp (h.tendsto_n hd hΩ hγ)

/-- The Gram matrix is eventually almost surely nonsingular. -/
lemma tendsto_det_zero (hΩ : IsBody Ω) (hγ : 1 < γ) (h : Regime Ω γ R n) :
    Tendsto (fun m => volume {x : Fin (n m) → Fin d → UnitAddCircle |
      (gram Ω (R m) x).det = 0}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually_le_pc hΩ hγ] with m hm
  have := ae_gram_det_ne_zero hΩ (R m) hm
  rw [ae_iff] at this
  simpa using this.symm

end Regime

/-! ## Rules for convergence in probability -/

section

variable {n : ℕ → ℕ}

/-- Union bound for vanishing probabilities. -/
lemma tendsto_volume_union {A B : ∀ m, Set (Fin (n m) → Fin d → UnitAddCircle)}
    (hA : Tendsto (fun m => volume (A m)) atTop (𝓝 0))
    (hB : Tendsto (fun m => volume (B m)) atTop (𝓝 0)) :
    Tendsto (fun m => volume (A m ∪ B m)) atTop (𝓝 0) := by
  have h := hA.add hB
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
    fun m => measure_union_le _ _

lemma tendsto_volume_mono {A B : ∀ m, Set (Fin (n m) → Fin d → UnitAddCircle)}
    (hB : Tendsto (fun m => volume (B m)) atTop (𝓝 0)) (h : ∀ᶠ m in atTop, A m ⊆ B m) :
    Tendsto (fun m => volume (A m)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (Eventually.of_forall fun _ => zero_le) (h.mono fun _ hm => measure_mono hm)

/-- A set whose complement has vanishing probability has probability tending to one. -/
lemma tendsto_volume_one {A : ∀ m, Set (Fin (n m) → Fin d → UnitAddCircle)}
    (hA : Tendsto (fun m => volume (A m)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun m => volume (A m)) atTop (𝓝 1) := by
  have h : Tendsto (fun m => 1 - volume (A m)ᶜ) atTop (𝓝 1) := by
    have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞))) hA (Or.inl (by simp))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds (fun m => ?_)
    fun m => prob_le_one
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = volume (A m ∪ (A m)ᶜ) := by rw [union_compl_self]; exact measure_univ.symm
    _ ≤ _ := measure_union_le _ _

lemma ProbTendsto.probBounded {Z : ∀ m, (Fin (n m) → Fin d → UnitAddCircle) → ℝ} {L : ℝ}
    (h : ProbTendsto n Z L) : ProbBounded n Z := by
  intro ε hε
  refine ⟨|L| + 1, ?_⟩
  filter_upwards [(h 1 one_pos).eventually (gt_mem_nhds hε)] with m hm
  refine (measure_mono fun x hx => ?_).trans hm.le
  have h1 : |L| + 1 < |Z m x| := hx
  have h2 := abs_sub_abs_le_abs_sub (Z m x) L
  change 1 ≤ |Z m x - L|
  linarith

/-- Divergence to infinity in probability excludes boundedness in probability. -/
lemma ProbTendstoAtTop.not_probBounded {Z : ∀ m, (Fin (n m) → Fin d → UnitAddCircle) → ℝ}
    (h : ProbTendstoAtTop n Z) : ¬ ProbBounded n Z := by
  intro hb
  obtain ⟨M, hM⟩ := hb (1 / 4) (by norm_num)
  have h1 := (h M).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1 / 4))
  obtain ⟨m, h2, h3⟩ := (hM.and h1).exists
  have h4 : (1 : ℝ≥0∞) ≤ 1 / 4 + 1 / 4 := by
    calc (1 : ℝ≥0∞) = volume (univ : Set (Fin (n m) → Fin d → UnitAddCircle)) :=
          measure_univ.symm
      _ ≤ volume ({x | M < |Z m x|} ∪ {x | Z m x ≤ M}) := by
          refine measure_mono fun x _ => ?_
          rcases le_or_gt (Z m x) M with h5 | h5
          · exact Or.inr h5
          · exact Or.inl (h5.trans_le (le_abs_self _))
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add h2 h3.le)
  have h5 : (1 / 4 + 1 / 4 : ℝ≥0∞) < 1 := by
    rw [← ENNReal.toReal_lt_toReal (by simp) (by simp)]
    rw [ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  exact absurd h4 (not_le.2 h5)

end

end

end RandomNodeTrigonometricInterpolationHasSecond
