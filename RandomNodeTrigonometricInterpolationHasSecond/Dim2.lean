/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Sum
public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Const

/-!
# Dimension two: the logarithmic law (Sections 13 to 15)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace Dim2

/-- Section 15 for a fixed number of nodes: a deviation of the normalised noise from `c` by at least
`ε` is at most as probable as a deviation of the normalised sum of the reciprocals from `K` by at
least `ε / 2`. -/
lemma noise_le_sum {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) {R c K ε : ℝ} {N m : ℕ}
    (hN : N = m + 1) (hle : N ≤ pc Ω R) (hc : |(N : ℝ) / pc Ω R * K - c| < ε / 2) :
    volume.real {x : Fin N → Tor 2 | ε ≤ |noiseV Ω R x / Real.log N - c|} ≤
      volume.real {x : Fin (m + 1) → Tor 2 |
        ε / 2 ≤ |sumX Ω R (Real.log ((m : ℝ) + 1)) x - K|} := by
  subst hN
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_gram_det_ne_zero hΩ R hle] with x hx hε
  by_contra hlt
  have hlt : |sumX Ω R (Real.log ((m : ℝ) + 1)) x - K| < ε / 2 := not_le.1 hlt
  have hp : (0 : ℝ) < pc Ω R := Nat.cast_pos.2 (pc_pos hΩ _)
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h1 : noiseV Ω R x / Real.log ((m + 1 : ℕ) : ℝ) =
      ((m + 1 : ℕ) : ℝ) / pc Ω R * sumX Ω R (Real.log ((m : ℝ) + 1)) x := by
    rw [noiseV_eq hΩ R x hx, sumX]
    simp_rw [range_nodeMap]
    simp only [nodeMap]
    push_cast
    rw [mul_inv]
    field_simp
  have h0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / pc Ω R := by positivity
  have h2 : ((m + 1 : ℕ) : ℝ) / pc Ω R ≤ 1 := (div_le_one hp).2 (by exact_mod_cast hle)
  have h3 : ε ≤ |noiseV Ω R x / Real.log ((m + 1 : ℕ) : ℝ) - c| := hε
  rw [h1] at h3
  set a := ((m + 1 : ℕ) : ℝ) / pc Ω R
  set s := sumX Ω R (Real.log ((m : ℝ) + 1)) x
  have h4 : a * s - c = a * (s - K) + (a * K - c) := by ring
  have h5 : |a * (s - K)| ≤ |s - K| := by
    rw [abs_mul, abs_of_nonneg h0]; exact mul_le_of_le_one_left (abs_nonneg _) h2
  rw [h4] at h3
  linarith [abs_add_le (a * (s - K)) (a * K - c)]

lemma d2LimitC_eq {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) (γ : ℝ) :
    d2LimitC Ω γ = Real.pi * (volume Ω).toReal / γ ^ 2 * (limI Ω γ).toReal := by
  simp only [d2LimitC, pwGradMatrix_eq hΩ, limI]

lemma d2LimitC_eq_KK {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) (γ : ℝ) :
    d2LimitC Ω γ = 1 / γ * KK Ω γ := by
  rw [d2LimitC_eq hΩ, KK, sq]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Part (b) of the main theorem, convergence in probability. -/
lemma noise_tendsto {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {R : ℕ → ℝ}
    {n : ℕ → ℕ} (h : Regime Ω γ R n) :
    ProbTendsto n (fun m x => noiseV Ω (R m) x / Real.log (n m)) (d2LimitC Ω γ) := by
  have hγ0 : 0 < γ := by linarith
  have hrat : Tendsto (fun j => (pc Ω (R j) : ℝ) / n j) atTop (𝓝 γ) := by
    simpa only [pc_eq_ncard hΩ] using h.ratio
  have hr : Reg Ω γ R n := Reg.of_node hΩ hγ0 ⟨h.R_top, hrat⟩
  have hinv : Tendsto (fun j => (n j : ℝ) / pc Ω (R j)) atTop (𝓝 (1 / γ)) := by
    have := hrat.inv₀ hγ0.ne'
    simpa only [inv_div, one_div] using this
  have hpos : ∀ᶠ j in atTop, n j = (n j - 1) + 1 := by
    filter_upwards [hrat.eventually_ne hγ0.ne'] with j hj
    have : n j ≠ 0 := fun h0 => hj (by rw [h0, Nat.cast_zero, div_zero])
    omega
  have hr' : Reg Ω γ R (fun j => n j - 1) := hr.pred hpos
  have hlt : ∀ᶠ j in atTop, n j ≤ pc Ω (R j) := by
    filter_upwards [hinv.eventually_lt_const ((div_lt_one hγ0).2 hγ)] with j hj
    rw [div_lt_one (Nat.cast_pos.2 (pc_pos hΩ _))] at hj
    exact_mod_cast hj.le
  intro ε hε
  have hc : ∀ᶠ j in atTop, |(n j : ℝ) / pc Ω (R j) * KK Ω γ - d2LimitC Ω γ| < ε / 2 := by
    have h1 := (hinv.mul_const (KK Ω γ)).sub_const (d2LimitC Ω γ)
    rw [← d2LimitC_eq_KK hΩ, sub_self] at h1
    have h2 := h1.abs
    rw [abs_zero] at h2
    exact h2.eventually_lt_const (half_pos hε)
  have hreal : Tendsto (fun j => volume.real {x : Fin (n j) → Tor 2 |
      ε ≤ |noiseV Ω (R j) x / Real.log (n j) - d2LimitC Ω γ|}) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun j =>
      ha.trans_le measureReal_nonneg, fun θ hθ => ?_⟩
    filter_upwards [hc, hlt, hpos, sumX_tendsto hΩ hγ hr' (half_pos hε) (half_pos hθ)]
      with j h1 h2 h3 h4
    exact ((noise_le_sum hΩ h3 h2 h1).trans h4).trans_lt (half_lt_self hθ)
  have h5 := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at h5
  refine h5.congr fun j => ?_
  exact ofReal_measureReal (measure_ne_top _ _)

lemma lower_eq {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) (γ : ℝ) :
    (volume Ω).toReal / (4 * Real.pi * γ ^ 2 * √(secondMomentMatrix Ω).det) =
      Real.pi * (volume Ω).toReal / γ ^ 2 * infI Ω := by
  have h1 : 0 < √(secondMomentMatrix Ω).det := Real.sqrt_pos.2 (det_moment_pos hΩ)
  have h2 := Real.pi_pos
  rw [infI_eq hΩ]
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp
  · field_simp

lemma infI_pos {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) : 0 < infI Ω :=
  inv_pos.2 (Real.sqrt_pos.2 (gInf_det_pos hΩ))

end Dim2

open Dim2

open scoped Matrix in
theorem dim2_main {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) :
    (∀ γ > 1,
      (∫⁻ ω, invSqrtDet (pwGradMatrix Ω (pppPoints ω))
        ∂(pppMeasure 2 (pppIntensity Ω γ))) ≠ ⊤ ∧
      0 < d2LimitC Ω γ ∧
      (volume Ω).toReal / (4 * Real.pi * γ ^ 2 * Real.sqrt (secondMomentMatrix Ω).det) ≤
        d2LimitC Ω γ ∧
      ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => noiseV Ω (R m) x / Real.log (n m)) (d2LimitC Ω γ)) ∧
    Tendsto
      (fun γ => d2LimitC Ω γ /
        ((volume Ω).toReal / (4 * Real.pi * γ ^ 2 * Real.sqrt (secondMomentMatrix Ω).det)))
      atTop (𝓝 1) ∧
    StrictAntiOn (d2LimitC Ω) (Set.Ioi 1) := by
  have hV := vol_pos hΩ
  have hπ := Real.pi_pos
  have hI := infI_pos hΩ
  have hfac : ∀ γ : ℝ, 1 < γ → 0 < Real.pi * (volume Ω).toReal / γ ^ 2 := fun γ hγ => by
    have : 0 < γ := by linarith
    positivity
  refine ⟨fun γ hγ => ⟨?_, ?_, ?_, fun R n h => noise_tendsto hΩ hγ h⟩, ?_, ?_⟩
  · simp only [pwGradMatrix_eq hΩ]
    exact limI_ne_top hΩ hγ
  · rw [d2LimitC_eq hΩ]
    exact mul_pos (hfac γ hγ) (hI.trans_le (infI_le hΩ hγ))
  · rw [d2LimitC_eq hΩ, lower_eq hΩ]
    exact mul_le_mul_of_nonneg_left (infI_le hΩ hγ) (hfac γ hγ).le
  · have h1 := (tendsto_limI hΩ).div_const (infI Ω)
    rw [div_self hI.ne'] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with γ hγ
    rw [d2LimitC_eq hΩ, lower_eq hΩ, mul_div_mul_left _ _ (hfac γ hγ).ne']
  · intro γ hγ γ' hγ' hlt
    have hγ : 1 < γ := hγ
    have hγ' : 1 < γ' := hγ'
    rw [d2LimitC_eq hΩ, d2LimitC_eq hΩ]
    have h1 : (limI Ω γ').toReal ≤ (limI Ω γ).toReal :=
      ENNReal.toReal_mono (limI_ne_top hΩ hγ) (limI_anti hΩ (by linarith) hlt.le)
    have h2 : Real.pi * (volume Ω).toReal / γ' ^ 2 < Real.pi * (volume Ω).toReal / γ ^ 2 :=
      div_lt_div_of_pos_left (by positivity) (by positivity)
        (pow_lt_pow_left₀ hlt (by linarith) two_ne_zero)
    exact mul_lt_mul h2 h1 (hI.trans_le (infI_le hΩ hγ')) (hfac γ hγ).le

end

end RandomNodeTrigonometricInterpolationHasSecond
