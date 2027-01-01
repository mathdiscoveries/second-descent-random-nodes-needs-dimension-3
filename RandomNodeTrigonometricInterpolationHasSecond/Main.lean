/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.KernelLimit
public import RandomNodeTrigonometricInterpolationHasSecond.LinearAlgebra
public import RandomNodeTrigonometricInterpolationHasSecond.PaleyWiener
public import RandomNodeTrigonometricInterpolationHasSecond.PoissonProcess
public import RandomNodeTrigonometricInterpolationHasSecond.Risk

/-!
# The noise part of the risk: the law in every dimension

`part_b_dim2_log_law` and `part_c_dim3_finite_limit` add the structure of the limiting quadratic
form and of the limiting supremum to the limit theorems of `Dim2` and `Dim3`. `noise_part_law`
combines the three cases for a compact convex origin-symmetric body with nonempty interior and
every regime of ratio `γ > 1`, always in probability: `V` has a finite positive limit in dimension
at least three, `V / log n` has a positive limit in dimension two, and `log V / log n` has the limit
`2 / θ - 1` in dimension one. `limit_objects_every_dimension` records that the second moment matrix
is positive definite and that the limiting supremum lies in `[0, 1]` in every dimension.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

/-- **C3 (Part (b): full `d = 2` logarithmic law and Poisson limit constant `c(Ω, γ)`).**
For every compact convex origin-symmetric body `Ω ⊆ ℝ^2` with nonempty interior:
- the second moment matrix `M` is positive definite with `0 < det M`;
- for every point configuration `Λ ⊆ ℝ^2`, `pwGradMatrix Ω Λ` is symmetric positive semidefinite
  and represents the quadratic form `pwGradSup Ω Λ`;
- for every `γ > 1`, `E[(det q_γ)^(-1/2)] < ∞`, `0 < c(Ω, γ)`,
  `c(Ω, γ) ≥ |Ω| / (4 π γ² √(det M))`, and `V / log n → c(Ω, γ)` in probability along every
  `Regime Ω γ R n`;
- the ratio `c(Ω, γ) / (|Ω| / (4 π γ² √(det M)))` tends to `1` as `γ → ∞`, and `c(Ω, ·)` is
  strictly decreasing on `(1, ∞)`. -/
theorem part_b_dim2_log_law (Ω : Set (Fin 2 → ℝ)) (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (secondMomentMatrix Ω).PosDef ∧
    0 < (secondMomentMatrix Ω).det ∧
    (∀ Λ : Set (Fin 2 → ℝ), (pwGradMatrix Ω Λ).PosSemidef ∧
      ∀ u : Fin 2 → ℝ, (∑ i : Fin 2, ∑ j : Fin 2, u i * pwGradMatrix Ω Λ i j * u j) =
        pwGradSup Ω Λ u) ∧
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
  have hΩ : IsBody Ω := ⟨hc, hv, hi, hs⟩
  exact ⟨secondMomentMatrix_posDef hc hv hi hs, secondMomentMatrix_det_pos hc hv hi hs,
    fun Λ => pwGradMatrix_posSemidef_and_represents hΩ Λ, (dim2_main hΩ).1,
    (dim2_main hΩ).2.1, (dim2_main hΩ).2.2⟩

/-- **C4 (Part (c): full `d ≥ 3` finite Poisson limit `v(Ω, γ)` and properties).**
For every dimension `d ≥ 3` and every compact convex origin-symmetric body `Ω ⊆ ℝ^d` with
nonempty interior:
- for every `Λ ⊆ ℝ^d`, `pwValSup Ω Λ ∈ [0, 1]`;
- for every `γ > 1`, `E[1 / w_γ] < ∞`, `0 < v(Ω, γ)`, `1 / (γ - 1) ≤ v(Ω, γ)`, and
  `V → v(Ω, γ)` in probability along every `Regime Ω γ R n`;
- `v(Ω, ·)` is strictly decreasing on `(1, ∞)`, tends to `+∞` as `γ → 1+`, and satisfies
  `γ v(Ω, γ) → 1` as `γ → ∞`. -/
theorem part_c_dim3_finite_limit {d : ℕ} (hd : 3 ≤ d) (Ω : Set (Fin d → ℝ)) (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (∀ Λ : Set (Fin d → ℝ), pwValSup Ω Λ ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ γ > 1,
      (∫⁻ ω, invENN (pwValSup Ω (pppPoints ω)) ∂(pppMeasure d (pppIntensity Ω γ))) ≠ ⊤ ∧
      0 < d3LimitV Ω γ ∧
      1 / (γ - 1) ≤ d3LimitV Ω γ ∧
      ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => noiseV Ω (R m) x) (d3LimitV Ω γ)) ∧
    StrictAntiOn (d3LimitV Ω) (Set.Ioi 1) ∧
    Tendsto (d3LimitV Ω) (𝓝[>] 1) atTop ∧
    Tendsto (fun γ => γ * d3LimitV Ω γ) atTop (𝓝 1) := by
  have hΩ : IsBody Ω := ⟨hc, hv, hi, hs⟩
  exact ⟨fun Λ => pwValSup_mem_Icc hΩ Λ, (dim3_main hd hΩ).1, (dim3_main hd hΩ).2.1,
    (dim3_main hd hΩ).2.2.1, (dim3_main hd hΩ).2.2.2⟩

/-- **C1 (Headline noise-part dimension trichotomy).**
For every dimension `d ≥ 1` and compact convex origin-symmetric body `Ω ⊆ ℝ^d` with nonempty
interior, under any proportional scaling regime `R_m → ∞` and `|Q_{R_m}| / n_m → γ > 1`:
- for `d ≥ 3`, `V` converges in probability to a positive strictly decreasing function `v(γ)`
  with `v(γ) → 0` as `γ → ∞`;
- for `d = 2`, `V / log n` converges in probability to a positive function `c(γ)`;
- for `d = 1`, the equation `∫_0^∞ exp(θ u) / cosh(u) du = π γ / 2` has exactly one solution
  `θ ∈ (0, 1)`, and for this `θ` the exponent `2 / θ - 1` is above `1` and `log V / log n` converges
  to it in probability. The equation does not contain `Ω`, so the exponent depends only on `γ`. -/
theorem noise_part_law {d : ℕ} (hd : 1 ≤ d) (Ω : Set (Fin d → ℝ)) (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (3 ≤ d → ∃ v : ℝ → ℝ, StrictAntiOn v (Set.Ioi 1) ∧ (∀ γ > 1, 0 < v γ) ∧
      Tendsto v atTop (𝓝 0) ∧
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => noiseV Ω (R m) x) (v γ)) ∧
    (d = 2 → ∃ c : ℝ → ℝ, (∀ γ > 1, 0 < c γ) ∧
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => noiseV Ω (R m) x / Real.log (n m)) (c γ)) ∧
    (d = 1 → ∀ γ > 1,
      (∃! θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (θ * u) / Real.cosh u) = Real.pi * γ / 2) ∧
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (θ * u) / Real.cosh u) = Real.pi * γ / 2 →
        1 < 2 / θ - 1 ∧
        ∀ R n, Regime Ω γ R n →
          ProbTendsto n (fun m x => Real.log (noiseV Ω (R m) x) / Real.log (n m))
            (2 / θ - 1)) := by
  have hΩ : IsBody Ω := ⟨hc, hv, hi, hs⟩
  refine ⟨fun hd3 => ?_, fun hd2 => ?_, fun hd1 => ?_⟩
  · obtain ⟨h1, h2, _, h4⟩ := dim3_main hd3 hΩ
    refine ⟨d3LimitV Ω, h2, fun γ hγ => (h1 γ hγ).2.1, ?_, fun γ hγ => (h1 γ hγ).2.2.2⟩
    have h5 := h4.mul tendsto_inv_atTop_zero
    rw [mul_zero] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    field_simp
  · subst hd2
    exact ⟨d2LimitC Ω, fun γ hγ => ((dim2_main hΩ).1 γ hγ).2.1,
      fun γ hγ => ((dim2_main hΩ).1 γ hγ).2.2.2⟩
  · subst hd1
    intro γ hγ
    refine ⟨existsUnique_d1Theta hγ, fun θ hθ hI => ?_⟩
    obtain rfl : d1Theta γ = θ := d1Theta_eq_of_eq hγ hθ hI
    exact ⟨d1Tau_gt_one hγ, fun R n h => (dim1_main hΩ hγ h).1⟩

/-- **C8 (Facts on the second moment matrix and the evaluation residual in every dimension).**
For every `d` and every compact convex origin-symmetric body `Ω ⊆ ℝ^d` with nonempty interior, the
`d × d` second moment matrix `M` is positive definite, and `pwValSup Ω Λ ∈ [0, 1]` for every point
configuration `Λ ⊆ ℝ^d`. -/
theorem limit_objects_every_dimension {d : ℕ} (Ω : Set (Fin d → ℝ)) (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (secondMomentMatrix Ω).PosDef ∧
    ∀ Λ : Set (Fin d → ℝ), pwValSup Ω Λ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨secondMomentMatrix_posDef hc hv hi hs, fun Λ => pwValSup_mem_Icc ⟨hc, hv, hi, hs⟩ Λ⟩

end

end RandomNodeTrigonometricInterpolationHasSecond
