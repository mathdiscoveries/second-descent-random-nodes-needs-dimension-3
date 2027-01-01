/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim1
public import RandomNodeTrigonometricInterpolationHasSecond.Dim2
public import RandomNodeTrigonometricInterpolationHasSecond.Dim3
public import RandomNodeTrigonometricInterpolationHasSecond.Examples

/-!
# The conditional risk (Section 17)

For `d ≥ 1`, a compact convex origin-symmetric body `Ω ⊆ ℝ^d` with nonempty interior, a fixed real
trigonometric polynomial `f`, noise level `σ > 0`, and independent mean-zero unit-variance real
noise (independent of the nodes), once `R > 0` is large enough that `freq Ω R` contains all
frequencies of `f` and the Gram matrix is nonsingular, the conditional risk is `B + σ² V` with
`0 ≤ B ≤ ∫ f²`. In every regime of ratio `γ > 1` it therefore diverges in probability in dimensions
one and two. In dimension at least three it lies between `σ² v(Ω, γ) - η` and
`∫ f² + σ² v(Ω, γ) + η` with probability tending to one, for every `η > 0`. For the equivalence
with boundedness in probability, every admissible body has a regime of ratio `2`, and random signs
serve as unit noise.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)} {γ : ℝ} {R : ℕ → ℝ} {n : ℕ → ℕ}

/-- All frequencies of a fixed trigonometric polynomial are eventually available. -/
lemma eventually_support_subset (hΩ : IsBody Ω) (hR : Tendsto R atTop atTop)
    (c : (Fin d → ℤ) →₀ ℂ) :
    ∀ᶠ m in atTop, (c.support : Set (Fin d → ℤ)) ⊆ freq Ω (R m) := by
  have h : ∀ k ∈ c.support, ∀ᶠ m in atTop, k ∈ freq Ω (R m) := fun k _ => by
    have h0 := zero_mem_interior_of_body hΩ.convex hΩ.int hΩ.symm
    have h1 : Tendsto (fun m => (R m)⁻¹ • fun i => (k i : ℝ)) atTop (𝓝 (0 : Fin d → ℝ)) := by
      have := (tendsto_inv_atTop_zero.comp hR).smul_const (fun i => (k i : ℝ))
      simpa using this
    filter_upwards [h1.eventually (isOpen_interior.mem_nhds h0), hR.eventually_gt_atTop 0]
      with m hm hpos
    exact ⟨_, interior_subset hm, by simp [smul_smul, mul_inv_cancel₀ hpos.ne']⟩
  have h2 := (Finset.eventually_all c.support).2 h
  exact h2.mono fun m hm k hk => hm k hk

/-- `V → ∞` in probability in dimensions one and two. -/
lemma noiseV_tendsto_atTop (hd : d = 1 ∨ d = 2) (hΩ : IsBody Ω) (hγ : 1 < γ)
    (h : Regime Ω γ R n) : ProbTendstoAtTop n fun m x => noiseV Ω (R m) x := by
  intro M
  rcases hd with rfl | rfl
  · have h1 := (dim1_main hΩ hγ h).2.1 |M|
    refine tendsto_volume_mono h1 ?_
    filter_upwards [h.eventually_one_le hγ] with m hm x hx
    have h2 : (1 : ℝ) ≤ n m := by exact_mod_cast hm
    have h3 : noiseV Ω (R m) x ≤ |M| := le_trans hx (le_abs_self M)
    change noiseV Ω (R m) x / (n m : ℝ) ≤ |M|
    rw [div_le_iff₀ (by linarith)]
    nlinarith [abs_nonneg M]
  · obtain ⟨_, hc0, _, hlim⟩ := (dim2_main hΩ).1 γ hγ
    have h1 := hlim R n h (d2LimitC Ω γ / 2) (half_pos hc0)
    refine tendsto_volume_mono h1 ?_
    have hlog := h.tendsto_log_n (by norm_num) hΩ hγ
    filter_upwards [hlog.eventually_gt_atTop 0,
      hlog.eventually_gt_atTop (2 * M / d2LimitC Ω γ)] with m hm1 hm2 x hx
    have h2 : noiseV Ω (R m) x ≤ M := hx
    have h3 : noiseV Ω (R m) x / Real.log (n m) ≤ d2LimitC Ω γ / 2 := by
      rw [div_le_iff₀ hm1]
      rw [div_lt_iff₀ hc0] at hm2
      nlinarith
    change _ ≤ |_|
    rw [abs_sub_comm]
    exact le_trans (by linarith) (le_abs_self _)

/-- A regime of ratio `2` for a given body. -/
lemma exists_regime_two (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ (R : ℕ → ℝ) (n : ℕ → ℕ), Regime Ω 2 R n := by
  have hR : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hp := (tendsto_pc_atTop hd hΩ).comp hR
  refine ⟨fun m => m, fun m => ⌈(pc Ω m : ℝ) / 2⌉₊, hR, ?_⟩
  simp_rw [← pc_eq_ncard hΩ]
  have h1 := (tendsto_nat_ceil_div_atTop (R := ℝ)).comp (hp.atTop_div_const two_pos)
  have h2 := (h1.inv₀ one_ne_zero).const_mul 2
  simp only [inv_one, mul_one] at h2
  refine h2.congr fun m => ?_
  simp only [Function.comp_apply]
  rw [inv_div]
  ring

/-- **C5 (Part (d): minimum-norm interpolation, bias–variance decomposition, and risk dichotomy).**
For every `d ≥ 1`, admissible body `Ω ⊆ ℝ^d`, real trigonometric polynomial `c`, and noise level
`σ > 0`:
1. Whenever `R > 0`, `↑c.support ⊆ freq Ω R`, `(gram Ω R x).det ≠ 0`, and `ξ` is independent
   mean-zero unit-variance noise: `minNormCoeff` interpolates any data `y` with minimum `ℓ²`
   coefficient norm among all interpolants supported on `freq Ω R`, `condRisk = interpBias + σ² V`,
   and `0 ≤ interpBias ≤ ∫ f² dμ`.
2. If `d = 1` or `d = 2`, then for every `γ > 1`, every `Regime Ω γ R n`, and every sequence of
   unit-noise models, `condRisk → ∞` in probability.
3. If `d ≥ 3`, then for every `γ > 1`, every `Regime Ω γ R n`, every sequence of unit-noise models,
   and every `η > 0`, the probability that
   `σ² v(Ω, γ) - η ≤ condRisk ≤ ∫ f² dμ + σ² v(Ω, γ) + η` tends to `1`, while the lower bound
   `σ² v(Ω, γ) → ∞` as `γ → 1+`.
4. The risk is bounded in probability at every fixed ratio `γ > 1` (for all regimes and unit-noise
   models) if and only if `d ≥ 3`. -/
theorem part_d_risk_dichotomy {d : ℕ} (hd : 1 ≤ d) (Ω : Set (Fin d → ℝ)) (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω)
    (c : (Fin d → ℤ) →₀ ℂ) (hreal : IsRealTrigPoly c) (σ : ℝ) (hσ : 0 < σ) :
    (∀ (R : ℝ), 0 < R → (c.support : Set (Fin d → ℤ)) ⊆ freq Ω R →
      ∀ (n : ℕ) (x : Fin n → Fin d → UnitAddCircle), (gram Ω R x).det ≠ 0 →
        (∀ y : Fin n → ℂ,
          (∀ j : Fin n, minNormInterpolant Ω R x y (x j) = y j) ∧
          ∀ b : (Fin d → ℤ) → ℂ, (∀ k, k ∉ freq Ω R → b k = 0) →
            (∀ j : Fin n,
              (∑ᶠ k ∈ freq Ω R, b k * ∏ a : Fin d, (fourier (k a) (x j a) : ℂ)) = y j) →
            (∑ᶠ k ∈ freq Ω R, ‖minNormCoeff Ω R x y k‖ ^ 2) ≤
              ∑ᶠ k ∈ freq Ω R, ‖b k‖ ^ 2) ∧
        (∀ (Ξ : Type) [MeasurableSpace Ξ] (μΞ : Measure Ξ) (ξ : Fin n → Ξ → ℝ),
          IsUnitNoise μΞ ξ →
          condRisk Ω R c σ μΞ ξ x = interpBias Ω R c x + σ ^ 2 * noiseV Ω R x) ∧
        0 ≤ interpBias Ω R c x ∧
        interpBias Ω R c x ≤ ∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2) ∧
    ((d = 1 ∨ d = 2) →
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ∀ (Ξ : ℕ → Type) [∀ m, MeasurableSpace (Ξ m)]
          (μΞ : ∀ m, Measure (Ξ m)) (ξ : ∀ m, Fin (n m) → Ξ m → ℝ),
          (∀ m, IsUnitNoise (μΞ m) (ξ m)) →
          ProbTendstoAtTop n (fun m x => condRisk Ω (R m) c σ (μΞ m) (ξ m) x)) ∧
    (3 ≤ d →
      Tendsto (fun γ => σ ^ 2 * d3LimitV Ω γ) (𝓝[>] 1) atTop ∧
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ∀ (Ξ : ℕ → Type) [∀ m, MeasurableSpace (Ξ m)]
          (μΞ : ∀ m, Measure (Ξ m)) (ξ : ∀ m, Fin (n m) → Ξ m → ℝ),
          (∀ m, IsUnitNoise (μΞ m) (ξ m)) →
          ∀ η > 0, Tendsto (fun m => volume {x : Fin (n m) → Fin d → UnitAddCircle |
            σ ^ 2 * d3LimitV Ω γ - η ≤ condRisk Ω (R m) c σ (μΞ m) (ξ m) x ∧
            condRisk Ω (R m) c σ (μΞ m) (ξ m) x ≤
              (∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2) +
                σ ^ 2 * d3LimitV Ω γ + η}) atTop (𝓝 1)) ∧
    ((∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ∀ (Ξ : ℕ → Type) [∀ m, MeasurableSpace (Ξ m)]
          (μΞ : ∀ m, Measure (Ξ m)) (ξ : ∀ m, Fin (n m) → Ξ m → ℝ),
          (∀ m, IsUnitNoise (μΞ m) (ξ m)) →
          ProbBounded n (fun m x => condRisk Ω (R m) c σ (μΞ m) (ξ m) x)) ↔ 3 ≤ d) := by
  have hΩ : IsBody Ω := ⟨hc, hv, hi, hs⟩
  have hσ2 : 0 < σ ^ 2 := by positivity
  have hlow : (d = 1 ∨ d = 2) →
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ∀ (Ξ : ℕ → Type) [∀ m, MeasurableSpace (Ξ m)]
          (μΞ : ∀ m, Measure (Ξ m)) (ξ : ∀ m, Fin (n m) → Ξ m → ℝ),
          (∀ m, IsUnitNoise (μΞ m) (ξ m)) →
          ProbTendstoAtTop n (fun m x => condRisk Ω (R m) c σ (μΞ m) (ξ m) x) := by
    intro hd12 γ hγ R n h Ξ _ μΞ ξ hξ M
    refine tendsto_volume_mono (tendsto_volume_union (h.tendsto_det_zero hΩ hγ)
      (noiseV_tendsto_atTop hd12 hΩ hγ h (M / σ ^ 2))) ?_
    filter_upwards [eventually_support_subset hΩ h.R_top c] with m hm x hx
    by_cases hdet : (gram Ω (R m) x).det = 0
    · exact Or.inl hdet
    · right
      obtain ⟨h1, h2, _⟩ := condRisk_decomposition_and_bias_bounds hc hreal hm x hdet σ
        (μΞ m) (ξ m) (hξ m)
      have h3 : condRisk Ω (R m) c σ (μΞ m) (ξ m) x ≤ M := hx
      change noiseV Ω (R m) x ≤ M / σ ^ 2
      rw [le_div_iff₀ hσ2]
      nlinarith
  have hhigh : 3 ≤ d → ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ∀ (Ξ : ℕ → Type) [∀ m, MeasurableSpace (Ξ m)]
          (μΞ : ∀ m, Measure (Ξ m)) (ξ : ∀ m, Fin (n m) → Ξ m → ℝ),
          (∀ m, IsUnitNoise (μΞ m) (ξ m)) →
          ∀ η > 0, Tendsto (fun m => volume {x : Fin (n m) → Fin d → UnitAddCircle |
            σ ^ 2 * d3LimitV Ω γ - η ≤ condRisk Ω (R m) c σ (μΞ m) (ξ m) x ∧
            condRisk Ω (R m) c σ (μΞ m) (ξ m) x ≤
              (∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2) +
                σ ^ 2 * d3LimitV Ω γ + η}ᶜ) atTop (𝓝 0) := by
    intro hd3 γ hγ R n h Ξ _ μΞ ξ hξ η hη
    have hV := ((dim3_main hd3 hΩ).1 γ hγ).2.2.2 R n h (η / σ ^ 2) (by positivity)
    refine tendsto_volume_mono (tendsto_volume_union (h.tendsto_det_zero hΩ hγ) hV) ?_
    filter_upwards [eventually_support_subset hΩ h.R_top c] with m hm x hx
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨hdet, hVx⟩ := hcon
    obtain ⟨h1, h2, h3⟩ := condRisk_decomposition_and_bias_bounds hc hreal hm x hdet σ
      (μΞ m) (ξ m) (hξ m)
    have h4 : |noiseV Ω (R m) x - d3LimitV Ω γ| < η / σ ^ 2 := not_le.1 hVx
    rw [abs_lt, lt_div_iff₀ hσ2, neg_lt, ← neg_sub, neg_neg, lt_div_iff₀ hσ2] at h4
    refine hx ⟨?_, ?_⟩
    · rw [h1]; nlinarith
    · rw [h1]; nlinarith
  refine ⟨fun R _ hsupp n x hdet => ⟨fun y => ⟨fun j => minNormInterpolant_interpolates hc R x
    hdet y j, fun b _ hb => minNormCoeff_minimal hc R x hdet y b hb⟩, ?_, ?_, ?_⟩, hlow, ?_, ?_⟩
  · intro Ξ _ μΞ ξ hξ
    exact (condRisk_decomposition_and_bias_bounds hc hreal hsupp x hdet σ μΞ ξ hξ).1
  · exact (condRisk_decomposition_and_bias_bounds hc hreal hsupp x hdet σ (radMeasure n)
      (radNoise n) (radNoise_isUnitNoise n)).2.1
  · exact (condRisk_decomposition_and_bias_bounds hc hreal hsupp x hdet σ (radMeasure n)
      (radNoise n) (radNoise_isUnitNoise n)).2.2
  · intro hd3
    exact ⟨(dim3_main hd3 hΩ).2.2.1.const_mul_atTop hσ2,
      fun γ hγ R n h Ξ _ μΞ ξ hξ η hη => tendsto_volume_one (hhigh hd3 γ hγ R n h Ξ μΞ ξ hξ η hη)⟩
  · constructor
    · intro hb
      by_contra hd3
      have hd12 : d = 1 ∨ d = 2 := by omega
      obtain ⟨R, n, h⟩ := exists_regime_two hd hΩ
      exact (hlow hd12 2 one_lt_two R n h (fun m => Fin (n m) → Bool) (fun m => radMeasure (n m))
        (fun m => radNoise (n m)) fun m => radNoise_isUnitNoise (n m)).not_probBounded
        (hb 2 one_lt_two R n h _ _ _ fun m => radNoise_isUnitNoise (n m))
    · intro hd3 γ hγ R n h Ξ _ μΞ ξ hξ ε hε
      have h1 := (hhigh hd3 γ hγ R n h Ξ μΞ ξ hξ 1 one_pos).eventually (gt_mem_nhds hε)
      have hv0 := ((dim3_main hd3 hΩ).1 γ hγ).2.1
      have hf0 : 0 ≤ ∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2 :=
        integral_nonneg fun _ => sq_nonneg _
      refine ⟨(∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2) +
        σ ^ 2 * d3LimitV Ω γ + 1, ?_⟩
      filter_upwards [h1] with m hm
      refine le_trans (measure_mono fun x hx => ?_) hm.le
      intro hg
      obtain ⟨h2, h3⟩ := hg
      have h4 : (∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2) +
        σ ^ 2 * d3LimitV Ω γ + 1 < |condRisk Ω (R m) c σ (μΞ m) (ξ m) x| := hx
      have h5 : 0 < σ ^ 2 * d3LimitV Ω γ := by positivity
      have h6 := abs_le.2 ⟨by linarith, h3⟩
      linarith

end

end RandomNodeTrigonometricInterpolationHasSecond
