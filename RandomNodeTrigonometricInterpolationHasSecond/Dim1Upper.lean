/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Patch
public import RandomNodeTrigonometricInterpolationHasSecond.Transfer
public import RandomNodeTrigonometricInterpolationHasSecond.Cells
public import RandomNodeTrigonometricInterpolationHasSecond.D1Analytic
public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Prob

/-!
# Dimension one: the upper bound (Sections 16.4 to 16.6)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace Dim1Upper

open Dim1Node Dim1Dual

/-- The number of frequencies in dimension one. -/
lemma pc_bounds {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) :
    ∃ v C : ℝ, 0 < v ∧ 0 < C ∧ ∀ ρ : ℝ, 1 ≤ ρ →
      v * ρ - C ≤ pc Ω ρ ∧ (pc Ω ρ : ℝ) ≤ v * ρ + C := by
  obtain ⟨C, hC, h⟩ := pc_asymptotic hΩ
  refine ⟨(volume Ω).toReal, C, volume_body_toReal_pos hΩ.compact hΩ.int, hC, fun ρ hρ => ?_⟩
  have := abs_le.1 (h ρ hρ)
  simp only [pow_one, Nat.sub_self, pow_zero, mul_one] at this
  exact ⟨by linarith, by linarith⟩

lemma eventually_le_mul {a : ℝ} (ha : 0 < a) (b : ℝ) : ∀ᶠ l : ℝ in atTop, b ≤ a * l :=
  (tendsto_id.const_mul_atTop ha).eventually_ge_atTop b

/-- Choice of `ε`, `γ''` and two auxiliary ratios. -/
lemma exists_ratios {γ g C₂ : ℝ} (hγ : 1 < γ) (hg : g < γ) (hC₂ : 0 < C₂) :
    ∃ ε γ₁ γ₂ γ₃ : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ C₂ * ε ≤ 1 / 8 ∧ g < γ₂ ∧ 1 < γ₂ ∧ 1 < γ₃ ∧ γ₃ < γ₁ ∧
      γ₁ < γ ∧ γ₂ = γ₃ * (1 - ε) := by
  set x := max g 1 with hx
  have hxγ : x < γ := max_lt hg hγ
  have hx1 : 1 ≤ x := le_max_right _ _
  have hγ0 : 0 < γ := by linarith
  let ε := min (1 / 2) (min (1 / (8 * C₂)) ((γ - x) / (2 * γ)))
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by positivity)
    (div_pos (by linarith) (by linarith)))
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε ≤ 1 / (8 * C₂) := (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : ε ≤ (γ - x) / (2 * γ) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at hε2 hε3
  have h1 : x < γ * (1 - ε) := by nlinarith
  obtain ⟨y, hy1, hy2⟩ := exists_between h1
  have h1ε : 0 < 1 - ε := by linarith
  have h3 : y / (1 - ε) < γ := (div_lt_iff₀ h1ε).2 hy2
  obtain ⟨z, hz1, hz2⟩ := exists_between h3
  refine ⟨ε, z, y, y / (1 - ε), hε0, hε1, by linarith, (le_max_left _ _).trans_lt hy1,
    hx1.trans_lt hy1, ?_, hz1, hz2, (div_mul_cancel₀ _ h1ε.ne').symm⟩
  rw [lt_div_iff₀ h1ε]; linarith

/-- Choice of the integer `K`. -/
lemma exists_scale {x R : ℝ} (hx : 0 < x) (h : x ≤ R) :
    ∃ K : ℕ, 1 ≤ K ∧ x ≤ R / K ∧ R / K ≤ 2 * x := by
  have hx1 : 1 ≤ R / x := (one_le_div hx).2 h
  have hK1 : 1 ≤ ⌊R / x⌋₊ := Nat.le_floor (by simpa using hx1)
  have hK1' : (1 : ℝ) ≤ ⌊R / x⌋₊ := by exact_mod_cast hK1
  have hK0 : (0 : ℝ) < ⌊R / x⌋₊ := by linarith
  have hKle : (⌊R / x⌋₊ : ℝ) ≤ R / x := Nat.floor_le (by linarith)
  have hKlt : R / x < ⌊R / x⌋₊ + 1 := Nat.lt_floor_add_one _
  refine ⟨_, hK1, ?_, ?_⟩
  · rw [le_div_iff₀ hK0, mul_comm]; exact (le_div_iff₀ hx).1 hKle
  · rw [div_le_iff₀ hK0]
    have := (div_lt_iff₀ hx).1 hKlt
    nlinarith

/-- The loss factors of Lemma 26 and Corollary 12 are small powers of the sample size. -/
lemma loss_bounds {M CM L Λ η δ C' θ κ ξ ℓ : ℝ} (hM0 : 0 ≤ M) (hΛ : 0 < Λ) (hδ0 : 0 < δ)
    (hκ0 : 0 < κ) (hκ : κ = 2 / θ + 5 * η) (hMup : M + 1 ≤ 2 * CM * L * Λ)
    (hΛ3 : 2 * CM * L * Λ ≤ Real.exp (η * Λ)) (hδL : 68 * CM * L * δ ≤ η)
    (hΛ2 : 2 * C' ≤ η * Λ) (hΛ5 : Real.log 4 ≤ Λ) (hξℓ : (κ + 1) * Λ ≤ ξ * ℓ) :
    (M + 1) * Real.exp (2 * (17 * δ * M + C')) * Real.exp (2 * ((1 / θ + η) * Λ)) ≤
        Real.exp (κ * Λ) ∧
      Real.exp (-ξ * ℓ) ≤ ((M + 1) * Real.exp (2 * (17 * δ * M + C')) *
        Real.exp (2 * ((1 / θ + η) * Λ)))⁻¹ ∧
      Real.exp (-2 * ξ * ℓ) ≤ 1 / 4 * √((M + 1) * Real.exp (2 * (17 * δ * M + C')) *
        Real.exp (2 * ((1 / θ + η) * Λ)))⁻¹ := by
  have hU : (M + 1) * Real.exp (2 * (17 * δ * M + C')) * Real.exp (2 * ((1 / θ + η) * Λ)) ≤
      Real.exp (κ * Λ) := by
    have h1 : M + 1 ≤ Real.exp (η * Λ) := hMup.trans hΛ3
    have h2 : 2 * (17 * δ * M + C') ≤ 2 * (η * Λ) := by
      have h3 : 34 * δ * M ≤ 34 * δ * (2 * CM * L * Λ) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h4 := mul_le_mul_of_nonneg_right hδL hΛ.le
      linarith
    calc _ ≤ Real.exp (η * Λ) * Real.exp (2 * (η * Λ)) * Real.exp (2 * ((1 / θ + η) * Λ)) := by
          gcongr
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, hκ]
        congr 1; ring
  have hUinv : Real.exp (-(κ * Λ)) ≤ ((M + 1) * Real.exp (2 * (17 * δ * M + C')) *
      Real.exp (2 * ((1 / θ + η) * Λ)))⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hU
  have hκΛ : 0 < κ * Λ := mul_pos hκ0 hΛ
  refine ⟨hU, le_trans (Real.exp_le_exp.2 (by linarith)) hUinv, ?_⟩
  have h1 : √(Real.exp (-(κ * Λ))) = Real.exp (-(κ * Λ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have h2 : (1 : ℝ) / 4 = Real.exp (-Real.log 4) := by
    rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hUinv) (by norm_num))
  rw [h1, h2, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

/-- The mean number of near nodes is at most `M / γ''`. -/
lemma mean_near_le {k M v C γ₁ γ₂ w R K : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 ≤ γ₂) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hk : k * γ₁ ≤ v * R + C) (hM : w * (R / K) - C ≤ M + 1)
    (hl : C + 1 + C * γ₂ / γ₁ ≤ (w - v * γ₂ / γ₁) * (R / K)) : k / K * γ₂ ≤ M := by
  have hK0 : 0 < K := by linarith
  set ℓ := R / K with hℓ
  have h1 : k ≤ (v * R + C) / γ₁ := (le_div_iff₀ hγ₁).2 hk
  have h2 : k / K ≤ (v * ℓ + C) / γ₁ := by
    rw [div_le_iff₀ hK0]
    refine h1.trans ?_
    have h3 : v * R + C ≤ (v * ℓ + C) * K := by
      have : ℓ * K = R := div_mul_cancel₀ _ hK0.ne'
      have h4 : C ≤ C * K := le_mul_of_one_le_right hC hK
      calc v * R + C = v * (ℓ * K) + C := by rw [this]
        _ ≤ _ := by linarith
    calc (v * R + C) / γ₁ ≤ (v * ℓ + C) * K / γ₁ := by gcongr
      _ = _ := by ring
  have h3 : (v * ℓ + C) / γ₁ * γ₂ = v * γ₂ / γ₁ * ℓ + C * γ₂ / γ₁ := by ring
  have h4 := mul_le_mul_of_nonneg_right h2 hγ₂
  rw [h3] at h4
  linarith

/-- Choice of the exponent `θ < θ(γ)`. -/
lemma exists_theta {γ : ℝ} (hγ : 1 < γ) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧ 2 / Real.pi * d1Integral θ < γ ∧
      2 / θ = d1Tau γ + 1 + η₀ / 2 := by
  obtain ⟨⟨hg0, hg1⟩, hgI⟩ := d1Theta_spec hγ
  have hπ := Real.pi_pos
  obtain ⟨θ, hθ0, hθg', hθinv⟩ : ∃ θ : ℝ, 0 < θ ∧ θ < d1Theta γ ∧
      1 / θ = 1 / d1Theta γ + η₀ / 4 := by
    refine ⟨(1 / d1Theta γ + η₀ / 4)⁻¹, by positivity, ?_, by rw [one_div, inv_inv]⟩
    rw [inv_lt_comm₀ (by positivity) hg0, ← one_div]; linarith
  have hθ1 : θ < 1 := hθg'.trans hg1
  refine ⟨θ, hθ0, hθ1, ?_, ?_⟩
  · have h1 : d1Integral θ < Real.pi * γ / 2 := hgI ▸ d1Integral_strictMonoOn hθ1 hg1 hθg'
    calc 2 / Real.pi * d1Integral θ < 2 / Real.pi * (Real.pi * γ / 2) := by gcongr
      _ = γ := by field_simp
  · have : 2 / θ = 2 * (1 / θ) := by ring
    rw [this, hθinv, d1Tau]; ring

/-- Largeness of the logarithm of the sample size. -/
lemma exists_log_large {L CM η C' ℓ₀ : ℝ} (hL0 : 0 < L) (hCM0 : 0 < CM) (hη0 : 0 < η) :
    ∃ Λ₀ : ℝ, ∀ Λ ≥ Λ₀, 0 < Λ ∧ ℓ₀ ≤ L * Λ ∧ 2 * C' ≤ η * Λ ∧
      2 * CM * L * Λ ≤ Real.exp (η * Λ) ∧ Real.log 4 ≤ η * Λ ∧ Real.log 4 ≤ Λ := by
  have h1 : ∀ᶠ Λ : ℝ in atTop, 2 * CM * L * Λ ≤ Real.exp (η * Λ) := by
    have h2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hη0)
    have h3 := h2.eventually (gt_mem_nhds (show (0 : ℝ) < η / (2 * CM * L) by positivity))
    filter_upwards [h3] with Λ h4
    simp only [Function.comp_apply, id, pow_one, Real.exp_neg] at h4
    rw [← div_eq_mul_inv, div_lt_div_iff₀ (Real.exp_pos _) (by positivity)] at h4
    have : η * (2 * CM * L * Λ) ≤ η * Real.exp (η * Λ) := by linarith
    exact le_of_mul_le_mul_left this hη0
  exact eventually_atTop.1 ((eventually_gt_atTop 0).and ((eventually_le_mul hL0 _).and
    ((eventually_le_mul hη0 _).and (h1.and ((eventually_le_mul hη0 _).and
      (eventually_ge_atTop _))))))

/-- Size of the number `M` of admissible zeros. -/
lemma size_bounds {v C ε ℓ M x : ℝ} (hv : 0 < v) (hC : 0 < C) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    (hℓ : 2 ≤ ℓ) (hℓx : ℓ ≤ 2 * x) (hl : C + 1 ≤ v / 4 * ℓ) (h1 : v * ((1 - ε) * ℓ) - C ≤ M + 1)
    (h2 : M + 1 ≤ v * ((1 - ε) * ℓ) + C) :
    M + 1 ≤ (v + C) * ℓ ∧ M + 1 ≤ 2 * (v + C) * x ∧ v / 4 * ℓ ≤ M := by
  have hvℓ : 0 < v * ℓ := by positivity
  have h3 : 0 < ε * (v * ℓ) := by positivity
  have h4 : ε * (v * ℓ) ≤ 1 / 2 * (v * ℓ) := mul_le_mul_of_nonneg_right hε1 hvℓ.le
  have h5 : C * 2 ≤ C * ℓ := mul_le_mul_of_nonneg_left hℓ hC.le
  have h6 : M + 1 ≤ (v + C) * ℓ := by linarith
  have h7 : (v + C) * ℓ ≤ (v + C) * (2 * x) := mul_le_mul_of_nonneg_left hℓx (by positivity)
  exact ⟨h6, by linarith, by linarith⟩

/-- The constants `C_1` and `L` of the written proof in one. -/
lemma exists_L {c₀ a b ξ κ : ℝ} (hc₀ : 0 < c₀) (ha : 0 < a) (hξ0 : 0 < ξ) :
    ∃ L : ℝ, 1 ≤ L ∧ 2 ≤ c₀ * L ∧ b ≤ a * L ∧ κ + 1 ≤ ξ * L :=
  ((eventually_ge_atTop 1).and ((eventually_le_mul hc₀ 2).and ((eventually_le_mul ha _).and
    (eventually_le_mul hξ0 _)))).exists

/-- Largeness of the local scale. -/
lemma exists_scale_large {v C ε γ₁ γ₂ γ₃ : ℝ} (ℓ₁ ℓ₂ ℓ₃ C₂ : ℝ) (hv : 0 < v) (hε : ε ≤ 1 / 2)
    (hγ₂ : 1 < γ₂) (hγ₃ : 1 < γ₃) (hγ₃₁ : γ₃ < γ₁) (hγe : γ₂ = γ₃ * (1 - ε)) :
    ∃ ℓ₀ : ℝ, ∀ l ≥ ℓ₀, ℓ₁ ≤ l ∧ ℓ₂ ≤ l ∧ ℓ₃ ≤ l ∧ 2 ≤ l ∧ 8 * C₂ ≤ l ∧
      C + C / γ₃ ≤ (v * (1 - ε) - v / γ₃) * l ∧
      C + 1 + C * γ₂ / γ₁ ≤ (v * (1 - ε) - v * γ₂ / γ₁) * l ∧ C + 1 ≤ v / 4 * l := by
  have hγ₃0 : 0 < γ₃ := by linarith
  have hγ₁0 : 0 < γ₁ := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  have ha1 : 0 < v * (1 - ε) - v / γ₃ := by
    have : v / γ₃ < v * (1 - ε) := by
      rw [div_lt_iff₀ hγ₃0]; nlinarith
    linarith
  have ha2 : 0 < v * (1 - ε) - v * γ₂ / γ₁ := by
    have : v * γ₂ / γ₁ < v * (1 - ε) := by
      rw [div_lt_iff₀ hγ₁0, hγe]
      have := mul_lt_mul_of_pos_left hγ₃₁ (mul_pos hv h1ε)
      linarith
    linarith
  exact eventually_atTop.1 ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and
      ((eventually_le_mul ha1 _).and ((eventually_le_mul ha2 _).and
        (eventually_le_mul (by positivity) _))))))))

/-- The bound of Section 16.6 for one large sample size. -/
lemma one_step {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ (γ₁ L Λ₀ s : ℝ) (N : ℕ), 1 < γ₁ ∧ γ₁ < γ ∧ 0 < s ∧ ∀ (n : ℕ) (R : ℝ), Λ₀ ≤ Real.log n →
      γ₁ * n ≤ pc Ω R → 1 ≤ R → L * Real.log n ≤ R →
      volume {x : Fin n → Tor 1 | (n : ℝ) ^ (d1Tau γ + η₀) < noiseV Ω R x} ≤
        ENNReal.ofReal (Real.exp (-Real.log n) + N * Real.exp (-(s * Real.log n))) := by
  obtain ⟨θ, hθ0, hθ1, hgγ, hθτ⟩ := exists_theta hγ hη₀
  have hπ := Real.pi_pos
  set η := η₀ / 12 with hη
  have hη0 : 0 < η := by positivity
  -- constants of the finished modules
  obtain ⟨c₁, hc₁, hpatch⟩ := patch le_rfl hΩ
  obtain ⟨c₂, C₂, hc₂, hC₂, htrans⟩ := transfer_wT le_rfl hΩ
  obtain ⟨v, C, hv, hC, hpc⟩ := pc_bounds hΩ
  obtain ⟨ε, γ₁, γ₂, γ₃, hε0, hε1, hεC, hgγ₂, hγ₂, hγ₃, hγ₃₁, hγ₁, hγe⟩ :=
    exists_ratios hγ hgγ hC₂
  obtain ⟨u₁, c₆, hu₁, hc₆, hu⟩ := exists_exponent_const hgγ₂
  obtain ⟨c₀, ℓ₁, hc₀, hℓ₁, hcount⟩ := near_count le_rfl hΩ hγ₃ hγ₃₁
  set CM := v + C with hCM
  have hCM0 : 0 < CM := by positivity
  set A := max 1 (6 * CM) with hA
  have hA1 : 1 ≤ A := le_max_left _ _
  set ξ := min (c₁ * ε) (c₂ * ε * (1 / 2)) with hξ
  have hξ0 : 0 < ξ := lt_min (by positivity) (by positivity)
  obtain ⟨ℓ₂, hℓ₂, hpatch⟩ := hpatch ε ξ A hε0 hε1 hξ0 (min_le_left _ _) hA1
  obtain ⟨ℓ₃, hℓ₃, htrans⟩ := htrans ε (1 / 2) ξ A hε0 hε1 (by norm_num) le_rfl hξ0
    (min_le_right _ _) hA1
  set κ := 2 / θ + 5 * η with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨L, hL1, hLc, hLu, hLξ⟩ := exists_L (a := c₆ * u₁ * (v / 4)) (b := 1 + θ * η) (κ := κ)
    hc₀ (by positivity) hξ0
  have hL0 : 0 < L := by linarith
  -- the net
  set δ := min (1 / 2) (η / (68 * CM * L)) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδL : 68 * CM * L * δ ≤ η := by
    have : δ ≤ η / (68 * CM * L) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨N, G, μ, C', hC', hGm, hdual⟩ := exists_dual hδ0 (min_le_left _ _ : δ ≤ 1 / 2)
  choose θ' hθ'0 hθ'1 hθ' using fun i =>
    exists_exponent hθ0 hθ1 (by linarith : 0 < γ₂) hu₁ hc₆ hu (hGm i).2.1
  -- the size of the local scale
  have hγ₃0 : 0 < γ₃ := by linarith
  have hγ₁0 : 0 < γ₁ := by linarith
  have h1ε : 0 < 1 - ε := by linarith
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_scale_large (C := C) ℓ₁ ℓ₂ ℓ₃ C₂ hv hε1 hγ₂ hγ₃ hγ₃₁ hγe
  -- the size of the logarithm
  obtain ⟨Λ₀, hΛ₀⟩ := exists_log_large (C' := C') (ℓ₀ := ℓ₀) hL0 hCM0 hη0
  refine ⟨γ₁, L, Λ₀, θ * η, N, by linarith, hγ₁, by positivity, fun n R hn hnp hR hLR => ?_⟩
  obtain ⟨hΛ, hΛ1, hΛ2, hΛ3, hΛ4, hΛ5⟩ := hΛ₀ _ hn
  set Λ := Real.log n with hΛd
  have hn0 : n ≠ 0 := by rintro rfl; simp [hΛd] at hΛ
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hnexp : (n : ℝ) = Real.exp Λ := (Real.exp_log hnpos).symm
  -- the integer `K`
  have hLΛ : 0 < L * Λ := by positivity
  obtain ⟨K, hK1, hℓlo, hℓhi⟩ := exists_scale hLΛ hLR
  have hK1' : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hK0 : (0 : ℝ) < K := by linarith
  set ℓ := R / K with hℓ
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8⟩ := hℓ₀ ℓ (hΛ1.trans hℓlo)
  have hℓ0 : 0 < ℓ := by linarith
  have hKR : ∀ l : ℝ, l ≤ ℓ → l * K ≤ R := fun l h => (le_div_iff₀ hK0).1 h
  -- the number of frequencies at the local scale
  obtain ⟨M, hM⟩ : ∃ M : ℕ, pc Ω ((1 - ε) * ℓ) = M + 1 :=
    ⟨pc Ω ((1 - ε) * ℓ) - 1, by have := pc_pos hΩ ((1 - ε) * ℓ); omega⟩
  have hMR : (pc Ω ((1 - ε) * ℓ) : ℝ) = M + 1 := by exact_mod_cast hM
  have hb1 : 1 ≤ (1 - ε) * ℓ := by
    have := mul_le_mul_of_nonneg_right (by linarith : 1 / 2 ≤ 1 - ε) hℓ0.le
    linarith
  have hMlo := (hpc _ hb1).1
  have hMhi := (hpc _ hb1).2
  rw [hMR] at hMlo hMhi
  obtain ⟨hMup, hMup', hMdown⟩ := size_bounds hv hC hε0 hε1 hl4 hℓhi hl8 hMlo hMhi
  rw [← hCM] at hMup hMup'
  rw [← mul_assoc] at hMup'
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set w₀ := (1 / θ + η) * Λ with hw₀
  have hw₀0 : 0 ≤ w₀ := by positivity
  have hθw : θ * w₀ = (1 + θ * η) * Λ := by rw [hw₀]; field_simp
  -- the loss factors
  have hξℓ : (κ + 1) * Λ ≤ ξ * ℓ :=
    ((mul_le_mul_of_nonneg_right hLξ hΛ.le).trans_eq (mul_assoc _ _ _)).trans
      (mul_le_mul_of_nonneg_left hℓlo hξ0.le)
  obtain ⟨hU, n1, n2⟩ := loss_bounds hM0 hΛ hδ0 hκ0 hκ hMup' hΛ3 hδL hΛ2 hΛ5 hξℓ
  rw [← hw₀] at hU n1 n2
  have n3 : 3 / 4 ≤ 1 - C₂ * (ε + K / R) := by
    have h1 : (K : ℝ) / R = 1 / ℓ := by rw [hℓ, one_div_div]
    have h2 : C₂ * (1 / ℓ) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_iff₀ hℓ0]; linarith
    rw [h1, mul_add]; linarith
  have n4 : ((M + 1 : ℕ) : ℝ) * 6 ≤ A * (R / K) ^ 1 := by
    have h1 : 6 * CM * ℓ ≤ A * ℓ := mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ0.le
    rw [pow_one, ← hℓ]; push_cast; linarith
  -- the final comparison
  have hpn : (n : ℝ) ≤ pc Ω R :=
    (le_mul_of_one_le_left hnpos.le (by linarith)).trans hnp
  have hfin : (pc Ω R : ℝ)⁻¹ * (4 * (((M : ℝ) + 1) * Real.exp (2 * (17 * δ * M + C')) *
      Real.exp (2 * w₀))) ≤ (n : ℝ) ^ (d1Tau γ + η₀) := by
    have h4 : (4 : ℝ) ≤ Real.exp (η * Λ) := (Real.log_le_iff_le_exp (by norm_num)).1 hΛ4
    calc _ ≤ (n : ℝ)⁻¹ * (Real.exp (η * Λ) * Real.exp (κ * Λ)) := by gcongr
      _ = Real.exp (Λ * (2 / θ + 6 * η - 1)) := by
        rw [hnexp, ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add, hκ]; congr 1; ring
      _ = Real.exp (Λ * (d1Tau γ + η₀)) := by
        rw [hθτ, hη]; congr 1; ring
      _ = _ := by rw [Real.rpow_def_of_pos hnpos]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hkn : ((k + 1 : ℕ) : ℝ) = k + 1 := by push_cast; ring
  have hkp : (k : ℝ) * γ₁ ≤ pc Ω R := by
    have : ((k + 1 : ℕ) : ℝ) * γ₁ ≤ pc Ω R := by rw [mul_comm]; exact hnp
    rw [hkn] at this; linarith
  have hq : (k : ℝ) / K * γ₂ ≤ M :=
    mean_near_le (w := v * (1 - ε)) hγ₁0 (by linarith) hK1' hC.le (hkp.trans (hpc R hR).2)
      (by linarith) hl7
  have hexp : θ * w₀ ≤ c₆ * u₁ * M := by
    rw [hθw]
    have h1 : c₆ * u₁ * (v / 4 * (L * Λ)) ≤ c₆ * u₁ * M :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hℓlo (by positivity)).trans hMdown)
        (by positivity)
    have h2 := mul_le_mul_of_nonneg_right hLu hΛ.le
    linarith
  have hT : (pc Ω (R / K) : ℝ) / γ₃ ≤ M + 1 := by
    have h1 := (hpc ℓ (by linarith)).2
    calc (pc Ω (R / K) : ℝ) / γ₃ ≤ (v * ℓ + C) / γ₃ := by gcongr
      _ = v / γ₃ * ℓ + C / γ₃ := by ring
      _ ≤ _ := by linarith
  have hprob := prob_bad_le hΩ (k := k) (K := K) (ρ := R)
    (B := ((k + 1 : ℕ) : ℝ) ^ (d1Tau γ + η₀)) (T := (pc Ω (R / K) : ℝ) / γ₃)
    (e₁ := Real.exp (-c₀ * (R / K) ^ 1)) (e₂ := Real.exp (-(θ * w₀))) (w₀ := w₀) (M := M)
    (by exact_mod_cast hpn) (fun i => (hGm i).1) (μ := μ) (θ := θ') (Real.exp_nonneg _)
    (fun x hdet hcnt hsum => (noiseV_le_of_good hΩ hK1 (ε := ε) (ξ := ξ) (A := A) (C₂ := C₂)
      hdual (fun S hS hs => hpatch K R hK1 (hKR _ hl2) S hS hs)
      (fun S hS hw y => (htrans K R hK1 (hKR _ hl3) S hS hw y _ Subset.rfl).2 rfl)
      hM n1 n2 n3 n4 hθ'0 (fun i => by linarith [hθ'1 i]) x hdet hcnt hsum).trans hfin)
    hT (fun y => hcount K R hK1 (hKR _ hl1) k ((le_div_iff₀ hγ₁0).2 hkp) y)
    (fun i y => lintegral_exp_shift_le hK1 (hGm i).1 (hθ'0 i).le (hGm i).2.1
      ((hGm i).2.2 _ (hθ'0 i).le ((hθ'1 i).trans_lt hθ1))
      (hθ' i _ _ _ (by positivity) hw₀0 hq hexp) y)
  refine hprob.trans (ENNReal.ofReal_le_ofReal ?_)
  have hk1 : (k : ℝ) + 1 = Real.exp Λ := by rw [← hkn, hnexp]
  rw [hk1, pow_one, ← hℓ]
  have h1 : Real.exp Λ * Real.exp (-c₀ * ℓ) ≤ Real.exp (-Λ) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h2 := mul_le_mul_of_nonneg_left hℓlo hc₀.le
    have h3 := mul_le_mul_of_nonneg_right hLc hΛ.le
    linarith
  have h2 : Real.exp Λ * (N * Real.exp (-(θ * w₀))) = N * Real.exp (-(θ * η * Λ)) := by
    rw [mul_left_comm, ← Real.exp_add, hθw]; congr 2; ring
  rw [h2]
  linarith

end Dim1Upper

/-- **Section 16.6.** `V ≤ n^{τ(γ) + η}` with probability tending to one. -/
theorem dim1_upper {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {R : ℕ → ℝ}
    {n : ℕ → ℕ} (h : Regime Ω γ R n) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m => volume {x : Fin (n m) → Tor 1 |
      (n m : ℝ) ^ (d1Tau γ + η) < noiseV Ω (R m) x}) atTop (𝓝 0) := by
  obtain ⟨γ₁, L, Λ₀, s, N, h1γ₁, hγ₁, hs, hstep⟩ := Dim1Upper.one_step hΩ hγ hη
  obtain ⟨v, C, hv, hC, hpc⟩ := Dim1Upper.pc_bounds hΩ
  have hratio : Tendsto (fun m => (pc Ω (R m) : ℝ) / n m) atTop (𝓝 γ) := by
    simp_rw [pc_eq_ncard hΩ]; exact h.ratio
  have hp : Tendsto (fun m => (pc Ω (R m) : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun m => v * R m - C) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (h.R_top.const_mul_atTop hv)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [h.R_top.eventually_ge_atTop 1] with m hm using (hpc _ hm).1
  have hnt : Tendsto (fun m => (n m : ℝ)) atTop atTop := by
    have h1 := hp.atTop_mul_pos (inv_pos.2 (by linarith : 0 < γ)) (hratio.inv₀ (by linarith))
    refine h1.congr fun m => ?_
    have : (pc Ω (R m) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pc_pos hΩ _).ne'
    rw [inv_div, mul_div_cancel₀ _ this]
  have hlog : Tendsto (fun m => Real.log (n m)) atTop atTop := Real.tendsto_log_atTop.comp hnt
  have hge : ∀ᶠ m in atTop, γ₁ * n m ≤ pc Ω (R m) := by
    filter_upwards [hratio.eventually (lt_mem_nhds hγ₁), hnt.eventually_gt_atTop 0] with m h1 h2
    exact ((lt_div_iff₀ h2).1 h1).le
  have hLR : ∀ᶠ m in atTop, L * Real.log (n m) ≤ R m := by
    have h1 : Tendsto (fun x : ℝ => x / Real.log x) atTop atTop := by
      have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
        · filter_upwards [eventually_gt_atTop 1] with x hx
          exact div_pos (Real.log_pos hx) (by linarith)
      exact h2.inv_tendsto_nhdsGT_zero.congr fun x => by simp
    filter_upwards [(h1.comp hnt).eventually_ge_atTop ((v + C) * L), hge,
      hlog.eventually_gt_atTop 0, h.R_top.eventually_ge_atTop 1] with m h2 h3 h4 h5
    simp only [Function.comp_apply] at h2
    rw [le_div_iff₀ h4] at h2
    have h6 := (hpc _ h5).2
    have h7 : (n m : ℝ) ≤ (v + C) * R m := by
      have : (0 : ℝ) ≤ n m := Nat.cast_nonneg _
      nlinarith
    have h8 : (v + C) * (L * Real.log (n m)) ≤ (v + C) * R m := by linarith
    exact le_of_mul_le_mul_left h8 (by positivity)
  have hlim : Tendsto (fun m => ENNReal.ofReal (Real.exp (-Real.log (n m)) +
      N * Real.exp (-(s * Real.log (n m))))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m => Real.exp (-Real.log (n m))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hlog
    have h2 : Tendsto (fun m => Real.exp (-(s * Real.log (n m)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (hlog.const_mul_atTop hs)
    have h3 := ENNReal.tendsto_ofReal (h1.add (h2.const_mul (N : ℝ)))
    simpa using h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun m => zero_le) ?_
  filter_upwards [hlog.eventually_ge_atTop Λ₀, hge, h.R_top.eventually_ge_atTop 1, hLR]
    with m h1 h2 h3 h4
  exact hstep (n m) (R m) h1 h2 h3 h4

end

end RandomNodeTrigonometricInterpolationHasSecond
