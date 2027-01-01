/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarLocal
public import RandomNodeTrigonometricInterpolationHasSecond.LocalReduction

/-!
# Tail of the reciprocal residual without a very close neighbour (Proposition 21 (i))
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

/-- Small bands do not reach the critical number of points. -/
lemma exists_eps {g : ℝ} (hg : 1 < g) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 8 ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → 1 < ((1 - ε) ^ 3) ^ 2 * g := by
  have hg0 : 0 < g := by linarith
  have h1 : 0 < (g - 1) / (7 * g) := div_pos (by linarith) (by positivity)
  refine ⟨min (1 / 8) ((g - 1) / (7 * g)), by positivity, min_le_left _ _, fun ε hε hε' => ?_⟩
  have h2 : ε ≤ 1 / 8 := hε'.trans (min_le_left _ _)
  have h3 : ε ≤ (g - 1) / (7 * g) := hε'.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 := one_add_mul_le_pow (a := -ε) (by linarith) 6
  push_cast at h4
  have h5 : 1 - 6 * ε ≤ ((1 - ε) ^ 3) ^ 2 := by
    rw [← pow_mul]; norm_num; linarith [show (1 + -ε) = 1 - ε by ring]
  calc 1 < (1 - 6 * ε) * g := by nlinarith
    _ ≤ _ := by gcongr

/-- `exp (-x) ≤ t ^ (-a)` once `x ≥ a log t`. -/
lemma exp_le_rpow {t a x : ℝ} (ht : 0 < t) (h : a * Real.log t ≤ x) :
    Real.exp (-x) ≤ t ^ (-a) := by
  rw [Real.rpow_def_of_pos ht, Real.exp_le_exp]; linarith

lemma rpow_le_exp {t a x : ℝ} (ht : 0 < t) (h : x ≤ a * Real.log t) :
    t ^ (-a) ≤ Real.exp (-x) := by
  rw [Real.rpow_def_of_pos ht, Real.exp_le_exp]; linarith

/-- The exponents of Proposition 21 (i). -/
lemma far_exponent {t : ℝ} (ht : 1 ≤ t) :
    4 / t ≤ t ^ (-(1 / 1024) : ℝ) *
      ((t ^ (-(1 / 2) + 1 / 16 : ℝ)) ^ (-(1 / 8) : ℝ) * (t ^ (1 + 1 / 512 : ℝ) / 8)) ^
        (-(256 / 271) : ℝ) := by
  have ht0 : 0 < t := by linarith
  have e1 : (t ^ (-(1 / 2) + 1 / 16 : ℝ)) ^ (-(1 / 8) : ℝ) * (t ^ (1 + 1 / 512 : ℝ) / 8) =
      t ^ (541 / 512 : ℝ) * 8⁻¹ := by
    rw [← Real.rpow_mul ht0.le, ← mul_div_assoc, ← Real.rpow_add ht0, div_eq_mul_inv]; norm_num
  have e2 : (8 : ℝ)⁻¹ ^ (-(256 / 271) : ℝ) = 8 ^ (256 / 271 : ℝ) := by
    rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_neg]
  have e3 : (4 : ℝ) ≤ 8 ^ (256 / 271 : ℝ) := by
    calc (4 : ℝ) = 8 ^ (2 / 3 : ℝ) := by
          rw [show (8 : ℝ) = 2 ^ (3 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  rw [e1, Real.mul_rpow (by positivity) (by positivity), e2, ← Real.rpow_mul ht0.le, ← mul_assoc,
    ← Real.rpow_add ht0]
  have e4 : t⁻¹ ≤ t ^ (-(1 / 1024) + 541 / 512 * -(256 / 271) : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  calc 4 / t = t⁻¹ * 4 := by ring
    _ ≤ _ := by gcongr

theorem tail_far {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C t₀ c : ℝ, 0 < C ∧ 1 ≤ t₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ m : ℕ,
      (m + 1 : ℝ) ≤ pc Ω ρ / γ → ∀ t : ℝ, t₀ ≤ t → t ≤ Real.exp (c * ρ) →
        volume.real {z : Smp 2 m | wT (Qf Ω ρ) (range z.1) z.2 < 1 / t ∧
          ∀ i, t ^ (-(1 / 2) + 1 / 16 : ℝ) ≤ ρ * ‖z.1 i - z.2‖} ≤
          C * t ^ (-1 - 1 / 512 : ℝ) := by
  obtain ⟨γ', h1γ', hγ'⟩ := exists_between hγ
  obtain ⟨C, ε₁, c₃, hC, hε₁, hε₁', hc₃, hloc⟩ := localise (d := 2) le_rfl hΩ hγ
  obtain ⟨ε₀, hε₀, hε₀', hband⟩ := exists_eps h1γ'
  obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₀ ∧ ε ≤ 1 / (2 * C) :=
    ⟨min ε₁ (min ε₀ (1 / (2 * C))), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hCε : 1 / 2 ≤ 1 - C * ε := by
    have : C * ε ≤ C * (1 / (2 * C)) := by gcongr
    have e : C * (1 / (2 * C)) = 1 / 2 := by field_simp
    linarith
  obtain ⟨ℓ₀, hℓ₀, hloc⟩ := hloc ε hε e1
  set ξ := c₃ * ε with hξ
  have hξ0 : 0 < ξ := by positivity
  set H := 2 / ξ with hH
  have hH0 : 0 < H := by positivity
  obtain ⟨ℓ₁, hℓ₁, hev⟩ := local_event hΩ h1γ' hγ' hε (e2.trans hε₀') (hband ε hε e2)
    (ϑ := 1 / 1024 / (2 * H)) (B := 2 / H) (by positivity) (by positivity)
  refine ⟨19, max 8 (Real.exp (max ℓ₀ ℓ₁ / H)), 1 / H, by norm_num,
    le_max_of_le_left (by norm_num), by positivity, fun ρ hρ m hm t ht htρ => ?_⟩
  have ht8 : 8 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hlt : max ℓ₀ ℓ₁ / H ≤ Real.log t :=
    (Real.le_log_iff_exp_le ht0).2 ((le_max_right _ _).trans ht)
  have hlt0 : 0 < Real.log t := Real.log_pos (by linarith)
  have hT : max ℓ₀ ℓ₁ ≤ H * Real.log t := by rwa [div_le_iff₀' hH0] at hlt
  have hTρ : H * Real.log t ≤ ρ := by
    have := (Real.log_le_iff_le_exp ht0).2 htρ
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hH0] at this
    linarith
  obtain ⟨K, hK, hK1, hK2⟩ := scale_choice (by positivity : 0 < H * Real.log t) hTρ
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set ℓ := ρ / K with hℓ
  have hm' : (m : ℝ) ≤ pc Ω ρ / γ := by linarith
  have h1 := hloc K ρ hK (by
    rw [← le_div_iff₀ hK0]; exact ((le_max_left _ _).trans hT).trans hK1) m hm'
  set lam := t ^ (1 + 1 / 512 : ℝ) / 8 with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_div_iff₀ (by norm_num), one_mul]
    calc (8 : ℝ) ≤ t ^ (1 : ℝ) := by rwa [Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have h2 := hev K ρ hK (by
    rw [← le_div_iff₀ hK0]; exact ((le_max_right _ _).trans hT).trans hK1) m hm' lam hlam1
  rw [← hℓ] at h1 h2
  have hE : Real.exp (-ξ * ℓ) ≤ t ^ (-2 : ℝ) := by
    rw [neg_mul]
    refine exp_le_rpow ht0 ?_
    calc 2 * Real.log t = ξ * (H * Real.log t) := by rw [hH]; field_simp
      _ ≤ _ := by gcongr
  have hE2 : Real.exp (-(2 / H) * ℓ) ≤ t ^ (-2 : ℝ) := by
    rw [neg_mul]
    refine exp_le_rpow ht0 ?_
    calc 2 * Real.log t = 2 / H * (H * Real.log t) := by field_simp
      _ ≤ _ := by gcongr
  have hE3 : t ^ (-(1 / 1024) : ℝ) ≤ Real.exp (-(1 / 1024 / (2 * H)) * ℓ) := by
    rw [neg_mul (1 / 1024 / (2 * H)) ℓ]
    refine rpow_le_exp ht0 ?_
    calc 1 / 1024 / (2 * H) * ℓ ≤ 1 / 1024 / (2 * H) * (2 * (H * Real.log t)) := by gcongr
      _ = _ := by field_simp
  have ht2 : t ^ (-2 : ℝ) ≤ t ^ (-1 - 1 / 512 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hlaminv : 2 / lam = 16 * t ^ (-1 - 1 / 512 : ℝ) := by
    rw [hlam, show (-1 - 1 / 512 : ℝ) = -(1 + 1 / 512) by norm_num, Real.rpow_neg ht0.le]
    field_simp; norm_num
  refine (measureReal_mono (s₂ := {z : Smp 2 m | wT (Qf Ω ρ) (range z.1) z.2 <
      (1 - C * ε) * wT (Qf Ω ((1 - ε) * ℓ)) (nearS K (1 / 2) (range z.1) z.2)
        (K • z.2) - Real.exp (-ξ * ℓ)} ∪
      {z : Smp 2 m | ¬ LocGood Ω ε (1 / 1024 / (2 * H)) lam ℓ
          (nearS K (1 / 2) (range z.1) z.2) (K • z.2) fun a => ∀ i, a ≤ ρ * ‖z.1 i - z.2‖})
      ?_ (measure_ne_top _ _)).trans ?_
  · rintro z ⟨hz1, hz2⟩
    by_contra hn
    simp only [mem_union, mem_setOf_eq, not_or, not_not, not_lt] at hn
    obtain ⟨hn1, hn2⟩ := hn
    have h3 := hn2.2 (t ^ (-(1 / 2) + 1 / 16 : ℝ)) (by positivity)
      (Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)) hz2
    set W := wT (Qf Ω ((1 - ε) * ℓ)) (nearS K (1 / 2) (range z.1) z.2) (K • z.2) with hW
    have hW0 : 0 ≤ W := wT_nonneg _ _ _
    have h4 : 4 / t ≤ W := (far_exponent ht1).trans (le_trans (by gcongr) h3)
    have h5 : t ^ (-2 : ℝ) ≤ 1 / t := by
      rw [one_div, ← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
    have h6 : 1 / 2 * W ≤ (1 - C * ε) * W := by gcongr
    have h7 : 4 / t = 4 * (1 / t) := by ring
    linarith
  · refine (measureReal_union_le _ _).trans ((add_le_add h1 h2).trans ?_)
    rw [hlaminv]
    linarith

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
