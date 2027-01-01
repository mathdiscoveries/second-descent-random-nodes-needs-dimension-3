/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Palm

/-!
# The tail of the reciprocal residual in the plane (Proposition 23)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

/-- The constant `K_* = π (|Ω|/γ) E[(det q_γ)^{-1/2}]` of the tail. -/
def KK (Ω : Set (Fin 2 → ℝ)) (γ : ℝ) : ℝ :=
  (volume Ω).toReal / γ * (Real.pi * (limI Ω γ).toReal)

lemma KK_nonneg (Ω : Set (Fin 2 → ℝ)) {γ : ℝ} (hγ : 0 < γ) : 0 ≤ KK Ω γ := by
  unfold KK
  have := div_nonneg (ENNReal.toReal_nonneg (a := volume Ω)) hγ.le
  have := ENNReal.toReal_nonneg (a := limI Ω γ)
  positivity

/-- A constant times a negative power is eventually small. -/
lemma rpow_small (C : ℝ) {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, C * t ^ (-p) ≤ ε := by
  have h : Tendsto (fun t : ℝ => C * t ^ (-p)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hp).const_mul C
  exact h.eventually_le_const hε

lemma eventually_forall_ge {P : ℝ → Prop} (h : ∀ᶠ t in atTop, P t) :
    ∃ t₁ : ℝ, 1 ≤ t₁ ∧ ∀ t, t₁ ≤ t → P t := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  exact ⟨max 1 a, le_max_left _ _, fun t ht => ha t ((le_max_right _ _).trans ht)⟩

/-- **Proposition 23 (i), (ii).** -/
lemma tail_upper (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {η : ℝ} (hη : 0 < η) :
    ∃ t₁ : ℝ, 1 ≤ t₁ ∧ ∀ (ρ : ℕ → ℝ) (m : ℕ → ℕ), Reg Ω γ ρ m → ∀ᶠ j in atTop,
      ∀ t : ℝ, t₁ ≤ t → t ≤ ((m j : ℝ) + 1) ^ 2 →
        volume.real {z : Smp 2 (m j) | wT (Qf Ω (ρ j)) (range z.1) z.2 < 1 / t} ≤
          (KK Ω γ + η) / t := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C, t₀, c, hC, ht₀, hc, hF⟩ := planar_tail_far hΩ (mid_gt hγ)
  obtain ⟨C₁, hC₁, hT₁⟩ := taylor_wT hΩ
  obtain ⟨c', hc', hU⟩ := upper_mean hΩ hγ
  set lam := (volume Ω).toReal / γ with hlam
  have hlam0 : 0 < lam := div_pos (vol_pos hΩ) hγ0
  set I := (limI Ω γ).toReal with hI
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  obtain ⟨ε, hε, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧
      ε + (lam + ε) * (Real.pi * (1 + ε) ^ 2 * (I + ε)) ≤ KK Ω γ + η := by
    have h1 : Tendsto (fun ε : ℝ => ε + (lam + ε) * (Real.pi * (1 + ε) ^ 2 * (I + ε))) (𝓝[>] 0)
        (𝓝 (KK Ω γ)) := by
      have : ContinuousAt (fun ε : ℝ => ε + (lam + ε) * (Real.pi * (1 + ε) ^ 2 * (I + ε))) 0 := by
        fun_prop
      have h2 := this.tendsto
      simp only [add_zero, zero_add, one_pow, mul_one] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, h2, h3⟩ := ((h1.eventually_le_const (show KK Ω γ < KK Ω γ + η by linarith)).and
      self_mem_nhdsWithin).exists
    exact ⟨ε, h3, h2⟩
  obtain ⟨t₁, ht₁, hs⟩ := eventually_forall_ge
    ((rpow_small C (p := 1 / 512) (by norm_num) hε).and
      ((rpow_small C₁ (p := 3 / 8) (by norm_num) hε).and (eventually_ge_atTop t₀)))
  refine ⟨t₁, ht₁, fun ρ m hr => ?_⟩
  have hmt := hr.m_top hΩ hγ0
  have hpred : ∀ᶠ j in atTop, m j = (m j - 1) + 1 := by
    filter_upwards [hmt.eventually_ge_atTop 1] with j hj; omega
  have hr' := hr.pred hpred
  filter_upwards [hr.count hΩ hγ, hr.top.eventually_ge_atTop 1, hr.exp_large hΩ hγ0 1 hc,
    hr.exp_large hΩ hγ0 2 hc', hU ε hε ρ _ hr', hpred,
    hr.dens.eventually_le_const (show lam < lam + ε by linarith)] with j h1 h2 h3 h4 h5 h6 h7
  intro t ht htn
  obtain ⟨M, hM⟩ : ∃ M, M = m j - 1 := ⟨_, rfl⟩
  rw [← hM] at h5 h6
  have hρ : 0 < ρ j := by linarith
  have ht0 : 0 < t := by linarith
  have ht1 : 1 ≤ t := ht₁.trans ht
  obtain ⟨hs1, hs2, hs3⟩ := hs t ht
  have hfar := hF (ρ j) h2 (m j) h1 t hs3 (by linarith)
  set a : ℝ := t ^ (-(1 / 2) + 1 / 16 : ℝ) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos ht0 _
  have hnear := near_prob_upper hρ hC₁ (hT₁ (ρ j) hρ).2 ht0 ha0 M
  set s := √(1 / t) + C₁ * a ^ 2 with hsd
  -- the size of `s`
  have hst : √(1 / t) = t ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
  have ha2 : a ^ 2 = t ^ (-(1 / 2) : ℝ) * t ^ (-(3 / 8) : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
    norm_num
  have hs_le : s ≤ √(1 / t) * (1 + ε) := by
    rw [hsd, ha2, hst]
    have : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht0.le _
    nlinarith
  have hs0 : 0 < s := by positivity
  have hs_ge : √(1 / t) ≤ s := by rw [hsd]; linarith [mul_nonneg hC₁.le (sq_nonneg a)]
  have hsq : s ^ 2 ≤ 1 / t * (1 + ε) ^ 2 := by
    calc s ^ 2 ≤ (√(1 / t) * (1 + ε)) ^ 2 := pow_le_pow_left₀ hs0.le hs_le 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hsq' : 1 / t ≤ s ^ 2 := by
    calc 1 / t = √(1 / t) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs_ge 2
  have ha1 : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1 (by norm_num)
  have hH : 4 * a ^ 2 / (Real.pi * s ^ 2) ≤ Real.exp (c' * ρ j) := by
    refine le_trans ?_ h4
    have e1 : 4 * a ^ 2 / (Real.pi * s ^ 2) ≤ 4 * 1 / (2 * (1 / t)) := by
      gcongr
      · exact pow_le_one₀ ha0.le ha1
      · exact Real.two_le_pi
    refine e1.trans ?_
    have e2 : 4 * 1 / (2 * (1 / t)) = 2 * t := by field_simp; norm_num
    rw [e2]; linarith
  have hJ := h5 _ (show 0 < 4 * a ^ 2 / (Real.pi * s ^ 2) by positivity) hH
  set J := ∫ w : Smp 2 M, tr (4 * a ^ 2 / (Real.pi * s ^ 2)) √(detS Ω (ρ j) w) with hJd
  have hJ0 : 0 ≤ J := integral_nonneg fun w => (tr_pos (by positivity) _).le
  have hcount : ((M : ℝ) + 1) * (ρ j ^ 2)⁻¹ ≤ lam + ε := by
    have : ((M : ℝ) + 1) = m j := by rw [h6]; push_cast; ring
    rw [this, ← div_eq_mul_inv]; exact h7
  have hnear' : volume.real {z : Smp 2 (m j) | wT (Qf Ω (ρ j)) (range z.1) z.2 < 1 / t ∧
        ∃ i, ρ j * ‖z.1 i - z.2‖ < a} ≤ (lam + ε) * (Real.pi * (1 + ε) ^ 2 * (I + ε)) / t := by
    rw [h6]
    refine hnear.trans ?_
    calc _ = (((M : ℝ) + 1) * (ρ j ^ 2)⁻¹) * (Real.pi * s ^ 2 * J) := by ring
      _ ≤ (lam + ε) * (Real.pi * (1 / t * (1 + ε) ^ 2) * (I + ε)) := by gcongr
      _ = _ := by ring
  have hsplit : {z : Smp 2 (m j) | wT (Qf Ω (ρ j)) (range z.1) z.2 < 1 / t} ⊆
      {z : Smp 2 (m j) | wT (Qf Ω (ρ j)) (range z.1) z.2 < 1 / t ∧
        ∀ i, a ≤ ρ j * ‖z.1 i - z.2‖} ∪
      {z : Smp 2 (m j) | wT (Qf Ω (ρ j)) (range z.1) z.2 < 1 / t ∧
        ∃ i, ρ j * ‖z.1 i - z.2‖ < a} := by
    intro z hz
    by_cases h : ∃ i, ρ j * ‖z.1 i - z.2‖ < a
    · exact Or.inr ⟨hz, h⟩
    · exact Or.inl ⟨hz, fun i => not_lt.1 fun hi => h ⟨i, hi⟩⟩
  have hpow : C * t ^ (-1 - 1 / 512 : ℝ) ≤ ε / t := by
    have : t ^ (-1 - 1 / 512 : ℝ) = t ^ (-(1 / 512) : ℝ) / t := by
      rw [show (-1 - 1 / 512 : ℝ) = -(1 / 512) - 1 by ring, Real.rpow_sub_one ht0.ne']
    rw [this, ← mul_div_assoc]
    gcongr
  calc _ ≤ _ := (measureReal_mono hsplit).trans (measureReal_union_le _ _)
    _ ≤ ε / t + (lam + ε) * (Real.pi * (1 + ε) ^ 2 * (I + ε)) / t :=
        add_le_add (hfar.trans hpow) hnear'
    _ ≤ _ := by rw [← add_div]; gcongr

/-- **Proposition 23 (iii).** -/
lemma tail_lower (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, ∃ t₁ : ℝ, 1 ≤ t₁ ∧ ∀ (ρ : ℕ → ℝ) (m : ℕ → ℕ), Reg Ω γ ρ m → ∀ᶠ j in atTop,
      ∀ t : ℝ, t₁ ≤ t → (KK Ω γ - η) / t ≤
        volume.real {z : Smp 2 (m j) |
          wT (Qf Ω (ρ j)) (locS (ρ j) L (range z.1) z.2) z.2 < 1 / t} := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C₁, hC₁, hT₁⟩ := taylor_wT hΩ
  set lam := (volume Ω).toReal / γ with hlam
  have hlam0 : 0 < lam := div_pos (vol_pos hΩ) hγ0
  set I := (limI Ω γ).toReal with hI
  have hI0 : 0 ≤ I := ENNReal.toReal_nonneg
  obtain ⟨ε, hε, hε1, hεl, hεK⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < lam ∧
      KK Ω γ - η ≤ (lam - ε) * (Real.pi * (1 - ε) ^ 2 * max (I - ε) 0) - ε := by
    have h1 : Tendsto (fun ε : ℝ => (lam - ε) * (Real.pi * (1 - ε) ^ 2 * max (I - ε) 0) - ε)
        (𝓝[>] 0) (𝓝 (KK Ω γ)) := by
      have : ContinuousAt (fun ε : ℝ =>
          (lam - ε) * (Real.pi * (1 - ε) ^ 2 * max (I - ε) 0) - ε) 0 := by fun_prop
      have h2 := this.tendsto
      simp only [sub_zero, one_pow, mul_one, max_eq_left hI0] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have hlt : ∀ b : ℝ, 0 < b → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < b := fun b hb =>
      (eventually_lt_nhds hb).filter_mono nhdsWithin_le_nhds
    obtain ⟨ε, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := (((h1.eventually_const_le
      (show KK Ω γ - η < KK Ω γ by linarith)).and self_mem_nhdsWithin).and
        (hlt 1 one_pos)).and (hlt lam hlam0) |>.exists
    exact ⟨ε, h3, h4, h5, h2⟩
  obtain ⟨δ, hδ, L, hL⟩ := lower_mean hΩ hγ hε
  set A := C₁ / δ with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨t₁, ht₁, hs⟩ := eventually_forall_ge
    ((rpow_small (A * C₁) (p := 1 / 2) (by norm_num) hε).and
      ((rpow_small (4 * A) (p := 1) one_pos one_pos).and
        (rpow_small ((lam + 1) ^ 2 * 16 * A ^ 2) (p := 1) one_pos hε)))
  refine ⟨L + 1, t₁, ht₁, fun ρ m hr => ?_⟩
  have hmt := hr.m_top hΩ hγ0
  have hpred : ∀ᶠ j in atTop, m j = (m j - 1) + 1 := by
    filter_upwards [hmt.eventually_ge_atTop 1] with j hj; omega
  have hr' := hr.pred hpred
  filter_upwards [hr.top.eventually_ge_atTop (2 * (L + 1 : ℝ)), hL ρ _ hr', hpred,
    hr.dens.eventually_const_le (show lam - ε < lam by linarith),
    hr.dens.eventually_le_const (show lam < lam + 1 by linarith)] with j h1 h2 h3 h4 h5
  intro t ht
  obtain ⟨M, hM⟩ : ∃ M, M = m j - 1 := ⟨_, rfl⟩
  rw [← hM] at h2 h3
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hρ : 0 < ρ j := by linarith
  have ht0 : 0 < t := by linarith
  obtain ⟨hs1, hs2, hs3⟩ := hs t ht
  rw [Real.rpow_neg_one] at hs2 hs3
  set r := √(A * (1 / t)) with hrd
  have hr0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrsq : r ^ 2 = A * (1 / t) := Real.sq_sqrt (by positivity)
  have hr2 : r ≤ 1 / 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    rw [hrsq, one_div]; linarith
  have hst : √(1 / t) = t ^ (-(1 / 2) : ℝ) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]
  have hsge : √(1 / t) * (1 - ε) ≤ √(1 / t) - C₁ * r ^ 2 := by
    have e1 : C₁ * r ^ 2 = √(1 / t) * (A * C₁ * √(1 / t)) := by
      rw [hrsq]
      have := Real.mul_self_sqrt (show 0 ≤ 1 / t by positivity)
      linear_combination (-(A * C₁)) * this
    rw [e1]
    have : A * C₁ * √(1 / t) ≤ ε := by rw [hst]; exact hs1
    have h0 := Real.sqrt_nonneg (1 / t)
    nlinarith
  have hsge0 : 0 ≤ √(1 / t) * (1 - ε) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
  have hlow := near_prob_lower h1 hC₁ hδ (hT₁ (ρ j) hρ).1 (hT₁ (ρ j) hρ).2 ht0 hr0 hr2 hrsq
    (hsge0.trans hsge) M
  rw [h3]
  refine le_trans ?_ hlow
  set J := ∫ w : Smp 2 M, lowφ δ (detL Ω (ρ j) L w) with hJd
  have hJ : max (I - ε) 0 ≤ J :=
    max_le h2 (integral_nonneg fun w => lowφ_nonneg hδ _)
  have hcast : ((M : ℝ) + 1) = m j := by rw [h3]; push_cast; ring
  have hsq : 1 / t * (1 - ε) ^ 2 ≤ (√(1 / t) - C₁ * r ^ 2) ^ 2 := by
    calc 1 / t * (1 - ε) ^ 2 = (√(1 / t) * (1 - ε)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ _ := pow_le_pow_left₀ hsge0 hsge 2
  have hmain : (lam - ε) * (Real.pi * (1 - ε) ^ 2 * max (I - ε) 0) / t ≤
      ((M : ℝ) + 1) * ((ρ j ^ 2)⁻¹ * (Real.pi * (√(1 / t) - C₁ * r ^ 2) ^ 2 * J)) := by
    calc _ = (lam - ε) * (Real.pi * (1 / t * (1 - ε) ^ 2) * max (I - ε) 0) := by ring
      _ ≤ ((m j : ℝ) / ρ j ^ 2) * (Real.pi * (√(1 / t) - C₁ * r ^ 2) ^ 2 * J) := by
          have : 0 ≤ lam - ε := by linarith
          gcongr
      _ = _ := by rw [hcast]; ring
  have herr : ((M : ℝ) + 1) ^ 2 * ((2 * (r / ρ j)) ^ 2) ^ 2 ≤ ε / t := by
    have e1 : ((M : ℝ) + 1) ^ 2 * ((2 * (r / ρ j)) ^ 2) ^ 2 =
        ((m j : ℝ) / ρ j ^ 2) ^ 2 * 16 * (r ^ 2) ^ 2 := by
      rw [hcast]; field_simp; norm_num
    rw [e1, hrsq]
    calc _ ≤ (lam + 1) ^ 2 * 16 * (A * (1 / t)) ^ 2 := by gcongr
      _ = ((lam + 1) ^ 2 * 16 * A ^ 2 * t⁻¹) / t := by field_simp
      _ ≤ ε / t := by gcongr
  calc (KK Ω γ - η) / t ≤ ((lam - ε) * (Real.pi * (1 - ε) ^ 2 * max (I - ε) 0) - ε) / t := by
        gcongr
    _ = (lam - ε) * (Real.pi * (1 - ε) ^ 2 * max (I - ε) 0) / t - ε / t := sub_div _ _ _
    _ ≤ _ := sub_le_sub hmain herr

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
