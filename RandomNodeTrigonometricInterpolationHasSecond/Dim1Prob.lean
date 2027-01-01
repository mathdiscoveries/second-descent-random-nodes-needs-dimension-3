/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Good

/-!
# Probability of the bad event (Section 16.6, Steps 2 and 3)

The exponents `θ_i` of the exponential statistics, their moments, and the probability that some node
violates the hypotheses of `noiseV_le_of_good`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Node

open MeasureTheory Filter Topology Set Dim1Strip
open scoped Classical Real ENNReal ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 1 → ℝ)}

/-- Choice of the constants `m_1`, `κ`, `c_6` of the written proof. -/
lemma exists_exponent_const {θ γ₂ : ℝ} (h : 2 / π * d1Integral θ < γ₂) :
    ∃ u₁ c₆ : ℝ, 0 < u₁ ∧ 0 < c₆ ∧ ∀ u, 0 ≤ u → u ≤ u₁ →
      2 / π * d1Integral θ * (Real.exp u - 1) ≤ γ₂ * ((1 - c₆) * u) := by
  have hI : 0 ≤ 2 / π * d1Integral θ := mul_nonneg (by positivity) (d1Integral_nonneg θ)
  have hγ : 0 < γ₂ := hI.trans_lt h
  set a := 2 / π * d1Integral θ / γ₂ with ha
  have ha0 : 0 ≤ a := div_nonneg hI hγ.le
  have ha1 : a < 1 := (div_lt_one hγ).2 h
  have hIa : 2 / π * d1Integral θ = γ₂ * a := by rw [ha]; field_simp
  refine ⟨min 1 ((1 - a) / 2), (1 - a) / 2, lt_min one_pos (by linarith), by linarith,
    fun u hu0 hu => ?_⟩
  have hu1 : u ≤ 1 := hu.trans (min_le_left _ _)
  have hu2 : u ≤ (1 - a) / 2 := hu.trans (min_le_right _ _)
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := u) (by rwa [abs_of_nonneg hu0])
  have h2 : Real.exp u - 1 ≤ u + u ^ 2 := by linarith [(abs_le.1 h1).2]
  rw [hIa, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2 ha0).trans ?_) hγ.le
  nlinarith [mul_nonneg hu0 (sub_nonneg.2 hu2), mul_nonneg (mul_nonneg hu0 hu0) (sub_pos.2 ha1).le]

/-- The exponent of a statistic with mean parameter `μ`. -/
lemma exists_exponent {θ γ₂ u₁ c₆ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hγ : 0 < γ₂) (hu₁ : 0 < u₁)
    (hc₆ : 0 < c₆)
    (hu : ∀ u, 0 ≤ u → u ≤ u₁ → 2 / π * d1Integral θ * (Real.exp u - 1) ≤ γ₂ * ((1 - c₆) * u))
    {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ θ', 0 < θ' ∧ θ' ≤ θ ∧ ∀ (q M w₀ : ℝ), 0 ≤ q → 0 ≤ w₀ → q * γ₂ ≤ M → θ * w₀ ≤ c₆ * u₁ * M →
      q * (2 / π * d1Integral θ' * (Real.exp (θ' * μ) - 1)) - θ' * (M * μ + w₀) ≤ -(θ * w₀) := by
  have key : ∀ u q M : ℝ, 0 ≤ u → u ≤ u₁ → 0 ≤ q → q * γ₂ ≤ M →
      q * (2 / π * d1Integral θ * (Real.exp u - 1)) ≤ M * ((1 - c₆) * u) := fun u q M h0 h1 hq hM => by
    have h2 := hu u h0 h1
    have h3 : 0 ≤ (1 - c₆) * u := by
      have : 0 ≤ 2 / π * d1Integral θ * (Real.exp u - 1) :=
        mul_nonneg (mul_nonneg (by positivity) (d1Integral_nonneg θ))
          (sub_nonneg.2 (Real.one_le_exp h0))
      exact nonneg_of_mul_nonneg_right (this.trans h2) hγ
    calc _ ≤ q * (γ₂ * ((1 - c₆) * u)) := mul_le_mul_of_nonneg_left h2 hq
      _ = q * γ₂ * ((1 - c₆) * u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hM h3
  rcases le_or_gt (θ * μ) u₁ with h | h
  · refine ⟨θ, hθ0, le_rfl, fun q M w₀ hq hw hM _ => ?_⟩
    have h1 := key (θ * μ) q M (by positivity) h hq hM
    have hM0 : 0 ≤ M := (mul_nonneg hq hγ.le).trans hM
    nlinarith [mul_nonneg (mul_nonneg hM0 hc₆.le) (mul_nonneg hθ0.le hμ)]
  · have hμ0 : 0 < μ := by
      rcases hμ.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero] at h; linarith
      · exact h0
    have hle : u₁ / μ ≤ θ := (div_le_iff₀ hμ0).2 h.le
    refine ⟨u₁ / μ, by positivity, hle, fun q M w₀ hq hw hM hMw => ?_⟩
    have e : u₁ / μ * μ = u₁ := div_mul_cancel₀ _ hμ0.ne'
    have h1 := key u₁ q M hu₁.le le_rfl hq hM
    have h2 : d1Integral (u₁ / μ) ≤ d1Integral θ :=
      d1Integral_strictMonoOn.monotoneOn (hle.trans_lt hθ1) hθ1 hle
    have h3 : q * (2 / π * d1Integral (u₁ / μ) * (Real.exp u₁ - 1)) ≤
        q * (2 / π * d1Integral θ * (Real.exp u₁ - 1)) := by
      have : 0 ≤ Real.exp u₁ - 1 := sub_nonneg.2 (Real.one_le_exp hu₁.le)
      gcongr
    have h4 : 0 ≤ u₁ / μ * w₀ := by positivity
    have h5 : u₁ / μ * (M * μ + w₀) = M * u₁ + u₁ / μ * w₀ := by
      rw [mul_add, mul_left_comm, e]
    rw [e, h5]
    linarith

lemma lintegral_exp_shift_le {K : ℕ} (hK : 1 ≤ K) {G : UnitAddCircle → ℝ} (hG : Measurable G)
    {θ μ M w₀ θ₁ : ℝ} (hθ0 : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hGe : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * G x)) ≤
      ENNReal.ofReal (1 + 2 / π * d1Integral θ * (Real.exp (θ * μ) - 1))) {k : ℕ}
    (h : (k : ℝ) / K * (2 / π * d1Integral θ * (Real.exp (θ * μ) - 1)) - θ * (M * μ + w₀) ≤ θ₁)
    (y : Tor 1) :
    ∫⁻ z : Fin k → Tor 1, ENNReal.ofReal (Real.exp (θ * (st K G z y - M * μ - w₀))) ≤
      ENNReal.ofReal (Real.exp θ₁) := by
  have h1 : ∀ z : Fin k → Tor 1, ENNReal.ofReal (Real.exp (θ * (st K G z y - M * μ - w₀))) =
      ENNReal.ofReal (Real.exp (-(θ * (M * μ + w₀)))) *
        ENNReal.ofReal (Real.exp (θ * st K G z y)) := fun z => by
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2; ring
  simp_rw [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_exp_st_le hK hG hθ0 hμ hGe y) _).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))

lemma card_nearI_eq (K : ℕ) {k : ℕ} (z : Fin k → Tor 1) (y : Tor 1) :
    ((nearI K z y).card : ℝ) = st K (fun _ => 1) z y := by simp [st]

/-- The probability of the bad event, for one number `k + 1` of nodes. -/
theorem prob_bad_le (hΩ : IsBody Ω) {k K : ℕ} {ρ B T e₁ e₂ w₀ : ℝ} {N M : ℕ}
    (hk : k + 1 ≤ pc Ω ρ) {G : Fin N → UnitAddCircle → ℝ} (hG : ∀ i, Measurable (G i))
    {μ θ : Fin N → ℝ} (he₂ : 0 ≤ e₂)
    (hgood : ∀ x : Fin (k + 1) → Tor 1, (gram Ω ρ x).det ≠ 0 →
      (∀ j, (nearI K (oth x j) (x j)).card ≤ M) →
      ∑ j, ∑ i, Real.exp (θ i * (st K (G i) (oth x j) (x j) - M * μ i - w₀)) ≤ 1 →
      noiseV Ω ρ x ≤ B)
    (hT : T ≤ M + 1)
    (hc : ∀ y : Tor 1, volume.real {z : Fin k → Tor 1 | T < (nearI K z y).card + 1} ≤ e₁)
    (hm : ∀ i (y : Tor 1), ∫⁻ z : Fin k → Tor 1,
      ENNReal.ofReal (Real.exp (θ i * (st K (G i) z y - M * μ i - w₀))) ≤ ENNReal.ofReal e₂) :
    volume {x : Fin (k + 1) → Tor 1 | B < noiseV Ω ρ x} ≤
      ENNReal.ofReal ((k + 1) * e₁ + (k + 1) * (N * e₂)) := by
  have he₁ : 0 ≤ e₁ := measureReal_nonneg.trans (hc 0)
  let D : Set (Fin (k + 1) → Tor 1) := {x | (gram Ω ρ x).det = 0}
  let F : Fin (k + 1) → Set (Fin (k + 1) → Tor 1) := fun j =>
    {x | T < (nearI K (oth x j) (x j)).card + 1}
  let a : (Fin (k + 1) → Tor 1) → ℝ≥0∞ := fun x => ∑ j, ∑ i,
    ENNReal.ofReal (Real.exp (θ i * (st K (G i) (oth x j) (x j) - M * μ i - w₀)))
  have hoth : ∀ j, Measurable fun x : Fin (k + 1) → Tor 1 => (oth x j, x j) := fun j =>
    (measurable_pi_iff.2 fun i => measurable_pi_apply _).prodMk (measurable_pi_apply j)
  have hsub : {x | B < noiseV Ω ρ x} ⊆ D ∪ (⋃ j, F j) ∪ {x | 1 ≤ a x} := fun x hx => by
    by_contra hnot
    simp only [mem_union, mem_iUnion, not_or, not_exists] at hnot
    obtain ⟨⟨h1, h2⟩, h3⟩ := hnot
    refine absurd (hgood x h1 (fun j => ?_) ?_) (not_le.2 hx)
    · have h4 : ((nearI K (oth x j) (x j)).card : ℝ) + 1 ≤ T := not_lt.1 (h2 j)
      have h5 : ((nearI K (oth x j) (x j)).card : ℝ) ≤ M := by linarith
      exact_mod_cast h5
    · have h4 : a x < 1 := not_le.1 h3
      have h5 : a x = ENNReal.ofReal (∑ j, ∑ i,
          Real.exp (θ i * (st K (G i) (oth x j) (x j) - M * μ i - w₀))) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun i _ => Real.exp_nonneg _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => Real.exp_nonneg _]
      rw [h5, ← ENNReal.ofReal_one] at h4
      exact ((ENNReal.ofReal_lt_ofReal_iff one_pos).1 h4).le
  have hD : volume D = 0 := by
    have := ae_gram_det_ne_zero hΩ ρ hk
    rw [ae_iff] at this; simpa [D] using this
  have hF : ∀ j, volume (F j) ≤ ENNReal.ofReal e₁ := fun j => by
    let s : Set ((Fin k → Tor 1) × Tor 1) := {p | T < (nearI K p.1 p.2).card + 1}
    have hs : MeasurableSet s := by
      simp only [s, card_nearI_eq]
      exact measurableSet_lt measurable_const
        ((measurable_st K (G := fun _ => 1) measurable_const).add_const 1)
    have h1 := lintegral_cond_le j (h := s.indicator 1) (measurable_one.indicator hs)
      (C := ENNReal.ofReal e₁) fun y => by
        have : ∀ z : Fin k → Tor 1, s.indicator (1 : (Fin k → Tor 1) × Tor 1 → ℝ≥0∞) (z, y) =
          {z : Fin k → Tor 1 | T < (nearI K z y).card + 1}.indicator 1 z := fun z => rfl
        simp_rw [this]
        have hs' : MeasurableSet {z : Fin k → Tor 1 | T < (nearI K z y).card + 1} :=
          measurable_prodMk_right hs
        rw [lintegral_indicator_one hs']
        haveI : IsFiniteMeasure (volume : Measure (Fin k → Tor 1)) :=
          ⟨by rw [volume_nodes_univ_eq_one]; exact ENNReal.one_lt_top⟩
        exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) he₁).2 (hc y)
    refine le_trans (le_of_eq ?_) h1
    exact (lintegral_indicator_one (hoth j hs)).symm
  have ha : volume {x | 1 ≤ a x} ≤ ENNReal.ofReal ((k + 1) * (N * e₂)) := by
    have hmeas : ∀ j i, Measurable fun x : Fin (k + 1) → Tor 1 =>
        ENNReal.ofReal (Real.exp (θ i * (st K (G i) (oth x j) (x j) - M * μ i - w₀))) :=
      fun j i => by
        have h1 := (measurable_st K (hG i) (m := k)).comp (hoth j)
        exact (Real.measurable_exp.comp (((h1.sub_const _).sub_const _).const_mul _)).ennreal_ofReal
    have h1 : ∫⁻ x, a x ≤ ∑ _j : Fin (k + 1), ∑ _i : Fin N, ENNReal.ofReal e₂ := by
      simp only [a]
      rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun i _ => hmeas j i]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [lintegral_finsetSum _ fun i _ => hmeas j i]
      refine Finset.sum_le_sum fun i _ => ?_
      refine lintegral_cond_le j (h := fun p => ENNReal.ofReal
        (Real.exp (θ i * (st K (G i) p.1 p.2 - M * μ i - w₀)))) ?_ (hm i)
      have h1 := measurable_st K (hG i) (m := k)
      exact (Real.measurable_exp.comp (((h1.sub_const _).sub_const _).const_mul _)).ennreal_ofReal
    have h2 := mul_meas_ge_le_lintegral₀ (μ := volume)
      (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun i _ => hmeas j i).aemeasurable
      (1 : ℝ≥0∞) (f := a)
    rw [one_mul] at h2
    refine (h2.trans h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    congr 1
    rw [← Nat.cast_succ, ENNReal.ofReal_natCast]
  calc volume {x | B < noiseV Ω ρ x} ≤ volume (D ∪ (⋃ j, F j) ∪ {x | 1 ≤ a x}) :=
        measure_mono hsub
    _ ≤ volume D + volume (⋃ j, F j) + volume {x | 1 ≤ a x} :=
        (measure_union_le _ _).trans (by gcongr; exact measure_union_le _ _)
    _ ≤ 0 + ENNReal.ofReal ((k + 1) * e₁) + ENNReal.ofReal ((k + 1) * (N * e₂)) := by
        gcongr
        · exact hD.le
        · refine (measure_iUnion_fintype_le _ _).trans
            ((Finset.sum_le_sum fun j _ => hF j).trans (le_of_eq ?_))
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (by positivity), ← Nat.cast_succ, ENNReal.ofReal_natCast]
    _ = _ := by rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity)]

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Node
