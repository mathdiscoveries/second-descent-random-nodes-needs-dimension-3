/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth comparisons for the chain argument
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open Filter Topology Set

noncomputable section

namespace Chain

lemma ev_poly_le_exp (D k : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ ρ : ℝ in atTop, D * ρ ^ k ≤ Real.exp (b * ρ ^ a) := by
  have h1 := (isLittleO_rpow_exp_pos_mul_atTop (k / a) hb).comp_tendsto (tendsto_rpow_atTop ha)
  have hD : 0 < 1 / (|D| + 1) := by positivity
  filter_upwards [h1.bound hD, eventually_ge_atTop 0] with ρ hρ h0
  simp only [Function.comp_apply] at hρ
  rw [← Real.rpow_mul h0, mul_div_cancel₀ _ ha.ne', Real.norm_of_nonneg (Real.rpow_nonneg h0 _),
    Real.norm_of_nonneg (Real.exp_pos _).le, div_mul_eq_mul_div, one_mul,
    le_div_iff₀ (by positivity)] at hρ
  have h2 : 0 ≤ ρ ^ k := Real.rpow_nonneg h0 _
  nlinarith [le_abs_self D]

lemma ev_poly_le_exp_one (D k : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ ρ : ℝ in atTop, D * ρ ^ k ≤ Real.exp (b * ρ) := by
  simpa using ev_poly_le_exp D k one_pos hb

lemma ev_log_le (D : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ρ : ℝ in atTop, D * Real.log ρ ≤ ρ ^ a := by
  have hD : 0 < 1 / (|D| + 1) := by positivity
  filter_upwards [(isLittleO_log_rpow_atTop ha).bound hD, eventually_ge_atTop 1] with ρ hρ h1
  have h2 : 0 ≤ Real.log ρ := Real.log_nonneg h1
  rw [Real.norm_of_nonneg h2, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
    div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hρ
  nlinarith [le_abs_self D]

lemma ev_rpow_le (D : ℝ) {a b : ℝ} (hab : a < b) :
    ∀ᶠ ρ : ℝ in atTop, D * ρ ^ a ≤ ρ ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.2 hab)).eventually_ge_atTop D,
    eventually_ge_atTop 1] with ρ hρ h1
  have h2 : 0 < ρ := by linarith
  calc D * ρ ^ a ≤ ρ ^ (b - a) * ρ ^ a := by gcongr
    _ = ρ ^ b := by rw [← Real.rpow_add h2]; congr 1; ring

lemma le_cellN (d : ℕ) (ρ : ℝ) : ρ ^ (1 / (16 * (d : ℝ))) ≤ cellN d ρ := Nat.le_ceil _

lemma cellN_le (d : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ) : (cellN d ρ : ℝ) ≤ 2 * ρ ^ (1 / (16 * (d : ℝ))) := by
  have h1 : 1 ≤ ρ ^ (1 / (16 * (d : ℝ))) := Real.one_le_rpow hρ (by positivity)
  have h2 := (Nat.ceil_lt_add_one (zero_le_one.trans h1)).le
  rw [cellN]; linarith

lemma one_le_cellN (d : ℕ) {ρ : ℝ} (hρ : 1 ≤ ρ) : 1 ≤ cellN d ρ := by
  have h1 : 1 ≤ ρ ^ (1 / (16 * (d : ℝ))) := Real.one_le_rpow hρ (by positivity)
  exact_mod_cast h1.trans (le_cellN d ρ)

lemma ev_cellN_le {d : ℕ} (hd : 1 ≤ d) : ∀ᶠ ρ : ℝ in atTop, (cellN d ρ : ℝ) ≤ ρ := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha : 1 / (16 * (d : ℝ)) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  filter_upwards [ev_rpow_le 2 ha, eventually_ge_atTop 1] with ρ h1 h2
  rw [Real.rpow_one] at h1
  exact (cellN_le d h2).trans h1

/-- The number of deleted points tends to infinity and is of order `ρ / log ρ`. -/
lemma ev_floor {κ : ℝ} (hκ : 0 < κ) : ∀ᶠ ρ : ℝ in atTop,
    1 ≤ ⌊κ * ρ / Real.log ρ⌋₊ ∧ κ * ρ / Real.log ρ ≤ 2 * ⌊κ * ρ / Real.log ρ⌋₊ := by
  filter_upwards [ev_log_le (1 / κ) one_pos, eventually_gt_atTop 1] with ρ h1 h2
  have hL : 0 < Real.log ρ := Real.log_pos h2
  rw [Real.rpow_one, div_mul_eq_mul_div, one_mul, div_le_iff₀ hκ] at h1
  have h3 : 1 ≤ κ * ρ / Real.log ρ := (one_le_div hL).2 (by linarith)
  have h4 : 1 ≤ ⌊κ * ρ / Real.log ρ⌋₊ := Nat.le_floor (by simpa using h3)
  refine ⟨h4, ?_⟩
  have h5 := Nat.lt_floor_add_one (κ * ρ / Real.log ρ)
  have h6 : (1 : ℝ) ≤ ⌊κ * ρ / Real.log ρ⌋₊ := by exact_mod_cast h4
  linarith

/-- The arithmetic at the end of the proof of Proposition 7. -/
lemma ev_chain {d : ℕ} (hd : 1 ≤ d) {ζ κ B A c C : ℝ} (hζ : 0 < ζ) (hκ : 0 < κ)
    (hA : 0 < A) (hc : 0 < c) (hC : 0 < C) : ∀ᶠ ρ : ℝ in atTop,
      Real.exp (-ζ * ρ) ≤ 1 / 8 ∧
      16 * (A * ρ ^ d) ^ 2 * Real.exp (-ζ * ρ + ρ / cellN d ρ) < 1 ∧
      (A * ρ ^ d * (C * (16 * (A * ρ ^ d) ^ 2 * Real.exp (-ζ * ρ + ρ / cellN d ρ)) ^
        (c * (cellN d ρ / ρ)))) ^ ⌊κ * ρ / Real.log ρ⌋₊ ≤ Real.exp (-B * ρ) := by
  set a : ℝ := 1 / (16 * (d : ℝ)) with ha
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ha0 : 0 < a := by positivity
  filter_upwards [ev_poly_le_exp_one 8 0 hζ,
    ev_poly_le_exp_one (32 * A ^ 2) (2 * d) (show 0 < ζ / 4 by positivity),
    ev_poly_le_exp (A * C) d ha0 (show 0 < c * ζ / 4 by positivity),
    (tendsto_rpow_atTop ha0).eventually_ge_atTop (4 / ζ),
    ev_log_le (8 * B / (κ * (c * ζ))) ha0, ev_floor hκ, eventually_gt_atTop 1]
    with ρ h1 h2 h3 h4 h5 h6 h7
  have hρ : 0 < ρ := by linarith
  have hL : 0 < Real.log ρ := Real.log_pos h7
  set N : ℝ := (cellN d ρ : ℝ) with hN
  have hNa : ρ ^ a ≤ N := le_cellN d ρ
  have hNζ : 4 / ζ ≤ N := h4.trans hNa
  have hN0 : 0 < N := lt_of_lt_of_le (by positivity) hNζ
  have hrN : ρ / N ≤ ζ / 4 * ρ := by
    rw [div_le_iff₀ hN0]
    have h8 : 1 ≤ ζ / 4 * N := by
      have := mul_le_mul_of_nonneg_left hNζ (show 0 ≤ ζ / 4 by positivity)
      have h9 : ζ / 4 * (4 / ζ) = 1 := by field_simp
      linarith
    nlinarith
  set σ := 16 * (A * ρ ^ d) ^ 2 * Real.exp (-ζ * ρ + ρ / N) with hσ
  have hσ0 : 0 < σ := by positivity
  have hσ2 : 2 * σ ≤ Real.exp (-(ζ / 2 * ρ)) := by
    have h8 : (32 * A ^ 2) * ρ ^ (2 * (d : ℝ)) = 2 * (16 * (A * ρ ^ d) ^ 2) := by
      have : ρ ^ (2 * (d : ℝ)) = (ρ ^ d) ^ 2 := by
        rw [← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
      rw [this]; ring
    rw [h8] at h2
    calc 2 * σ = 2 * (16 * (A * ρ ^ d) ^ 2) * Real.exp (-ζ * ρ + ρ / N) := by rw [hσ]; ring
      _ ≤ Real.exp (ζ / 4 * ρ) * Real.exp (-ζ * ρ + ζ / 4 * ρ) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hσ1 : σ ≤ Real.exp (-(ζ / 2 * ρ)) := by linarith
  have hexp1 : Real.exp (-(ζ / 2 * ρ)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 < ζ / 2 * ρ := by positivity
    linarith)
  refine ⟨?_, by linarith, ?_⟩
  · rw [Real.rpow_zero, mul_one] at h1
    rw [neg_mul, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h1
  set M := ⌊κ * ρ / Real.log ρ⌋₊ with hM
  have hδ : σ ^ (c * (N / ρ)) ≤ Real.exp (-(c * ζ / 2 * ρ ^ a)) := by
    calc σ ^ (c * (N / ρ)) ≤ Real.exp (-(ζ / 2 * ρ)) ^ (c * (N / ρ)) :=
          Real.rpow_le_rpow hσ0.le hσ1 (by positivity)
      _ = Real.exp (-(c * ζ / 2 * N)) := by
          rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ _ := by gcongr
  have hbase : A * ρ ^ d * (C * σ ^ (c * (N / ρ))) ≤ Real.exp (-(c * ζ / 4 * ρ ^ a)) := by
    rw [Real.rpow_natCast] at h3
    calc A * ρ ^ d * (C * σ ^ (c * (N / ρ)))
        = A * C * ρ ^ d * σ ^ (c * (N / ρ)) := by ring
      _ ≤ Real.exp (c * ζ / 4 * ρ ^ a) * Real.exp (-(c * ζ / 2 * ρ ^ a)) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  refine (pow_le_pow_left₀ (by positivity) hbase M).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  have h8 : 8 * B * Real.log ρ ≤ κ * (c * ζ) * ρ ^ a := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h5
    linarith
  have h9 : κ * ρ ≤ 2 * M * Real.log ρ := (div_le_iff₀ hL).1 h6.2
  have h10 : B * ρ * Real.log ρ ≤ (M * (c * ζ / 4 * ρ ^ a)) * Real.log ρ := by
    have h11 : 0 ≤ c * ζ * ρ ^ a := by positivity
    calc B * ρ * Real.log ρ = ρ / 8 * (8 * B * Real.log ρ) := by ring
      _ ≤ ρ / 8 * (κ * (c * ζ) * ρ ^ a) := by gcongr
      _ = (κ * ρ) * (c * ζ * ρ ^ a) / 8 := by ring
      _ ≤ (2 * M * Real.log ρ) * (c * ζ * ρ ^ a) / 8 := by gcongr
      _ = _ := by ring
  have h12 := le_of_mul_le_mul_right h10 hL
  linarith

end Chain

end

end RandomNodeTrigonometricInterpolationHasSecond
