/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.LinearAlgebra
public import Mathlib.Analysis.Convex.Body

/-!
# Lattice points in a dilated body

For a compact convex symmetric body `Ω` with nonempty interior and real `ρ ≥ 1`, the number of
integer points of `ρ Ω` is `|Ω| ρ^d + O(ρ^{d-1})`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Set
open scoped Pointwise ENNReal

/-- `x^d` is Lipschitz with constant `d y^{d-1}` on `[0, y]`. -/
lemma pow_sub_pow_le_mul (d : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    y ^ d - x ^ d ≤ (d : ℝ) * y ^ (d - 1) * (y - x) := by
  have hy := hx.trans hxy
  rw [← geom_sum₂_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 hxy)
  calc ∑ i ∈ Finset.range d, y ^ i * x ^ (d - 1 - i)
      ≤ ∑ i ∈ Finset.range d, y ^ (d - 1) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have him : i ≤ d - 1 := by have := Finset.mem_range.1 hi; omega
        calc y ^ i * x ^ (d - 1 - i) ≤ y ^ i * y ^ (d - 1 - i) := by gcongr
          _ = y ^ (d - 1) := by rw [← pow_add, Nat.add_sub_of_le him]
    _ = _ := by simp

/-- `|ρ Ω ∩ ℤ^d| = |Ω| ρ^d + O(ρ^{d-1})` for `ρ ≥ 1`. -/
lemma ncard_freq_asymptotic {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 1 ≤ ρ →
      |((freq Ω ρ).ncard : ℝ) - (volume Ω).toReal * ρ ^ d| ≤ C * ρ ^ (d - 1) := by
  obtain ⟨r₀, _, hr₀, _, hball, _⟩ := exists_balls_of_body hc hv hi hs
  have hvol_fin : volume Ω ≠ ⊤ := (volume_body_pos_and_ne_top hc hi).2
  have hvol_pos : 0 < (volume Ω).toReal := volume_body_toReal_pos hc hi
  let a : ℝ := r₀⁻¹
  have ha_pos : 0 < a := inv_pos.2 hr₀
  have hcube_sub : ∀ u : Fin d → ℝ, (∀ i, |u i| ≤ 1) → u ∈ a • Ω := by
    intro u hu
    refine ⟨r₀ • u, ?_, by simp [a, smul_smul, inv_mul_cancel₀ hr₀.ne']⟩
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr₀.le]
    intro i
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hr₀]
    nlinarith [hu i]
  have hconv_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → ∀ {x y : Fin d → ℝ},
      x ∈ s • Ω → y ∈ t • Ω → x + y ∈ (s + t) • Ω := by
    intro s t hs0 ht0 x y hx hy
    rw [hv.add_smul hs0 ht0]
    exact Set.add_mem_add hx hy
  have hvol_smul : ∀ s : ℝ, 0 ≤ s →
      volume (s • Ω) = ENNReal.ofReal (s ^ d * (volume Ω).toReal) := by
    intro s hs0
    have hsm := Measure.addHaar_smul volume s Ω
    rw [hsm, Module.finrank_pi, Fintype.card_fin, abs_of_nonneg (pow_nonneg hs0 d),
      ENNReal.ofReal_mul (pow_nonneg hs0 d), ENNReal.ofReal_toReal hvol_fin]
  let Q (ρ : ℝ) : Finset (Fin d → ℤ) := (freq_finite hc ρ).toFinset
  have hQ : ∀ ρ (k : Fin d → ℤ), k ∈ Q ρ ↔ (fun i => (k i : ℝ)) ∈ ρ • Ω := fun ρ k =>
    (Set.Finite.mem_toFinset _)
  let U (ρ : ℝ) : Set (Fin d → ℝ) :=
    ⋃ k ∈ Q ρ, Set.pi Set.univ fun i : Fin d => Set.Ico (k i : ℝ) ((k i : ℝ) + 1)
  have hvol_U : ∀ ρ : ℝ, volume (U ρ) = ((freq Ω ρ).ncard : ℝ≥0∞) := by
    intro ρ
    unfold U
    rw [measure_biUnion_finset]
    · have h1 : ∀ k : Fin d → ℤ,
          volume (Set.pi Set.univ fun i : Fin d => Set.Ico (k i : ℝ) ((k i : ℝ) + 1)) = 1 := by
        intro k
        rw [MeasureTheory.volume_pi_pi]
        simp [Real.volume_Ico]
      simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      apply hne
      ext i
      have h1 := hx₁ i (mem_univ i)
      have h2 := hx₂ i (mem_univ i)
      simp only [mem_Ico] at h1 h2
      have h1' : k₁ i < k₂ i + 1 := by exact_mod_cast lt_of_le_of_lt h1.1 h2.2
      have h2' : k₂ i < k₁ i + 1 := by exact_mod_cast lt_of_le_of_lt h2.1 h1.2
      omega
    · intro k _
      exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  -- Upper inclusion: `U ρ ⊆ (ρ + a) • Ω` for `ρ ≥ 0`
  have hsub_up : ∀ ρ : ℝ, 0 ≤ ρ → U ρ ⊆ (ρ + a) • Ω := by
    intro ρ hθR x hx
    simp only [U, mem_iUnion] at hx
    obtain ⟨k, hk, hxk⟩ := hx
    have hk_mem : (fun i => (k i : ℝ)) ∈ (ρ) • Ω := (hQ ρ k).1 hk
    have hdiff : x - (fun i => (k i : ℝ)) ∈ a • Ω := by
      refine hcube_sub _ fun i => ?_
      have hi := hxk i (mem_univ i)
      simp only [Pi.sub_apply, mem_Ico] at hi ⊢
      rw [abs_le]
      constructor <;> linarith
    have heq : (fun i => (k i : ℝ)) + (x - (fun i => (k i : ℝ))) = x := add_sub_cancel _ _
    rw [← heq]
    exact hconv_add hθR ha_pos.le hk_mem hdiff
  -- Lower inclusion: `(ρ - a) • Ω ⊆ U ρ` whenever `a ≤ ρ`
  have hsub_lo : ∀ ρ : ℝ, a ≤ ρ → (ρ - a) • Ω ⊆ U ρ := by
    intro ρ hle x hx
    let k : Fin d → ℤ := fun i => ⌊x i⌋
    have hdiff : (fun i => (k i : ℝ)) - x ∈ a • Ω := by
      refine hcube_sub _ fun i => ?_
      simp only [Pi.sub_apply, k]
      rw [abs_le]
      exact ⟨by linarith [Int.lt_floor_add_one (x i)], by linarith [Int.floor_le (x i)]⟩
    have hk_mem : (fun i => (k i : ℝ)) ∈ (ρ) • Ω := by
      have heq : x + ((fun i => (k i : ℝ)) - x) = fun i => (k i : ℝ) := add_sub_cancel _ _
      rw [← heq, show ρ = (ρ - a) + a by ring]
      exact hconv_add (sub_nonneg.2 hle) ha_pos.le hx hdiff
    simp only [U, mem_iUnion]
    refine ⟨k, (hQ ρ k).2 hk_mem, fun i _ => ?_⟩
    simp only [mem_Ico, k]
    exact ⟨Int.floor_le (x i), Int.lt_floor_add_one (x i)⟩
  refine ⟨(d : ℝ) * (1 + a) ^ (d - 1) * a * (volume Ω).toReal + (volume Ω).toReal * (1 + a) ^ d,
    by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  set v := (volume Ω).toReal
  have hR1 : 1 ≤ ρ ^ (d - 1) := one_le_pow₀ hρ
  have hmain : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ (1 + a) * ρ → y - x = a →
      (y ^ d - x ^ d) * v ≤ ((d : ℝ) * (1 + a) ^ (d - 1) * a * v) * ρ ^ (d - 1) := by
    intro x y hx hxy hy hya
    have h1 := pow_sub_pow_le_mul d hx hxy
    rw [hya] at h1
    have h2 : y ^ (d - 1) ≤ (1 + a) ^ (d - 1) * ρ ^ (d - 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (hx.trans hxy) hy _
    calc (y ^ d - x ^ d) * v ≤ ((d : ℝ) * ((1 + a) ^ (d - 1) * ρ ^ (d - 1)) * a) * v := by
          gcongr
          exact h1.trans (by gcongr)
      _ = _ := by ring
  have hupv : v * ρ ^ d ≤ v * ρ ^ d := le_rfl
  have hup : ((freq Ω ρ).ncard : ℝ) ≤ (ρ + a) ^ d * v := by
    have h : ((freq Ω ρ).ncard : ℝ≥0∞) ≤ ENNReal.ofReal ((ρ + a) ^ d * v) := by
      rw [← hvol_U ρ, ← hvol_smul (ρ + a) (by positivity)]
      exact measure_mono (hsub_up ρ hρ0)
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at this
  have h1 := hmain ρ (ρ + a) hρ0 (by linarith) (by nlinarith) (by ring)
  have hextra : 0 ≤ v * (1 + a) ^ d * ρ ^ (d - 1) := by positivity
  rw [abs_le]
  constructor
  · by_cases hle : a ≤ ρ
    · have hlo : (ρ - a) ^ d * v ≤ ((freq Ω ρ).ncard : ℝ) := by
        have h : ENNReal.ofReal ((ρ - a) ^ d * v) ≤ ((freq Ω ρ).ncard : ℝ≥0∞) := by
          rw [← hvol_U ρ, ← hvol_smul (ρ - a) (sub_nonneg.2 hle)]
          exact measure_mono (hsub_lo ρ hle)
        have := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) h
        rwa [ENNReal.toReal_natCast, ENNReal.toReal_ofReal
          (mul_nonneg (pow_nonneg (sub_nonneg.2 hle) _) ENNReal.toReal_nonneg)] at this
      have h2 := hmain (ρ - a) ρ (sub_nonneg.2 hle) (by linarith) (by nlinarith) (by ring)
      nlinarith
    · have h3 : ρ ^ d ≤ (1 + a) ^ d := pow_le_pow_left₀ hρ0 (by linarith) d
      have h4 : v * ρ ^ d ≤ v * (1 + a) ^ d * ρ ^ (d - 1) := by
        calc v * ρ ^ d ≤ v * (1 + a) ^ d := by gcongr
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hR1
      have h5 : (0 : ℝ) ≤ (freq Ω ρ).ncard := Nat.cast_nonneg _
      have h6 : 0 ≤ (d : ℝ) * (1 + a) ^ (d - 1) * a * v * ρ ^ (d - 1) := by positivity
      nlinarith
  · nlinarith

end RandomNodeTrigonometricInterpolationHasSecond
