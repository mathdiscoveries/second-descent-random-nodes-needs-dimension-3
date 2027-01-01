/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PoissonLimit
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# An upper bound for the mean product of a local functional at two distant nodes
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace FarPairs

open PoissonLimit

/-! ## Comparison of the trinomial and the product of two binomial weights -/

lemma one_le_mul_exp {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) : 1 ≤ (1 - q) * Real.exp (2 * q) := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : Real.exp (-(2 * q)) ≤ 1 - q := by
    rw [← Real.le_log_iff_exp_le h1]
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h1)
    have h3 : (1 - q)⁻¹ ≤ 1 + 2 * q := by
      rw [inv_le_iff_one_le_mul₀ h1]; nlinarith
    linarith
  rw [Real.exp_neg] at h2
  have h4 := Real.exp_pos (2 * q)
  rwa [inv_le_iff_one_le_mul₀ h4] at h2

/-- One term of the double sum over the numbers of points in the two boxes. -/
lemma term_le {q T s : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (hT : 0 ≤ T) {c : ℕ → ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hc : ∀ k, c k ≤ T * q ^ k) {m k j : ℕ} (h : k + j ≤ m) :
    (m.choose k : ℝ) * (c k * (((m - k).choose j : ℝ) * ((1 - 2 * q) ^ (m - k - j) * c j))) ≤
      Real.exp (2 * q * s) * (((m.choose k : ℝ) * ((1 - q) ^ (m - k) * c k)) *
        ((m.choose j : ℝ) * ((1 - q) ^ (m - j) * c j))) +
      T ^ 2 * Real.exp (-s) * ((m.choose k : ℝ) * ((Real.exp 1 * q) ^ k *
        (((m - k).choose j : ℝ) * ((1 - 2 * q) ^ (m - k - j) * (Real.exp 1 * q) ^ j)))) := by
  have h1 : 0 ≤ 1 - 2 * q := by linarith
  have h2 : 0 ≤ 1 - q := by linarith
  have hck := hc0 k
  have hcj := hc0 j
  have hR1 : 0 ≤ Real.exp (2 * q * s) * (((m.choose k : ℝ) * ((1 - q) ^ (m - k) * c k)) *
        ((m.choose j : ℝ) * ((1 - q) ^ (m - j) * c j))) := by positivity
  have hR2 : 0 ≤ T ^ 2 * Real.exp (-s) * ((m.choose k : ℝ) * ((Real.exp 1 * q) ^ k *
        (((m - k).choose j : ℝ) * ((1 - 2 * q) ^ (m - k - j) * (Real.exp 1 * q) ^ j)))) := by
    positivity
  rcases le_or_gt ((k + j : ℕ) : ℝ) s with hs | hs
  · refine le_trans ?_ (le_add_of_nonneg_right hR2)
    have h3 : (1 - 2 * q) ^ (m - k - j) ≤
        Real.exp (2 * q * s) * ((1 - q) ^ (m - k) * (1 - q) ^ (m - j)) := by
      have h4 : (1 - 2 * q) ^ (m - k - j) ≤ ((1 - q) ^ 2) ^ (m - k - j) :=
        pow_le_pow_left₀ h1 (by nlinarith) _
      have h5 : 1 ≤ ((1 - q) * Real.exp (2 * q)) ^ (k + j) :=
        one_le_pow₀ (one_le_mul_exp hq0 hq)
      have h6 : Real.exp (2 * q) ^ (k + j) ≤ Real.exp (2 * q * s) := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by nlinarith)
      calc (1 - 2 * q) ^ (m - k - j) ≤ ((1 - q) ^ 2) ^ (m - k - j) * 1 := by rwa [mul_one]
        _ ≤ ((1 - q) ^ 2) ^ (m - k - j) * ((1 - q) * Real.exp (2 * q)) ^ (k + j) := by gcongr
        _ = Real.exp (2 * q) ^ (k + j) * ((1 - q) ^ (m - k) * (1 - q) ^ (m - j)) := by
          rw [mul_pow, ← pow_mul, ← pow_add, ← mul_assoc, ← pow_add, mul_comm]
          congr 2; omega
        _ ≤ _ := by gcongr
    have h7 : ((m - k).choose j : ℝ) ≤ (m.choose j : ℝ) := by
      exact_mod_cast Nat.choose_le_choose j (Nat.sub_le _ _)
    calc _ ≤ (m.choose k : ℝ) * (c k * ((m.choose j : ℝ) *
          ((Real.exp (2 * q * s) * ((1 - q) ^ (m - k) * (1 - q) ^ (m - j))) * c j))) := by gcongr
      _ = _ := by ring
  · refine le_trans ?_ (le_add_of_nonneg_left hR1)
    have h3 : 1 ≤ Real.exp (-s) * Real.exp 1 ^ (k + j) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    have h4 : c k * c j ≤ T ^ 2 * (q ^ k * q ^ j) := by
      calc c k * c j ≤ (T * q ^ k) * (T * q ^ j) := by gcongr <;> apply hc
        _ = _ := by ring
    calc _ = (m.choose k : ℝ) * ((m - k).choose j : ℝ) * (1 - 2 * q) ^ (m - k - j) *
          (c k * c j) * 1 := by ring
      _ ≤ (m.choose k : ℝ) * ((m - k).choose j : ℝ) * (1 - 2 * q) ^ (m - k - j) *
          (T ^ 2 * (q ^ k * q ^ j)) * (Real.exp (-s) * Real.exp 1 ^ (k + j)) := by gcongr
      _ = _ := by rw [mul_pow, mul_pow, pow_add]; ring

/-- The double sum against the square of the single sum. -/
lemma sum_le {q T s : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (hT : 0 ≤ T) {c : ℕ → ℝ}
    (hc0 : ∀ k, 0 ≤ c k) (hc : ∀ k, c k ≤ T * q ^ k) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (c k *
      ∑ j ∈ Finset.range (m - k + 1), ((m - k).choose j : ℝ) *
        ((1 - 2 * q) ^ (m - k - j) * c j)) ≤
      Real.exp (2 * q * s) *
        (∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((1 - q) ^ (m - k) * c k)) ^ 2 +
      T ^ 2 * Real.exp (-s) * (1 + 2 * (Real.exp 1 - 1) * q) ^ m := by
  have h2 : 0 ≤ 1 - q := by linarith
  set e : ℝ := Real.exp 1 * q with he
  have hbin : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (e ^ k *
      ∑ j ∈ Finset.range (m - k + 1), ((m - k).choose j : ℝ) *
        ((1 - 2 * q) ^ (m - k - j) * e ^ j)) = (1 + 2 * (Real.exp 1 - 1) * q) ^ m := by
    have h3 : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) *
        ((1 - 2 * q) ^ (N - j) * e ^ j) = (e + (1 - 2 * q)) ^ N := fun N => by
      rw [add_pow]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h3]
    have h4 : 1 + 2 * (Real.exp 1 - 1) * q = e + (e + (1 - 2 * q)) := by rw [he]; ring
    rw [h4, add_pow]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [← hbin, sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have h5 : ∑ j ∈ Finset.range (m - k + 1), ((m.choose k : ℝ) * ((1 - q) ^ (m - k) * c k)) *
        ((m.choose j : ℝ) * ((1 - q) ^ (m - j) * c j)) ≤
      ∑ j ∈ Finset.range (m + 1), ((m.choose k : ℝ) * ((1 - q) ^ (m - k) * c k)) *
        ((m.choose j : ℝ) * ((1 - q) ^ (m - j) * c j)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_subset_range.2 (by omega)) fun j _ _ => ?_
    have := hc0 k; have := hc0 j; positivity
  refine le_trans ?_ (add_le_add_left (mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le) _)
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' : j ≤ m - k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  exact term_le hq0 hq hT hc0 hc (by omega)

/-- The constants of the comparison. -/
lemma const_le {q κ T E : ℝ} {m : ℕ} (hm : 1 ≤ m) (hq0 : 0 ≤ q) (hκ : (m : ℝ) * q ≤ κ) :
    Real.exp (2 * q * √m) * E ^ 2 + T ^ 2 * Real.exp (-√m) * (1 + 2 * (Real.exp 1 - 1) * q) ^ m ≤
      (1 + (2 * κ * Real.exp (2 * κ) + 24 * Real.exp (4 * κ)) * (m : ℝ) ^ (-(1 / 2) : ℝ)) * E ^ 2 +
        (2 * κ * Real.exp (2 * κ) + 24 * Real.exp (4 * κ)) * T ^ 2 / (m : ℝ) ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  have hs0 : 0 < √(m : ℝ) := Real.sqrt_pos.2 hm0
  have hs1 : 1 ≤ √(m : ℝ) := Real.one_le_sqrt.2 hm1
  have hss : √(m : ℝ) * √(m : ℝ) = m := Real.mul_self_sqrt hm0.le
  have hr : (m : ℝ) ^ (-(1 / 2) : ℝ) = (√(m : ℝ))⁻¹ := by
    rw [Real.rpow_neg hm0.le, Real.sqrt_eq_rpow]
  rw [hr]
  have h1 : 2 * q * √(m : ℝ) ≤ 2 * κ * (√(m : ℝ))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hs0]; nlinarith
  have hi1 : (√(m : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs1
  have h2 : Real.exp (2 * q * √(m : ℝ)) ≤ 1 + 2 * κ * Real.exp (2 * κ) * (√(m : ℝ))⁻¹ := by
    set x := 2 * κ * (√(m : ℝ))⁻¹ with hx
    have hx0 : 0 ≤ x := by positivity
    have hx1 : x ≤ 2 * κ := by
      rw [hx]; exact mul_le_of_le_one_right (by positivity) hi1
    have h3 : Real.exp x ≤ 1 + x * Real.exp x := by
      have := Real.add_one_le_exp (-x)
      have h4 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos x]
    calc _ ≤ Real.exp x := Real.exp_le_exp.2 h1
      _ ≤ 1 + x * Real.exp x := h3
      _ ≤ 1 + x * Real.exp (2 * κ) := by gcongr
      _ = _ := by rw [hx]; ring
  have h5 : Real.exp (-√(m : ℝ)) ≤ 24 / (m : ℝ) ^ 2 := by
    have := Real.pow_div_factorial_le_exp (√(m : ℝ)) hs0.le 4
    have h6 : √(m : ℝ) ^ 4 = (m : ℝ) ^ 2 := by
      calc √(m : ℝ) ^ 4 = (√(m : ℝ) * √(m : ℝ)) ^ 2 := by ring
        _ = _ := by rw [hss]
    rw [h6] at this
    norm_num [Nat.factorial] at this
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact this
  have h7 : (1 + 2 * (Real.exp 1 - 1) * q) ^ m ≤ Real.exp (4 * κ) := by
    have h8 : Real.exp 1 - 1 ≤ 2 := by have := Real.exp_one_lt_d9; linarith
    have h9 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp (zero_le_one' ℝ)]
    calc (1 + 2 * (Real.exp 1 - 1) * q) ^ m ≤ Real.exp (4 * q) ^ m := by
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have := Real.add_one_le_exp (4 * q)
          nlinarith
      _ = Real.exp (4 * (m * q)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have h10 : T ^ 2 * Real.exp (-√(m : ℝ)) * (1 + 2 * (Real.exp 1 - 1) * q) ^ m ≤
      T ^ 2 * (24 / (m : ℝ) ^ 2) * Real.exp (4 * κ) := by
    have h9 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.one_le_exp (zero_le_one' ℝ)]
    gcongr
  refine add_le_add ?_ (h10.trans ?_)
  · refine mul_le_mul_of_nonneg_right (h2.trans ?_) (sq_nonneg _)
    have : 0 ≤ 24 * Real.exp (4 * κ) * (√(m : ℝ))⁻¹ := by positivity
    linarith
  · rw [show T ^ 2 * (24 / (m : ℝ) ^ 2) * Real.exp (4 * κ) =
      24 * Real.exp (4 * κ) * T ^ 2 / (m : ℝ) ^ 2 by ring]
    have : 0 ≤ 2 * κ * Real.exp (2 * κ) := by positivity
    gcongr
    linarith

/-! ## Two boxes far apart -/

lemma norm_le_of_mem_box {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} {t : Tor d} (h : liftR ρ t ∈ boxS d L) :
    ‖t‖ ≤ L / ρ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  have h1 : ‖t a‖ ≤ |repC (t a)| := by
    conv_lhs => rw [← coe_repC (t a)]
    exact QuotientAddGroup.norm_mk_le_norm
  refine h1.trans ?_
  have h2 := h a
  simp only [liftR] at h2
  rw [le_div_iff₀ hρ]
  have h3 : |repC (t a)| * ρ = |ρ * repC (t a)| := by rw [abs_mul, abs_of_pos hρ, mul_comm]
  rw [h3, abs_le]
  exact ⟨h2.1, h2.2.le⟩

lemma seen_disjoint {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} {y y' : Tor d} (h : 2 * L / ρ < ‖y - y'‖) :
    seen ρ L y' ⊆ (seen ρ L y)ᶜ := by
  intro x hx' hx
  have h1 := norm_le_of_mem_box hρ hx
  have h2 := norm_le_of_mem_box hρ hx'
  have h3 : ‖y - y'‖ ≤ ‖x - y'‖ + ‖x - y‖ := by
    calc ‖y - y'‖ = ‖(x - y') - (x - y)‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  have h4 : 2 * (L : ℝ) / ρ = L / ρ + L / ρ := by ring
  linarith

lemma cfg_insert {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} {y y' : Tor d} (h : 2 * L / ρ < ‖y' - y‖)
    (S : Set (Tor d)) : cfg ρ L (insert y' S) y = cfg ρ L S y := by
  rw [cfg_eq, cfg_eq, insert_inter_of_notMem]
  intro h1
  have h2 := norm_le_of_mem_box hρ h1
  have h3 : (L : ℝ) / ρ ≤ 2 * L / ρ := by gcongr; linarith [Nat.cast_nonneg (α := ℝ) L]
  linarith

/-- Mean of the product for two fixed distant points, by the numbers of points in the boxes. -/
lemma integral_two {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} (hL : 2 * (L : ℝ) ≤ ρ) {y y' : Tor d}
    (hy : 2 * L / ρ < ‖y - y'‖) {F : Set (Fin d → ℝ) → ℝ} {T : ℝ} (hF : Adm F T) (m : ℕ) :
    ∫ z : Fin m → Tor d, F (cfg ρ L (range z) y) * F (cfg ρ L (range z) y') =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
        ((((ρ ^ d)⁻¹) ^ k * ∫ u : Fin k → Fin d → ℝ, F (range u)
          ∂(Measure.pi fun _ => volume.restrict (boxS d L))) *
        ∑ j ∈ Finset.range (m - k + 1), ((m - k).choose j : ℝ) *
          ((1 - 2 * (2 * L / ρ) ^ d) ^ (m - k - j) *
          (((ρ ^ d)⁻¹) ^ j * ∫ u : Fin j → Fin d → ℝ, F (range u)
            ∂(Measure.pi fun _ => volume.restrict (boxS d L))))) := by
  have hsub := seen_disjoint hρ hy
  have hB := measurableSet_seen ρ L y
  have hB' := measurableSet_seen ρ L y'
  have hA := hF.comp_image (measurable_liftR_sub ρ y)
  have hA' := hF.comp_image (measurable_liftR_sub ρ y')
  have h1 : ∀ z : Fin m → Tor d, F (cfg ρ L (range z) y) * F (cfg ρ L (range z) y') =
      F ((fun x => liftR ρ (x - y)) '' (range z ∩ seen ρ L y)) *
        F ((fun x => liftR ρ (x - y')) '' ((range z ∩ (seen ρ L y)ᶜ) ∩ seen ρ L y')) := fun z => by
    rw [cfg_eq, cfg_eq, inter_assoc _ _ (seen ρ L y'), inter_eq_right.2 hsub]
  simp_rw [h1]
  rw [volume_pi, integral_inside_outside m volume hB hA (hA'.inter hB')]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_seen hρ hL y hF, integral_inside (m - k) (volume.restrict (seen ρ L y)ᶜ) hB' hA',
    Measure.restrict_restrict hB', inter_eq_left.2 hsub]
  simp_rw [integral_seen hρ hL y' hF]
  have h2 : (volume.restrict (seen ρ L y)ᶜ).real (seen ρ L y')ᶜ = 1 - 2 * (2 * L / ρ) ^ d := by
    rw [measureReal_restrict_apply hB'.compl, ← compl_union,
      probReal_compl_eq_one_sub (hB'.union hB), measureReal_union (disjoint_left.2 hsub) hB,
      measureReal_seen hρ hL, measureReal_seen hρ hL]
    ring
  rw [h2]

/-- The bound for two fixed distant points. -/
lemma integral_two_le {ρ b : ℝ} {L : ℕ} (hd : 1 ≤ d) (hρ : 4 * ((L : ℝ) + 1) ≤ ρ) {y y' : Tor d}
    (hy : 2 * L / ρ < ‖y - y'‖) {F : Set (Fin d → ℝ) → ℝ} {T : ℝ}
    (hF0 : ∀ S, 0 ≤ F S) (hF : Adm F T) {m : ℕ} (hm : 1 ≤ m) (hmb : (m : ℝ) ≤ b * ρ ^ d)
    {κ : ℝ} (hκ : κ = b * (2 * L) ^ d) :
    ∫ z : Fin m → Tor d, F (cfg ρ L (range z) y) * F (cfg ρ L (range z) y') ≤
      (1 + (2 * κ * Real.exp (2 * κ) + 24 * Real.exp (4 * κ)) * (m : ℝ) ^ (-(1 / 2) : ℝ)) *
        (∫ x : Fin m → Tor d, F (cfg ρ L (range x) 0)) ^ 2 +
        (2 * κ * Real.exp (2 * κ) + 24 * Real.exp (4 * κ)) * T ^ 2 / (m : ℝ) ^ 2 := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hρ0 : 0 < ρ := by linarith
  have hL : 2 * (L : ℝ) ≤ ρ := by linarith
  have hT := hF.nonneg
  set q : ℝ := (2 * (L : ℝ) / ρ) ^ d with hq
  have hq0 : 0 ≤ q := by positivity
  have hq2 : q ≤ 1 / 2 := by
    have h1 : 2 * (L : ℝ) / ρ ≤ 1 / 2 := by rw [div_le_iff₀ hρ0]; linarith
    calc q ≤ (1 / 2) ^ d := pow_le_pow_left₀ (by positivity) h1 d
      _ ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
      _ = _ := pow_one _
  rw [integral_two hρ0 hL hy hF, integral_cfg hρ0 hL 0 hF]
  have hc0 : ∀ k, 0 ≤ ((ρ ^ d)⁻¹) ^ k * ∫ u : Fin k → Fin d → ℝ, F (range u)
      ∂(Measure.pi fun _ => volume.restrict (boxS d L)) := fun k =>
    mul_nonneg (by positivity) (integral_nonneg fun _ => hF0 _)
  have hc : ∀ k, ((ρ ^ d)⁻¹) ^ k * ∫ u : Fin k → Fin d → ℝ, F (range u)
      ∂(Measure.pi fun _ => volume.restrict (boxS d L)) ≤ T * q ^ k := fun k => by
    have h1 := (le_abs_self _).trans (hF.abs_integral_le (ι := Fin k) (volume.restrict (boxS d L)))
    rw [measureReal_def, Measure.restrict_apply_univ, volume_boxS, Fintype.card_fin] at h1
    calc _ ≤ ((ρ ^ d)⁻¹) ^ k * (T * ((2 * (L : ℝ)) ^ d) ^ k) := by gcongr
      _ = T * q ^ k := by rw [hq, div_pow, div_eq_mul_inv, mul_pow]; ring
  refine (sum_le (s := √(m : ℝ)) hq0 hq2 hT hc0 hc m).trans (const_le hm hq0 ?_)
  rw [hκ, hq, div_pow]
  calc (m : ℝ) * ((2 * (L : ℝ)) ^ d / ρ ^ d) ≤ (b * ρ ^ d) * ((2 * (L : ℝ)) ^ d / ρ ^ d) := by
        gcongr
    _ = _ := by field_simp

/-! ## Averaging over the two nodes -/

/-- Joint measurability of functionals of the configuration. -/
lemma measurable_cfg {α ι : Type*} [MeasurableSpace α] [Fintype ι] {Φ : Set (Fin d → ℝ) → ℝ}
    {M : ℝ} (h : Adm Φ M) (ρ : ℝ) (L : ℕ) {u : α → ι → Tor d} {y : α → Tor d}
    (hu : ∀ i, Measurable fun a => u a i) (hy : Measurable y) :
    Measurable fun a => Φ (cfg ρ L (range (u a)) (y a)) := by
  have h1 : ∀ a, cfg ρ L (range (u a)) (y a) =
      range (fun i => liftR ρ (u a i - y a)) ∩ boxS d L := fun a => by
    rw [cfg, ← range_comp]; rfl
  simp_rw [h1]
  exact ((h.inter (measurableSet_boxS d L)).meas' ι).comp
    (measurable_pi_iff.2 fun i => (measurable_liftR ρ).comp ((hu i).sub hy))

/-- A bound for all values of one coordinate bounds the mean. -/
lemma integral_insertNth_le {n : ℕ} (j : Fin (n + 1)) {H : (Fin (n + 1) → Tor d) → ℝ}
    (hH : Measurable H) {C K : ℝ} (hb : ∀ x, |H x| ≤ C)
    (h : ∀ y, ∫ z : Fin n → Tor d, H (j.insertNth y z) ≤ K) : ∫ x, H x ≤ K := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Tor d) j).symm
  have hm := h1.measurable
  rw [← h1.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have hint : Integrable (fun p : Tor d × (Fin n → Tor d) =>
      H ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Tor d) j).symm p))
      (volume : Measure (Tor d × (Fin n → Tor d))) :=
    Integrable.of_bound (C := C) (hH.comp hm).aestronglyMeasurable
      (ae_of_all _ fun p => by simpa using hb _)
  rw [Measure.volume_eq_prod] at hint ⊢
  rw [integral_prod _ hint]
  calc _ ≤ ∫ _ : Tor d, K := integral_mono hint.integral_prod_left (integrable_const _) h
    _ = K := by simp

lemma image_compl_insertNth {n : ℕ} (j : Fin (n + 1)) (y : Tor d) (z : Fin n → Tor d) :
    (j.insertNth y z : Fin (n + 1) → Tor d) '' {j}ᶜ = range z := by
  rw [← Fin.range_succAbove, ← range_comp]
  congr 1
  funext i
  simp

end FarPairs

open PoissonLimit FarPairs

/-- For a local functional of the configuration around a node with values in `[0, T]`, the mean of
the product over two distant nodes is at most the square of the mean, up to a relative error
`C m^(-1/2)` and an additive error `C T² / m²`. In the product the functional sees the other `n - 1`
nodes from node `j`, where `n = m + 2`; in the mean on the right it sees `m` nodes from `0`. -/
theorem far_pairs (hd : 1 ≤ d) (L : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ℝ) (m : ℕ), 4 * (L + 1) ≤ ρ → 1 ≤ m →
      a * ρ ^ d ≤ m → (m : ℝ) ≤ b * ρ ^ d →
      ∀ (F : Set (Fin d → ℝ) → ℝ) (T : ℝ), 1 ≤ T → (∀ S, 0 ≤ F S ∧ F S ≤ T) →
        (∀ k, Measurable fun u : Fin k → Fin d → ℝ => F (range u)) →
        ∀ j j' : Fin (m + 2), j ≠ j' →
          ∫ x : Fin (m + 2) → Tor d,
              (if 2 * L / ρ < ‖x j - x j'‖ then
                F (cfg ρ L (x '' {j}ᶜ) (x j)) * F (cfg ρ L (x '' {j'}ᶜ) (x j')) else 0) ≤
            (1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) *
              (∫ x : Fin m → Tor d, F (cfg ρ L (range x) 0)) ^ 2 + C * T ^ 2 / (m : ℝ) ^ 2 := by
  set κ : ℝ := b * (2 * L) ^ d with hκ
  have hκ0 : 0 ≤ κ := by positivity
  refine ⟨2 * κ * Real.exp (2 * κ) + 24 * Real.exp (4 * κ), by positivity, ?_⟩
  intro ρ m hρ hm _ hmb F T _ hFT hFm j j' hjj
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hρ0 : 0 < ρ := by linarith
  have hF : Adm F T := ⟨fun S => by rw [abs_of_nonneg (hFT S).1]; exact (hFT S).2, hFm⟩
  have hT := hF.nonneg
  set K : ℝ := (1 + (2 * κ * Real.exp (2 * κ) + 24 * Real.exp (4 * κ)) *
    (m : ℝ) ^ (-(1 / 2) : ℝ)) * (∫ x : Fin m → Tor d, F (cfg ρ L (range x) 0)) ^ 2 +
      (2 * κ * Real.exp (2 * κ) + 24 * Real.exp (4 * κ)) * T ^ 2 / (m : ℝ) ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjj.symm
  set H : (Fin (m + 2) → Tor d) → ℝ := fun x =>
    if 2 * L / ρ < ‖x j - x (j.succAbove i)‖ then
      F (cfg ρ L (x '' {j}ᶜ) (x j)) *
        F (cfg ρ L (x '' {j.succAbove i}ᶜ) (x (j.succAbove i))) else 0 with hH
  have hmF : ∀ l : Fin (m + 2), Measurable fun x : Fin (m + 2) → Tor d =>
      F (cfg ρ L (x '' {l}ᶜ) (x l)) := fun l => by
    have h1 : ∀ x : Fin (m + 2) → Tor d, x '' {l}ᶜ = range fun i => x (l.succAbove i) :=
      fun x => by rw [← Fin.range_succAbove, ← range_comp]; rfl
    simp_rw [h1]
    exact measurable_cfg hF ρ L (fun i => measurable_pi_apply _) (measurable_pi_apply l)
  have hHm : Measurable H := by
    have e1 : Measurable fun x : Fin (m + 2) → Tor d => x j := measurable_pi_apply _
    have e2 : Measurable fun x : Fin (m + 2) → Tor d => x (j.succAbove i) := measurable_pi_apply _
    have e3 : Measurable fun x : Fin (m + 2) → Tor d => ‖x j - x (j.succAbove i)‖ :=
      (e1.sub e2).norm
    exact Measurable.ite (measurableSet_lt measurable_const e3) ((hmF _).mul (hmF _))
      measurable_const
  have hHb : ∀ x, |H x| ≤ T * T := fun x => by
    simp only [hH]
    split_ifs
    · rw [abs_mul]; exact mul_le_mul (hF.bd _) (hF.bd _) (abs_nonneg _) hT
    · rw [abs_zero]; positivity
  refine integral_insertNth_le j hHm hHb fun y => ?_
  have hins : Measurable fun z : Fin (m + 1) → Tor d => (j.insertNth y z : Fin (m + 2) → Tor d) := by
    refine measurable_pi_iff.2 fun l => ?_
    rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨l, rfl⟩
    · simp
    · simpa using measurable_pi_apply l
  have hm2 : Measurable fun z : Fin (m + 1) → Tor d => H (j.insertNth y z) := hHm.comp hins
  refine integral_insertNth_le (H := fun z : Fin (m + 1) → Tor d => H (j.insertNth y z)) i hm2
    (fun z => hHb _) fun y' => ?_
  have hval : ∀ z : Fin m → Tor d,
      H (j.insertNth y (i.insertNth y' z : Fin (m + 1) → Tor d)) =
        if 2 * L / ρ < ‖y - y'‖ then
          F (cfg ρ L (range z) y) * F (cfg ρ L (range z) y') else 0 := by
    intro z
    simp only [hH, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    split_ifs with hy
    · have h1 : range (i.insertNth y' z : Fin (m + 1) → Tor d) = insert y' (range z) := by
        ext v
        simp only [mem_insert_iff, mem_range]
        constructor
        · rintro ⟨l, rfl⟩
          rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l, rfl⟩
          · left; simp
          · right; exact ⟨l, by simp⟩
        · rintro (rfl | ⟨l, rfl⟩)
          · exact ⟨i, by simp⟩
          · exact ⟨i.succAbove l, by simp⟩
      have h2 : (j.insertNth y (i.insertNth y' z : Fin (m + 1) → Tor d) : Fin (m + 2) → Tor d) ''
          {j.succAbove i}ᶜ = insert y (range z) := by
        ext v
        simp only [mem_image, mem_compl_iff, mem_singleton_iff, mem_insert_iff, mem_range]
        constructor
        · rintro ⟨l, hl, rfl⟩
          rcases Fin.eq_self_or_eq_succAbove j l with rfl | ⟨l, rfl⟩
          · simp
          · rcases Fin.eq_self_or_eq_succAbove i l with rfl | ⟨l, rfl⟩
            · exact absurd rfl hl
            · right; exact ⟨l, by simp⟩
        · rintro (rfl | ⟨l, rfl⟩)
          · exact ⟨j, (Fin.succAbove_ne j i).symm, by simp⟩
          · exact ⟨j.succAbove (i.succAbove l),
              fun h => Fin.succAbove_ne i l (Fin.succAbove_right_injective h), by simp⟩
      rw [image_compl_insertNth, h1, h2, cfg_insert hρ0 (by rwa [norm_sub_rev]),
        cfg_insert hρ0 hy]
    · rfl
  simp_rw [hval]
  split_ifs with hy
  · exact integral_two_le hd hρ hy (fun S => (hFT S).1) hF hm hmb hκ
  · simpa using hK0

end

end RandomNodeTrigonometricInterpolationHasSecond
