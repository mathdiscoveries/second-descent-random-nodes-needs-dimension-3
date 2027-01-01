/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarFactors
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Factors for pairs of near points (Lemma 19)

Points are recorded by their differences `c` from the base point `y`; `ℓ * ‖c‖` is the rescaled
distance.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

/-- Cross product of the lifts. -/
def crs (c c' : Tor 2) : ℝ := lf (c 0) * lf (c' 1) - lf (c 1) * lf (c' 0)

/-- Normalised cross product, a replacement for `|sin φ|`; it is `1` if the first point is `0`. -/
def sn (c c' : Tor 2) : ℝ := if c = 0 then 1 else |crs c c'| / (2 * ‖c‖ * ‖c'‖)

/-- The interpolated lower bound of `|z| max (|sin φ|, |z'|)`. -/
def mm (ℓ : ℝ) (c c' : Tor 2) : ℝ :=
  ℓ * ‖c‖ * (sn c c' ^ (2 / 5 : ℝ) * (ℓ * ‖c'‖) ^ (3 / 5 : ℝ))

/-- Product of the pair factors along a list. -/
def PA (ℓ : ℝ) : List (Tor 2) → ℝ
  | [] => 1
  | [c] => ℓ * ‖c‖
  | c :: c' :: L => mm ℓ c c' * PA ℓ L

lemma abs_lf_le (c : Tor 2) (a : Fin 2) : |lf (c a)| ≤ ‖c‖ := by
  rw [abs_lf]; exact norm_le_pi_norm c a

lemma exists_abs_lf_eq (c : Tor 2) : ∃ a, |lf (c a)| = ‖c‖ := by
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun a => ‖c a‖) ⟨0, Finset.mem_univ _⟩
  refine ⟨a, le_antisymm (abs_lf_le c a) ?_⟩
  rw [abs_lf, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  exact fun b => ha b (Finset.mem_univ _)

lemma abs_crs_le (c c' : Tor 2) : |crs c c'| ≤ 2 * ‖c‖ * ‖c'‖ := by
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := mul_le_mul (abs_lf_le c 0) (abs_lf_le c' 1) (abs_nonneg _) (norm_nonneg _)
  have := mul_le_mul (abs_lf_le c 1) (abs_lf_le c' 0) (abs_nonneg _) (norm_nonneg _)
  linarith

lemma sn_nonneg (c c' : Tor 2) : 0 ≤ sn c c' := by unfold sn; split_ifs <;> positivity

lemma sn_le_one (c c' : Tor 2) : sn c c' ≤ 1 := by
  unfold sn; split_ifs
  · exact le_rfl
  · exact div_le_one_of_le₀ (abs_crs_le c c') (by positivity)

lemma mm_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) (c c' : Tor 2) : 0 ≤ mm ℓ c c' := by
  have := sn_nonneg c c'; unfold mm; positivity

lemma PA_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : ∀ L, 0 ≤ PA ℓ L
  | [] => zero_le_one
  | [c] => by unfold PA; positivity
  | c :: c' :: L => mul_nonneg (mm_nonneg hℓ c c') (PA_nonneg hℓ L)

lemma sr_neg (n : ℕ) (c : UnitAddCircle) : sr n (-c) = -sr n c := by
  rw [← coe_lf c, ← AddCircle.coe_neg, sr_coe, sr_coe, mul_neg, Real.sin_neg]

lemma sr_sub (n : ℕ) (c c' : UnitAddCircle) :
    sr n (c - c') = Real.sin (2 * Real.pi * n * (lf c - lf c')) := by
  rw [← sr_coe, AddCircle.coe_sub, coe_lf, coe_lf]

/-- One-point factor. -/
lemma one_point (hΩ : IsBody Ω) {b ℓ : ℝ} {n : ℕ} (hn : ∀ a, fq n a ∈ Qf Ω b) (hℓ : 0 < ℓ)
    (hϖ : 2 * Real.pi * n / ℓ ≤ 1 / 7) (y c : Tor 2) (hc : ℓ * ‖c‖ ≤ 1) :
    ∃ h : Tor 2 → ℂ, IsMul Ω b h ∧ h (y + c) = 0 ∧
      2 * Real.pi * n / ℓ / 2 * (ℓ * ‖c‖) ≤ ‖h y‖ := by
  obtain ⟨a, ha⟩ := exists_abs_lf_eq c
  refine ⟨sF n a (y + c), sF_isMul hΩ (hn a) _, sF_self _ _ _, ?_⟩
  have h1 : sF n a (y + c) y = ((-sr n (c a) : ℝ) : ℂ) := by
    simp [sF, sub_add_cancel_left, sr_neg]
  have h2 : 2 * Real.pi * n * ‖c‖ = 2 * Real.pi * n / ℓ * (ℓ * ‖c‖) := by field_simp
  have h3 : |2 * Real.pi * n * lf (c a)| = 2 * Real.pi * n * ‖c‖ := by
    rw [abs_mul, ha, abs_of_nonneg (by positivity)]
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, sr_eq]
  refine le_trans (le_of_eq ?_) (abs_sin_ge ?_)
  · rw [h3, h2]; ring
  · rw [h3, h2]
    have : 0 ≤ 2 * Real.pi * n / ℓ := by positivity
    have : 0 ≤ ℓ * ‖c‖ := by positivity
    nlinarith

/-- Arithmetic of the large-angle case: the cubic error of the sines is absorbed. -/
lemma wide_real {ϖ ℓ X X' Y s D : ℝ} (hℓ : 0 < ℓ) (hϖ0 : 0 ≤ ϖ) (hϖ : ϖ ≤ 1 / 7) (hX : 0 ≤ X)
    (hY : 0 ≤ Y) (hX' : 0 ≤ X') (hXX : X ≤ X') (hYX : Y ≤ 2 * X') (hs : 0 ≤ s)
    (hc : ℓ * X' ≤ 1) (hsX : ℓ * X' ≤ s)
    (h : (ϖ * ℓ) ^ 2 * (s * (2 * X * X')) -
      ϖ * ℓ * X * (ϖ * ℓ * Y) * ((ϖ * ℓ * X) ^ 2 + (ϖ * ℓ * Y) ^ 2) / 3 ≤ D) :
    ϖ * (ℓ * X) * s / 2 * (ϖ * ℓ * Y) ≤ D := by
  refine le_trans ?_ h
  have e1 : (ϖ * ℓ * X) ^ 2 + (ϖ * ℓ * Y) ^ 2 ≤ 5 / 49 * s := by
    have t1 : ϖ * (ℓ * X') ≤ 1 / 7 * (ℓ * X') := mul_le_mul_of_nonneg_right hϖ (by positivity)
    have t2 : (ϖ * (ℓ * X')) ^ 2 ≤ (1 / 7 * (ℓ * X')) ^ 2 := by gcongr
    have t3 : (ℓ * X') ^ 2 ≤ s := by nlinarith [mul_nonneg hℓ.le hX']
    have t4 : (ϖ * ℓ * X) ^ 2 ≤ (ϖ * (ℓ * X')) ^ 2 := by
      rw [mul_assoc]; gcongr
    have t5 : (ϖ * ℓ * Y) ^ 2 ≤ (ϖ * (ℓ * (2 * X'))) ^ 2 := by
      rw [mul_assoc]; gcongr
    nlinarith
  have e2 : ϖ * ℓ * X * (ϖ * ℓ * Y) * ((ϖ * ℓ * X) ^ 2 + (ϖ * ℓ * Y) ^ 2) / 3 ≤
      ϖ * ℓ * X * (ϖ * ℓ * Y) * (5 / 49 * s) / 3 := by gcongr
  have e3 : (ϖ * ℓ) ^ 2 * (s * (X * Y)) ≤ (ϖ * ℓ) ^ 2 * (s * (2 * X * X')) := by
    have : X * Y ≤ 2 * X * X' := by nlinarith
    gcongr
  have e4 : 0 ≤ (ϖ * ℓ) ^ 2 * (s * (X * Y)) := by positivity
  nlinarith

lemma diff_zero {ϖ ℓ X' w : ℝ} (hℓ : 0 < ℓ) (hϖ0 : 0 < ϖ) (hϖ : ϖ ≤ 1 / 7)
    (hw : |w| ≤ 2 * X') (hc : ℓ * X' ≤ 1) (h : Real.sin (ϖ * ℓ * w) = 0) : w = 0 := by
  by_contra hne
  have hX' : 0 ≤ X' := by linarith [abs_nonneg w]
  have h4 : |ϖ * ℓ * w| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    calc ϖ * ℓ * |w| ≤ ϖ * ℓ * (2 * X') := by gcongr
      _ = ϖ * (2 * (ℓ * X')) := by ring
      _ ≤ 1 / 7 * (2 * 1) := by gcongr
      _ ≤ 1 := by norm_num
  have h5 := abs_sin_ge h4
  rw [h, abs_zero] at h5
  have : 0 < |ϖ * ℓ * w| := abs_pos.2 (by positivity)
  linarith

/-- Two-point factor in the case of a large angle. -/
lemma two_point_wide (hΩ : IsBody Ω) {b ℓ : ℝ} {n : ℕ} (hn : ∀ a, fq n a ∈ Qf Ω b) (hℓ : 0 < ℓ)
    (hϖ : 2 * Real.pi * n / ℓ ≤ 1 / 7) (y c c' : Tor 2) (hc0 : c ≠ 0) (hc'0 : c' ≠ 0)
    (hcc : ‖c‖ ≤ ‖c'‖) (hc : ℓ * ‖c'‖ ≤ 1) (hs : ℓ * ‖c'‖ ≤ sn c c') :
    ∃ h : Tor 2 → ℂ, IsMul Ω b h ∧ h (y + c) = 0 ∧ h (y + c') = 0 ∧
      2 * Real.pi * n / ℓ / 4 * (ℓ * ‖c‖) * sn c c' ≤ ‖h y‖ := by
  set ϖ := 2 * Real.pi * n / ℓ with hϖd
  have hϖ0 : 0 ≤ ϖ := by positivity
  have hϖl : 2 * Real.pi * n = ϖ * ℓ := by rw [hϖd]; field_simp
  set X := ‖c‖ with hX
  set X' := ‖c'‖ with hX'
  have hX0 : 0 < X := norm_pos_iff.2 hc0
  have hX'0 : 0 < X' := norm_pos_iff.2 hc'0
  -- sines of the difference
  let σ : Fin 2 → ℝ := fun a => sr n (c' a - c a)
  have hσ : ∀ a, σ a = Real.sin (ϖ * ℓ * (lf (c' a) - lf (c a))) := fun a => by
    simp only [σ]; rw [sr_sub, hϖl]
  obtain ⟨e, -, he⟩ := Finset.exists_max_image Finset.univ (fun a => |σ a|) ⟨0, Finset.mem_univ _⟩
  set m := |σ e| with hm
  have hσm : ∀ a, |σ a| ≤ m := fun a => he a (Finset.mem_univ _)
  have hm0 : 0 ≤ m := abs_nonneg _
  have hW : ∀ a, |lf (c' a) - lf (c a)| ≤ 2 * X' := fun a => by
    refine (abs_sub _ _).trans ?_
    linarith [abs_lf_le c a, abs_lf_le c' a]
  obtain ⟨Y, hY⟩ : ∃ Y, Y = max |lf (c' 0) - lf (c 0)| |lf (c' 1) - lf (c 1)| := ⟨_, rfl⟩
  have hYa : ∀ a, |lf (c' a) - lf (c a)| ≤ Y := by
    rw [Fin.forall_fin_two, hY]; exact ⟨le_max_left _ _, le_max_right _ _⟩
  have hY2 : Y ≤ 2 * X' := by rw [hY]; exact max_le (hW 0) (hW 1)
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hYa 0)
  have hmY : m ≤ ϖ * ℓ * Y := by
    rw [hm, hσ]
    refine Real.abs_sin_le_abs.trans ?_
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hYa e) (by positivity)
  let h : Tor 2 → ℂ := fun u => ((σ 1 / (2 * m) : ℝ) : ℂ) * sF n 0 (y + c) u -
    ((σ 0 / (2 * m) : ℝ) : ℂ) * sF n 1 (y + c) u
  have hcoef : ∀ a, |σ a / (2 * m)| ≤ 1 / 2 := fun a => by
    rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ 2 * m)]
    refine div_le_of_le_mul₀ (by positivity) (by norm_num) ?_
    linarith [hσm a]
  have hval : ∀ u, h u = ((σ 1 / (2 * m) * sr n (u 0 - (y + c) 0) -
      σ 0 / (2 * m) * sr n (u 1 - (y + c) 1) : ℝ) : ℂ) := fun u => by
    simp [h, sF]
  refine ⟨h, ⟨?_, fun u => ?_⟩, ?_, ?_, ?_⟩
  · exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (sF_mem hΩ (hn 0) (y + c)))
      (Submodule.smul_mem _ _ (sF_mem hΩ (hn 1) (y + c)))
  · rw [hval, Complex.norm_real, Real.norm_eq_abs]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul (hcoef 1) (abs_sr_le n (u 0 - (y + c) 0)) (abs_nonneg _) (by norm_num)
    have h2 := mul_le_mul (hcoef 0) (abs_sr_le n (u 1 - (y + c) 1)) (abs_nonneg _) (by norm_num)
    linarith
  · rw [hval]; simp [sr_zero]
  · rw [hval]
    have : ∀ a, (y + c') a - (y + c) a = c' a - c a := fun a => by simp
    rw [this, this]
    change ((σ 1 / (2 * m) * σ 0 - σ 0 / (2 * m) * σ 1 : ℝ) : ℂ) = 0
    rw [show σ 1 / (2 * m) * σ 0 - σ 0 / (2 * m) * σ 1 = 0 by ring, Complex.ofReal_zero]
  · have h1 : ∀ a, sr n (y a - (y + c) a) = -Real.sin (ϖ * ℓ * lf (c a)) := fun a => by
      rw [Pi.add_apply, sub_add_cancel_left, sr_neg, sr_eq, hϖl]
    have h2 : h y = ((-(Real.sin (ϖ * ℓ * lf (c 0)) * σ 1 - Real.sin (ϖ * ℓ * lf (c 1)) * σ 0) /
        (2 * m) : ℝ) : ℂ) := by
      rw [hval, h1, h1]; congr 1; ring
    rw [h2, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ 2 * m), hσ, hσ]
    have hsn : sn c c' * (2 * X * X') = |crs c c'| := by
      rw [sn, if_neg hc0, div_mul_cancel₀ _ (by positivity)]
    have hcross := cross_sin_ge (a₀ := ϖ * ℓ * lf (c 0)) (a₁ := ϖ * ℓ * lf (c 1))
      (b₀ := ϖ * ℓ * (lf (c' 0) - lf (c 0))) (b₁ := ϖ * ℓ * (lf (c' 1) - lf (c 1)))
      (A := ϖ * ℓ * X) (B := ϖ * ℓ * Y)
      (by rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (abs_lf_le c 0) (by positivity))
      (by rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (abs_lf_le c 1) (by positivity))
      (by rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hYa 0) (by positivity))
      (by rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hYa 1) (by positivity))
    have hcr : |ϖ * ℓ * lf (c 0) * (ϖ * ℓ * (lf (c' 1) - lf (c 1))) -
        ϖ * ℓ * lf (c 1) * (ϖ * ℓ * (lf (c' 0) - lf (c 0)))| = (ϖ * ℓ) ^ 2 * |crs c c'| := by
      have h3 : (0 : ℝ) ≤ (ϖ * ℓ) ^ 2 := by positivity
      conv_rhs => rw [← abs_of_nonneg h3, ← abs_mul]
      congr 1; rw [crs]; ring
    rw [hcr, ← hsn] at hcross
    set D := |Real.sin (ϖ * ℓ * lf (c 0)) * Real.sin (ϖ * ℓ * (lf (c' 1) - lf (c 1))) -
      Real.sin (ϖ * ℓ * lf (c 1)) * Real.sin (ϖ * ℓ * (lf (c' 0) - lf (c 0)))| with hD
    have hs0 : 0 < sn c c' := lt_of_lt_of_le (by positivity) hs
    have hs1 := sn_le_one c c'
    rcases hϖ0.eq_or_lt with h0 | hϖ0
    · rw [← h0]; simp; positivity
    -- the main estimate: `D ≥ ϖ (ℓ X) sn / 2 * m`
    have key : ϖ * (ℓ * X) * sn c c' / 2 * (ϖ * ℓ * Y) ≤ D := by
      exact wide_real hℓ hϖ0.le hϖ hX0.le hY0 hX'0.le hcc hY2 hs0.le (by linarith) (by linarith) hcross
    rcases hm0.eq_or_lt with hm00 | hm00
    · exfalso
      have hsz : ∀ a, lf (c' a) - lf (c a) = 0 := fun a =>
        diff_zero hℓ hϖ0 hϖ (hW a) hc
          ((hσ a).symm.trans (abs_nonpos_iff.1 ((hσm a).trans hm00.ge)))
      have : crs c c' = 0 := by
        have a0 := hsz 0; have a1 := hsz 1
        rw [sub_eq_zero] at a0 a1
        rw [crs, a0, a1]; ring
      rw [this, abs_zero] at hsn
      have : 0 < sn c c' * (2 * X * X') := by positivity
      linarith
    · rw [le_div_iff₀ (by positivity)]
      refine le_trans ?_ key
      have : ϖ / 4 * (ℓ * X) * sn c c' * (2 * m) = ϖ * (ℓ * X) * sn c c' / 2 * m := by ring
      rw [this]; gcongr

/-- Two-point factor. -/
lemma two_point (hΩ : IsBody Ω) {b ℓ : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : ∀ a, fq n a ∈ Qf Ω b)
    (hℓ : 0 < ℓ) (hϖ : 2 * Real.pi * n / ℓ ≤ 1 / 7) (y c c' : Tor 2)
    (hcc : ‖c‖ ≤ ‖c'‖) (hc : ℓ * ‖c'‖ ≤ 1) :
    ∃ h : Tor 2 → ℂ, IsMul Ω (b + b) h ∧ h (y + c) = 0 ∧ h (y + c') = 0 ∧
      (2 * Real.pi * n / ℓ) ^ 2 / 4 * mm ℓ c c' ≤ ‖h y‖ := by
  have hϖ0 : 0 ≤ 2 * Real.pi * n / ℓ := by positivity
  have hX'0 : 0 ≤ ℓ * ‖c'‖ := by positivity
  have hs0 := sn_nonneg c c'
  have hs1 := sn_le_one c c'
  by_cases hcase : c ≠ 0 ∧ c' ≠ 0 ∧ ℓ * ‖c'‖ ≤ sn c c'
  · obtain ⟨h, h1, h2, h3, h4⟩ :=
      two_point_wide hΩ hn hℓ hϖ y c c' hcase.1 hcase.2.1 hcc hc hcase.2.2
    refine ⟨h, h1.mono hΩ hb (by linarith), h2, h3, le_trans ?_ h4⟩
    have e1 : sn c c' ^ (2 / 5 : ℝ) * (ℓ * ‖c'‖) ^ (3 / 5 : ℝ) ≤ sn c c' := by
      calc _ ≤ sn c c' ^ (2 / 5 : ℝ) * sn c c' ^ (3 / 5 : ℝ) := by
            gcongr; exact hcase.2.2
        _ = sn c c' := by
            rw [← Real.rpow_add' hs0 (by norm_num)]; norm_num
    rw [mm]
    have e2 : ℓ * ‖c‖ * (sn c c' ^ (2 / 5 : ℝ) * (ℓ * ‖c'‖) ^ (3 / 5 : ℝ)) ≤
        ℓ * ‖c‖ * sn c c' := by gcongr
    have e3 : (2 * Real.pi * n / ℓ) ^ 2 ≤ 2 * Real.pi * n / ℓ := by nlinarith
    have e4 : 0 ≤ ℓ * ‖c‖ * sn c c' := by positivity
    calc _ ≤ (2 * Real.pi * n / ℓ) / 4 * (ℓ * ‖c‖ * sn c c') := by gcongr
      _ = _ := by ring
  · have hc2 : ℓ * ‖c‖ ≤ 1 := le_trans (by gcongr) hc
    obtain ⟨h, h1, h2, h3⟩ := one_point hΩ hn hℓ hϖ y c hc2
    obtain ⟨h', h1', h2', h3'⟩ := one_point hΩ hn hℓ hϖ y c' hc
    refine ⟨fun x => h x * h' x, h1.mul hΩ hb hb h1', by simp [h2], by simp [h2'], ?_⟩
    rw [norm_mul]
    refine le_trans ?_ (mul_le_mul h3 h3' (by positivity) (norm_nonneg _))
    have e1 : ℓ * ‖c‖ * (sn c c' ^ (2 / 5 : ℝ) * (ℓ * ‖c'‖) ^ (3 / 5 : ℝ)) ≤
        ℓ * ‖c‖ * (ℓ * ‖c'‖) := by
      by_cases h0 : c = 0
      · simp [h0]
      by_cases h0' : c' = 0
      · simp [h0']
      have h5 : sn c c' ≤ ℓ * ‖c'‖ := by
        by_contra hlt
        exact hcase ⟨h0, h0', (not_le.1 hlt).le⟩
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc _ ≤ (ℓ * ‖c'‖) ^ (2 / 5 : ℝ) * (ℓ * ‖c'‖) ^ (3 / 5 : ℝ) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs0 h5 (by norm_num)) (by positivity)
        _ = ℓ * ‖c'‖ := by
            rw [← Real.rpow_add' hX'0 (by norm_num)]; norm_num
    rw [mm]
    calc _ ≤ (2 * Real.pi * n / ℓ) ^ 2 / 4 * (ℓ * ‖c‖ * (ℓ * ‖c'‖)) := by gcongr
      _ = _ := by ring

/-- Product of the factors for a list of near points, ordered by distance. -/
lemma chain (hΩ : IsBody Ω) {b ℓ : ℝ} (hb : 0 ≤ b) {n : ℕ} (hn : ∀ a, fq n a ∈ Qf Ω b)
    (hℓ : 0 < ℓ) (hϖ : 2 * Real.pi * n / ℓ ≤ 1 / 7) (y : Tor 2) :
    ∀ L : List (Tor 2), L.Pairwise (fun c c' => ‖c‖ ≤ ‖c'‖) → (∀ c ∈ L, ℓ * ‖c‖ ≤ 1) →
      ∃ h : Tor 2 → ℂ, IsMul Ω (L.length * b) h ∧ (∀ c ∈ L, h (y + c) = 0) ∧
        ((2 * Real.pi * n / ℓ) ^ 2 / 4) ^ L.length * PA ℓ L ≤ ‖h y‖
  | [], _, _ => ⟨fun _ => 1, IsMul.one hΩ _, by simp, by simp [PA]⟩
  | [c], _, hc => by
    obtain ⟨h, h1, h2, h3⟩ := one_point hΩ hn hℓ hϖ y c (hc c (by simp))
    refine ⟨h, by simpa using h1, by simpa using h2, le_trans ?_ h3⟩
    have hϖ0 : 0 ≤ 2 * Real.pi * n / ℓ := by positivity
    simp only [List.length_singleton, pow_one, PA]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  | c :: c' :: L, hs, hc => by
    rw [List.pairwise_cons, List.pairwise_cons] at hs
    obtain ⟨h, h1, h2, h3⟩ := chain hΩ hb hn hℓ hϖ y L hs.2.2 fun x hx => hc x (by simp [hx])
    obtain ⟨g, g1, g2, g3, g4⟩ := two_point hΩ hb hn hℓ hϖ y c c' (hs.1 c' (by simp))
      (hc c' (by simp))
    refine ⟨fun x => g x * h x, ?_, ?_, ?_⟩
    · have := g1.mul hΩ (by positivity) (by positivity) h1
      convert this using 1
      push_cast [List.length_cons]; ring
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [g2]
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [g3]
      · simp [h2 x hx]
    · rw [norm_mul]
      have hϖ0 : 0 ≤ 2 * Real.pi * n / ℓ := by positivity
      have hϖ1 : (2 * Real.pi * n / ℓ) ^ 2 / 4 ≤ 1 := by nlinarith
      set q := (2 * Real.pi * n / ℓ) ^ 2 / 4 with hq
      have hq0 : 0 ≤ q := by positivity
      have hP := PA_nonneg hℓ.le L
      have hm := mm_nonneg hℓ.le c c'
      refine le_trans ?_ (mul_le_mul g4 h3 (by positivity) (norm_nonneg _))
      calc q ^ (c :: c' :: L).length * PA ℓ (c :: c' :: L)
          = q * (q * mm ℓ c c' * (q ^ L.length * PA ℓ L)) := by
            simp only [List.length_cons, PA]; ring
        _ ≤ 1 * (q * mm ℓ c c' * (q ^ L.length * PA ℓ L)) := by gcongr
        _ = _ := one_mul _

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
