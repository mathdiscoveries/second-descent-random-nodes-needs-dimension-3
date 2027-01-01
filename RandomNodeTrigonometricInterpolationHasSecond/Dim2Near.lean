/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Law

/-!
# The residual near one node (Proposition 23, geometric part)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

lemma continuous_qT (Ω : Set (Fin 2 → ℝ)) (ρ : ℝ) (S : Set (Tor 2)) (x : Tor 2) :
    Continuous (qT Ω ρ S x) := by
  have h : qT Ω ρ S x = fun u => resid (kv (Qf Ω ρ) '' insert x S)
      ((u 0 : ℂ) • dv (Qf Ω ρ) ρ x (stdE 0) + (u 1 : ℂ) • dv (Qf Ω ρ) ρ x (stdE 1)) :=
    funext fun u => qT_eq Ω ρ S x u
  rw [h]
  exact (continuous_resid _).comp (by fun_prop)

lemma volume_qT_lt (ρ : ℝ) (S : Set (Tor 2)) (x : Tor 2)
    (hd : 0 < (gT stdE (Qf Ω ρ) ρ S x).det) {s : ℝ} (hs : 0 ≤ s) :
    volume {u : Fin 2 → ℝ | qT Ω ρ S x u < s ^ 2} =
      ENNReal.ofReal (Real.pi * s ^ 2 * (√(gT stdE (Qf Ω ρ) ρ S x).det)⁻¹) := by
  simp_rw [qT_eq]
  exact volume_form_lt _ (fun i => dv (Qf Ω ρ) ρ x (stdE i)) hd hs

lemma volume_box (r : ℝ) (hr : 0 ≤ r) :
    volume (Metric.closedBall (0 : Fin 2 → ℝ) r) = ENNReal.ofReal (4 * r ^ 2) := by
  rw [Real.volume_pi_closedBall _ hr, Fintype.card_fin]
  congr 1; ring

/-- Area of the displacements for which the residual at a point near a node is small. -/
lemma near_upper {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C)
    (hT : ∀ (S : Set (Tor 2)) (x v : Tor 2),
      |√(wT (Qf Ω ρ) (insert x S) (x + v)) - √(qT Ω ρ S x (liftR ρ v))| ≤ C * (ρ * ‖v‖) ^ 2)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (S : Set (Tor 2)) (x : Tor 2) :
    volume.real {v : Tor 2 | ‖v‖ ≤ a / ρ ∧ wT (Qf Ω ρ) (insert x S) (x + v) < 1 / t} ≤
      (ρ ^ 2)⁻¹ * (Real.pi * (√(1 / t) + C * a ^ 2) ^ 2 *
        tr (4 * a ^ 2 / (Real.pi * (√(1 / t) + C * a ^ 2) ^ 2))
          √(gT stdE (Qf Ω ρ) ρ S x).det) := by
  set s := √(1 / t) + C * a ^ 2 with hs
  have hs0 : 0 < s := by positivity
  set D := (gT stdE (Qf Ω ρ) ρ S x).det with hD
  set B : Set (Fin 2 → ℝ) := Metric.closedBall 0 a ∩ {u | qT Ω ρ S x u < s ^ 2} with hB
  have hBm : MeasurableSet B := measurableSet_closedBall.inter
    (measurableSet_lt (continuous_qT Ω ρ S x).measurable measurable_const)
  have h1 : {v : Tor 2 | ‖v‖ ≤ a / ρ ∧ wT (Qf Ω ρ) (insert x S) (x + v) < 1 / t} ⊆
      {v | liftR ρ v ∈ B} := by
    rintro v ⟨hv, hw⟩
    have hv' : ρ * ‖v‖ ≤ a := by rwa [le_div_iff₀ hρ, mul_comm] at hv
    refine ⟨by rw [mem_closedBall_zero_iff, norm_liftR hρ.le]; exact hv', ?_⟩
    have h2 := (abs_le.1 (hT S x v)).1
    have h3 : √(wT (Qf Ω ρ) (insert x S) (x + v)) < √(1 / t) :=
      Real.sqrt_lt_sqrt (wT_nonneg _ _ _) hw
    have h4 : C * (ρ * ‖v‖) ^ 2 ≤ C * a ^ 2 := by gcongr
    have h5 : √(qT Ω ρ S x (liftR ρ v)) < s := by linarith
    exact (Real.sqrt_lt' hs0).1 h5
  have hR : 0 ≤ Real.pi * s ^ 2 * tr (4 * a ^ 2 / (Real.pi * s ^ 2)) √D :=
    mul_nonneg (by positivity) (tr_pos (by positivity) _).le
  have hvolB : volume B ≤ ENNReal.ofReal (Real.pi * s ^ 2 * tr (4 * a ^ 2 / (Real.pi * s ^ 2)) √D) := by
    rcases le_total (1 / (4 * a ^ 2 / (Real.pi * s ^ 2))) √D with h | h
    · have hD0 : 0 < D := Real.sqrt_pos.1 (lt_of_lt_of_le (by positivity) h)
      rw [tr_eq_inv (by positivity) h, ← volume_qT_lt ρ S x hD0 hs0.le]
      exact measure_mono inter_subset_right
    · have h2 : tr (4 * a ^ 2 / (Real.pi * s ^ 2)) √D = 4 * a ^ 2 / (Real.pi * s ^ 2) := by
        rw [tr, max_eq_right (by rwa [one_div] at h), inv_inv]
      rw [h2, mul_div_cancel₀ _ (by positivity), ← volume_box a ha.le]
      exact measure_mono inter_subset_left
  have h6 : volume {v : Tor 2 | ‖v‖ ≤ a / ρ ∧ wT (Qf Ω ρ) (insert x S) (x + v) < 1 / t} ≤
      ENNReal.ofReal ((ρ ^ 2)⁻¹ * (Real.pi * s ^ 2 * tr (4 * a ^ 2 / (Real.pi * s ^ 2)) √D)) := by
    rw [ENNReal.ofReal_mul (by positivity)]
    refine (measure_mono h1).trans ((volume_liftR hρ hBm).1.trans ?_)
    gcongr
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h6

/-- The other direction, for the nodes of a box and a determinant above `δ`. -/
lemma near_lower {ρ C δ : ℝ} {L : ℕ} (hρ : 2 * (L + 1 : ℝ) ≤ ρ) (hC : 0 < C) (hδ : 0 < δ)
    (hN : ∀ (x : Tor 2) (i : Fin 2), ‖dv (Qf Ω ρ) ρ x (stdE i)‖ ^ 2 ≤ C)
    (hT : ∀ (S : Set (Tor 2)) (x v : Tor 2),
      |√(wT (Qf Ω ρ) (insert x S) (x + v)) - √(qT Ω ρ S x (liftR ρ v))| ≤ C * (ρ * ‖v‖) ^ 2)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hr2 : r ≤ 1 / 2) (hrt : r ^ 2 = C / δ * (1 / t))
    (hσ : 0 ≤ √(1 / t) - C * r ^ 2) (S : Set (Tor 2)) (x : Tor 2) :
    (ρ ^ 2)⁻¹ * (Real.pi * (√(1 / t) - C * r ^ 2) ^ 2 *
        lowφ δ (gT stdE (Qf Ω ρ) ρ (locS ρ L S x) x).det) ≤
      volume.real {v : Tor 2 | ‖v‖ ≤ r / ρ ∧
        wT (Qf Ω ρ) (locS ρ (L + 1) (insert x S) (x + v)) (x + v) < 1 / t} := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hρ0 : 0 < ρ := by linarith
  set σ := √(1 / t) - C * r ^ 2 with hσd
  set S' := locS ρ L S x with hS'
  set D := (gT stdE (Qf Ω ρ) ρ S' x).det with hD
  rcases le_or_gt D δ with hDδ | hDδ
  · rw [lowφ_eq_zero hδ hDδ, mul_zero, mul_zero]; exact measureReal_nonneg
  have hD0 : 0 < D := hδ.trans hDδ
  set B : Set (Fin 2 → ℝ) := {u | qT Ω ρ S' x u < σ ^ 2} with hB
  have hBm : MeasurableSet B := measurableSet_lt (continuous_qT Ω ρ S' x).measurable measurable_const
  have hs1 : σ ≤ √(1 / t) := by rw [hσd]; linarith [mul_nonneg hC.le (sq_nonneg r)]
  have hBr : ∀ u ∈ B, ‖u‖ ≤ r := fun u hu => by
    refine (pi_norm_le_iff_of_nonneg hr.le).2 fun i => ?_
    have h1 : qT Ω ρ S' x u ≤ 1 / t := by
      refine (le_of_lt hu).trans ?_
      calc σ ^ 2 ≤ √(1 / t) ^ 2 := pow_le_pow_left₀ hσ hs1 2
        _ = 1 / t := Real.sq_sqrt (by positivity)
    rw [qT_eq] at h1
    have h2 := form_coord_le (D := fun i => dv (Qf Ω ρ) ρ x (stdE i)) (hN x) h1 i
    have h3 : δ * u i ^ 2 ≤ C * (1 / t) :=
      (mul_le_mul_of_nonneg_right hDδ.le (sq_nonneg _)).trans h2
    have h4 : u i ^ 2 ≤ r ^ 2 := by
      rw [hrt, div_mul_eq_mul_div, le_div_iff₀ hδ]; linarith
    rw [Real.norm_eq_abs]
    exact abs_le_of_sq_le_sq h4 hr.le
  have hsub : {v | liftR ρ v ∈ B} ⊆ {v : Tor 2 | ‖v‖ ≤ r / ρ ∧
      wT (Qf Ω ρ) (locS ρ (L + 1) (insert x S) (x + v)) (x + v) < 1 / t} := by
    intro v hv
    have h1 := hBr _ hv
    rw [norm_liftR hρ0.le] at h1
    refine ⟨by rw [le_div_iff₀ hρ0, mul_comm]; exact h1, ?_⟩
    have h2 : insert x S' ⊆ locS ρ (L + 1) (insert x S) (x + v) := by
      rintro s (rfl | hs)
      · refine ⟨mem_insert _ _, fun a => ?_⟩
        have h3 : ‖liftR ρ (s - (s + v))‖ ≤ r := by
          rw [norm_liftR hρ0.le, show s - (s + v) = -v by abel, norm_neg]; exact h1
        have h4 := abs_le.1 (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm (liftR ρ (s - (s + v))) a)).trans h3)
        push_cast
        constructor <;> linarith [h4.1, h4.2]
      · refine ⟨mem_insert_of_mem _ hs.1, ?_⟩
        rw [show s - (x + v) = s - x - v by abel]
        exact liftR_sub hρ hs.2 (h1.trans hr2)
    refine (wT_anti h2 _).trans_lt ?_
    have h3 := (abs_le.1 (hT S' x v)).2
    have h4 : √(qT Ω ρ S' x (liftR ρ v)) < σ := by
      have hσ0 : 0 < σ := by
        refine hσ.lt_of_ne fun h0 => ?_
        have : qT Ω ρ S' x (liftR ρ v) < σ ^ 2 := hv
        rw [← h0] at this
        have h5 : 0 ≤ qT Ω ρ S' x (liftR ρ v) := resid_nonneg _ _
        linarith [this, h5, show (0 : ℝ) ^ 2 = 0 by norm_num]
      exact (Real.sqrt_lt' hσ0).2 hv
    have h5 : C * (ρ * ‖v‖) ^ 2 ≤ C * r ^ 2 := by gcongr
    have h6 : √(wT (Qf Ω ρ) (insert x S') (x + v)) < √(1 / t) := by linarith
    exact (Real.sqrt_lt_sqrt_iff (wT_nonneg _ _ _)).1 h6
  have hbox : B ⊆ fbox 2 ρ := fun u hu => mem_fbox_of_norm ((hBr u hu).trans_lt (by linarith))
  have h7 : volume {v : Tor 2 | liftR ρ v ∈ B} =
      ENNReal.ofReal ((ρ ^ 2)⁻¹ * (Real.pi * σ ^ 2 * (√D)⁻¹)) := by
    rw [(volume_liftR hρ0 hBm).2 hbox, volume_qT_lt ρ S' x hD0 hσ,
      ← ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (measureReal_mono hsub)
  rw [Measure.real, h7, ENNReal.toReal_ofReal (by positivity)]
  gcongr
  exact lowφ_le_inv hδ hD0

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
