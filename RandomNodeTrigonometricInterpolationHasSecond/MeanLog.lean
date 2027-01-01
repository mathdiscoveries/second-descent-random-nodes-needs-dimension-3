/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.MeanLogAux

/-!
# The mean logarithm of the residual (Lemmas 2 and 3)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace MeanLog

/-- The residual of the `j`-th point given the earlier ones. -/
def stepW (Q : Finset (Fin d → ℤ)) {p : ℕ} (u : Fin p → Tor d) (j : Fin p) : ℝ :=
  wT Q (u '' Iio j) (u j)

/-- Determinant formula of the proof of Lemma 3, in logarithmic form. -/
lemma sum_neg_log_stepW_le {Q : Finset (Fin d → ℤ)} {p : ℕ} (hp : p = Q.card) (e : Fin p ≃ Q)
    {u : Fin p → Tor d} (hu : cdet (fun j => (e j).1) u ≠ 0) :
    (∀ j, 0 < stepW Q u j) ∧
      ∑ j, -Real.log (stepW Q u j) ≤
        p * Real.log p - 2 * Real.log ‖cdet (fun j => (e j).1) u‖ := by
  have h := cdet_sq_le hp e u
  have hD : 0 < ‖cdet (fun j => (e j).1) u‖ := norm_pos_iff.2 hu
  have hpp : (0 : ℝ) < (p : ℝ) ^ p := by
    rcases p.eq_zero_or_pos with rfl | h0
    · simp
    · positivity
  have hpos : 0 < ∏ j, stepW Q u j := lt_of_lt_of_le (by positivity) h
  have hW : ∀ j, 0 < stepW Q u j := fun j =>
    lt_of_le_of_ne (wT_nonneg _ _ _) fun h0 => hpos.ne' (Finset.prod_eq_zero (Finset.mem_univ j)
      h0.symm)
  refine ⟨hW, ?_⟩
  have h1 := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow, Real.log_pow] at h1
  have h2 : Real.log (∏ j, stepW Q u j) = ∑ j, Real.log (stepW Q u j) :=
    Real.log_prod fun j _ => (hW j).ne'
  change _ ≤ Real.log (∏ j, stepW Q u j) at h1
  rw [h2] at h1
  rw [Finset.sum_neg_distrib]
  push_cast at h1
  linarith

/-- For any bijection `e : Fin p ≃ Q`, the character determinant is almost surely nonzero. -/
lemma ae_cdet_equiv {Q : Finset (Fin d → ℤ)} {p : ℕ} (e : Fin p ≃ Q) :
    ∀ᵐ u : Fin p → Tor d, cdet (fun j => (e j).1) u ≠ 0 :=
  ae_cdet_ne_zero (Subtype.val_injective.comp e.injective)

lemma measurable_stepW (Q : Finset (Fin d → ℤ)) {p : ℕ} (j : Fin p) :
    Measurable fun u : Fin p → Tor d => stepW Q u j :=
  measurable_wT_image (fun i => continuous_apply i) (continuous_apply j) _

/-- The sum of the mean logarithms is at most `p log p`. -/
lemma sum_lintegral_stepW_le {Q : Finset (Fin d → ℤ)} {p : ℕ} (hp : p = Q.card) (e : Fin p ≃ Q) :
    ∑ j, ∫⁻ u : Fin p → Tor d, ENNReal.ofReal (-Real.log (stepW Q u j)) ≤
      ENNReal.ofReal (p * Real.log p) := by
  set D : (Fin p → Tor d) → ℂ := cdet (fun j => (e j).1) with hD
  have hDc : Continuous D := continuous_cdet _
  obtain ⟨η, hη⟩ := exists_separating Q
  have hinj : Function.Injective fun j => dotZ η ((e j).1) := fun a b h =>
    e.injective (Subtype.ext (hη (e a).2 (e b).2 h))
  set L : ℝ := Real.log (p.factorial : ℝ) with hL
  have h1 : ∫⁻ u, ENNReal.ofReal (L - Real.log ‖D u‖) ≤ ENNReal.ofReal L :=
    lintegral_cdet_le η _ p _ hinj le_rfl
  have hnn : ∀ u, 0 ≤ L - Real.log ‖D u‖ := fun u => sub_nonneg.2 (log_norm_cdet_le _ u le_rfl)
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast p.factorial_pos)
  have hint : Integrable fun u => L - Real.log ‖D u‖ := by
    refine ⟨(measurable_const.sub
      (Real.measurable_log.comp hDc.norm.measurable)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)]
    exact h1.trans_lt ENNReal.ofReal_lt_top
  have hint2 : Integrable fun u => Real.log ‖D u‖ := by
    have h := (integrable_const L).sub hint
    refine h.congr (ae_of_all _ fun u => ?_)
    simp only [Pi.sub_apply]; ring
  have h2 : 0 ≤ ∫ u, Real.log ‖D u‖ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn),
      ENNReal.ofReal_le_ofReal_iff hL0, integral_sub (integrable_const _) hint2] at h1
    simp only [integral_const, probReal_univ, one_smul] at h1
    linarith
  have hint3 : Integrable fun u => (p : ℝ) * Real.log p - 2 * Real.log ‖D u‖ :=
    (integrable_const _).sub (hint2.const_mul 2)
  have hstep0 : ∀ (u : Fin p → Tor d) (j : Fin p), 0 ≤ -Real.log (stepW Q u j) := fun u j =>
    neg_nonneg.2 (Real.log_nonpos (wT_nonneg _ _ _) (wT_le_one _ _ _))
  have hsw : ∫⁻ u : Fin p → Tor d, ∑ j, ENNReal.ofReal (-Real.log (stepW Q u j)) =
      ∑ j, ∫⁻ u : Fin p → Tor d, ENNReal.ofReal (-Real.log (stepW Q u j)) :=
    lintegral_finsetSum _ fun j _ =>
      (Real.measurable_log.comp (measurable_stepW Q j)).neg.ennreal_ofReal
  rw [← hsw]
  calc ∫⁻ u : Fin p → Tor d, ∑ j, ENNReal.ofReal (-Real.log (stepW Q u j))
      ≤ ∫⁻ u, ENNReal.ofReal ((p : ℝ) * Real.log p - 2 * Real.log ‖D u‖) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_cdet_equiv e] with u hu
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => hstep0 u j]
        exact ENNReal.ofReal_le_ofReal (sum_neg_log_stepW_le hp e hu).2
    _ = ENNReal.ofReal (∫ u, ((p : ℝ) * Real.log p - 2 * Real.log ‖D u‖)) := by
        refine (ofReal_integral_eq_lintegral_ofReal hint3 ?_).symm
        filter_upwards [ae_cdet_equiv e] with u hu
        exact (Finset.sum_nonneg fun j _ => hstep0 u j).trans (sum_neg_log_stepW_le hp e hu).2
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_sub (integrable_const _) (hint2.const_mul 2)]
        simp only [integral_const, probReal_univ, one_smul]
        have h8 : ∫ u, 2 * Real.log ‖D u‖ = 2 * ∫ u, Real.log ‖D u‖ := integral_const_mul _ _
        rw [h8]
        exact sub_le_self _ (mul_nonneg zero_le_two h2)

lemma measurable_wT_smp (Q : Finset (Fin d → ℤ)) (m : ℕ) :
    Measurable fun z : Smp d m => wT Q (range z.1) z.2 :=
  measurable_wT_range (fun i => (continuous_apply i).comp continuous_fst) continuous_snd

/-- The first `m` points and the `j`-th point, `m ≤ j`. -/
lemma measurePreserving_step {m p : ℕ} (hm : m ≤ p) (j : Fin p) (hj : m ≤ j) :
    MeasurePreserving (fun u : Fin p → Tor d =>
      ((fun k => u (Fin.castLE hm k), u j) : Smp d m)) volume volume :=
  measurePreserving_smp (Fin.castLE_injective hm) fun k h => by
    have h1 := congrArg Fin.val h
    simp only [Fin.val_castLE] at h1
    omega

lemma stepW_le_wT {Q : Finset (Fin d → ℤ)} {m p : ℕ} (hm : m ≤ p) (j : Fin p) (hj : m ≤ j)
    (u : Fin p → Tor d) :
    stepW Q u j ≤ wT Q (range fun k => u (Fin.castLE hm k)) (u j) := by
  refine wT_anti ?_ _
  rintro _ ⟨k, rfl⟩
  exact ⟨_, Fin.lt_def.2 (by simp only [Fin.val_castLE]; omega), rfl⟩

end MeanLog

open MeanLog

/-- Almost surely an iid point has a positive residual with respect to fewer than `|Q|` nodes. -/
theorem ae_wT_pos {Q : Finset (Fin d → ℤ)} {m : ℕ} (hm : m < Q.card) :
    ∀ᵐ z : Smp d m, 0 < wT Q (range z.1) z.2 := by
  let e : Fin Q.card ≃ Q := Q.equivFin.symm
  have hmp := measurePreserving_step (d := d) hm.le ⟨m, hm⟩ le_rfl
  have hset : MeasurableSet {z : Smp d m | 0 < wT Q (range z.1) z.2} :=
    measurableSet_lt measurable_const (measurable_wT_smp Q m)
  rw [← hmp.map_eq, ae_map_iff hmp.aemeasurable hset]
  filter_upwards [ae_cdet_equiv e] with u hu
  exact ((sum_neg_log_stepW_le rfl e hu).1 ⟨m, hm⟩).trans_le (stepW_le_wT hm.le _ le_rfl u)

/-- **Lemma 3.** `E log (1 / W_S(y)) ≤ p / (p - m) log p` for `m < p = |Q|` nodes. -/
theorem mean_log {Q : Finset (Fin d → ℤ)} {m : ℕ} (hm : m < Q.card) :
    ∫⁻ z : Smp d m, ENNReal.ofReal (-Real.log (wT Q (range z.1) z.2)) ≤
      ENNReal.ofReal ((Q.card : ℝ) / (Q.card - m) * Real.log Q.card) := by
  let e : Fin Q.card ≃ Q := Q.equivFin.symm
  set I := ∫⁻ z : Smp d m, ENNReal.ofReal (-Real.log (wT Q (range z.1) z.2)) with hI
  have hj : ∀ j ∈ Finset.Ici (⟨m, hm⟩ : Fin Q.card),
      I ≤ ∫⁻ u : Fin Q.card → Tor d, ENNReal.ofReal (-Real.log (stepW Q u j)) := fun j hj => by
    have hmj : m ≤ j := Fin.le_def.1 (Finset.mem_Ici.1 hj)
    have hF : Measurable fun z : Smp d m => ENNReal.ofReal (-Real.log (wT Q (range z.1) z.2)) :=
      (Real.measurable_log.comp (measurable_wT_smp Q m)).neg.ennreal_ofReal
    rw [hI, ← (measurePreserving_step (d := d) hm.le j hmj).lintegral_comp hF]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_cdet_equiv e] with u hu
    refine ENNReal.ofReal_le_ofReal (neg_le_neg ?_)
    exact Real.log_le_log ((sum_neg_log_stepW_le rfl e hu).1 j) (stepW_le_wT hm.le j hmj u)
  have h1 : ((Q.card - m : ℕ) : ℝ≥0∞) * I ≤ ENNReal.ofReal (Q.card * Real.log Q.card) := by
    refine le_trans ?_ (sum_lintegral_stepW_le rfl e)
    calc ((Q.card - m : ℕ) : ℝ≥0∞) * I = ∑ _j ∈ Finset.Ici (⟨m, hm⟩ : Fin Q.card), I := by
          rw [Finset.sum_const, Fin.card_Ici, nsmul_eq_mul]
      _ ≤ _ := (Finset.sum_le_sum hj).trans
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  have hc : (0 : ℝ) < Q.card - m := sub_pos.2 (by exact_mod_cast hm)
  have h2 : ((Q.card - m : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((Q.card : ℝ) - m) := by
    rw [← Nat.cast_sub hm.le, ENNReal.ofReal_natCast]
  rw [h2, mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hc).ne')
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_div_of_pos hc] at h1
  refine h1.trans_eq ?_
  congr 1
  ring

end

end RandomNodeTrigonometricInterpolationHasSecond
