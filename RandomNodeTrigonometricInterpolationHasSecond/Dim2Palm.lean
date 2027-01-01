/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Near

/-!
# Sums over the nodes near the further point (Proposition 23, probabilistic part)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)} {d : ℕ}

/-- Probability of an event near the `i`-th node, seen from that node. -/
lemma palm_prob {m : ℕ} {P : Set (Tor d) → Tor d → Prop}
    (hP : MeasurableSet {z : Smp d (m + 1) | P (range z.1) z.2}) (r : ℝ) (i : Fin (m + 1)) :
    Integrable (fun w : Smp d m => volume.real {v : Tor d | ‖v‖ ≤ r ∧
      P (insert w.2 (range w.1)) (w.2 + v)}) ∧
    volume.real {z : Smp d (m + 1) | ‖z.1 i - z.2‖ ≤ r ∧ P (range z.1) z.2} =
      ∫ w : Smp d m, volume.real {v : Tor d | ‖v‖ ≤ r ∧ P (insert w.2 (range w.1)) (w.2 + v)} := by
  haveI : IsProbabilityMeasure (volume : Measure (Smp d m × Tor d)) := by
    have : (volume : Measure (Smp d m × Tor d)) = (volume : Measure (Smp d m)).prod volume := rfl
    rw [this]; infer_instance
  let F : Set (Tor d) → Tor d → ℝ := fun S y => if P S y then 1 else 0
  have hF : Measurable fun z : Smp d (m + 1) => F (range z.1) z.2 :=
    Measurable.ite hP measurable_const measurable_const
  have h1 := palm_integral hF r i
  have hz : MeasurableSet {z : Smp d (m + 1) | ‖z.1 i - z.2‖ ≤ r ∧ P (range z.1) z.2} :=
    (measurableSet_le (by fun_prop : Continuous fun z : Smp d (m + 1) =>
      ‖z.1 i - z.2‖).measurable measurable_const).inter hP
  have hjoin : MeasurableSet {p : Smp d m × Tor d | P (insert p.1.2 (range p.1.1)) (p.1.2 + p.2)} := by
    have := (continuous_joinMap d m).measurable hP
    refine cast (congrArg _ ?_) this
    ext p; simp only [mem_preimage, mem_ofPred_eq, range_joinMap]; rfl
  have hp : MeasurableSet {p : Smp d m × Tor d | ‖p.2‖ ≤ r ∧
      P (insert p.1.2 (range p.1.1)) (p.1.2 + p.2)} :=
    (measurableSet_le measurable_snd.norm measurable_const).inter hjoin
  have e1 : ∫ z : Smp d (m + 1), (if ‖z.1 i - z.2‖ ≤ r then F (range z.1) z.2 else 0) =
      volume.real {z : Smp d (m + 1) | ‖z.1 i - z.2‖ ≤ r ∧ P (range z.1) z.2} := by
    rw [← integral_indicator_one hz]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [F, indicator, mem_ofPred_eq, Pi.one_apply, ite_and]
  have hpi : Integrable (fun p : Smp d m × Tor d => {p : Smp d m × Tor d | ‖p.2‖ ≤ r ∧
      P (insert p.1.2 (range p.1.1)) (p.1.2 + p.2)}.indicator (1 : Smp d m × Tor d → ℝ) p)
      ((volume : Measure (Smp d m)).prod volume) := (integrable_const (1 : ℝ)).indicator hp
  have e2 : ∀ w : Smp d m, ∫ v : Tor d, {p : Smp d m × Tor d | ‖p.2‖ ≤ r ∧
      P (insert p.1.2 (range p.1.1)) (p.1.2 + p.2)}.indicator (1 : Smp d m × Tor d → ℝ) (w, v) =
      volume.real {v : Tor d | ‖v‖ ≤ r ∧ P (insert w.2 (range w.1)) (w.2 + v)} := fun w => by
    exact integral_indicator_one (μ := (volume : Measure (Tor d)))
      (measurable_prodMk_left (x := w) hp)
  refine ⟨by simpa only [e2] using hpi.integral_prod_left, ?_⟩
  rw [← e1, ← h1]
  simp_rw [← e2]
  rw [← integral_prod _ hpi]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [F, indicator, mem_ofPred_eq, Pi.one_apply, ite_and]

/-- Two given nodes are both near the further point. -/
lemma two_near {m : ℕ} {i k : Fin m} (hik : i ≠ k) {r : ℝ} (hr : 0 ≤ r) :
    volume.real {z : Smp d m | ‖z.1 i - z.2‖ ≤ r ∧ ‖z.1 k - z.2‖ ≤ r} ≤ ((2 * r) ^ d) ^ 2 := by
  let s : Fin m → Set (Tor d) := fun l => if l = i ∨ l = k then Metric.closedBall 0 r else univ
  have hs : MeasurableSet (Set.pi univ s) := MeasurableSet.univ_pi fun l => by
    simp only [s]; split_ifs
    · exact measurableSet_closedBall
    · exact MeasurableSet.univ
  have h1 : {z : Smp d m | ‖z.1 i - z.2‖ ≤ r ∧ ‖z.1 k - z.2‖ ≤ r} ⊆
      (fun (z : Smp d m) (i : Fin m) => z.1 i - z.2) ⁻¹' (Set.pi univ s) := by
    rintro z ⟨h1, h2⟩ l _
    simp only [s]
    split_ifs with h
    · rcases h with rfl | rfl
      · simpa using h1
      · simpa using h2
    · trivial
  have h2 : volume (Set.pi univ s) = volume (Metric.closedBall (0 : Tor d) r) ^ 2 := by
    rw [volume_pi_pi, Finset.prod_eq_mul i k hik]
    · simp [s, sq]
    · rintro l _ ⟨h3, h4⟩
      simp only [s, h3, h4, or_self, if_false]
      exact volume_torus_univ_eq_one d
    · simp
    · simp
  refine (measureReal_mono h1).trans ?_
  rw [Measure.real, (mp_center d m).measure_preimage hs.nullMeasurableSet, h2, ENNReal.toReal_pow]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (volume_ball_tor r hr) 2

lemma measurableSet_wT_lt (Q : Finset (Fin d → ℤ)) (m : ℕ) (b : ℝ) :
    MeasurableSet {z : Smp d m | wT Q (range z.1) z.2 < b} :=
  measurableSet_lt (measurable_wT_smp Q m) measurable_const

/-- Upper bound for the probability of a small residual with a near node. -/
lemma near_prob_upper {ρ C : ℝ} (hρ : 0 < ρ) (hC : 0 < C)
    (hT : ∀ (S : Set (Tor 2)) (x v : Tor 2),
      |√(wT (Qf Ω ρ) (insert x S) (x + v)) - √(qT Ω ρ S x (liftR ρ v))| ≤ C * (ρ * ‖v‖) ^ 2)
    {t a : ℝ} (ht : 0 < t) (ha : 0 < a) (m : ℕ) :
    volume.real {z : Smp 2 (m + 1) | wT (Qf Ω ρ) (range z.1) z.2 < 1 / t ∧
        ∃ i, ρ * ‖z.1 i - z.2‖ < a} ≤
      (m + 1 : ℝ) * ((ρ ^ 2)⁻¹ * (Real.pi * (√(1 / t) + C * a ^ 2) ^ 2 *
        ∫ w : Smp 2 m, tr (4 * a ^ 2 / (Real.pi * (√(1 / t) + C * a ^ 2) ^ 2)) √(detS Ω ρ w))) := by
  have hH : 0 < 4 * a ^ 2 / (Real.pi * (√(1 / t) + C * a ^ 2) ^ 2) := by positivity
  have h1 : {z : Smp 2 (m + 1) | wT (Qf Ω ρ) (range z.1) z.2 < 1 / t ∧
        ∃ i, ρ * ‖z.1 i - z.2‖ < a} ⊆
      ⋃ i : Fin (m + 1), {z | ‖z.1 i - z.2‖ ≤ a / ρ ∧ wT (Qf Ω ρ) (range z.1) z.2 < 1 / t} := by
    rintro z ⟨hz, i, hi⟩
    refine mem_iUnion.2 ⟨i, ?_, hz⟩
    rw [le_div_iff₀ hρ, mul_comm]; exact hi.le
  refine (measureReal_mono h1).trans ((measureReal_iUnion_fintype_le _).trans ?_)
  have h2 : ∀ i : Fin (m + 1), volume.real {z : Smp 2 (m + 1) | ‖z.1 i - z.2‖ ≤ a / ρ ∧
      wT (Qf Ω ρ) (range z.1) z.2 < 1 / t} ≤ (ρ ^ 2)⁻¹ * (Real.pi * (√(1 / t) + C * a ^ 2) ^ 2 *
        ∫ w : Smp 2 m, tr (4 * a ^ 2 / (Real.pi * (√(1 / t) + C * a ^ 2) ^ 2)) √(detS Ω ρ w)) := by
    intro i
    obtain ⟨hi, he⟩ := palm_prob (P := fun S y => wT (Qf Ω ρ) S y < 1 / t)
      (measurableSet_wT_lt (Qf Ω ρ) (m + 1) (1 / t)) (a / ρ) i
    rw [he, ← integral_const_mul, ← integral_const_mul]
    exact integral_mono hi (((integrable_tr_sqrt (measurable_detS Ω ρ m).aemeasurable
      hH).const_mul _).const_mul _) fun w => near_upper hρ hC hT ht ha (range w.1) w.2
  refine (Finset.sum_le_sum fun i _ => h2 i).trans_eq ?_
  simp

/-- Bonferroni's inequality for events that need a near node. -/
lemma bonferroni {m : ℕ} {r : ℝ} (hr : 0 ≤ r) {E : Set (Smp d m)} (hE : MeasurableSet E) :
    ∑ i, volume.real {z : Smp d m | ‖z.1 i - z.2‖ ≤ r ∧ z ∈ E} - (m : ℝ) ^ 2 * ((2 * r) ^ d) ^ 2 ≤
      volume.real E := by
  let f : Fin m → Smp d m → ℝ := fun i z => if ‖z.1 i - z.2‖ ≤ r ∧ z ∈ E then 1 else 0
  have hms : ∀ i, MeasurableSet {z : Smp d m | ‖z.1 i - z.2‖ ≤ r ∧ z ∈ E} := fun i =>
    (measurableSet_le (by fun_prop : Continuous fun z : Smp d m =>
      ‖z.1 i - z.2‖).measurable measurable_const).inter hE
  have hfm : ∀ i, Measurable (f i) := fun i =>
    Measurable.ite (hms i) measurable_const measurable_const
  have hf01 : ∀ i z, f i z = 0 ∨ f i z = 1 := fun i z => by
    simp only [f]; split_ifs <;> simp
  have hfi : ∀ i, Integrable (f i) := fun i =>
    Integrable.of_bound (hfm i).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rcases hf01 i z with h | h <;> simp [h])
  have hffi : ∀ i k, Integrable fun z => f i z * f k z := fun i k =>
    Integrable.of_bound ((hfm i).mul (hfm k)).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rcases hf01 i z with h | h <;> rcases hf01 k z with h' | h' <;> simp [h, h'])
  have h1 : ∀ i, ∫ z, f i z = volume.real {z : Smp d m | ‖z.1 i - z.2‖ ≤ r ∧ z ∈ E} := fun i => by
    rw [← integral_indicator_one (hms i)]
    exact integral_congr_ae (ae_of_all _ fun z => by
      simp only [f, indicator, mem_ofPred_eq, Pi.one_apply])
  have h2 : ∀ i k, i ≠ k → ∫ z, f i z * f k z ≤ ((2 * r) ^ d) ^ 2 := fun i k hik => by
    refine le_trans ?_ (two_near (d := d) hik hr)
    have hm2 : MeasurableSet {z : Smp d m | ‖z.1 i - z.2‖ ≤ r ∧ ‖z.1 k - z.2‖ ≤ r} :=
      (measurableSet_le (by fun_prop : Continuous fun z : Smp d m =>
        ‖z.1 i - z.2‖).measurable measurable_const).inter
      (measurableSet_le (by fun_prop : Continuous fun z : Smp d m =>
        ‖z.1 k - z.2‖).measurable measurable_const)
    rw [← integral_indicator_one hm2]
    refine integral_mono (hffi i k) ((integrable_const (1 : ℝ)).indicator hm2) fun z => ?_
    simp only [f, indicator, mem_ofPred_eq, Pi.one_apply]
    split_ifs with a b c <;> simp_all
  have hpt : ∀ z, ∑ i, f i z - ∑ i, ∑ k ∈ Finset.univ.erase i, f i z * f k z ≤
      E.indicator (1 : Smp d m → ℝ) z := fun z => by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz, Pi.one_apply]
      set c := ∑ i, f i z with hc
      have e1 : ∑ i, ∑ k ∈ Finset.univ.erase i, f i z * f k z = c ^ 2 - c := by
        have e2 : ∀ i, ∑ k ∈ Finset.univ.erase i, f i z * f k z = f i z * c - f i z := fun i => by
          rw [Finset.sum_erase_eq_sub (Finset.mem_univ i), ← Finset.mul_sum]
          congr 1
          rcases hf01 i z with h | h <;> simp [h]
        simp_rw [e2]
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sq]
      rw [e1]; nlinarith [sq_nonneg (c - 1)]
    · have : ∀ i, f i z = 0 := fun i => by simp [f, hz]
      simp [this, hz]
  have h3 : ∫ z, (∑ i, f i z - ∑ i, ∑ k ∈ Finset.univ.erase i, f i z * f k z) ≤ volume.real E := by
    rw [← integral_indicator_one hE]
    exact integral_mono ((integrable_finsetSum _ fun i _ => hfi i).sub
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hffi i k))
      ((integrable_const (1 : ℝ)).indicator hE) hpt
  rw [integral_sub (integrable_finsetSum _ fun i _ => hfi i)
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hffi i k),
    integral_finsetSum _ fun i _ => hfi i,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hffi i k] at h3
  simp_rw [h1] at h3
  refine le_trans (sub_le_sub_left ?_ _) h3
  calc ∑ i, ∫ z, ∑ k ∈ Finset.univ.erase i, f i z * f k z
      ≤ ∑ _i : Fin m, (m : ℝ) * ((2 * r) ^ d) ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [integral_finsetSum _ fun k _ => hffi i k]
        calc _ ≤ ∑ _k ∈ Finset.univ.erase i, ((2 * r) ^ d) ^ 2 :=
              Finset.sum_le_sum fun k hk => h2 i k (Finset.ne_of_mem_erase hk).symm
          _ ≤ ∑ _k : Fin m, ((2 * r) ^ d) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun _ _ _ => by positivity
          _ = _ := by simp
    _ = _ := by simp; ring

/-- Lower bound for the probability of a small residual in a box. -/
lemma near_prob_lower {ρ C δ : ℝ} {L : ℕ} (hρ : 2 * (L + 1 : ℝ) ≤ ρ) (hC : 0 < C) (hδ : 0 < δ)
    (hN : ∀ (x : Tor 2) (i : Fin 2), ‖dv (Qf Ω ρ) ρ x (stdE i)‖ ^ 2 ≤ C)
    (hT : ∀ (S : Set (Tor 2)) (x v : Tor 2),
      |√(wT (Qf Ω ρ) (insert x S) (x + v)) - √(qT Ω ρ S x (liftR ρ v))| ≤ C * (ρ * ‖v‖) ^ 2)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (hr2 : r ≤ 1 / 2) (hrt : r ^ 2 = C / δ * (1 / t))
    (hσ : 0 ≤ √(1 / t) - C * r ^ 2) (m : ℕ) :
    (m + 1 : ℝ) * ((ρ ^ 2)⁻¹ * (Real.pi * (√(1 / t) - C * r ^ 2) ^ 2 *
        ∫ w : Smp 2 m, lowφ δ (detL Ω ρ L w))) - (m + 1 : ℝ) ^ 2 * ((2 * (r / ρ)) ^ 2) ^ 2 ≤
      volume.real {z : Smp 2 (m + 1) |
        wT (Qf Ω ρ) (locS ρ (L + 1) (range z.1) z.2) z.2 < 1 / t} := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hρ0 : 0 < ρ := by linarith
  have hE : MeasurableSet {z : Smp 2 (m + 1) |
      wT (Qf Ω ρ) (locS ρ (L + 1) (range z.1) z.2) z.2 < 1 / t} :=
    measurableSet_lt (measurable_wT_loc _ _ _ _) measurable_const
  refine le_trans ?_ (bonferroni (r := r / ρ) (by positivity) hE)
  push_cast
  refine sub_le_sub_right ?_ _
  have h2 : ∀ i : Fin (m + 1), (ρ ^ 2)⁻¹ * (Real.pi * (√(1 / t) - C * r ^ 2) ^ 2 *
        ∫ w : Smp 2 m, lowφ δ (detL Ω ρ L w)) ≤
      volume.real {z : Smp 2 (m + 1) | ‖z.1 i - z.2‖ ≤ r / ρ ∧
        z ∈ {z : Smp 2 (m + 1) | wT (Qf Ω ρ) (locS ρ (L + 1) (range z.1) z.2) z.2 < 1 / t}} := by
    intro i
    obtain ⟨hi, he⟩ := palm_prob
      (P := fun S y => wT (Qf Ω ρ) (locS ρ (L + 1) S y) y < 1 / t) hE (r / ρ) i
    refine le_trans ?_ he.ge
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono (((Integrable.of_bound ((continuous_lowφ hδ).measurable.comp
      (measurable_detL Ω ρ L m)).aestronglyMeasurable _ (ae_of_all _ fun w => by
        rw [Real.norm_eq_abs]; exact abs_lowφ_le hδ _)).const_mul _).const_mul _) hi
      fun w => near_lower hρ hC hδ hN hT ht hr hr2 hrt hσ (range w.1) w.2
  refine le_trans (Eq.le ?_) (Finset.sum_le_sum fun i _ => h2 i)
  simp

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
