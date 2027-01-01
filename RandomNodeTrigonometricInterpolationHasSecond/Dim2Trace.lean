/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2GradLaw

/-!
# The mean trace of the change of the gradient form (Lemma 22)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

/-- Change of the residual at the further point when the nodes outside a box are left out. -/
def Dl (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (L : ℕ) (S : Set (Tor 2)) (y : Tor 2) : ℝ :=
  wT Q (locS ρ L S y) y - wT Q S y

lemma Dl_nonneg (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (L : ℕ) (S : Set (Tor 2)) (y : Tor 2) :
    0 ≤ Dl Q ρ L S y := sub_nonneg.2 (wT_anti (locS_subset ρ L S y) y)

lemma Dl_le_one (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (L : ℕ) (S : Set (Tor 2)) (y : Tor 2) :
    Dl Q ρ L S y ≤ 1 := by
  have := wT_le_one Q (locS ρ L S y) y
  have := wT_nonneg Q S y
  unfold Dl; linarith

lemma measurable_Dl (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (L m : ℕ) :
    Measurable fun z : Smp 2 m => Dl Q ρ L (range z.1) z.2 :=
  (measurable_wT_loc Q ρ L m).sub (measurable_wT_smp Q m)

/-- Change of the trace of the gradient form. -/
def trD (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (L : ℕ) (S : Set (Tor 2)) (x : Tor 2) : ℝ :=
  (resid (kv Q '' insert x (locS ρ L S x)) (dv Q ρ x (stdE 0)) -
    resid (kv Q '' insert x S) (dv Q ρ x (stdE 0))) +
  (resid (kv Q '' insert x (locS ρ L S x)) (dv Q ρ x (stdE 1)) -
    resid (kv Q '' insert x S) (dv Q ρ x (stdE 1)))

/-- The points of the enlarged set near `x + v` are, apart from `x`, near `x`. -/
lemma locS_insert_subset {ρ : ℝ} {L : ℕ} (hρ : 2 * (L + 1 : ℝ) ≤ ρ) (S : Set (Tor 2)) (x : Tor 2)
    {v : Tor 2} (hv : ρ * ‖v‖ ≤ 1 / 2) :
    locS ρ L (insert x S) (x + v) ⊆ insert x (locS ρ (L + 1) S x) := by
  rintro s ⟨rfl | hs, hb⟩
  · exact mem_insert _ _
  · refine mem_insert_of_mem _ ⟨hs, ?_⟩
    have := liftR_sub hρ hb (v := -v) (by rwa [norm_neg])
    rwa [show s - (x + v) - -v = s - x by abel] at this

/-- Pointwise bound of the change of the form by the change of the residual. -/
lemma form_diff_le {ρ : ℝ} {L : ℕ} {C : ℝ} (hρ : 2 * (L + 1 : ℝ) ≤ ρ)
    (hC : ∀ (x : Tor 2) (u : Fin 2 → ℝ),
      ‖kv (Qf Ω ρ) (x + toT ρ u) - (kv (Qf Ω ρ) x + dv (Qf Ω ρ) ρ x u)‖ ≤ C * ‖u‖ ^ 2)
    (S : Set (Tor 2)) (x : Tor 2) {v : Tor 2} (hv : ρ * ‖v‖ ≤ 1 / 2) :
    qT Ω ρ (locS ρ (L + 1) S x) x (liftR ρ v) - qT Ω ρ S x (liftR ρ v) ≤
      2 * Dl (Qf Ω ρ) ρ L (insert x S) (x + v) + 2 * (C * (ρ * ‖v‖) ^ 2) ^ 2 := by
  have hρ0 : 0 < ρ := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have h1 := hC x (liftR ρ v)
  rw [toT_liftR hρ0.ne', norm_liftR hρ0.le] at h1
  have hsub : insert x (locS ρ (L + 1) S x) ⊆ insert x S := insert_subset_insert (locS_subset _ _ _ _)
  have h2 := resid_sub_triangle (image_mono (f := kv (Qf Ω ρ)) hsub)
    (kv (Qf Ω ρ) x + dv (Qf Ω ρ) ρ x (liftR ρ v)) (kv (Qf Ω ρ) (x + v))
  rw [resid_add_of_mem (mem_image_of_mem _ (mem_insert _ _)),
    resid_add_of_mem (mem_image_of_mem _ (mem_insert _ _))] at h2
  have h3 : wT (Qf Ω ρ) (insert x (locS ρ (L + 1) S x)) (x + v) ≤
      wT (Qf Ω ρ) (locS ρ L (insert x S) (x + v)) (x + v) :=
    wT_anti (locS_insert_subset hρ S x hv) _
  have h4 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  unfold qT Dl
  unfold wT at h3 ⊢
  linarith

lemma qT_diff_eq (ρ : ℝ) (S' S : Set (Tor 2)) (x : Tor 2) (u : Fin 2 → ℝ) :
    qT Ω ρ S' x u - qT Ω ρ S x u =
      (gT stdE (Qf Ω ρ) ρ S' x 0 0 - gT stdE (Qf Ω ρ) ρ S x 0 0) * u 0 ^ 2 +
      2 * (gT stdE (Qf Ω ρ) ρ S' x 0 1 - gT stdE (Qf Ω ρ) ρ S x 0 1) * u 0 * u 1 +
      (gT stdE (Qf Ω ρ) ρ S' x 1 1 - gT stdE (Qf Ω ρ) ρ S x 1 1) * u 1 ^ 2 := by
  have h := fun T : Set (Tor 2) => gradForm_quad (kv (Qf Ω ρ) '' insert x T)
    (fun i => dv (Qf Ω ρ) ρ x (stdE i)) (u 0) (u 1)
  rw [qT_eq, qT_eq]
  have h1 := h S'
  have h2 := h S
  unfold gT
  linarith

lemma trD_eq (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (L : ℕ) (S : Set (Tor 2)) (x : Tor 2) :
    trD Q ρ L S x = (gT stdE Q ρ (locS ρ L S x) x 0 0 - gT stdE Q ρ S x 0 0) +
      (gT stdE Q ρ (locS ρ L S x) x 1 1 - gT stdE Q ρ S x 1 1) := by
  simp only [trD, gT, gradForm_diag_zero, gradForm_diag_one]

lemma measurable_near_Dl (Q : Finset (Fin 2 → ℤ)) (ρ r : ℝ) (L m : ℕ) :
    Measurable fun p : Smp 2 m × Tor 2 =>
      if ‖p.2‖ ≤ r then Dl Q ρ L (insert p.1.2 (range p.1.1)) (p.1.2 + p.2) else 0 := by
  refine Measurable.ite (measurableSet_le measurable_snd.norm measurable_const) ?_
    measurable_const
  have e : (fun p : Smp 2 m × Tor 2 => Dl Q ρ L (insert p.1.2 (range p.1.1)) (p.1.2 + p.2)) =
      (fun z : Smp 2 (m + 1) => Dl Q ρ L (range z.1) z.2) ∘ joinMap := by
    ext p; simp only [Function.comp, range_joinMap]; rfl
  rw [e]; exact (measurable_Dl Q ρ L (m + 1)).comp (continuous_joinMap 2 m).measurable

lemma integrable_near_Dl (Q : Finset (Fin 2 → ℤ)) (ρ r : ℝ) (L m : ℕ) :
    Integrable fun p : Smp 2 m × Tor 2 =>
      if ‖p.2‖ ≤ r then Dl Q ρ L (insert p.1.2 (range p.1.1)) (p.1.2 + p.2) else 0 := by
  haveI : IsProbabilityMeasure (volume : Measure (Smp 2 m × Tor 2)) := by
    have : (volume : Measure (Smp 2 m × Tor 2)) = (volume : Measure (Smp 2 m)).prod volume := rfl
    rw [this]; infer_instance
  refine Integrable.of_bound (measurable_near_Dl Q ρ r L m).aestronglyMeasurable 1
    (ae_of_all _ fun p => ?_)
  split_ifs
  · rw [Real.norm_of_nonneg (Dl_nonneg _ _ _ _ _)]; exact Dl_le_one _ _ _ _ _
  · simp

/-- Trace at one node, averaged over a small square. -/
lemma trace_point {ρ h : ℝ} {L : ℕ} {C : ℝ} (hρ : 2 * (L + 1 : ℝ) ≤ ρ) (hh : 0 < h)
    (hh2 : h ≤ 1 / 2)
    (hC : ∀ (x : Tor 2) (u : Fin 2 → ℝ),
      ‖kv (Qf Ω ρ) (x + toT ρ u) - (kv (Qf Ω ρ) x + dv (Qf Ω ρ) ρ x u)‖ ≤ C * ‖u‖ ^ 2)
    {m : ℕ} (w : Smp 2 m)
    (hi : Integrable fun v : Tor 2 => if ‖v‖ ≤ h / ρ then
      Dl (Qf Ω ρ) ρ L (insert w.2 (range w.1)) (w.2 + v) else 0) :
    (ρ ^ 2)⁻¹ * (4 * h ^ 4 / 3 * trD (Qf Ω ρ) ρ (L + 1) (range w.1) w.2) ≤
      2 * (∫ v : Tor 2, if ‖v‖ ≤ h / ρ then
        Dl (Qf Ω ρ) ρ L (insert w.2 (range w.1)) (w.2 + v) else 0) +
      2 * C ^ 2 * h ^ 4 * (4 * h ^ 2 / ρ ^ 2) := by
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hρ0 : 0 < ρ := by linarith
  have hiff : ∀ v : Tor 2, ρ * ‖v‖ ≤ h ↔ ‖v‖ ≤ h / ρ := fun v => by
    rw [le_div_iff₀ hρ0, mul_comm]
  have hv : volume.real {v : Tor 2 | ‖v‖ ≤ h / ρ} ≤ 4 * h ^ 2 / ρ ^ 2 := by
    have := volume_ball_tor (d := 2) (h / ρ) (by positivity)
    have e : {v : Tor 2 | ‖v‖ ≤ h / ρ} = Metric.closedBall 0 (h / ρ) := by ext v; simp
    rw [e]; refine this.trans_eq (by ring)
  have hms : MeasurableSet {v : Tor 2 | ‖v‖ ≤ h / ρ} :=
    measurableSet_le measurable_norm measurable_const
  rw [trD_eq, ← integral_liftR hρ0 hh.le (by linarith)
    (b := gT stdE (Qf Ω ρ) ρ (locS ρ (L + 1) (range w.1) w.2) w.2 0 1 -
      gT stdE (Qf Ω ρ) ρ (range w.1) w.2 0 1)]
  have hK : Integrable fun v : Tor 2 =>
      {v : Tor 2 | ‖v‖ ≤ h / ρ}.indicator (fun _ => 2 * C ^ 2 * h ^ 4) v :=
    (integrable_const _).indicator hms
  calc _ ≤ ∫ v : Tor 2, (2 * (if ‖v‖ ≤ h / ρ then
        Dl (Qf Ω ρ) ρ L (insert w.2 (range w.1)) (w.2 + v) else 0) +
        {v : Tor 2 | ‖v‖ ≤ h / ρ}.indicator (fun _ => 2 * C ^ 2 * h ^ 4) v) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun v => ?_) ((hi.const_mul 2).add hK)
          (ae_of_all _ fun v => ?_)
        · simp only [Pi.zero_apply]
          split_ifs
          · rw [← qT_diff_eq]
            exact sub_nonneg.2 (resid_anti (image_mono
              (insert_subset_insert (locS_subset _ _ _ _))) _)
          · exact le_rfl
        · simp only [indicator, mem_ofPred_eq, hiff]
          split_ifs with h1
          · rw [← qT_diff_eq]
            have h1' := (hiff v).2 h1
            refine (form_diff_le hρ hC (range w.1) w.2 (h1'.trans hh2)).trans ?_
            have h2 : (C * (ρ * ‖v‖) ^ 2) ^ 2 ≤ C ^ 2 * h ^ 4 := by
              rw [mul_pow, ← pow_mul]
              exact mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) h1' 4) (sq_nonneg C)
            linarith
          · simp
    _ ≤ _ := by
        rw [integral_add (hi.const_mul 2) hK, integral_const_mul, integral_indicator_const _ hms,
          smul_eq_mul, mul_comm (volume.real _)]
        gcongr

/-- **Lemma 22**, mean trace: the change of the form is controlled by the change of the residual at
a uniform further point, weighted with the number of nodes near that point. -/
lemma mean_trace (hΩ : IsBody Ω) : ∃ C : ℝ, 0 < C ∧ ∀ (ρ h : ℝ) (L m : ℕ), 2 * (L + 1 : ℝ) ≤ ρ →
    0 < h → h ≤ 1 / 2 →
    ∫ w : Smp 2 m, trD (Qf Ω ρ) ρ (L + 1) (range w.1) w.2 ≤ C * h ^ 2 +
      C * (ρ ^ 2 / (m + 1)) / h ^ 4 *
        ∫ z : Smp 2 (m + 1), cnt (h / ρ) z * Dl (Qf Ω ρ) ρ L (range z.1) z.2 := by
  obtain ⟨C, hC, hT⟩ := taylor_kv hΩ
  refine ⟨6 * C ^ 2 + 2, by positivity, fun ρ h L m hρ hh hh2 => ?_⟩
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hρ0 : 0 < ρ := by linarith
  set G : Smp 2 m × Tor 2 → ℝ := fun p => if ‖p.2‖ ≤ h / ρ then
    Dl (Qf Ω ρ) ρ L (insert p.1.2 (range p.1.1)) (p.1.2 + p.2) else 0 with hG
  have hGi : Integrable G ((volume : Measure (Smp 2 m)).prod volume) :=
    integrable_near_Dl (Qf Ω ρ) ρ (h / ρ) L m
  set J := ∫ z : Smp 2 (m + 1), cnt (h / ρ) z * Dl (Qf Ω ρ) ρ L (range z.1) z.2 with hJ
  have h1 : (m + 1 : ℝ) * ∫ p, G p = J := by
    have h2 : ∀ i : Fin (m + 1), ∫ p, G p = ∫ z : Smp 2 (m + 1),
        if ‖z.1 i - z.2‖ ≤ h / ρ then Dl (Qf Ω ρ) ρ L (range z.1) z.2 else 0 := fun i =>
      palm_integral (F := Dl (Qf Ω ρ) ρ L) (measurable_Dl _ _ _ _) (h / ρ) i
    have h3 : J = ∑ i : Fin (m + 1), ∫ z : Smp 2 (m + 1),
        if ‖z.1 i - z.2‖ ≤ h / ρ then Dl (Qf Ω ρ) ρ L (range z.1) z.2 else 0 := by
      rw [← integral_finsetSum]
      · refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [cnt, Finset.sum_mul, ite_mul, one_mul, zero_mul]
      · intro i _
        refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun z => ?_)
        · exact Measurable.ite (measurableSet_le (by fun_prop : Continuous fun z : Smp 2 (m + 1) =>
            ‖z.1 i - z.2‖).measurable measurable_const) (measurable_Dl _ _ _ _) measurable_const
        · split_ifs
          · rw [Real.norm_of_nonneg (Dl_nonneg _ _ _ _ _)]; exact Dl_le_one _ _ _ _ _
          · simp
    rw [h3, Finset.sum_congr rfl fun i _ => (h2 i).symm]
    simp
  have h4 : ∫ p, G p = ∫ w : Smp 2 m, ∫ v : Tor 2, G (w, v) := integral_prod _ hGi
  have htr0 : ∀ w : Smp 2 m, 0 ≤ trD (Qf Ω ρ) ρ (L + 1) (range w.1) w.2 := fun w => by
    have h0 := fun v => sub_nonneg.2 (resid_anti (image_mono (f := kv (Qf Ω ρ))
      (insert_subset_insert (a := w.2) (locS_subset ρ (L + 1) (range w.1) w.2))) v)
    exact add_nonneg (h0 _) (h0 _)
  have h5 : ∫ w : Smp 2 m, (ρ ^ 2)⁻¹ * (4 * h ^ 4 / 3 *
      trD (Qf Ω ρ) ρ (L + 1) (range w.1) w.2) ≤
      ∫ w : Smp 2 m, (2 * (∫ v : Tor 2, G (w, v)) +
        2 * C ^ 2 * h ^ 4 * (4 * h ^ 2 / ρ ^ 2)) := by
    refine integral_mono_of_nonneg (ae_of_all _ fun w => ?_)
      ((hGi.integral_prod_left.const_mul 2).add (integrable_const _)) ?_
    · have := htr0 w; simp only [Pi.zero_apply]; positivity
    · filter_upwards [hGi.prod_right_ae] with w hw
      exact trace_point hρ hh hh2 (fun x u => (hT ρ hρ0 x u).2) w hw
  rw [integral_const_mul, integral_const_mul, integral_add (hGi.integral_prod_left.const_mul 2)
    (integrable_const _), integral_const_mul, ← h4] at h5
  simp only [integral_const, probReal_univ, one_smul] at h5
  set A := ∫ w : Smp 2 m, trD (Qf Ω ρ) ρ (L + 1) (range w.1) w.2
  have hm : (0 : ℝ) < m + 1 := by positivity
  have h6 : ∫ p, G p = J / (m + 1) := by rw [← h1]; field_simp
  have hJ0 : 0 ≤ J := integral_nonneg fun z => mul_nonneg (cnt_nonneg _ _) (Dl_nonneg _ _ _ _ _)
  rw [h6] at h5
  have h7 : A ≤ 6 * C ^ 2 * h ^ 2 + 3 / 2 * (ρ ^ 2 / (m + 1)) / h ^ 4 * J := by
    have h8 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ ρ ^ 2 * (3 / (4 * h ^ 4)) by positivity)
    have e1 : ρ ^ 2 * (3 / (4 * h ^ 4)) * ((ρ ^ 2)⁻¹ * (4 * h ^ 4 / 3 * A)) = A := by field_simp
    rw [e1] at h8
    refine h8.trans_eq ?_
    field_simp
    ring
  refine h7.trans (add_le_add ?_ ?_)
  · gcongr; linarith
  · gcongr; nlinarith [sq_nonneg C]

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
