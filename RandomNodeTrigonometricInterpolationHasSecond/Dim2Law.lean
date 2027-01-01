/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Regime
public import RandomNodeTrigonometricInterpolationHasSecond.Planar

/-!
# Means of the inverse square root determinant (Lemma 22)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

/-- Determinant of the gradient form at the further point of a sample. -/
def detS (Ω : Set (Fin 2 → ℝ)) (ρ : ℝ) {m : ℕ} (w : Smp 2 m) : ℝ :=
  (gT stdE (Qf Ω ρ) ρ (range w.1) w.2).det

/-- The same for the nodes in a box. -/
def detL (Ω : Set (Fin 2 → ℝ)) (ρ : ℝ) (L : ℕ) {m : ℕ} (w : Smp 2 m) : ℝ :=
  (gT stdE (Qf Ω ρ) ρ (locS ρ L (range w.1) w.2) w.2).det

lemma measurable_detS (Ω : Set (Fin 2 → ℝ)) (ρ : ℝ) (m : ℕ) :
    Measurable (detS Ω ρ : Smp 2 m → ℝ) := measurable_det_smp _ _ _

lemma measurable_detL (Ω : Set (Fin 2 → ℝ)) (ρ : ℝ) (L m : ℕ) :
    Measurable (detL Ω ρ L : Smp 2 m → ℝ) := measurable_det_loc _ _ _ _

lemma detS_le_detL (Ω : Set (Fin 2 → ℝ)) (ρ : ℝ) (L : ℕ) {m : ℕ} (w : Smp 2 m) :
    detS Ω ρ w ≤ detL Ω ρ L w :=
  det_anti (image_mono (insert_subset_insert (locS_subset _ _ _ _))) _

lemma detS_nonneg (Ω : Set (Fin 2 → ℝ)) (ρ : ℝ) {m : ℕ} (w : Smp 2 m) : 0 ≤ detS Ω ρ w :=
  det_nonneg _ _

lemma continuous_tr_sqrt {h : ℝ} (hh : 0 < h) : Continuous fun D => tr h √D :=
  (continuous_tr hh).comp Real.continuous_sqrt

lemma abs_tr_le {h : ℝ} (hh : 0 < h) (w : ℝ) : |tr h w| ≤ h := by
  rw [abs_of_pos (tr_pos hh w)]; exact tr_le hh w

lemma integrable_tr_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : AEMeasurable f μ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun a => tr h √(f a)) μ :=
  Integrable.of_bound ((continuous_tr_sqrt hh).measurable.comp_aemeasurable hf).aestronglyMeasurable
    h (ae_of_all _ fun _ => by rw [Real.norm_eq_abs]; exact abs_tr_le hh _)

/-- Uniform integrability from Proposition 21 (ii). -/
lemma det_tail (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) : ∃ C t₀ c : ℝ, 0 < C ∧ 1 ≤ t₀ ∧ 0 < c ∧
    ∀ ρ : ℝ, 1 ≤ ρ → ∀ m : ℕ, (m + 1 : ℝ) ≤ pc Ω ρ / γ → ∀ h H : ℝ, t₀ ≤ h → h ≤ H →
      H ≤ Real.exp (c * ρ) →
      ∫ w : Smp 2 m, tr H √(detS Ω ρ w) ≤
        (∫ w : Smp 2 m, tr h √(detS Ω ρ w)) + 16 * C * h ^ (-(1 / 16) : ℝ) := by
  obtain ⟨C, t₀, c, hC, ht, hc, hT⟩ := planar_tail_det hΩ hγ
  refine ⟨C, t₀, c, hC, ht, hc, fun ρ hρ m hm h H hh hH hHe => ?_⟩
  have hh0 : 0 < h := by linarith
  refine integral_tr_le_add (μ := (volume : Measure (Smp 2 m))) (f := fun w => √(detS Ω ρ w)) (measurable_detS Ω ρ m).sqrt hh0 hH hC.le
    fun t ht1 ht2 => ?_
  have ht0 : 0 < t := by linarith
  have h1 := hT ρ hρ m hm t (hh.trans ht1) (ht2.trans hHe)
  have e : {w : Smp 2 m | √(detS Ω ρ w) < 1 / t} =
      {z : Smp 2 m | (gT stdE (Qf Ω ρ) ρ (range z.1) z.2).det < (t ^ 2)⁻¹} := by
    ext w
    simp only [mem_ofPred_eq]
    rw [Real.sqrt_lt' (by positivity), one_div, inv_pow]; rfl
  rw [e]; exact h1

/-- The mean of the limit, as an extended number. -/
def limI (Ω : Set (Fin 2 → ℝ)) (γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, invSqrtDet (gP Ω (pppPoints ω)) ∂(pppMeasure 2 (pppIntensity Ω γ))

lemma intensity_coe {γ : ℝ} (hγ : 0 < γ) :
    ((pppIntensity Ω γ : ℝ≥0) : ℝ) = (volume Ω).toReal / γ :=
  Real.coe_toNNReal _ (div_nonneg ENNReal.toReal_nonneg hγ.le)

/-- Convergence in law of the determinant for the nodes in a box. -/
lemma law_detL (hΩ : IsBody Ω) {γ : ℝ} (hγ : 0 < γ) {ρ : ℕ → ℝ} {m : ℕ → ℕ} (h : Reg Ω γ ρ m)
    (L : ℕ) {φ : ℝ → ℝ} (hφ : Continuous φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) :
    Tendsto (fun j => ∫ z : Smp 2 (m j), φ (detL Ω (ρ j) L z)) atTop
      (𝓝 (∫ ω, φ (gP Ω (pppPoints ω ∩ boxS 2 L)).det ∂(pppMeasure 2 (pppIntensity Ω γ)))) := by
  refine law_box hΩ h.top ?_ L hφ hM
  rw [intensity_coe hγ]; exact h.dens

lemma lim_box (hΩ : IsBody Ω) (lam : ℝ≥0) {φ : ℝ → ℝ} (hφ : Continuous φ) {M : ℝ}
    (hM : ∀ x, |φ x| ≤ M) :
    Tendsto (fun L => ∫ ω, φ (gP Ω (pppPoints ω ∩ boxS 2 L)).det ∂(pppMeasure 2 lam)) atTop
      (𝓝 (∫ ω, φ (gP Ω (pppPoints ω)).det ∂(pppMeasure 2 lam))) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun L =>
    (hφ.measurable.comp_aemeasurable (aemeasurable_det_box hΩ lam L)).aestronglyMeasurable)
    (integrable_const _) (fun L => ae_of_all _ fun ω => hM _) (ae_of_all _ fun ω => ?_)
  exact (hφ.tendsto _).comp (tendsto_det_gP _)

lemma tr_eventually {D : ℝ} (hD : 0 < D) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    ∀ᶠ k in atTop, tr (a k) √D = (√D)⁻¹ := by
  have hs := Real.sqrt_pos.2 hD
  filter_upwards [ha.eventually_ge_atTop (1 / √D), ha.eventually_gt_atTop 0] with k hk hk0
  exact tr_eq_inv hk0 (by rwa [div_le_iff₀ hk0, ← div_le_iff₀' hs])

lemma invSqrtDet_pos {A : Matrix (Fin 2) (Fin 2) ℝ} (h : 0 < A.det) :
    invSqrtDet A = ENNReal.ofReal (√A.det)⁻¹ := if_pos h

/-- The truncated reciprocals converge to `invSqrtDet`. -/
lemma tendsto_invSqrtDet {A : Matrix (Fin 2) (Fin 2) ℝ} (h0 : 0 ≤ A.det) {a : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) :
    Tendsto (fun k => ENNReal.ofReal (tr (a k) √A.det)) atTop (𝓝 (invSqrtDet A)) := by
  rcases h0.eq_or_lt with h | h
  · rw [invSqrtDet, if_neg (by rw [← h]; exact lt_irrefl _), ← h, Real.sqrt_zero]
    refine (ENNReal.tendsto_ofReal_atTop.comp ha).congr' ?_
    filter_upwards [ha.eventually_gt_atTop 0] with k hk
    rw [Function.comp, tr, max_eq_right (inv_pos.2 hk).le, inv_inv]
  · rw [invSqrtDet_pos h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tr_eventually h ha] with k hk
    rw [hk]

/-- **Lemma 22**: the limiting mean is finite. -/
lemma limI_ne_top (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) : limI Ω γ ≠ ⊤ := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C, t₀, c, hC, ht, hc, hT⟩ := det_tail hΩ (mid_gt hγ)
  obtain ⟨ρ, m, hr⟩ := exists_reg Ω hγ0
  have ht0 : 0 < t₀ := by linarith
  set B := t₀ + 16 * C * t₀ ^ (-(1 / 16) : ℝ)
  have h1 : ∀ h, t₀ ≤ h → ∀ L, ∫ ω, tr h √(gP Ω (pppPoints ω ∩ boxS 2 L)).det
      ∂(pppMeasure 2 (pppIntensity Ω γ)) ≤ B := fun h hh L => by
    have hh0 : 0 < h := by linarith
    refine le_of_tendsto (law_detL hΩ hγ0 hr L (continuous_tr_sqrt hh0) fun _ => abs_tr_le hh0 _) ?_
    filter_upwards [hr.count hΩ hγ, hr.top.eventually_ge_atTop 1, hr.exp_large hΩ hγ0 h hc]
      with j h1 h2 h3
    have h4 := hT (ρ j) h2 (m j) h1 t₀ h le_rfl hh (by
      refine le_trans ?_ h3
      have : (1 : ℝ) ≤ ((m j : ℝ) + 1) ^ 2 :=
        one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) (m j)])
      exact le_mul_of_one_le_right hh0.le this)
    have h5 : ∫ w : Smp 2 (m j), tr t₀ √(detS Ω (ρ j) w) ≤ t₀ := by
      calc _ ≤ ∫ _w : Smp 2 (m j), t₀ := integral_mono
            (integrable_tr_sqrt (measurable_detS _ _ _).aemeasurable ht0) (integrable_const _)
            fun w => tr_le ht0 _
        _ = t₀ := by simp
    calc _ ≤ ∫ w : Smp 2 (m j), tr h √(detS Ω (ρ j) w) := integral_mono
          (integrable_tr_sqrt (measurable_detL _ _ _ _).aemeasurable hh0)
          (integrable_tr_sqrt (measurable_detS _ _ _).aemeasurable hh0)
          fun w => tr_anti hh0 (Real.sqrt_le_sqrt (detS_le_detL _ _ _ _))
      _ ≤ _ := h4.trans (add_le_add_left h5 _)
  have h2 : ∀ h, t₀ ≤ h → ∫ ω, tr h √(gP Ω (pppPoints ω)).det
      ∂(pppMeasure 2 (pppIntensity Ω γ)) ≤ B := fun h hh => by
    have hh0 : 0 < h := by linarith
    exact le_of_tendsto' (lim_box hΩ _ (continuous_tr_sqrt hh0) fun _ => abs_tr_le hh0 _) (h1 h hh)
  have ha : Tendsto (fun k : ℕ => (k : ℝ) + t₀) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hm := aemeasurable_det_gP hΩ (pppIntensity Ω γ)
  have h3 : limI Ω γ ≤ ENNReal.ofReal B := by
    calc limI Ω γ = ∫⁻ ω, liminf (fun k : ℕ => ENNReal.ofReal
          (tr ((k : ℝ) + t₀) √(gP Ω (pppPoints ω)).det)) atTop
          ∂(pppMeasure 2 (pppIntensity Ω γ)) :=
          lintegral_congr fun ω => (tendsto_invSqrtDet (det_gP_nonneg _) ha).liminf_eq.symm
      _ ≤ liminf (fun k : ℕ => ∫⁻ ω, ENNReal.ofReal
          (tr ((k : ℝ) + t₀) √(gP Ω (pppPoints ω)).det)
          ∂(pppMeasure 2 (pppIntensity Ω γ))) atTop :=
          lintegral_liminf_le' fun k => ((continuous_tr_sqrt
            (by positivity)).measurable.comp_aemeasurable hm).ennreal_ofReal
      _ ≤ ENNReal.ofReal B := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨k, hk⟩ := hb.exists
          refine hk.trans ?_
          have hk0 : 0 < (k : ℝ) + t₀ := by positivity
          rw [← ofReal_integral_eq_lintegral_ofReal (integrable_tr_sqrt hm hk0)
            (ae_of_all _ fun ω => (tr_pos hk0 _).le)]
          exact ENNReal.ofReal_le_ofReal (h2 _ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  exact (h3.trans_lt ENNReal.ofReal_lt_top).ne

lemma aemeasurable_invSqrtDet (hΩ : IsBody Ω) (lam : ℝ≥0) :
    AEMeasurable (fun ω => invSqrtDet (gP Ω (pppPoints ω))) (pppMeasure 2 lam) :=
  aemeasurable_of_tendsto_metrizable_ae atTop (fun k : ℕ => ((continuous_tr_sqrt
    (by positivity : 0 < (k : ℝ) + 1)).measurable.comp_aemeasurable
      (aemeasurable_det_gP hΩ lam)).ennreal_ofReal)
    (ae_of_all _ fun ω => tendsto_invSqrtDet (det_gP_nonneg _)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

/-- The determinant of the limiting form is almost surely positive. -/
lemma ae_det_pos (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∀ᵐ ω ∂(pppMeasure 2 (pppIntensity Ω γ)), 0 < (gP Ω (pppPoints ω)).det := by
  filter_upwards [ae_lt_top' (aemeasurable_invSqrtDet hΩ _) (limI_ne_top hΩ hγ)] with ω hω
  by_contra h
  rw [invSqrtDet, if_neg h] at hω
  exact lt_irrefl _ hω

/-- Truncated means of the limit are bounded by the full mean. -/
lemma integral_tr_le_limI (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {h : ℝ} (hh : 0 < h) :
    ∫ ω, tr h √(gP Ω (pppPoints ω)).det ∂(pppMeasure 2 (pppIntensity Ω γ)) ≤
      (limI Ω γ).toReal := by
  have hm := aemeasurable_det_gP hΩ (pppIntensity Ω γ)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (tr_pos hh _).le)
    (integrable_tr_sqrt hm hh).aestronglyMeasurable]
  refine ENNReal.toReal_mono (limI_ne_top hΩ hγ) (lintegral_mono_ae ?_)
  filter_upwards [ae_det_pos hΩ hγ] with ω hω
  rw [invSqrtDet_pos hω]
  exact ENNReal.ofReal_le_ofReal (tr_le_inv (Real.sqrt_pos.2 hω))

/-- **Lemma 22**, upper bound: means of the truncated inverse root determinant, uniformly in the
truncation. -/
lemma upper_mean (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) : ∃ c : ℝ, 0 < c ∧ ∀ η : ℝ, 0 < η →
    ∀ (ρ : ℕ → ℝ) (m : ℕ → ℕ), Reg Ω γ ρ m → ∀ᶠ j in atTop, ∀ H : ℝ, 0 < H →
      H ≤ Real.exp (c * ρ j) →
      ∫ w : Smp 2 (m j), tr H √(detS Ω (ρ j) w) ≤ (limI Ω γ).toReal + η := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C, t₀, c, hC, ht, hc, hT⟩ := det_tail hΩ (mid_gt hγ)
  obtain ⟨C₁, hC₁, hT₁⟩ := taylor_wT hΩ
  refine ⟨c, hc, fun η hη ρ m hr => ?_⟩
  -- truncation level
  obtain ⟨h, hht, hh⟩ : ∃ h, t₀ ≤ h ∧ 16 * C * h ^ (-(1 / 16) : ℝ) ≤ η / 3 := by
    have h1 : Tendsto (fun h : ℝ => 16 * C * h ^ (-(1 / 16) : ℝ)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 16 by norm_num)).const_mul (16 * C)
    obtain ⟨h, h2, h3⟩ := ((h1.eventually_le_const (show 0 < η / 3 by positivity)).and
      (eventually_ge_atTop t₀)).exists
    exact ⟨h, h3, h2⟩
  have hh0 : 0 < h := by linarith
  obtain ⟨L, hL⟩ := trace_small hΩ hγ (η := η / 6 / (h ^ 3 * (3 * C₁))) (by positivity)
  have hbox : ∫ ω, tr h √(gP Ω (pppPoints ω ∩ boxS 2 L)).det ∂(pppMeasure 2 (pppIntensity Ω γ)) ≤
      (limI Ω γ).toReal := by
    refine le_trans (integral_mono (integrable_tr_sqrt (aemeasurable_det_box hΩ _ L) hh0)
      (integrable_tr_sqrt (aemeasurable_det_gP hΩ _) hh0) fun ω =>
        tr_anti hh0 (Real.sqrt_le_sqrt (det_gP_anti inter_subset_left)))
      (integral_tr_le_limI hΩ hγ hh0)
  have hlaw := law_detL hΩ hγ0 hr L (continuous_tr_sqrt hh0) fun _ => abs_tr_le hh0 _
  filter_upwards [hL ρ m hr, hr.count hΩ hγ, hr.top.eventually_ge_atTop 1,
    hlaw.eventually_le_const (show _ < (limI Ω γ).toReal + η / 6 by linarith)] with j h1 h2 h3 h4
  intro H hH0 hH
  have hρ : 0 < ρ j := by linarith
  have hiS := fun {t : ℝ} (ht : 0 < t) =>
    integrable_tr_sqrt (measurable_detS Ω (ρ j) (m j)).aemeasurable (μ := volume) ht
  have h5 : ∫ w : Smp 2 (m j), tr h √(detS Ω (ρ j) w) ≤ (limI Ω γ).toReal + η / 3 := by
    have hi1 := integrable_tr_sqrt (measurable_detL Ω (ρ j) L (m j)).aemeasurable (μ := volume) hh0
    have hpt : ∀ w : Smp 2 (m j), detL Ω (ρ j) L w - detS Ω (ρ j) w ≤
        3 * C₁ * trD (Qf Ω (ρ j)) (ρ j) L (range w.1) w.2 := fun w =>
      det_sub_le (image_mono (insert_subset_insert (locS_subset _ _ _ _))) _
        ((hT₁ (ρ j) hρ).1 w.2)
    have htr0 : ∀ w : Smp 2 (m j), 0 ≤ trD (Qf Ω (ρ j)) (ρ j) L (range w.1) w.2 := fun w => by
      have h0 := fun v => sub_nonneg.2 (resid_anti (image_mono (f := kv (Qf Ω (ρ j)))
        (insert_subset_insert (a := w.2) (locS_subset (ρ j) L (range w.1) w.2))) v)
      exact add_nonneg (h0 _) (h0 _)
    have htrm : Measurable fun w : Smp 2 (m j) => trD (Qf Ω (ρ j)) (ρ j) L (range w.1) w.2 := by
      have hd : ∀ u, Continuous fun w : Smp 2 (m j) => dv (Qf Ω (ρ j)) (ρ j) w.2 u :=
        fun u => (continuous_dv _ _ u).comp continuous_snd
      have e1 : ∀ u, Measurable fun w : Smp 2 (m j) =>
          resid (kv (Qf Ω (ρ j)) '' insert w.2 (locS (ρ j) L (range w.1) w.2))
            (dv (Qf Ω (ρ j)) (ρ j) w.2 u) := fun u => by
        simp_rw [locS_range]
        exact measurable_finite_select (g := fun J w => resid (kv (Qf Ω (ρ j)) ''
          insert w.2 (w.1 '' J)) (dv (Qf Ω (ρ j)) (ρ j) w.2 u)) (measurableSet_loc _ L (m j))
          fun J => measurable_resid_insert (continuous_kv _) (continuous_node 2 (m j))
            continuous_snd (hd u) J
      have e2 : ∀ u, Measurable fun w : Smp 2 (m j) =>
          resid (kv (Qf Ω (ρ j)) '' insert w.2 (range w.1)) (dv (Qf Ω (ρ j)) (ρ j) w.2 u) :=
        fun u => by
          simp_rw [← image_univ]
          exact measurable_resid_insert (continuous_kv _) (continuous_node 2 (m j))
            continuous_snd (hd u) univ
      exact ((e1 _).sub (e2 _)).add ((e1 _).sub (e2 _))
    have htri : Integrable fun w : Smp 2 (m j) => trD (Qf Ω (ρ j)) (ρ j) L (range w.1) w.2 := by
      refine Integrable.of_bound htrm.aestronglyMeasurable (2 * C₁) (ae_of_all _ fun w => ?_)
      rw [Real.norm_of_nonneg (htr0 w)]
      have h0 := fun i => (resid_le (kv (Qf Ω (ρ j)) '' insert w.2 (locS (ρ j) L (range w.1) w.2))
        (dv (Qf Ω (ρ j)) (ρ j) w.2 (stdE i))).trans ((hT₁ (ρ j) hρ).1 w.2 i)
      have h0' := fun i => resid_nonneg (kv (Qf Ω (ρ j)) '' insert w.2 (range w.1))
        (dv (Qf Ω (ρ j)) (ρ j) w.2 (stdE i))
      have a0 := h0 0; have a1 := h0 1; have b0 := h0' 0; have b1 := h0' 1
      unfold trD; linarith
    calc _ ≤ ∫ w : Smp 2 (m j), (tr h √(detL Ω (ρ j) L w) +
          h ^ 3 * (3 * C₁) * trD (Qf Ω (ρ j)) (ρ j) L (range w.1) w.2) := by
          refine integral_mono (hiS hh0) (hi1.add (htri.const_mul _)) fun w => ?_
          have e1 := tr_sqrt_sub_le hh0 (detS_le_detL Ω (ρ j) L w)
          have e2 := mul_le_mul_of_nonneg_left (hpt w) (by positivity : 0 ≤ h ^ 3)
          simp only
          linarith
      _ ≤ (limI Ω γ).toReal + η / 6 + η / 6 := by
          rw [integral_add hi1 (htri.const_mul _), integral_const_mul]
          refine add_le_add h4 ?_
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ h ^ 3 * (3 * C₁))
          rwa [mul_div_cancel₀ _ (by positivity)] at this
      _ = _ := by ring
  rcases le_total H h with hHh | hHh
  · refine (integral_mono (hiS hH0) (hiS hh0) fun w => tr_mono hH0 hHh).trans (h5.trans ?_)
    linarith
  · refine (hT (ρ j) h3 (m j) h2 h H hht hHh hH).trans ?_
    exact (add_le_add h5 hh).trans (by linarith)

/-! ## Lower truncation -/

/-- `D^{-1/2}`, cut off continuously for `D ≤ δ`. -/
def lowφ (δ D : ℝ) : ℝ := tr (√δ)⁻¹ √D * min 1 (max 0 (D / δ - 1))

lemma continuous_lowφ {δ : ℝ} (hδ : 0 < δ) : Continuous (lowφ δ) :=
  (continuous_tr_sqrt (inv_pos.2 (Real.sqrt_pos.2 hδ))).mul (by fun_prop)

lemma lowφ_nonneg {δ : ℝ} (hδ : 0 < δ) (D : ℝ) : 0 ≤ lowφ δ D :=
  mul_nonneg (tr_pos (inv_pos.2 (Real.sqrt_pos.2 hδ)) _).le (le_min zero_le_one (le_max_left _ _))

lemma lowφ_le_tr {δ : ℝ} (hδ : 0 < δ) (D : ℝ) : lowφ δ D ≤ tr (√δ)⁻¹ √D :=
  mul_le_of_le_one_right (tr_pos (inv_pos.2 (Real.sqrt_pos.2 hδ)) _).le (min_le_left _ _)

lemma abs_lowφ_le {δ : ℝ} (hδ : 0 < δ) (D : ℝ) : |lowφ δ D| ≤ (√δ)⁻¹ := by
  rw [abs_of_nonneg (lowφ_nonneg hδ D)]
  exact (lowφ_le_tr hδ D).trans (tr_le (inv_pos.2 (Real.sqrt_pos.2 hδ)) _)

lemma lowφ_eq_zero {δ D : ℝ} (hδ : 0 < δ) (h : D ≤ δ) : lowφ δ D = 0 := by
  have : D / δ - 1 ≤ 0 := by rw [sub_nonpos, div_le_one hδ]; exact h
  rw [lowφ, max_eq_left this, min_eq_right zero_le_one, mul_zero]

lemma lowφ_le_inv {δ D : ℝ} (hδ : 0 < δ) (h : 0 < D) : lowφ δ D ≤ (√D)⁻¹ :=
  (lowφ_le_tr hδ D).trans (tr_le_inv (Real.sqrt_pos.2 h))

lemma lowφ_eventually {D : ℝ} (hD : 0 < D) :
    ∀ᶠ k : ℕ in atTop, lowφ ((k : ℝ) + 1)⁻¹ D = (√D)⁻¹ := by
  have ha : Tendsto (fun k : ℕ => (√((k : ℝ) + 1)⁻¹)⁻¹) atTop atTop := by
    have : Tendsto (fun k : ℕ => √((k : ℝ) + 1)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    refine this.congr fun k => ?_
    rw [Real.sqrt_inv, inv_inv]
  filter_upwards [tr_eventually hD ha, eventually_ge_atTop ⌈2 / D⌉₊] with k h1 h2
  have h3 : 2 / D ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast h2)
  have h4 : 2 ≤ D * ((k : ℝ) + 1) := by
    have := (div_le_iff₀ hD).1 h3; nlinarith
  have h5 : 1 ≤ max 0 (D / ((k : ℝ) + 1)⁻¹ - 1) := by
    refine le_max_of_le_right ?_
    rw [div_inv_eq_mul]; linarith
  rw [lowφ, h1, min_eq_left h5, mul_one]

/-- **Lemma 22**, lower bound: a fixed box and a fixed cut-off give almost the full mean. -/
lemma lower_mean (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ (ρ : ℕ → ℝ) (m : ℕ → ℕ), Reg Ω γ ρ m → ∀ᶠ j in atTop,
      (limI Ω γ).toReal - η ≤ ∫ w : Smp 2 (m j), lowφ δ (detL Ω (ρ j) L w) := by
  have hγ0 : 0 < γ := by linarith
  have hm := aemeasurable_det_gP hΩ (pppIntensity Ω γ)
  have hδ : ∀ k : ℕ, 0 < ((k : ℝ) + 1)⁻¹ := fun k => by positivity
  have hint : ∀ k : ℕ, Integrable (fun ω => lowφ ((k : ℝ) + 1)⁻¹ (gP Ω (pppPoints ω)).det)
      (pppMeasure 2 (pppIntensity Ω γ)) := fun k =>
    Integrable.of_bound ((continuous_lowφ (hδ k)).measurable.comp_aemeasurable
      hm).aestronglyMeasurable _ (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs]; exact abs_lowφ_le (hδ k) _)
  have h1 : Tendsto (fun k : ℕ => ∫ ω, lowφ ((k : ℝ) + 1)⁻¹ (gP Ω (pppPoints ω)).det
      ∂(pppMeasure 2 (pppIntensity Ω γ))) atTop (𝓝 (limI Ω γ).toReal) := by
    have hG : Integrable (fun ω => (invSqrtDet (gP Ω (pppPoints ω))).toReal)
        (pppMeasure 2 (pppIntensity Ω γ)) :=
      integrable_toReal_of_lintegral_ne_top (aemeasurable_invSqrtDet hΩ _) (limI_ne_top hΩ hγ)
    have h2 : (limI Ω γ).toReal = ∫ ω, (invSqrtDet (gP Ω (pppPoints ω))).toReal
        ∂(pppMeasure 2 (pppIntensity Ω γ)) := by
      rw [integral_toReal (aemeasurable_invSqrtDet hΩ _)
        (ae_lt_top' (aemeasurable_invSqrtDet hΩ _) (limI_ne_top hΩ hγ))]; rfl
    rw [h2]
    have hval : ∀ ω, 0 < (gP Ω (pppPoints ω)).det →
        (invSqrtDet (gP Ω (pppPoints ω))).toReal = (√(gP Ω (pppPoints ω)).det)⁻¹ := fun ω h => by
      rw [invSqrtDet_pos h, ENNReal.toReal_ofReal (by positivity)]
    refine tendsto_integral_of_dominated_convergence _ (fun k => (hint k).aestronglyMeasurable) hG
      (fun k => ?_) ?_
    · filter_upwards [ae_det_pos hΩ hγ] with ω hω
      rw [Real.norm_of_nonneg (lowφ_nonneg (hδ k) _), hval ω hω]
      exact lowφ_le_inv (hδ k) hω
    · filter_upwards [ae_det_pos hΩ hγ] with ω hω
      rw [hval ω hω]
      exact tendsto_const_nhds.congr' ((lowφ_eventually hω).mono fun k hk => hk.symm)
  obtain ⟨k, hk⟩ := (h1.eventually_const_lt
    (show (limI Ω γ).toReal - η < (limI Ω γ).toReal by linarith)).exists
  obtain ⟨L, hL⟩ := ((lim_box hΩ (pppIntensity Ω γ) (continuous_lowφ (hδ k))
    (abs_lowφ_le (hδ k))).eventually_const_lt hk).exists
  refine ⟨_, hδ k, L, fun ρ m hr => ?_⟩
  filter_upwards [(law_detL hΩ hγ0 hr L (continuous_lowφ (hδ k))
    (abs_lowφ_le (hδ k))).eventually_const_lt hL] with j hj using hj.le

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
