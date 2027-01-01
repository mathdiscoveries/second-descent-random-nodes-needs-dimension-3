/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Law

/-!
# Properties of the constant (Section 15, last part)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

/-! ## The form without any condition -/

lemma resid_empty {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (v : H) : resid (∅ : Set H) v = ‖v‖ ^ 2 := by
  have h : van (∅ : Set H) = ⊤ := by simp [van]
  have h2 : (van (∅ : Set H)).starProjection v = v :=
    Submodule.starProjection_eq_self_iff.2 (by rw [h]; trivial)
  rw [resid, h2]

/-- The gradient form when no value is prescribed. -/
def gInf (Ω : Set (Fin 2 → ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  gradForm (∅ : Set (HP Ω)) fun i => dP Ω 0 (stdE i)

lemma inner_clP (hΩ : IsBody Ω) {f g : (Fin 2 → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    ⟪clP Ω f, clP Ω g⟫_ℂ = ∫ w in Ω, g w * conj (f w) := by
  rw [clP_eq hΩ hf, clP_eq hΩ hg, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_cont hΩ hf).coeFn_toLp, (memLp_cont hΩ hg).coeFn_toLp] with w h1 h2
  rw [h1, h2, RCLike.inner_apply]

lemma dF_mul_conj (hΩ : IsBody Ω) (u v w : Fin 2 → ℝ) :
    dF Ω v w * conj (dF Ω u w) =
      ((4 * Real.pi ^ 2 * (volume Ω).toReal⁻¹ * ((∑ i, w i * v i) * ∑ i, w i * u i) : ℝ) : ℂ) := by
  have h1 : ((√(volume Ω).toReal)⁻¹ : ℂ) * ((√(volume Ω).toReal)⁻¹ : ℂ) =
      (((volume Ω).toReal⁻¹ : ℝ) : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (vol_pos hΩ).le, Complex.ofReal_inv]
  simp only [dF, map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_I, Complex.conj_conj,
    map_ofNat, map_neg, neg_neg]
  calc _ = (((√(volume Ω).toReal)⁻¹ : ℂ) * ((√(volume Ω).toReal)⁻¹ : ℂ)) *
        (4 * Real.pi ^ 2 * (-(Complex.I * Complex.I)) * (((∑ i, w i * v i : ℝ) : ℂ) *
          ((∑ i, w i * u i : ℝ) : ℂ))) := by ring
    _ = _ := by rw [h1, Complex.I_mul_I]; push_cast; ring

lemma gInf_apply (hΩ : IsBody Ω) (i j : Fin 2) :
    gInf Ω i j = 4 * Real.pi ^ 2 * secondMomentMatrix Ω i j := by
  have hp : ∀ v : HP Ω, (van (∅ : Set (HP Ω))).starProjection v = v := fun v =>
    Submodule.starProjection_eq_self_iff.2 (by
      have : van (∅ : Set (HP Ω)) = ⊤ := by simp [van]
      rw [this]; trivial)
  have hs : ∀ (w : Fin 2 → ℝ) (i : Fin 2), ∑ a, w a * stdE i a = w i := fun w i => by
    simp [stdE, Pi.single_apply]
  simp only [gInf, gradForm, Matrix.of_apply, hp]
  rw [dP_eq, dP_eq, inner_clP hΩ (continuous_dF Ω _) (continuous_dF Ω _)]
  simp_rw [dF_mul_conj hΩ, hs]
  refine (congrArg Complex.re (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict Ω)
    (f := fun w : Fin 2 → ℝ => 4 * Real.pi ^ 2 * (volume Ω).toReal⁻¹ * (w j * w i)))).trans ?_
  refine (Complex.ofReal_re _).trans ?_
  change ∫ w in Ω, 4 * Real.pi ^ 2 * (volume Ω).toReal⁻¹ * (w j * w i) =
    4 * Real.pi ^ 2 * ((volume Ω).toReal⁻¹ * ∫ w in Ω, w i * w j)
  rw [integral_const_mul]
  simp_rw [mul_comm]
  ring

lemma gInf_det (hΩ : IsBody Ω) :
    (gInf Ω).det = (4 * Real.pi ^ 2) ^ 2 * (secondMomentMatrix Ω).det := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [gInf_apply hΩ]; ring

lemma det_gP_le (Ω : Set (Fin 2 → ℝ)) (Λ : Set (Fin 2 → ℝ)) : (gP Ω Λ).det ≤ (gInf Ω).det :=
  det_anti (empty_subset _) _

lemma det_moment_pos (hΩ : IsBody Ω) : 0 < (secondMomentMatrix Ω).det := by
  obtain ⟨ω, hω⟩ := (ae_det_pos hΩ (γ := 2) (by norm_num)).exists
  have h := hω.trans_le (det_gP_le Ω (pppPoints ω))
  rw [gInf_det hΩ] at h
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h

/-- The value of the mean for the unconditioned form. -/
def infI (Ω : Set (Fin 2 → ℝ)) : ℝ := (√(gInf Ω).det)⁻¹

lemma infI_eq (hΩ : IsBody Ω) : infI Ω = (4 * Real.pi ^ 2 * √(secondMomentMatrix Ω).det)⁻¹ := by
  rw [infI, gInf_det hΩ, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma gInf_det_pos (hΩ : IsBody Ω) : 0 < (gInf Ω).det := by
  rw [gInf_det hΩ]; have := det_moment_pos hΩ; positivity

/-- Lower bound for the constant. -/
lemma infI_le (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) : infI Ω ≤ (limI Ω γ).toReal := by
  have h : ENNReal.ofReal (infI Ω) ≤ limI Ω γ := by
    calc ENNReal.ofReal (infI Ω) =
          ∫⁻ _ω, ENNReal.ofReal (infI Ω) ∂(pppMeasure 2 (pppIntensity Ω γ)) := by simp
      _ ≤ _ := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_det_pos hΩ hγ] with ω hω
          rw [invSqrtDet_pos hω]
          exact ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.sqrt_pos.2 hω)
            (Real.sqrt_le_sqrt (det_gP_le _ _)))
  exact (ENNReal.ofReal_le_iff_le_toReal (limI_ne_top hΩ hγ)).1 h

/-! ## Monotonicity -/

lemma invSqrtDet_anti {A B : Matrix (Fin 2) (Fin 2) ℝ} (h : A.det ≤ B.det) :
    invSqrtDet B ≤ invSqrtDet A := by
  by_cases hA : 0 < A.det
  · rw [invSqrtDet_pos hA, invSqrtDet_pos (hA.trans_le h)]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (Real.sqrt_pos.2 hA) (Real.sqrt_le_sqrt h))
  · rw [invSqrtDet, invSqrtDet, if_neg hA]; exact le_top

lemma intensity_anti (Ω : Set (Fin 2 → ℝ)) {γ γ' : ℝ} (hγ : 0 < γ) (h : γ ≤ γ') :
    pppIntensity Ω γ' ≤ pppIntensity Ω γ :=
  Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_left ENNReal.toReal_nonneg hγ h)

lemma limI_anti (hΩ : IsBody Ω) {γ γ' : ℝ} (hγ : 0 < γ) (h : γ ≤ γ') : limI Ω γ' ≤ limI Ω γ := by
  obtain ⟨P, _, h1, h2, h3⟩ := ppp_coupling 2 (intensity_anti Ω hγ h)
  rw [limI, limI, ← h1, ← h2, lintegral_map' (by rw [h1]; exact aemeasurable_invSqrtDet hΩ _)
    measurable_fst.aemeasurable, lintegral_map' (by rw [h2]; exact aemeasurable_invSqrtDet hΩ _)
    measurable_snd.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [h3] with w hw
  exact invSqrtDet_anti (det_gP_anti hw)

/-! ## The limit of a large ratio -/

section loss

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma norm_sub_proj_sq (A : Set H) (z : H) :
    ‖z - (van A).starProjection z‖ ^ 2 = ‖z‖ ^ 2 - resid A z := by
  have h := (van A).norm_sq_eq_add_norm_sq_starProjection z
  rw [Submodule.starProjection_orthogonal_val] at h
  rw [resid]; linarith

/-- One more condition, by a vector that is orthogonal to `D` and almost orthogonal to the span
of `A`, changes the residual of `D` little. -/
lemma loss_insert {A : Set H} {v D : H} (hvD : ⟪v, D⟫_ℂ = 0) (hv : ‖v‖ ≤ 1) :
    ‖D‖ ^ 2 - resid (insert v A) D ≤
      (‖D‖ ^ 2 - resid A D) + 2 * (1 - resid A v) * ‖D‖ ^ 2 := by
  have hDA := resid_le A D
  have hD0 := resid_nonneg (insert v A) D
  have hv1 : resid A v ≤ 1 := (resid_le A v).trans (pow_le_one₀ (norm_nonneg _) hv)
  rcases le_or_gt (resid A v) (1 / 2) with h | h
  · nlinarith [sq_nonneg ‖D‖]
  set K := van A
  set p := K.starProjection v with hp
  set q := K.starProjection D with hq
  have hpK : p ∈ K := Submodule.starProjection_apply_mem _ _
  have hqK : q ∈ K := Submodule.starProjection_apply_mem _ _
  have hpn : ‖p‖ ^ 2 = resid A v := rfl
  have hpn0 : 0 < ‖p‖ ^ 2 := by rw [hpn]; linarith
  have hpp : ⟪p, p⟫_ℂ = ((‖p‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hin : ∀ z ∈ K, ∀ y : H, ⟪y, z⟫_ℂ = ⟪K.starProjection y, z⟫_ℂ := fun z hz y => by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hz]
  set c : ℂ := ⟪p, q⟫_ℂ / ((‖p‖ ^ 2 : ℝ) : ℂ) with hc
  have hpC : ((‖p‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpn0.ne'
  set g := q - c • p with hg
  have hgK : g ∈ K := Submodule.sub_mem _ hqK (Submodule.smul_mem _ _ hpK)
  have hpg : ⟪p, g⟫_ℂ = 0 := by
    rw [hg, inner_sub_right, inner_smul_right, hpp, hc, div_mul_cancel₀ _ hpC, sub_self]
  have hgv : g ∈ van (insert v A) := by
    refine mem_van.2 fun a ha => ?_
    rcases ha with rfl | ha
    · rw [hin g hgK]; exact hpg
    · exact mem_van.1 hgK a ha
  have hDg : ⟪D, g⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    have e : q = g + c • p := by rw [hg]; abel
    rw [hin g hgK, ← hq]
    conv_lhs => rw [e]
    rw [inner_add_left, inner_smul_left, hpg, mul_zero, add_zero, inner_self_eq_norm_sq_to_K]
    norm_cast
  have h1 := norm_inner_sq_le_resid hgv D
  rw [hDg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at h1
  have h2 : ‖g‖ ^ 2 ≤ resid (insert v A) D := by
    rcases (sq_nonneg ‖g‖).eq_or_lt with h0 | h0
    · rw [← h0]; exact hD0
    · rw [sq (‖g‖ ^ 2)] at h1; exact le_of_mul_le_mul_left h1 h0
  -- size of `g`
  have h3 : ‖q‖ ^ 2 = ‖g‖ ^ 2 + ‖c‖ ^ 2 * ‖p‖ ^ 2 := by
    have e : q = g + c • p := by rw [hg]; abel
    have h4 : ⟪g, c • p⟫_ℂ = 0 := by
      rw [inner_smul_right, ← inner_conj_symm, hpg, map_zero, mul_zero]
    have h5 := norm_add_sq (𝕜 := ℂ) g (c • p)
    rw [← e, h4, norm_smul, mul_pow] at h5
    simpa using h5
  have h6 : ‖⟪p, q⟫_ℂ‖ ^ 2 ≤ (1 - resid A v) * ‖D‖ ^ 2 := by
    have e1 : ⟪p, q⟫_ℂ = -⟪v - p, D - q⟫_ℂ := by
      have a1 : ⟪v, q⟫_ℂ = ⟪p, q⟫_ℂ := hin q hqK v
      have a2 : ⟪p, D⟫_ℂ = ⟪p, q⟫_ℂ := by
        rw [← inner_conj_symm, hin p hpK D, inner_conj_symm]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, hvD, a1, a2]; ring
    have h7 := norm_sub_proj_sq A v
    have h8 := norm_sub_proj_sq A D
    rw [e1, norm_neg]
    calc _ ≤ (‖v - p‖ * ‖D - q‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
      _ = ‖v - p‖ ^ 2 * ‖D - q‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := by
          refine mul_le_mul ?_ ?_ (sq_nonneg _) (by linarith)
          · rw [h7]; linarith [pow_le_one₀ (n := 2) (norm_nonneg _) hv]
          · rw [h8]; linarith [resid_nonneg A D]
  have h9 : ‖c‖ ^ 2 * ‖p‖ ^ 2 ≤ 2 * (1 - resid A v) * ‖D‖ ^ 2 := by
    have e1 : ‖c‖ ^ 2 * ‖p‖ ^ 2 = ‖⟪p, q⟫_ℂ‖ ^ 2 / ‖p‖ ^ 2 := by
      rw [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      field_simp
    rw [e1, div_le_iff₀ hpn0, hpn]
    have : 0 ≤ (1 - resid A v) * ‖D‖ ^ 2 := by
      have : 0 ≤ 1 - resid A v := by linarith
      positivity
    nlinarith
  have h10 : ‖q‖ ^ 2 = resid A D := rfl
  linarith

/-- Distance to the span is controlled by nearby vectors. -/
lemma loss_taylor {A : Set H} {v w D : H} {t e : ℝ} (ht : 0 < t) (he : ‖w - v - (t : ℂ) • D‖ ≤ e) :
    t ^ 2 * (‖D‖ ^ 2 - resid A D) ≤
      3 * (‖w‖ ^ 2 - resid A w) + 3 * (‖v‖ ^ 2 - resid A v) + 3 * e ^ 2 := by
  let R : H → H := fun z => z - (van A).starProjection z
  have hR : ∀ z, ‖R z‖ ^ 2 = ‖z‖ ^ 2 - resid A z := norm_sub_proj_sq A
  have h1 : (t : ℂ) • R D = R w - R v - R (w - v - (t : ℂ) • D) := by
    simp only [R, map_sub, map_smul, smul_sub]; abel
  have h2 : ‖R (w - v - (t : ℂ) • D)‖ ≤ e := by
    have h3 := hR (w - v - (t : ℂ) • D)
    have h4 : ‖R (w - v - (t : ℂ) • D)‖ ^ 2 ≤ ‖w - v - (t : ℂ) • D‖ ^ 2 := by
      rw [h3]; linarith [resid_nonneg A (w - v - (t : ℂ) • D)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h4 |>.trans he
  have h5 : t * ‖R D‖ ≤ ‖R w‖ + ‖R v‖ + e := by
    have : ‖(t : ℂ) • R D‖ = t * ‖R D‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    rw [← this, h1]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) h2)
  rw [← hR, ← hR, ← hR, ← mul_pow]
  have h6 := pow_le_pow_left₀ (by positivity) h5 2
  nlinarith [sq_nonneg (‖R w‖ - ‖R v‖), sq_nonneg (‖R w‖ - e), sq_nonneg (‖R v‖ - e)]

end loss

lemma inner_kP_dP (hΩ : IsBody Ω) (u : Fin 2 → ℝ) : ⟪kP Ω 0, dP Ω 0 u⟫_ℂ = 0 := by
  rw [kP_eq, dP_eq, inner_clP hΩ (continuous_kF Ω 0) (continuous_dF Ω u)]
  set f : (Fin 2 → ℝ) → ℂ := fun w => dF Ω u w * conj (kF Ω 0 w) with hf
  have hodd : ∀ w, f (-w) = -f w := fun w => by
    simp only [hf, dF, kF, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, Complex.ofReal_neg,
      Pi.zero_apply, mul_zero, neg_zero, Finset.sum_const_zero, map_neg, mul_neg]
  have hset : Neg.neg ⁻¹' Ω = Ω := by
    ext w; exact ⟨fun h => by simpa using hΩ.symm _ h, fun h => hΩ.symm w h⟩
  have h1 := (Measure.measurePreserving_neg (volume : Measure (Fin 2 → ℝ))).setIntegral_preimage_emb
    (Homeomorph.neg _).measurableEmbedding f Ω
  rw [hset] at h1
  simp_rw [hodd] at h1
  rw [integral_neg] at h1
  exact self_eq_neg.1 h1.symm

/-- Mean loss of the form for a large ratio. -/
lemma mean_loss (hΩ : IsBody Ω) (u : Fin 2 → ℝ) {η : ℝ} (hη : 0 < η) : ∃ γ₀ : ℝ, 2 ≤ γ₀ ∧
    ∀ γ, γ₀ ≤ γ → ∫ ω, (‖dP Ω 0 u‖ ^ 2 - resid (kP Ω '' insert 0 (pppPoints ω)) (dP Ω 0 u))
      ∂(pppMeasure 2 (pppIntensity Ω γ)) ≤ η := by
  obtain ⟨C, hC, _, _, hT⟩ := taylor_kP hΩ
  set D := dP Ω 0 u with hD
  set b := C * ‖u‖ ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  obtain ⟨t, ht, ht2⟩ : ∃ t : ℝ, 0 < t ∧ 3 * b ^ 2 * t ^ 2 ≤ η / 2 := by
    have h1 : Tendsto (fun t : ℝ => 3 * b ^ 2 * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun t : ℝ => 3 * b ^ 2 * t ^ 2) 0 := by fun_prop
      have h2 := this.tendsto
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    obtain ⟨t, h2, h3⟩ := ((h1.eventually_le_const (show 0 < η / 2 by positivity)).and
      self_mem_nhdsWithin).exists
    exact ⟨t, h3, h2⟩
  set A := 6 / t ^ 2 + 2 * ‖D‖ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  refine ⟨max 2 (2 * A / η), le_max_left _ _, fun γ hγ => ?_⟩
  have hγ2 : 2 ≤ γ := (le_max_left _ _).trans hγ
  have hγ1 : 1 < γ := by linarith
  have hγ0 : 0 < γ := by linarith
  have hAγ : A * (1 / γ) ≤ η / 2 := by
    have := (le_max_right _ _).trans hγ
    rw [div_le_iff₀ hη] at this
    rw [mul_one_div, div_le_iff₀ hγ0]; linarith
  set P := pppMeasure 2 (pppIntensity Ω γ)
  let W : (Fin 2 → ℝ) → PPPSpace 2 → ℝ := fun x ω => 1 - wP Ω (pppPoints ω) x
  have hWi : ∀ x, Integrable (fun ω => wP Ω (pppPoints ω) x) P := fun x =>
    Integrable.of_bound (aemeasurable_wP one_le_two hΩ _ x).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (Real.norm_of_nonneg (resid_nonneg _ _)).trans_le
        ((resid_le _ _).trans (pow_le_one₀ (norm_nonneg _) (norm_kP_le hΩ x))))
  have hWI : ∀ x, Integrable (W x) P := fun x => (integrable_const 1).sub (hWi x)
  have hWm : ∀ x, ∫ ω, W x ω ∂P ≤ 1 / γ := fun x => by
    have h1 := mean_wP_ge le_rfl hΩ hγ1 x
    simp only [W]
    rw [integral_sub (integrable_const _) (hWi x)]
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have hpt : ∀ ω, ‖D‖ ^ 2 - resid (kP Ω '' insert 0 (pppPoints ω)) D ≤
      (3 / t ^ 2) * W (t • u) ω + (3 / t ^ 2 + 2 * ‖D‖ ^ 2) * W 0 ω + 3 * b ^ 2 * t ^ 2 := by
    intro ω
    have h1 := loss_insert (A := kP Ω '' pppPoints ω) (inner_kP_dP hΩ u) (norm_kP_le hΩ 0)
    rw [← image_insert_eq] at h1
    have h2 := loss_taylor (A := kP Ω '' pppPoints ω) (v := kP Ω 0) (w := kP Ω (t • u))
      (D := D) (e := b * t ^ 2) ht (by
        have := hT (t • u)
        rw [dP_smul hΩ, norm_smul, Real.norm_of_nonneg ht.le] at this
        refine this.trans_eq ?_
        rw [hb]; ring)
    have h3 : ‖kP Ω (t • u)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_kP_le hΩ _)
    have h4 : ‖kP Ω (0 : Fin 2 → ℝ)‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (norm_kP_le hΩ _)
    have h5 : t ^ 2 * (‖D‖ ^ 2 - resid (kP Ω '' pppPoints ω) D) ≤
        3 * W (t • u) ω + 3 * W 0 ω + 3 * (b * t ^ 2) ^ 2 := by
      simp only [W, wP]; linarith
    have h6 : ‖D‖ ^ 2 - resid (kP Ω '' pppPoints ω) D ≤
        (3 / t ^ 2) * W (t • u) ω + (3 / t ^ 2) * W 0 ω + 3 * b ^ 2 * t ^ 2 := by
      have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ (t ^ 2)⁻¹ by positivity)
      rw [inv_mul_cancel_left₀ (by positivity)] at h7
      refine h7.trans_eq ?_
      field_simp
    refine h1.trans ?_
    have h8 : W 0 ω = 1 - resid (kP Ω '' pppPoints ω) (kP Ω 0) := rfl
    rw [← h8]
    linarith
  have hi1 := (hWI (t • u)).const_mul (3 / t ^ 2)
  have hi2 := (hWI 0).const_mul (3 / t ^ 2 + 2 * ‖D‖ ^ 2)
  have hi3 : Integrable (fun ω => (3 / t ^ 2) * W (t • u) ω +
      (3 / t ^ 2 + 2 * ‖D‖ ^ 2) * W 0 ω) P := hi1.add hi2
  calc _ ≤ ∫ ω, ((3 / t ^ 2) * W (t • u) ω + (3 / t ^ 2 + 2 * ‖D‖ ^ 2) * W 0 ω +
        3 * b ^ 2 * t ^ 2) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun ω => sub_nonneg.2 (resid_le _ _))
          (hi3.add (integrable_const _)) (ae_of_all _ hpt)
    _ ≤ (3 / t ^ 2) * (1 / γ) + (3 / t ^ 2 + 2 * ‖D‖ ^ 2) * (1 / γ) + η / 2 := by
        rw [integral_add hi3 (integrable_const _), integral_add hi1 hi2, integral_const_mul,
          integral_const_mul]
        simp only [integral_const, probReal_univ, one_smul]
        gcongr
        · exact hWm _
        · exact hWm _
    _ = A * (1 / γ) + η / 2 := by rw [hA]; ring
    _ ≤ η := by linarith

/-- The part of the mean above the truncation level decreases in the ratio. -/
lemma excess_anti (hΩ : IsBody Ω) {γ γ' h : ℝ} (hγ : 1 < γ) (hγγ : γ ≤ γ') (hh : 0 < h) :
    (limI Ω γ').toReal - ∫ ω, tr h √(gP Ω (pppPoints ω)).det ∂(pppMeasure 2 (pppIntensity Ω γ')) ≤
    (limI Ω γ).toReal - ∫ ω, tr h √(gP Ω (pppPoints ω)).det
      ∂(pppMeasure 2 (pppIntensity Ω γ)) := by
  have hγ' : 1 < γ' := hγ.trans_le hγγ
  have hG : ∀ γ, 1 < γ → AEMeasurable (fun ω => (invSqrtDet (gP Ω (pppPoints ω))).toReal -
      tr h √(gP Ω (pppPoints ω)).det) (pppMeasure 2 (pppIntensity Ω γ)) := fun γ _ =>
    (aemeasurable_invSqrtDet hΩ _).ennreal_toReal.sub
      ((continuous_tr_sqrt hh).measurable.comp_aemeasurable (aemeasurable_det_gP hΩ _))
  have hGi : ∀ γ, 1 < γ → Integrable (fun ω => (invSqrtDet (gP Ω (pppPoints ω))).toReal -
      tr h √(gP Ω (pppPoints ω)).det) (pppMeasure 2 (pppIntensity Ω γ)) := fun γ hγ =>
    (integrable_toReal_of_lintegral_ne_top (aemeasurable_invSqrtDet hΩ _) (limI_ne_top hΩ hγ)).sub
      (integrable_tr_sqrt (aemeasurable_det_gP hΩ _) hh)
  have hE : ∀ γ, 1 < γ → (limI Ω γ).toReal -
      ∫ ω, tr h √(gP Ω (pppPoints ω)).det ∂(pppMeasure 2 (pppIntensity Ω γ)) =
      ∫ ω, ((invSqrtDet (gP Ω (pppPoints ω))).toReal - tr h √(gP Ω (pppPoints ω)).det)
        ∂(pppMeasure 2 (pppIntensity Ω γ)) := fun γ hγ => by
    rw [integral_sub (integrable_toReal_of_lintegral_ne_top (aemeasurable_invSqrtDet hΩ _)
      (limI_ne_top hΩ hγ)) (integrable_tr_sqrt (aemeasurable_det_gP hΩ _) hh),
      integral_toReal (aemeasurable_invSqrtDet hΩ _)
        (ae_lt_top' (aemeasurable_invSqrtDet hΩ _) (limI_ne_top hΩ hγ))]
    rfl
  rw [hE γ hγ, hE γ' hγ']
  obtain ⟨P, _, h1, h2, h3⟩ := ppp_coupling 2 (intensity_anti Ω (by linarith) hγγ)
  have m1 := hG γ' hγ'; have m2 := hG γ hγ
  have i1 := hGi γ' hγ'; have i2 := hGi γ hγ
  have p1 := ae_det_pos hΩ hγ'; have p2 := ae_det_pos hΩ hγ
  rw [← h1] at m1 i1 p1 ⊢
  rw [← h2] at m2 i2 p2 ⊢
  rw [integral_map measurable_fst.aemeasurable m1.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable m2.aestronglyMeasurable]
  refine integral_mono_ae (i1.comp_measurable measurable_fst) (i2.comp_measurable measurable_snd) ?_
  filter_upwards [h3, ae_of_ae_map measurable_fst.aemeasurable p1,
    ae_of_ae_map measurable_snd.aemeasurable p2] with w hw q1 q2
  have hd := det_gP_anti (Ω := Ω) hw
  rw [invSqrtDet_pos q1, invSqrtDet_pos q2, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  set x := √(gP Ω (pppPoints w.1)).det
  set y := √(gP Ω (pppPoints w.2)).det
  have hy : 0 < y := Real.sqrt_pos.2 q2
  have hyx : y ≤ x := Real.sqrt_le_sqrt hd
  have hx : 0 < x := hy.trans_le hyx
  rcases le_total (1 / h) x with hxh | hxh
  · rw [tr_eq_inv hh hxh, sub_self]
    exact sub_nonneg.2 (tr_le_inv hy)
  · have e : ∀ z, z ≤ 1 / h → tr h z = h := fun z hz => by
      rw [tr, max_eq_right (by rwa [one_div] at hz), inv_inv]
    rw [e x hxh, e y (hyx.trans hxh)]
    exact sub_le_sub_right (inv_anti₀ hy hyx) _

/-- The mean tends to its value for the unconditioned form. -/
lemma tendsto_limI (hΩ : IsBody Ω) :
    Tendsto (fun γ => (limI Ω γ).toReal) atTop (𝓝 (infI Ω)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with γ hγ
    exact ha.trans_le (infI_le hΩ hγ)
  have h12 : (1 : ℝ) < 2 := one_lt_two
  set ε := (a - infI Ω) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  -- truncation level from the ratio `2`
  obtain ⟨h, hh, hh2⟩ : ∃ h : ℝ, 0 < h ∧ (limI Ω 2).toReal -
      ∫ ω, tr h √(gP Ω (pppPoints ω)).det ∂(pppMeasure 2 (pppIntensity Ω 2)) ≤ ε := by
    have hG : Integrable (fun ω => (invSqrtDet (gP Ω (pppPoints ω))).toReal)
        (pppMeasure 2 (pppIntensity Ω 2)) :=
      integrable_toReal_of_lintegral_ne_top (aemeasurable_invSqrtDet hΩ _) (limI_ne_top hΩ h12)
    have h2 : (limI Ω 2).toReal = ∫ ω, (invSqrtDet (gP Ω (pppPoints ω))).toReal
        ∂(pppMeasure 2 (pppIntensity Ω 2)) := by
      rw [integral_toReal (aemeasurable_invSqrtDet hΩ _)
        (ae_lt_top' (aemeasurable_invSqrtDet hΩ _) (limI_ne_top hΩ h12))]; rfl
    have ha' : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h3 : Tendsto (fun k : ℕ => ∫ ω, tr ((k : ℝ) + 1) √(gP Ω (pppPoints ω)).det
        ∂(pppMeasure 2 (pppIntensity Ω 2))) atTop (𝓝 (limI Ω 2).toReal) := by
      rw [h2]
      refine tendsto_integral_of_dominated_convergence _ (fun k => (integrable_tr_sqrt
        (aemeasurable_det_gP hΩ _) (by positivity)).aestronglyMeasurable) hG (fun k => ?_) ?_
      · filter_upwards [ae_det_pos hΩ h12] with ω hω
        rw [Real.norm_of_nonneg (tr_pos (by positivity) _).le, invSqrtDet_pos hω,
          ENNReal.toReal_ofReal (by positivity)]
        exact tr_le_inv (Real.sqrt_pos.2 hω)
      · filter_upwards [ae_det_pos hΩ h12] with ω hω
        rw [invSqrtDet_pos hω, ENNReal.toReal_ofReal (by positivity)]
        exact tendsto_const_nhds.congr' ((tr_eventually hω ha').mono fun k hk => hk.symm)
    obtain ⟨k, hk⟩ := (h3.eventually_const_le
      (show (limI Ω 2).toReal - ε < (limI Ω 2).toReal by linarith)).exists
    exact ⟨(k : ℝ) + 1, by positivity, by linarith⟩
  obtain ⟨C, hC, hN, _, _⟩ := taylor_kP hΩ
  have hNe : ∀ i : Fin 2, ‖dP Ω 0 (stdE i)‖ ^ 2 ≤ C ^ 2 := fun i => by
    have h1 := hN (stdE i)
    have h2 : ‖(stdE i : Fin 2 → ℝ)‖ = 1 := by simp [stdE, Pi.norm_single]
    rw [h2, mul_one] at h1
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  have hκ0 : 0 < ε / (h ^ 3 * (3 * C ^ 2)) := by positivity
  obtain ⟨γ₀, hγ₀, hl0⟩ := mean_loss hΩ (stdE 0) hκ0
  obtain ⟨γ₁, hγ₁, hl1⟩ := mean_loss hΩ (stdE 1) hκ0
  filter_upwards [eventually_ge_atTop (max γ₀ γ₁)] with γ hγ
  have g0 := (le_max_left _ _).trans hγ
  have g1 := (le_max_right _ _).trans hγ
  have hex := excess_anti hΩ h12 (hγ₀.trans g0) hh
  have k0 := hl0 γ g0
  have k1 := hl1 γ g1
  set P := pppMeasure 2 (pppIntensity Ω γ)
  have hr : ∀ i : Fin 2, Integrable (fun ω => ‖dP Ω 0 (stdE i)‖ ^ 2 -
      resid (kP Ω '' insert 0 (pppPoints ω)) (dP Ω 0 (stdE i))) P := fun i => by
    have hm : AEMeasurable (fun ω => resid (kP Ω '' insert 0 (pppPoints ω)) (dP Ω 0 (stdE i))) P :=
      aemeasurable_full one_le_two _
        (F := fun T => resid (kP Ω '' insert 0 T) (dP Ω 0 (stdE i)))
        (measurable_residP_insert hΩ _) fun Λ => tendsto_resid_box Λ {0} _
    refine Integrable.of_bound (hm.const_sub _).aestronglyMeasurable (C ^ 2)
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (resid_le _ _))]
    linarith [hNe i, resid_nonneg (kP Ω '' insert 0 (pppPoints ω)) (dP Ω 0 (stdE i))]
  have hmain : ∫ ω, tr h √(gP Ω (pppPoints ω)).det ∂P ≤ infI Ω + 2 * ε := by
    have hpt : ∀ ω, tr h √(gP Ω (pppPoints ω)).det ≤ infI Ω + h ^ 3 * (3 * C ^ 2) *
        ((‖dP Ω 0 (stdE 0)‖ ^ 2 - resid (kP Ω '' insert 0 (pppPoints ω)) (dP Ω 0 (stdE 0))) +
        (‖dP Ω 0 (stdE 1)‖ ^ 2 - resid (kP Ω '' insert 0 (pppPoints ω)) (dP Ω 0 (stdE 1)))) := by
      intro ω
      have e1 := tr_sqrt_sub_le hh (det_gP_le Ω (pppPoints ω))
      have e2 := det_sub_le (empty_subset (kP Ω '' insert 0 (pppPoints ω)))
        (fun i => dP Ω 0 (stdE i)) hNe
      simp only [resid_empty] at e2
      have e3 := mul_le_mul_of_nonneg_left e2 (by positivity : 0 ≤ h ^ 3)
      have e4 : tr h √(gInf Ω).det ≤ infI Ω := tr_le_inv (Real.sqrt_pos.2 (gInf_det_pos hΩ))
      have e5 : (gInf Ω).det - (gP Ω (pppPoints ω)).det =
        (gradForm (∅ : Set (HP Ω)) fun i => dP Ω 0 (stdE i)).det -
        (gradForm (kP Ω '' insert 0 (pppPoints ω)) fun i => dP Ω 0 (stdE i)).det := rfl
      rw [e5] at e1
      linarith
    have hi : Integrable (fun ω => h ^ 3 * (3 * C ^ 2) *
        ((‖dP Ω 0 (stdE 0)‖ ^ 2 - resid (kP Ω '' insert 0 (pppPoints ω)) (dP Ω 0 (stdE 0))) +
        (‖dP Ω 0 (stdE 1)‖ ^ 2 - resid (kP Ω '' insert 0 (pppPoints ω)) (dP Ω 0 (stdE 1))))) P :=
      ((hr 0).add (hr 1)).const_mul _
    refine (integral_mono (integrable_tr_sqrt (aemeasurable_det_gP hΩ _) hh)
      ((integrable_const _).add hi) hpt).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) hi, integral_const_mul, integral_add (hr 0) (hr 1)]
    simp only [integral_const, probReal_univ, one_smul]
    have e6 := mul_le_mul_of_nonneg_left (add_le_add k0 k1)
      (by positivity : 0 ≤ h ^ 3 * (3 * C ^ 2))
    have e7 : h ^ 3 * (3 * C ^ 2) * (ε / (h ^ 3 * (3 * C ^ 2)) + ε / (h ^ 3 * (3 * C ^ 2))) =
        2 * ε := by field_simp; norm_num
    linarith
  linarith

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
