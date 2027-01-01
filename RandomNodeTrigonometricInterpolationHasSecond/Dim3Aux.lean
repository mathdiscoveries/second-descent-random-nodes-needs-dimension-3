/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.LimitMean
public import RandomNodeTrigonometricInterpolationHasSecond.FarPairs

/-!
# The mean of the reciprocal limiting residual

Measurability of the limiting residual, the truncated reciprocal `cut T`, and the properties of
`E[1 / w_γ]` that follow from thinning and from Lemma 18.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim3

open MeasureTheory Filter Topology Set PoissonLimit
open scoped Classical ENNReal NNReal InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-! ## Evaluation vectors of the limit space -/

/-- The function whose class is `kP Ω x`. -/
def kfun (Ω : Set (Fin d → ℝ)) (x : Fin d → ℝ) : (Fin d → ℝ) → ℂ :=
  fun w => ((√(volume Ω).toReal)⁻¹ : ℂ) *
    conj (Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * x i : ℝ) : ℂ)))

lemma volume_pos (hΩ : IsBody Ω) : 0 < (volume Ω).toReal := by
  refine ENNReal.toReal_pos (fun h => ?_) hΩ.compact.measure_lt_top.ne
  exact (isOpen_interior.measure_pos volume hΩ.int).ne' (measure_mono_null interior_subset h)

lemma norm_exp_eq_one (t : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ = 1 := by
  have : (2 * Real.pi * Complex.I * (t : ℂ)) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma norm_kfun (Ω : Set (Fin d → ℝ)) (x w : Fin d → ℝ) :
    ‖kfun Ω x w‖ = (√(volume Ω).toReal)⁻¹ := by
  rw [kfun, norm_mul, RCLike.norm_conj, norm_exp_eq_one, mul_one, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]

lemma continuous_kfun (x : Fin d → ℝ) : Continuous (kfun Ω x) := by
  unfold kfun
  refine continuous_const.mul (Complex.continuous_conj.comp (Complex.continuous_exp.comp ?_))
  exact continuous_const.mul (Complex.continuous_ofReal.comp (by fun_prop))

lemma finite_body (hΩ : IsBody Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hΩ.compact.measure_lt_top⟩

lemma memLp_kfun (hΩ : IsBody Ω) (x : Fin d → ℝ) : MemLp (kfun Ω x) 2 (volume.restrict Ω) := by
  haveI := finite_body hΩ
  exact MemLp.of_bound (continuous_kfun x).aestronglyMeasurable _
    (ae_of_all _ fun w => (norm_kfun Ω x w).le)

lemma kP_eq_toLp (hΩ : IsBody Ω) (x : Fin d → ℝ) : kP Ω x = (memLp_kfun hΩ x).toLp _ := by
  unfold kP clP
  exact dif_pos (memLp_kfun hΩ x)

lemma norm_kP_le (hΩ : IsBody Ω) (x : Fin d → ℝ) : ‖kP Ω x‖ ≤ 1 := by
  haveI := finite_body hΩ
  have hV := volume_pos hΩ
  rw [kP_eq_toLp hΩ]
  have h := Lp.norm_le_of_ae_bound (f := (memLp_kfun hΩ x).toLp _)
    (C := (√(volume Ω).toReal)⁻¹) (by positivity) (by
      filter_upwards [(memLp_kfun hΩ x).coeFn_toLp] with w hw
      rw [hw, norm_kfun])
  refine h.trans (le_of_eq ?_)
  have h1 : ((measureUnivNNReal (volume.restrict Ω) : ℝ≥0) : ℝ) = (volume Ω).toReal := by
    rw [measureUnivNNReal, Measure.restrict_apply_univ]; rfl
  rw [h1, Real.sqrt_eq_rpow]
  norm_num
  exact mul_inv_cancel₀ (Real.rpow_pos_of_pos hV _).ne'

lemma continuous_kP (hΩ : IsBody Ω) : Continuous (kP Ω) := by
  haveI := finite_body hΩ
  obtain ⟨B, hB⟩ := hΩ.compact.isBounded.exists_norm_le
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (body_zero_mem hΩ))
  set c : ℝ := (√(volume Ω).toReal)⁻¹ with hc
  have hc0 : 0 ≤ c := by positivity
  set A : ℝ := c * (2 * Real.pi * (d * B)) with hA
  have hA0 : 0 ≤ A := by positivity
  have key : ∀ x y : Fin d → ℝ, ∀ w ∈ Ω, ‖kfun Ω x w - kfun Ω y w‖ ≤ A * ‖x - y‖ := by
    intro x y w hw
    have h1 : kfun Ω x w - kfun Ω y w = (c : ℂ) * conj
        (Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * x i : ℝ) : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * y i : ℝ) : ℂ))) := by
      rw [kfun, kfun, map_sub, mul_sub, hc]; push_cast; rfl
    have h2 : ∀ s t : ℝ, ‖Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) -
        Complex.exp (2 * Real.pi * Complex.I * (t : ℂ))‖ ≤ 2 * Real.pi * |s - t| := by
      intro s t
      have h3 : Complex.exp (2 * Real.pi * Complex.I * (s : ℂ)) -
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * (t : ℂ)) *
            (Complex.exp (Complex.I * ((2 * Real.pi * (s - t) : ℝ) : ℂ)) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; push_cast; ring
      rw [h3, norm_mul, norm_exp_eq_one, one_mul]
      refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
    have h4 : |∑ i, w i * x i - ∑ i, w i * y i| ≤ d * B * ‖x - y‖ := by
      rw [← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ i, |w i * x i - w i * y i| ≤ ∑ _i : Fin d, B * ‖x - y‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [← mul_sub, abs_mul]
            exact mul_le_mul ((norm_le_pi_norm w i).trans (hB w hw)) (norm_le_pi_norm (x - y) i)
              (abs_nonneg _) hB0
        _ = _ := by simp; ring
    rw [h1, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hc0]
    calc _ ≤ c * (2 * Real.pi * (d * B * ‖x - y‖)) := by
          gcongr
          exact (h2 _ _).trans (by gcongr)
      _ = _ := by rw [hA]; ring
  set K : ℝ := (measureUnivNNReal (volume.restrict Ω) : ℝ) ^ (2 : ℝ≥0∞).toReal⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (K * A)) fun x y => ?_).continuous
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm, kP_eq_toLp hΩ,
    kP_eq_toLp hΩ, ← MemLp.toLp_sub]
  refine (Lp.norm_le_of_ae_bound (C := A * ‖x - y‖) (by positivity) ?_).trans
    (le_of_eq (by ring))
  filter_upwards [((memLp_kfun hΩ x).sub (memLp_kfun hΩ y)).coeFn_toLp,
    ae_restrict_mem hΩ.compact.measurableSet] with w hw hw2
  rw [hw]; exact key x y w hw2

lemma wP_nonneg (Λ : Set (Fin d → ℝ)) (x : Fin d → ℝ) : 0 ≤ wP Ω Λ x := resid_nonneg _ _

lemma wP_le_one (hΩ : IsBody Ω) (Λ : Set (Fin d → ℝ)) (x : Fin d → ℝ) : wP Ω Λ x ≤ 1 :=
  (resid_le _ _).trans (pow_le_one₀ (norm_nonneg _) (norm_kP_le hΩ x))

lemma wP_anti {Λ Λ' : Set (Fin d → ℝ)} (h : Λ ⊆ Λ') (x : Fin d → ℝ) : wP Ω Λ' x ≤ wP Ω Λ x :=
  resid_anti (image_mono h) _

lemma adm_wP (hΩ : IsBody Ω) (x : Fin d → ℝ) : Adm (fun T => wP Ω T x) 1 := by
  refine ⟨fun T => by rw [abs_of_nonneg (wP_nonneg _ _)]; exact wP_le_one hΩ _ _, fun k => ?_⟩
  have h : ∀ u : Fin k → Fin d → ℝ, wP Ω (range u) x = resid (range fun i => kP Ω (u i)) (kP Ω x) :=
    fun u => by rw [wP, ← range_comp]; rfl
  simp_rw [h]
  exact measurable_resid_range (fun i => (continuous_kP hΩ).comp (continuous_apply i))
    continuous_const

/-- Measurability of the residual of the Poisson process. -/
lemma aemeasurable_wP (hd : 1 ≤ d) (hΩ : IsBody Ω) (lam : ℝ≥0) (x : Fin d → ℝ) :
    AEMeasurable (fun ω => wP Ω (pppPoints ω) x) (pppMeasure d lam) := by
  refine aemeasurable_of_tendsto_metrizable_ae atTop
    (f := fun (L : ℕ) ω => wP Ω (pppPoints ω ∩ boxS d L) x)
    (fun L => aemeasurable_ppp_box hd lam L (adm_wP hΩ x)) (ae_of_all _ fun ω => ?_)
  have hmono : Monotone fun L : ℕ => kP Ω '' (pppPoints ω ∩ boxS d L) := by
    intro L L' h
    refine image_mono (inter_subset_inter_right _ fun v hv a => ?_)
    have h1 : (L : ℝ) ≤ L' := by exact_mod_cast h
    exact ⟨by linarith [(hv a).1], by linarith [(hv a).2]⟩
  have h1 := tendsto_resid_iUnion hmono (kP Ω x)
  have h2 : (⋃ L : ℕ, kP Ω '' (pppPoints ω ∩ boxS d L)) = kP Ω '' pppPoints ω := by
    rw [← image_iUnion, ← inter_iUnion]
    congr 1
    refine inter_eq_left.2 fun v _ => mem_iUnion.2 ?_
    obtain ⟨L, hL⟩ := exists_nat_gt ‖v‖
    refine ⟨L, fun a => ?_⟩
    have := abs_le.1 ((norm_le_pi_norm v a).trans hL.le)
    have h3 := (le_abs_self _).trans_lt ((norm_le_pi_norm v a).trans_lt hL)
    exact ⟨this.1, h3⟩
  rw [h2] at h1
  exact h1

/-! ## The truncated reciprocal -/

/-- `min (1 / w) T` for `w ≥ 0`, as a continuous function on the line. -/
def cut (T w : ℝ) : ℝ := (max w T⁻¹)⁻¹

section Cut

variable {T : ℝ} (hT : 0 < T)

include hT

lemma cut_arg_pos (w : ℝ) : 0 < max w T⁻¹ := lt_max_of_lt_right (inv_pos.2 hT)

lemma cut_pos (w : ℝ) : 0 < cut T w := inv_pos.2 (cut_arg_pos hT w)

lemma cut_le (w : ℝ) : cut T w ≤ T := by
  rw [cut, inv_le_comm₀ (cut_arg_pos hT w) hT]; exact le_max_right _ _

lemma cut_eq {w : ℝ} (h : T⁻¹ ≤ w) : cut T w = w⁻¹ := by rw [cut, max_eq_left h]

lemma cut_eq_of_le {w : ℝ} (h : w ≤ T⁻¹) : cut T w = T := by rw [cut, max_eq_right h, inv_inv]

lemma cut_anti {w w' : ℝ} (h : w ≤ w') : cut T w' ≤ cut T w :=
  inv_anti₀ (cut_arg_pos hT w) (max_le_max_right _ h)

lemma cut_mono {T' : ℝ} (h : T ≤ T') (w : ℝ) : cut T w ≤ cut T' w :=
  inv_anti₀ (cut_arg_pos (hT.trans_le h) w) (max_le_max_left _ (inv_anti₀ hT h))

lemma continuous_cut : Continuous (cut T) :=
  (continuous_id.max continuous_const).inv₀ fun w => (cut_arg_pos hT w).ne'

lemma cut_sub_le {w w' : ℝ} (h : w ≤ w') : cut T w - cut T w' ≤ T ^ 2 * (w' - w) := by
  have h1 := cut_arg_pos hT w
  have h2 := cut_arg_pos hT w'
  have h3 : cut T w - cut T w' = cut T w * cut T w' * (max w' T⁻¹ - max w T⁻¹) := by
    simp only [cut]; field_simp
  have h4 : max w' T⁻¹ - max w T⁻¹ ≤ w' - w := by
    rcases le_total w T⁻¹ with h5 | h5
    · rw [max_eq_right h5]
      rcases le_total w' T⁻¹ with h6 | h6
      · rw [max_eq_right h6]; linarith
      · rw [max_eq_left h6]; linarith
    · rw [max_eq_left h5, max_eq_left (h5.trans h)]
  have h5 : 0 ≤ max w' T⁻¹ - max w T⁻¹ := sub_nonneg.2 (max_le_max_right _ h)
  rw [h3, sq]
  exact mul_le_mul (mul_le_mul (cut_le hT _) (cut_le hT _) (cut_pos hT _).le hT.le) h4 h5
    (by positivity)

lemma abs_cut_le (w : ℝ) : |cut T w| ≤ T := by
  rw [abs_of_pos (cut_pos hT w)]; exact cut_le hT w

lemma cut_le_one_add (h1 : 1 ≤ T) {w : ℝ} (hw : w ≤ 1) : cut T w ≤ 1 + T * (1 - w) := by
  have h2 := cut_arg_pos hT w
  have h3 : max w T⁻¹ ≤ 1 := max_le hw (inv_le_one_of_one_le₀ h1)
  have h4 := cut_le hT w
  have h5 : cut T w * max w T⁻¹ = 1 := inv_mul_cancel₀ h2.ne'
  nlinarith [le_max_left w T⁻¹, cut_pos hT w]

end Cut

lemma invENN_anti {w w' : ℝ} (h : w ≤ w') : invENN w' ≤ invENN w := by
  unfold invENN
  by_cases h1 : 0 < w
  · rw [if_pos h1, if_pos (h1.trans_le h)]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ h1 h)
  · rw [if_neg h1]; exact le_top

lemma measurable_invENN : Measurable invENN :=
  Measurable.ite measurableSet_Ioi (ENNReal.measurable_ofReal.comp measurable_inv) measurable_const

lemma invENN_le_add {T w : ℝ} (hT : 0 < T) :
    invENN w ≤ (invENN w - ENNReal.ofReal T) + ENNReal.ofReal (cut T w) := by
  rcases le_total T⁻¹ w with h | h
  · rw [cut_eq hT h, invENN, if_pos ((inv_pos.2 hT).trans_le h)]
    exact le_add_self
  · rw [cut_eq_of_le hT h]; exact le_tsub_add

/-! ## The mean of the reciprocal -/

/-- `E[1 / w_γ]` as an extended number. -/
def recip (Ω : Set (Fin d → ℝ)) (γ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, invENN (wP Ω (pppPoints ω) 0) ∂(pppMeasure d (pppIntensity Ω γ))

lemma recip_eq (hΩ : IsBody Ω) (γ : ℝ) :
    ∫⁻ ω, invENN (pwValSup Ω (pppPoints ω)) ∂(pppMeasure d (pppIntensity Ω γ)) = recip Ω γ := by
  simp_rw [pwValSup_eq hΩ]; rfl

lemma aemeasurable_recip (hd : 1 ≤ d) (hΩ : IsBody Ω) (lam : ℝ≥0) :
    AEMeasurable (fun ω => invENN (wP Ω (pppPoints ω) 0)) (pppMeasure d lam) :=
  measurable_invENN.comp_aemeasurable (aemeasurable_wP hd hΩ lam 0)

/-- Thinning: decreasing functions of the residual have a smaller mean for larger `γ`. -/
lemma lintegral_mono_gamma (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ γ' : ℝ} (h0 : 0 < γ) (h : γ ≤ γ')
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) (hanti : ∀ a b, a ≤ b → g b ≤ g a) :
    ∫⁻ ω, g (wP Ω (pppPoints ω) 0) ∂(pppMeasure d (pppIntensity Ω γ')) ≤
      ∫⁻ ω, g (wP Ω (pppPoints ω) 0) ∂(pppMeasure d (pppIntensity Ω γ)) := by
  have hi : pppIntensity Ω γ' ≤ pppIntensity Ω γ := by
    unfold pppIntensity
    exact Real.toNNReal_le_toNNReal (by gcongr)
  obtain ⟨P, _, h1, h2, h3⟩ := ppp_coupling d hi
  have hm : ∀ lam, AEMeasurable (fun ω => g (wP Ω (pppPoints ω) 0)) (pppMeasure d lam) :=
    fun lam => hg.comp_aemeasurable (aemeasurable_wP hd hΩ lam 0)
  have e1 := hm (pppIntensity Ω γ')
  have e2 := hm (pppIntensity Ω γ)
  rw [← h1] at e1 ⊢
  rw [← h2] at e2 ⊢
  rw [lintegral_map' e1 measurable_fst.aemeasurable, lintegral_map' e2 measurable_snd.aemeasurable]
  refine lintegral_mono_ae ?_
  filter_upwards [h3] with w hw using hanti _ _ (wP_anti hw 0)

lemma recip_anti (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ γ' : ℝ} (h0 : 0 < γ) (h : γ ≤ γ') :
    recip Ω γ' ≤ recip Ω γ :=
  lintegral_mono_gamma hd hΩ h0 h measurable_invENN fun _ _ => invENN_anti

lemma integrable_cut (hd : 1 ≤ d) (hΩ : IsBody Ω) (lam : ℝ≥0) {T : ℝ} (hT : 0 < T) :
    Integrable (fun ω => cut T (wP Ω (pppPoints ω) 0)) (pppMeasure d lam) :=
  Integrable.of_bound (C := T)
    ((continuous_cut hT).measurable.comp_aemeasurable
      (aemeasurable_wP hd hΩ lam 0)).aestronglyMeasurable
    (ae_of_all _ fun ω => by simpa using abs_cut_le hT _)

lemma integrable_wP (hd : 1 ≤ d) (hΩ : IsBody Ω) (lam : ℝ≥0) :
    Integrable (fun ω => wP Ω (pppPoints ω) 0) (pppMeasure d lam) :=
  Integrable.of_bound (C := 1) (aemeasurable_wP hd hΩ lam 0).aestronglyMeasurable
    (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (wP_nonneg _ _)]; exact wP_le_one hΩ _ _)

lemma integral_affine (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) (a b : ℝ) :
    ∫ ω, (a + b * wP Ω (pppPoints ω) 0) ∂(pppMeasure d (pppIntensity Ω γ)) =
      a + b * (1 - 1 / γ) := by
  have h := integrable_wP (by omega : 1 ≤ d) hΩ (pppIntensity Ω γ)
  rw [integral_add (integrable_const _) (h.const_mul _), integral_const_mul, mean_wP hd hΩ hγ]
  simp

/-- Monotone convergence for the truncated reciprocals. -/
lemma recip_of_bound (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ K : ℝ}
    (hK : ∀ n : ℕ, ∫ ω, cut (n + 1) (wP Ω (pppPoints ω) 0) ∂(pppMeasure d (pppIntensity Ω γ)) ≤ K) :
    recip Ω γ ≠ ⊤ ∧ Tendsto (fun n : ℕ => ∫ ω, cut (n + 1) (wP Ω (pppPoints ω) 0)
      ∂(pppMeasure d (pppIntensity Ω γ))) atTop (𝓝 (recip Ω γ).toReal) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have h1 : Tendsto (fun n : ℕ => ∫⁻ ω, ENNReal.ofReal (cut (n + 1) (wP Ω (pppPoints ω) 0))
      ∂(pppMeasure d (pppIntensity Ω γ))) atTop (𝓝 (recip Ω γ)) := by
    refine lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (integrable_cut hd hΩ _ (hpos n)).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      (ae_of_all _ fun ω n n' h => ENNReal.ofReal_le_ofReal (cut_mono (hpos n) (by gcongr) _))
      (ae_of_all _ fun ω => ?_)
    rcases (wP_nonneg (Ω := Ω) (pppPoints ω) 0).eq_or_lt with h0 | h0
    · rw [← h0, invENN, if_neg (lt_irrefl _)]
      have h2 : ∀ n : ℕ, cut (n + 1) 0 = n + 1 := fun n =>
        cut_eq_of_le (hpos n) (inv_nonneg.2 (hpos n).le)
      simp_rw [h2]
      exact ENNReal.tendsto_ofReal_atTop.comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · rw [invENN, if_pos h0]
      obtain ⟨N, hN⟩ := exists_nat_gt (wP Ω (pppPoints ω) 0)⁻¹
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [cut_eq (hpos n)]
      rw [inv_le_comm₀ (hpos n) h0]
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
  have h2 : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (cut (n + 1) (wP Ω (pppPoints ω) 0))
      ∂(pppMeasure d (pppIntensity Ω γ)) = ENNReal.ofReal
        (∫ ω, cut (n + 1) (wP Ω (pppPoints ω) 0) ∂(pppMeasure d (pppIntensity Ω γ))) := fun n =>
    (ofReal_integral_eq_lintegral_ofReal (integrable_cut hd hΩ _ (hpos n))
      (ae_of_all _ fun ω => (cut_pos (hpos n) _).le)).symm
  simp_rw [h2] at h1
  have h3 : recip Ω γ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (le_of_tendsto' h1 fun n => ENNReal.ofReal_le_ofReal (hK n))
  refine ⟨h3, ((ENNReal.tendsto_toReal h3).comp h1).congr fun n => ?_⟩
  exact ENNReal.toReal_ofReal (integral_nonneg fun ω => (cut_pos (hpos n) _).le)

/-- Jensen's inequality with Lemma 18. -/
lemma recip_ge (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) (hfin : recip Ω γ ≠ ⊤) :
    γ / (γ - 1) ≤ (recip Ω γ).toReal := by
  have hd1 : 1 ≤ d := by omega
  have hm := aemeasurable_recip hd1 hΩ (pppIntensity Ω γ)
  have hwi := integrable_wP hd1 hΩ (pppIntensity Ω γ)
  have h1 := integrable_toReal_of_lintegral_ne_top hm hfin
  have hae := ae_lt_top' hm hfin
  have h2 := integral_toReal hm hae
  set a : ℝ := γ / (γ - 1) with ha
  have hγ1 : 0 < γ - 1 := by linarith
  have h3 : ∫ ω, (2 * a + -a ^ 2 * wP Ω (pppPoints ω) 0) ∂(pppMeasure d (pppIntensity Ω γ)) =
      a := by
    rw [integral_affine hd hΩ hγ, ha]
    have : γ ≠ 0 := by linarith
    field_simp
    ring
  change a ≤ (∫⁻ ω, invENN (wP Ω (pppPoints ω) 0) ∂(pppMeasure d (pppIntensity Ω γ))).toReal
  rw [← h2, ← h3]
  refine integral_mono_ae ((integrable_const _).add (hwi.const_mul _)) h1 ?_
  filter_upwards [hae] with ω hω
  have h0 : 0 < wP Ω (pppPoints ω) 0 := by
    by_contra h0; rw [invENN, if_neg h0] at hω; exact lt_irrefl _ hω
  rw [invENN, if_pos h0, ENNReal.toReal_ofReal (by positivity)]
  set w := wP Ω (pppPoints ω) 0
  have h4 : w⁻¹ - (2 * a + -a ^ 2 * w) = w⁻¹ * (1 - a * w) ^ 2 := by field_simp; ring
  have h5 : 0 ≤ w⁻¹ * (1 - a * w) ^ 2 := by positivity
  linarith

/-- The part of the reciprocal above a level vanishes as the level grows. -/
lemma tendsto_recip_above (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hfin : recip Ω γ ≠ ⊤) :
    Tendsto (fun n : ℕ => ∫⁻ ω, (invENN (wP Ω (pppPoints ω) 0) - ENNReal.ofReal (n + 1))
      ∂(pppMeasure d (pppIntensity Ω γ))) atTop (𝓝 0) := by
  have hm := aemeasurable_recip hd hΩ (pppIntensity Ω γ)
  have h := tendsto_lintegral_of_dominated_convergence'
    (μ := pppMeasure d (pppIntensity Ω γ))
    (F := fun (n : ℕ) ω => invENN (wP Ω (pppPoints ω) 0) - ENNReal.ofReal (n + 1))
    (f := fun _ => 0) (fun ω => invENN (wP Ω (pppPoints ω) 0))
    (fun n => hm.sub aemeasurable_const) (fun n => ae_of_all _ fun ω => tsub_le_self) hfin ?_
  · simpa using h
  · filter_upwards [ae_lt_top' hm hfin] with ω hω
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (invENN (wP Ω (pppPoints ω) 0)).toReal
    filter_upwards [eventually_ge_atTop N] with n hn
    symm
    rw [tsub_eq_zero_iff_le]
    rw [← ENNReal.ofReal_toReal hω.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (N : ℝ) ≤ n := by exact_mod_cast hn
    linarith

/-- `E[1 / w_γ] → 1` as `γ → ∞`. -/
lemma tendsto_recip (hd : 2 ≤ d) (hΩ : IsBody Ω) (hfin : ∀ γ > 1, recip Ω γ ≠ ⊤) :
    Tendsto (fun γ => (recip Ω γ).toReal) atTop (𝓝 1) := by
  have hd1 : 1 ≤ d := by omega
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [eventually_gt_atTop 1] with γ hγ
    refine ha.trans_le (le_trans ?_ (recip_ge hd hΩ hγ (hfin γ hγ)))
    rw [le_div_iff₀ (by linarith)]; linarith
  · set ε := (a - 1) / 3 with hε
    have hε0 : 0 < ε := by rw [hε]; linarith
    have h1 := (tendsto_recip_above hd1 hΩ (hfin 2 one_lt_two)).eventually
      (gt_mem_nhds (ENNReal.ofReal_pos.2 hε0))
    obtain ⟨n, hn⟩ := h1.exists
    set T : ℝ := n + 1 with hT
    have hT0 : 0 < T := by positivity
    have hT1 : 1 ≤ T := by rw [hT]; linarith [Nat.cast_nonneg (α := ℝ) n]
    filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (T / ε)] with γ hγ hγ2
    have hγ1 : 1 < γ := by linarith
    have hm := aemeasurable_recip hd1 hΩ (pppIntensity Ω γ)
    have hwi := integrable_wP hd1 hΩ (pppIntensity Ω γ)
    have h2 : recip Ω γ ≤ ENNReal.ofReal ε + ENNReal.ofReal (1 + ε) := by
      calc recip Ω γ ≤ ∫⁻ ω, ((invENN (wP Ω (pppPoints ω) 0) - ENNReal.ofReal T) +
            ENNReal.ofReal (cut T (wP Ω (pppPoints ω) 0))) ∂(pppMeasure d (pppIntensity Ω γ)) :=
            lintegral_mono fun ω => invENN_le_add hT0
        _ = ∫⁻ ω, (invENN (wP Ω (pppPoints ω) 0) - ENNReal.ofReal T)
              ∂(pppMeasure d (pppIntensity Ω γ)) +
            ∫⁻ ω, ENNReal.ofReal (cut T (wP Ω (pppPoints ω) 0))
              ∂(pppMeasure d (pppIntensity Ω γ)) :=
            lintegral_add_left' (hm.sub aemeasurable_const) _
        _ ≤ _ := by
            refine add_le_add ?_ ?_
            · refine le_trans (lintegral_mono_gamma hd1 hΩ two_pos hγ
                (g := fun w => invENN w - ENNReal.ofReal T)
                (measurable_invENN.sub measurable_const)
                fun _ _ h => tsub_le_tsub_right (invENN_anti h) _) hn.le
            · rw [← ofReal_integral_eq_lintegral_ofReal (integrable_cut hd1 hΩ _ hT0)
                (ae_of_all _ fun ω => (cut_pos hT0 _).le)]
              refine ENNReal.ofReal_le_ofReal ?_
              calc _ ≤ ∫ ω, ((1 + T) + -T * wP Ω (pppPoints ω) 0)
                    ∂(pppMeasure d (pppIntensity Ω γ)) :=
                    integral_mono (integrable_cut hd1 hΩ _ hT0)
                      ((integrable_const _).add (hwi.const_mul _))
                      fun ω => by
                        have := cut_le_one_add hT0 hT1 (wP_le_one hΩ (pppPoints ω) 0)
                        simp only; linarith
                _ = 1 + T / γ := by rw [integral_affine hd hΩ hγ1]; ring
                _ ≤ 1 + ε := by
                    have : T / γ ≤ ε := by
                      rw [div_le_iff₀ (by linarith)]
                      rw [div_le_iff₀ hε0] at hγ2; linarith
                    linarith
    rw [← ENNReal.ofReal_add hε0.le (by linarith)] at h2
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    rw [ENNReal.toReal_ofReal (by linarith)] at h3
    have : 3 * ε = a - 1 := by rw [hε]; ring
    linarith

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim3
