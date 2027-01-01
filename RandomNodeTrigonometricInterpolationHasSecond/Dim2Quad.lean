/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Binary quadratic forms, truncated reciprocals and layer-cake bounds (Sections 14 and 15)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

/-! ## Binary quadratic forms -/

/-- A nonnegative form has nonnegative coefficients and discriminant. -/
lemma psd_of_nonneg {a b c : ℝ} (h : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  refine ⟨ha, hc, ?_⟩
  rcases ha.eq_or_lt with h0 | h0
  · rcases eq_or_ne b 0 with hb | hb
    · simp [hb, ← h0]
    · have h1 := h (-(c + 1) / (2 * b)) 1
      have h2 : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp
      rw [h2, ← h0] at h1
      linarith
  · have h1 := h (-b) a
    have : 0 ≤ a * (a * c - b ^ 2) := by nlinarith
    nlinarith [nonneg_of_mul_nonneg_right this h0]

lemma mixed_abs_le {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : b ^ 2 ≤ a * c)
    (ha' : 0 ≤ a') (hc' : 0 ≤ c') (hb' : b' ^ 2 ≤ a' * c') :
    |2 * b * b'| ≤ a * c' + c * a' := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have h1 : b ^ 2 * b' ^ 2 ≤ (a * c) * (a' * c') := by
    apply mul_le_mul hb hb' (sq_nonneg _) (by positivity)
  nlinarith [sq_nonneg (a * c' - c * a')]

/-- Comparison of discriminants of two ordered nonnegative forms. -/
lemma disc_compare {a b c a' b' c' : ℝ}
    (h : ∀ x y : ℝ, 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2)
    (h' : ∀ x y : ℝ, a * x ^ 2 + 2 * b * x * y + c * y ^ 2 ≤
      a' * x ^ 2 + 2 * b' * x * y + c' * y ^ 2) :
    a * c - b ^ 2 ≤ a' * c' - b' ^ 2 ∧
    ∀ C, a' ≤ C → c' ≤ C →
      (a' * c' - b' ^ 2) - (a * c - b ^ 2) ≤ 3 * C * ((a' - a) + (c' - c)) := by
  obtain ⟨ha, hc, hb⟩ := psd_of_nonneg h
  obtain ⟨hda, hdc, hdb⟩ := psd_of_nonneg (a := a' - a) (b := b' - b) (c := c' - c)
    fun x y => by nlinarith [h' x y]
  have hm := abs_le.1 (mixed_abs_le ha hc hb hda hdc hdb)
  refine ⟨by nlinarith [hm.1, hm.2], fun C h1 h2 => ?_⟩
  have e1 : (a' - a) * (c' - c) ≤ C * (a' - a) := by nlinarith
  have e2 : a * (c' - c) ≤ C * (c' - c) := by nlinarith
  have e3 : c * (a' - a) ≤ C * (a' - a) := by nlinarith
  have e4 : 0 ≤ C * (c' - c) := mul_nonneg (by linarith) hdc
  nlinarith [hm.1, hm.2, sq_nonneg (b' - b)]

lemma coord_sq_le {a b c x y q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hq : a * x ^ 2 + 2 * b * x * y + c * y ^ 2 ≤ q) :
    (a * c - b ^ 2) * x ^ 2 ≤ c * q ∧ (a * c - b ^ 2) * y ^ 2 ≤ a * q := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hq hc, sq_nonneg (b * x + c * y)]
  · nlinarith [mul_le_mul_of_nonneg_left hq ha, sq_nonneg (b * y + a * x)]

lemma volume_disc (s : ℝ) (hs : 0 ≤ s) :
    volume {u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 < s ^ 2} = ENNReal.ofReal (Real.pi * s ^ 2) := by
  rcases hs.eq_or_lt with rfl | hs0
  · have : {u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 < 0 ^ 2} = ∅ := by
      ext u; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    rw [this]; simp
  have h1 := EuclideanSpace.volume_ball_fin_two (0 : EuclideanSpace ℝ (Fin 2)) s
  rw [← (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
    measurableSet_ball.nullMeasurableSet] at h1
  have h2 : WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) s =
      {u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 < s ^ 2} := by
    ext u
    rw [mem_preimage, mem_ball_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_lt' ?_]
    · simp [Fin.sum_univ_two]
    · exact hs0
  rw [← h2, h1, mul_comm, ENNReal.ofReal_mul Real.pi_pos.le, ENNReal.ofReal_pow hs]

/-- Area of an ellipse. -/
lemma volume_ellipse {a b c s : ℝ} (ha : 0 < a) (hd : 0 < a * c - b ^ 2) (hs : 0 ≤ s) :
    volume {u : Fin 2 → ℝ | a * u 0 ^ 2 + 2 * b * u 0 * u 1 + c * u 1 ^ 2 < s ^ 2} =
      ENNReal.ofReal (Real.pi * s ^ 2 * (√(a * c - b ^ 2))⁻¹) := by
  set D := a * c - b ^ 2 with hD
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![√a, b / √a; 0, √(D / a)]
  have hsa : 0 < √a := Real.sqrt_pos.2 ha
  have hdet : A.det = √D := by
    simp only [A, Matrix.det_fin_two_of, mul_zero, sub_zero]
    rw [← Real.sqrt_mul ha.le, mul_div_cancel₀ _ ha.ne']
  have hdet' : LinearMap.det (Matrix.toLin' A) = √D := by rw [LinearMap.det_toLin', hdet]
  have hset : {u : Fin 2 → ℝ | a * u 0 ^ 2 + 2 * b * u 0 * u 1 + c * u 1 ^ 2 < s ^ 2} =
      Matrix.toLin' A ⁻¹' {u : Fin 2 → ℝ | u 0 ^ 2 + u 1 ^ 2 < s ^ 2} := by
    ext u
    have h1 : (√a * u 0 + b / √a * u 1) ^ 2 + (√(D / a) * u 1) ^ 2 =
        a * u 0 ^ 2 + 2 * b * u 0 * u 1 + c * u 1 ^ 2 := by
      have e1 := Real.sq_sqrt ha.le
      have e2 := Real.sq_sqrt (show 0 ≤ D / a by positivity)
      have e3 : (√a * u 0 + b / √a * u 1) ^ 2 =
          √a ^ 2 * u 0 ^ 2 + 2 * b * u 0 * u 1 + b ^ 2 / √a ^ 2 * u 1 ^ 2 := by
        field_simp
        ring
      rw [e3, mul_pow, e1, e2, hD]
      field_simp
      ring
    simp only [mem_ofPred_eq, mem_preimage, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, A, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val', Matrix.cons_val_fin_one, zero_mul, zero_add]
    rw [h1]
  have hsD : 0 < √D := Real.sqrt_pos.2 hd
  rw [hset, Measure.addHaar_preimage_linearMap _ (by rw [hdet']; exact hsD.ne'), hdet',
    volume_disc s hs, abs_of_pos (inv_pos.2 hsD), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-! ## The truncated reciprocal -/

/-- `min (1 / w) T`, with the value `T` at `w ≤ 0`. -/
def tr (T w : ℝ) : ℝ := (max w T⁻¹)⁻¹

lemma tr_pos {T : ℝ} (hT : 0 < T) (w : ℝ) : 0 < tr T w :=
  inv_pos.2 (lt_max_of_lt_right (inv_pos.2 hT))

lemma tr_le {T : ℝ} (hT : 0 < T) (w : ℝ) : tr T w ≤ T :=
  inv_le_of_inv_le₀ hT (le_max_right _ _)

lemma tr_anti {T : ℝ} (hT : 0 < T) : Antitone (tr T) := fun _ _ h =>
  inv_anti₀ (lt_max_of_lt_right (inv_pos.2 hT)) (max_le_max_right _ h)

lemma tr_mono {T T' w : ℝ} (hT : 0 < T) (h : T ≤ T') : tr T w ≤ tr T' w :=
  inv_anti₀ (lt_max_of_lt_right (inv_pos.2 (hT.trans_le h)))
    (max_le_max_left _ (inv_anti₀ hT h))

lemma tr_le_inv {T w : ℝ} (hw : 0 < w) : tr T w ≤ w⁻¹ :=
  inv_anti₀ hw (le_max_left _ _)

lemma tr_eq_inv {T w : ℝ} (hT : 0 < T) (h : 1 / T ≤ w) : tr T w = w⁻¹ := by
  rw [tr, max_eq_left (by rwa [one_div] at h)]

lemma continuous_tr {T : ℝ} (hT : 0 < T) : Continuous (tr T) := by
  unfold tr
  exact (continuous_id.max continuous_const).inv₀ fun w =>
    (lt_max_of_lt_right (inv_pos.2 hT)).ne'

lemma tr_lt_iff {T w t : ℝ} (ht : 0 < t) (htT : t < T) : t < tr T w ↔ w < 1 / t := by
  have hT := ht.trans htT
  rw [tr, lt_inv_comm₀ ht (lt_max_of_lt_right (inv_pos.2 hT)), max_lt_iff, one_div]
  exact ⟨fun h => h.1, fun h => ⟨h, inv_strictAnti₀ ht htT⟩⟩

/-- Lipschitz bound for `D ↦ min (D^{-1/2}) h`. -/
lemma tr_sqrt_sub_le {h D D' : ℝ} (hh : 0 < h) (hD : D ≤ D') :
    tr h √D - tr h √D' ≤ h ^ 3 * (D' - D) := by
  set x := max √D h⁻¹ with hx
  set y := max √D' h⁻¹ with hy
  have hi : 0 < h⁻¹ := inv_pos.2 hh
  have hx0 : h⁻¹ ≤ x := le_max_right _ _
  have hy0 : h⁻¹ ≤ y := le_max_right _ _
  have hxy : x ≤ y := max_le_max_right _ (Real.sqrt_le_sqrt hD)
  have hxp := hi.trans_le hx0
  have hyp := hi.trans_le hy0
  have h2 : y ^ 2 - x ^ 2 ≤ D' - D := by
    rcases le_total √D' h⁻¹ with h1 | h1
    · have : y = h⁻¹ := max_eq_right h1
      have : x = h⁻¹ := max_eq_right ((Real.sqrt_le_sqrt hD).trans h1)
      simp_all
    · have e1 : y = √D' := max_eq_left h1
      have e2 : 0 < D' := Real.sqrt_pos.1 (hi.trans_le h1)
      have e3 : y ^ 2 = D' := by rw [e1, Real.sq_sqrt e2.le]
      have e4 : D ≤ x ^ 2 := by
        rcases le_total D 0 with h0 | h0
        · exact h0.trans (sq_nonneg _)
        · rw [← Real.sq_sqrt h0]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_left _ _) 2
      linarith
  have h3 : x⁻¹ - y⁻¹ = (y - x) / (x * y) := by field_simp
  change x⁻¹ - y⁻¹ ≤ _
  have h4 : (y - x) * h⁻¹ ≤ D' - D := by
    refine le_trans ?_ h2
    nlinarith
  have h5 : x⁻¹ ≤ h := inv_le_of_inv_le₀ hh hx0
  have h6 : y⁻¹ ≤ h := inv_le_of_inv_le₀ hh hy0
  have h7 : y - x ≤ h * (D' - D) := by
    have := mul_le_mul_of_nonneg_left h4 hh.le
    rwa [mul_comm (y - x), ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at this
  calc x⁻¹ - y⁻¹ = (y - x) * (x⁻¹ * y⁻¹) := by rw [h3]; field_simp
    _ ≤ (y - x) * (h * h) := by
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        exact mul_le_mul h5 h6 (inv_pos.2 hyp).le hh.le
    _ ≤ (h * (D' - D)) * (h * h) := by gcongr
    _ = _ := by ring

/-! ## Layer cake -/

section layer

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}

lemma measurable_tail (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) :
    Measurable fun t : ℝ => μ.real {a | f a < 1 / t} := by
  have : Monotone fun s : ℝ => μ.real {a | f a < s} := fun s t h =>
    measureReal_mono fun a (ha : f a < s) => ha.trans_le h
  exact this.measurable.comp (measurable_const.div measurable_id)

lemma intervalIntegrable_tail (μ : Measure α) [IsProbabilityMeasure μ] (f : α → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => μ.real {a | f a < 1 / t}) volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun (measurable_tail μ f).aestronglyMeasurable
    (ae_of_all _ fun t => by
      change ‖μ.real {a | f a < 1 / t}‖ ≤ ‖(1 : ℝ)‖
      rw [Real.norm_of_nonneg measureReal_nonneg, norm_one]; exact measureReal_le_one)

lemma integrable_tr (hf : Measurable f) {T : ℝ} (hT : 0 < T) : Integrable (fun a => tr T (f a)) μ :=
  Integrable.of_bound ((continuous_tr hT).measurable.comp hf).aestronglyMeasurable T
    (ae_of_all _ fun a => by rw [Real.norm_of_nonneg (tr_pos hT _).le]; exact tr_le hT _)

lemma integral_tr (hf : Measurable f) {T : ℝ} (hT : 0 < T) :
    ∫ a, tr T (f a) ∂μ = ∫ t in (0 : ℝ)..T, μ.real {a | f a < 1 / t} := by
  rw [(integrable_tr hf hT).integral_eq_integral_meas_lt (ae_of_all _ fun a => (tr_pos hT _).le),
    intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
  rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
      (show Ioo 0 T ⊆ Ioi 0 from fun t ht => ht.1)]
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [tr_lt_iff ht.1 ht.2]
  · intro t ht
    have h1 : T ≤ t := by
      by_contra h; exact ht.2 ⟨ht.1, not_le.1 h⟩
    have h2 : {a | t < tr T (f a)} = ∅ := by
      ext a; simpa using (tr_le hT _).trans h1
    rw [h2, measureReal_empty]

lemma integral_tr_le (hf : Measurable f) {T t₁ K : ℝ} (ht₁ : 0 < t₁) (hT : t₁ ≤ T)
    (h : ∀ t, t₁ ≤ t → t ≤ T → μ.real {a | f a < 1 / t} ≤ K / t) :
    ∫ a, tr T (f a) ∂μ ≤ t₁ + K * Real.log (T / t₁) := by
  rw [integral_tr hf (ht₁.trans_le hT), ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tail μ f 0 t₁) (intervalIntegrable_tail μ f t₁ T)]
  refine add_le_add ?_ ?_
  · calc _ ≤ ∫ t in (0 : ℝ)..t₁, (1 : ℝ) :=
          intervalIntegral.integral_mono_on ht₁.le (intervalIntegrable_tail μ f _ _)
            intervalIntegrable_const fun t _ => measureReal_le_one
      _ = t₁ := by simp
  · have hi : IntervalIntegrable (fun t : ℝ => K * (1 / t)) volume t₁ T :=
      ((intervalIntegral.intervalIntegrable_one_div fun t ht => by
        rw [uIcc_of_le hT] at ht; exact (ht₁.trans_le ht.1).ne') continuousOn_id).const_mul K
    calc _ ≤ ∫ t in t₁..T, K * (1 / t) :=
          intervalIntegral.integral_mono_on hT (intervalIntegrable_tail μ f _ _) hi fun t ht => by
            rw [mul_one_div]; exact h t ht.1 ht.2
      _ = _ := by rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ht₁
          (ht₁.trans_le hT)]

lemma le_integral_tr (hf : Measurable f) {T t₁ K : ℝ} (ht₁ : 0 < t₁) (hT : t₁ ≤ T)
    (h : ∀ t, t₁ ≤ t → t ≤ T → K / t ≤ μ.real {a | f a < 1 / t}) :
    K * Real.log (T / t₁) ≤ ∫ a, tr T (f a) ∂μ := by
  rw [integral_tr hf (ht₁.trans_le hT), ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tail μ f 0 t₁) (intervalIntegrable_tail μ f t₁ T)]
  have h0 : 0 ≤ ∫ t in (0 : ℝ)..t₁, μ.real {a | f a < 1 / t} :=
    intervalIntegral.integral_nonneg ht₁.le fun t _ => measureReal_nonneg
  have hi : IntervalIntegrable (fun t : ℝ => K * (1 / t)) volume t₁ T :=
    ((intervalIntegral.intervalIntegrable_one_div fun t ht => by
      rw [uIcc_of_le hT] at ht; exact (ht₁.trans_le ht.1).ne') continuousOn_id).const_mul K
  have : K * Real.log (T / t₁) = ∫ t in t₁..T, K * (1 / t) := by
    rw [intervalIntegral.integral_const_mul, integral_one_div_of_pos ht₁ (ht₁.trans_le hT)]
  rw [this]
  refine (intervalIntegral.integral_mono_on hT hi (intervalIntegrable_tail μ f _ _)
    fun t ht => ?_).trans (le_add_of_nonneg_left h0)
  rw [mul_one_div]; exact h t ht.1 ht.2

lemma integral_tr_le_add (hf : Measurable f) {h H C : ℝ} (hh : 0 < h) (hH : h ≤ H) (hC : 0 ≤ C)
    (hb : ∀ t, h ≤ t → t ≤ H → μ.real {a | f a < 1 / t} ≤ C * t ^ (-(17 / 16) : ℝ)) :
    ∫ a, tr H (f a) ∂μ ≤ ∫ a, tr h (f a) ∂μ + 16 * C * h ^ (-(1 / 16) : ℝ) := by
  rw [integral_tr hf (hh.trans_le hH), integral_tr hf hh,
    ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_tail μ f 0 h) (intervalIntegrable_tail μ f h H)]
  gcongr
  have h0 : (0 : ℝ) ∉ uIcc h H := by rw [uIcc_of_le hH]; exact fun h' => by linarith [h'.1]
  have hi : IntervalIntegrable (fun t : ℝ => C * t ^ (-(17 / 16) : ℝ)) volume h H :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul C
  refine (intervalIntegral.integral_mono_on hH (intervalIntegrable_tail μ f _ _) hi
    fun t ht => hb t ht.1 ht.2).trans ?_
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by norm_num, h0⟩)]
  have h1 : 0 ≤ H ^ (-(1 / 16) : ℝ) := Real.rpow_nonneg (hh.trans_le hH).le _
  rw [show (-(17 / 16) + 1 : ℝ) = -(1 / 16) by norm_num]
  have : (H ^ (-(1 / 16) : ℝ) - h ^ (-(1 / 16) : ℝ)) / (-(1 / 16)) =
    16 * h ^ (-(1 / 16) : ℝ) - 16 * H ^ (-(1 / 16) : ℝ) := by ring
  rw [this]
  nlinarith

end layer

/-! ## The gradient form as a function of the set of points -/

section form

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma gradForm_symm (A : Set H) (D : Fin 2 → H) : gradForm A D 1 0 = gradForm A D 0 1 := by
  simp only [gradForm, Matrix.of_apply]
  rw [← inner_conj_symm, Complex.conj_re]

/-- The quadratic form of `gradForm`, written out. -/
lemma gradForm_quad (A : Set H) (D : Fin 2 → H) (x y : ℝ) :
    gradForm A D 0 0 * x ^ 2 + 2 * gradForm A D 0 1 * x * y + gradForm A D 1 1 * y ^ 2 =
      resid A ((x : ℂ) • D 0 + (y : ℂ) • D 1) := by
  have := gradForm_apply_quad A D ![x, y]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, gradForm_symm] at this
  rw [← this]; ring

lemma gradForm_diag_zero (A : Set H) (D : Fin 2 → H) : gradForm A D 0 0 = resid A (D 0) := by
  have := gradForm_quad A D 1 0
  simpa using this

lemma gradForm_diag_one (A : Set H) (D : Fin 2 → H) : gradForm A D 1 1 = resid A (D 1) := by
  have := gradForm_quad A D 0 1
  simpa using this

lemma gradForm_offdiag (A : Set H) (D : Fin 2 → H) :
    gradForm A D 0 1 = (resid A (D 0 + D 1) - resid A (D 0) - resid A (D 1)) / 2 := by
  have := gradForm_quad A D 1 1
  rw [gradForm_diag_zero, gradForm_diag_one] at this
  simp only [Complex.ofReal_one, one_smul] at this
  linarith

lemma gradForm_det (A : Set H) (D : Fin 2 → H) :
    (gradForm A D).det = gradForm A D 0 0 * gradForm A D 1 1 - gradForm A D 0 1 ^ 2 := by
  rw [Matrix.det_fin_two, gradForm_symm]; ring

lemma gradForm_det_eq (A : Set H) (D : Fin 2 → H) :
    (gradForm A D).det = resid A (D 0) * resid A (D 1) -
      ((resid A (D 0 + D 1) - resid A (D 0) - resid A (D 1)) / 2) ^ 2 := by
  rw [gradForm_det, gradForm_diag_zero, gradForm_diag_one, gradForm_offdiag]

lemma gradForm_quad_nonneg (A : Set H) (D : Fin 2 → H) (x y : ℝ) :
    0 ≤ gradForm A D 0 0 * x ^ 2 + 2 * gradForm A D 0 1 * x * y + gradForm A D 1 1 * y ^ 2 := by
  rw [gradForm_quad]; exact resid_nonneg _ _

lemma det_nonneg (A : Set H) (D : Fin 2 → H) : 0 ≤ (gradForm A D).det := by
  rw [gradForm_det]
  have := (psd_of_nonneg (gradForm_quad_nonneg A D)).2.2
  linarith

lemma det_anti {A B : Set H} (h : A ⊆ B) (D : Fin 2 → H) :
    (gradForm B D).det ≤ (gradForm A D).det := by
  rw [gradForm_det, gradForm_det]
  refine (disc_compare (gradForm_quad_nonneg B D) fun x y => ?_).1
  rw [gradForm_quad, gradForm_quad]; exact resid_anti h _

lemma det_sub_le {A B : Set H} (h : A ⊆ B) (D : Fin 2 → H) {C : ℝ} (hC : ∀ i, ‖D i‖ ^ 2 ≤ C) :
    (gradForm A D).det - (gradForm B D).det ≤
      3 * C * ((resid A (D 0) - resid B (D 0)) + (resid A (D 1) - resid B (D 1))) := by
  rw [gradForm_det, gradForm_det]
  have := (disc_compare (gradForm_quad_nonneg B D) (a' := gradForm A D 0 0)
    (b' := gradForm A D 0 1) (c' := gradForm A D 1 1) fun x y => by
      rw [gradForm_quad, gradForm_quad]; exact resid_anti h _).2 C
    (by rw [gradForm_diag_zero]; exact (resid_le _ _).trans (hC 0))
    (by rw [gradForm_diag_one]; exact (resid_le _ _).trans (hC 1))
  simpa only [gradForm_diag_zero, gradForm_diag_one] using this

lemma det_le {A : Set H} {D : Fin 2 → H} {C : ℝ} (hC : ∀ i, ‖D i‖ ^ 2 ≤ C) :
    (gradForm A D).det ≤ C ^ 2 := by
  rw [gradForm_det, gradForm_diag_zero, gradForm_diag_one]
  have h0 := (resid_le A (D 0)).trans (hC 0)
  have h1 := (resid_le A (D 1)).trans (hC 1)
  nlinarith [resid_nonneg A (D 0), resid_nonneg A (D 1), sq_nonneg (gradForm A D 0 1)]

/-- Area of the set where a form with positive determinant is below `s²`. -/
lemma volume_form_lt (A : Set H) (D : Fin 2 → H) (hd : 0 < (gradForm A D).det) {s : ℝ}
    (hs : 0 ≤ s) :
    volume {u : Fin 2 → ℝ | resid A ((u 0 : ℂ) • D 0 + (u 1 : ℂ) • D 1) < s ^ 2} =
      ENNReal.ofReal (Real.pi * s ^ 2 * (√(gradForm A D).det)⁻¹) := by
  have h1 := psd_of_nonneg (gradForm_quad_nonneg A D)
  rw [gradForm_det] at hd ⊢
  have ha : 0 < gradForm A D 0 0 := by
    refine h1.1.lt_of_ne fun h0 => ?_
    rw [← h0] at hd; nlinarith [sq_nonneg (gradForm A D 0 1)]
  rw [← volume_ellipse ha hd hs]
  simp_rw [gradForm_quad]

lemma form_coord_le {A : Set H} {D : Fin 2 → H} {C : ℝ} (hC : ∀ i, ‖D i‖ ^ 2 ≤ C)
    {u : Fin 2 → ℝ} {q : ℝ} (hq : resid A ((u 0 : ℂ) • D 0 + (u 1 : ℂ) • D 1) ≤ q) (i : Fin 2) :
    (gradForm A D).det * u i ^ 2 ≤ C * q := by
  have h1 := psd_of_nonneg (gradForm_quad_nonneg A D)
  have hq0 : 0 ≤ q := (resid_nonneg _ _).trans hq
  rw [← gradForm_quad] at hq
  have h2 := coord_sq_le h1.1 h1.2.1 hq
  rw [gradForm_det]
  have h3 : gradForm A D 0 0 ≤ C := by
    rw [gradForm_diag_zero]; exact (resid_le _ _).trans (hC 0)
  have h4 : gradForm A D 1 1 ≤ C := by
    rw [gradForm_diag_one]; exact (resid_le _ _).trans (hC 1)
  fin_cases i
  · exact h2.1.trans (mul_le_mul_of_nonneg_right h4 hq0)
  · exact h2.2.trans (mul_le_mul_of_nonneg_right h3 hq0)

end form

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
