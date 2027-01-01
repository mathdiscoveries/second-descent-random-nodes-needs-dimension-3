/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarDiff
public import RandomNodeTrigonometricInterpolationHasSecond.Transfer

/-!
# Comparison of the gradient forms at the large and at the local scale (Section 13)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

lemma exists_unit_extremal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Set H) (v : H) :
    ∃ g ∈ van A, ‖g‖ ≤ 1 ∧ ⟪v, g⟫_ℂ = (√(resid A v) : ℂ) := by
  rcases (resid_nonneg A v).eq_or_lt with h0 | h0
  · exact ⟨0, Submodule.zero_mem _, by simp, by simp [← h0]⟩
  · obtain ⟨g, hg, h1, h2⟩ := exists_extremal A v
    have hs : 0 < √(resid A v) := Real.sqrt_pos.2 h0
    have hn : ‖g‖ = √(resid A v) := by rw [← h1, Real.sqrt_sq (norm_nonneg _)]
    refine ⟨((√(resid A v))⁻¹ : ℂ) • g, Submodule.smul_mem _ _ hg, ?_, ?_⟩
    · rw [norm_smul, hn, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le,
        inv_mul_cancel₀ hs.ne']
    · rw [inner_smul_right, h2]
      have h3 : (resid A v : ℂ) = (√(resid A v) : ℂ) * (√(resid A v) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0.le]
      have h4 : (√(resid A v) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
      rw [h3, ← mul_assoc, inv_mul_cancel₀ h4, one_mul]

/-- Correction of a function that vanishes on `S'` to one that vanishes on `S ∪ {y}`. -/
lemma one_direction {Q : Finset (Fin 2 → ℤ)} {F v : HQ Q} {S' S : Set (Tor 2)} {y : Tor 2}
    {C₂ η₁ η w B s : ℝ} (hF0 : ∀ s ∈ S', ev F s = 0) (hFn : ‖F‖ ≤ C₂)
    (hFy : ‖ev F y‖ ≤ η₁) (hFu : ‖⟪v, F⟫_ℂ - (s : ℂ)‖ ≤ η₁)
    (hdy : ‖del (kv Q '' S') (kv Q '' S) (kv Q y)‖ ≤ η)
    (hdu : ‖del (kv Q '' S') (kv Q '' S) v‖ ≤ 2 * η) (hw : 0 < w) (hW : w ^ 2 ≤ wT Q S y)
    (hB : ‖v‖ ≤ B) :
    s - (η₁ + 2 * C₂ * η + (η₁ + C₂ * η) / w * B) ≤
      (C₂ + (η₁ + C₂ * η) / w) * √(resid (kv Q '' insert y S) v) := by
  have hη : 0 ≤ η := (norm_nonneg _).trans hdy
  have hη₁ : 0 ≤ η₁ := (norm_nonneg _).trans hFy
  have hC₂ : 0 ≤ C₂ := (norm_nonneg _).trans hFn
  have hFv : F ∈ van (kv Q '' S') := mem_van_kv.2 hF0
  set P := (van (kv Q '' S)).starProjection F with hP
  have hPv : P ∈ van (kv Q '' S) := Submodule.starProjection_apply_mem _ _
  have hPn : ‖P‖ ≤ C₂ := ((van (kv Q '' S)).norm_starProjection_apply_le F).trans hFn
  have hdiff : ∀ (t : HQ Q) (e : ℝ), ‖del (kv Q '' S') (kv Q '' S) t‖ ≤ e →
      ‖⟪t, F⟫_ℂ - ⟪t, P⟫_ℂ‖ ≤ C₂ * e := fun t e he => by
    rw [← inner_sub_right, inner_del hFv]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul hFn he (norm_nonneg _) hC₂
  obtain ⟨φ, hφ0, hφn, hφy⟩ := exists_extremal_ev Q S y
  have hsw : w ≤ √(wT Q S y) := Real.le_sqrt_of_sq_le hW
  have hs0 : 0 < √(wT Q S y) := hw.trans_le hsw
  have hs0' : (√(wT Q S y) : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
  have hPy : ‖ev P y‖ ≤ η₁ + C₂ * η := by
    have h1 := hdiff (kv Q y) η hdy
    rw [inner_kv, inner_kv] at h1
    calc ‖ev P y‖ = ‖ev F y - (ev F y - ev P y)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hFy h1)
  set c : ℂ := ev P y / (√(wT Q S y) : ℂ) with hc
  have hcn : ‖c‖ ≤ (η₁ + C₂ * η) / w := by
    rw [hc, norm_div, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact div_le_div₀ (by positivity) hPy hw hsw
  set G := P - c • φ with hG
  have hG0 : G ∈ van (kv Q '' insert y S) := by
    refine mem_van_kv.2 fun t ht => ?_
    rw [hG, ev_sub, ev_smul]
    rcases mem_insert_iff.1 ht with rfl | ht
    · rw [hφy, hc, div_mul_cancel₀ _ hs0', sub_self]
    · rw [mem_van_kv.1 hPv t ht, hφ0 t ht, mul_zero, sub_zero]
  have hGn : ‖G‖ ≤ C₂ + (η₁ + C₂ * η) / w := by
    refine (norm_sub_le _ _).trans (add_le_add hPn ?_)
    rw [norm_smul]
    calc _ ≤ (η₁ + C₂ * η) / w * 1 := by gcongr
      _ = _ := mul_one _
  have h1 := norm_inner_sq_le_resid hG0 v
  have h2 : ‖⟪v, G⟫_ℂ‖ ≤ ‖G‖ * √(resid (kv Q '' insert y S) v) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (resid_nonneg _ _)]; exact h1
  have h3 : ‖⟪v, G⟫_ℂ - (s : ℂ)‖ ≤ η₁ + 2 * C₂ * η + (η₁ + C₂ * η) / w * B := by
    have e1 : ⟪v, G⟫_ℂ - (s : ℂ) = (⟪v, F⟫_ℂ - (s : ℂ)) - (⟪v, F⟫_ℂ - ⟪v, P⟫_ℂ) -
        c * ⟪v, φ⟫_ℂ := by
      rw [hG, inner_sub_right, inner_smul_right]; ring
    rw [e1]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hFu ?_)) ?_)
    · exact (hdiff v _ hdu).trans_eq (by ring)
    · rw [norm_mul]
      refine mul_le_mul hcn ?_ (norm_nonneg _) (by positivity)
      calc _ ≤ ‖v‖ * ‖φ‖ := norm_inner_le_norm _ _
        _ ≤ B * 1 := mul_le_mul hB hφn (norm_nonneg _) ((norm_nonneg _).trans hB)
        _ = B := mul_one _
  have h4 : s ≤ ‖⟪v, G⟫_ℂ‖ + ‖⟪v, G⟫_ℂ - (s : ℂ)‖ := by
    calc s ≤ ‖(s : ℂ)‖ := by rw [Complex.norm_real]; exact le_abs_self s
      _ = ‖⟪v, G⟫_ℂ - (⟪v, G⟫_ℂ - (s : ℂ))‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have h5 : ‖G‖ * √(resid (kv Q '' insert y S) v) ≤
      (C₂ + (η₁ + C₂ * η) / w) * √(resid (kv Q '' insert y S) v) := by gcongr
  linarith

/-- Comparison of the determinants from a comparison in all directions. -/
lemma det_transfer {QA QB : Finset (Fin 2 → ℤ)} {ρA ρB : ℝ} {SA SB : Set (Tor 2)} {yA yB : Tor 2}
    {C₃ CB η D : ℝ} (hC₃ : 0 < C₃) (hCB0 : 0 < CB)
    (hCB : ∀ u : Fin 2 → ℝ, ‖u‖ ≤ 1 → resid (kv QB '' insert yB SB) (dv QB ρB yB u) ≤ CB)
    (hD : 0 < D) (hη : 2 * η * √(2 * CB) ≤ D)
    (h : ∀ u : Fin 2 → ℝ, ‖u‖ ≤ 1 → √(resid (kv QB '' insert yB SB) (dv QB ρB yB u)) - η ≤
      C₃ * √(resid (kv QA '' insert yA SA) (dv QA ρA yA u)))
    (hdet : D ^ 2 ≤ (gT stdE QB ρB SB yB).det) :
    (D / (4 * C₃ ^ 2)) ^ 2 ≤ (gT stdE QA ρA SA yA).det := by
  set qA : (Fin 2 → ℝ) → ℝ := fun u => resid (kv QA '' insert yA SA) (dv QA ρA yA u) with hqA
  set qB : (Fin 2 → ℝ) → ℝ := fun u => resid (kv QB '' insert yB SB) (dv QB ρB yB u) with hqB
  have fA := gT_quad QA ρA SA yA
  have fB := gT_quad QB ρB SB yB
  have dA := gT_det QA ρA SA yA
  have dB := gT_det QB ρB SB yB
  set a := gT stdE QA ρA SA yA 0 0
  set b := gT stdE QA ρA SA yA 0 1
  set c := gT stdE QA ρA SA yA 1 1
  set a' := gT stdE QB ρB SB yB 0 0
  set b' := gT stdE QB ρB SB yB 0 1
  set c' := gT stdE QB ρB SB yB 1 1
  rw [dB] at hdet
  rw [dA]
  have ha' : a' ≤ CB := by
    have h1 := hCB ![1, 0] (by
      rw [pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]; simp)
    rw [← fB] at h1; simpa using h1
  have hc' : c' ≤ CB := by
    have h1 := hCB ![0, 1] (by
      rw [pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_two]; simp)
    rw [← fB] at h1; simpa using h1
  have hs : 0 < √(2 * CB) := Real.sqrt_pos.2 (by positivity)
  have hunit : ∀ w : Fin 2 → ℝ, ‖w‖ = 1 → qB w ≤ 4 * C₃ ^ 2 * qA w := by
    intro w hw
    have h1 : 1 ≤ w 0 ^ 2 + w 1 ^ 2 := by
      by_contra hlt
      have h2 : ‖w‖ < 1 := by
        rw [pi_norm_lt_iff zero_lt_one, Fin.forall_fin_two]
        refine ⟨?_, ?_⟩ <;>
        · rw [Real.norm_eq_abs, ← sq_lt_one_iff_abs_lt_one]
          nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
      linarith
    have hB0 : 0 ≤ qB w := resid_nonneg _ _
    have hA0 : 0 ≤ qA w := resid_nonneg _ _
    have h2 : D ^ 2 ≤ qB w * (2 * CB) := by
      have e1 : qB w * (a' + c') = (a' * c' - b' ^ 2) * (w 0 ^ 2 + w 1 ^ 2) +
          ((a' * w 0 + b' * w 1) ^ 2 + (b' * w 0 + c' * w 1) ^ 2) := by
        simp only [hqB]; rw [← fB]; ring
      have e2 : qB w * (a' + c') ≤ qB w * (2 * CB) := by gcongr; linarith
      nlinarith [sq_nonneg (a' * w 0 + b' * w 1), sq_nonneg (b' * w 0 + c' * w 1), sq_nonneg D]
    have h3 : D ≤ √(qB w) * √(2 * CB) := by
      rw [← Real.sqrt_mul hB0]; exact Real.le_sqrt_of_sq_le h2
    have h4 : 2 * η ≤ √(qB w) := le_of_mul_le_mul_right (hη.trans h3) hs
    have h5 := h w hw.le
    have h6 : √(qB w) ≤ 2 * C₃ * √(qA w) := by
      change √(qB w) - η ≤ C₃ * √(qA w) at h5
      linarith
    calc qB w = √(qB w) ^ 2 := (Real.sq_sqrt hB0).symm
      _ ≤ (2 * C₃ * √(qA w)) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, Real.sq_sqrt hA0]; ring
  have key := det_mono (a := 4 * C₃ ^ 2 * a) (b := 4 * C₃ ^ 2 * b) (c := 4 * C₃ ^ 2 * c)
    (a' := a') (b' := b') (c' := c') (fun u v => by
      have := fB ![u, v]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [this]; exact resid_nonneg _ _) (fun u v => by
      set N := ‖(![u, v] : Fin 2 → ℝ)‖ with hN
      rcases (norm_nonneg (![u, v] : Fin 2 → ℝ)).eq_or_lt with h0 | h0
      · have h1 : (![u, v] : Fin 2 → ℝ) = 0 := norm_eq_zero.1 h0.symm
        have hu : u = 0 := by simpa using congrFun h1 0
        have hv : v = 0 := by simpa using congrFun h1 1
        simp [hu, hv]
      · have h1 := hunit (N⁻¹ • ![u, v]) (by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ h0.ne'])
        simp only [hqA, hqB] at h1
        rw [← fA, ← fB] at h1
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg N)
        have hNN : N * N⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
        have e1 : ∀ p q r : ℝ, N ^ 2 * ((N⁻¹ * u) ^ 2 * p + 2 * (N⁻¹ * u * (N⁻¹ * v)) * q +
            (N⁻¹ * v) ^ 2 * r) = u ^ 2 * p + 2 * (u * v) * q + v ^ 2 * r := fun p q r => by
          calc _ = (N * N⁻¹) ^ 2 * (u ^ 2 * p + 2 * (u * v) * q + v ^ 2 * r) := by ring
            _ = _ := by rw [hNN]; ring
        have e2 : N ^ 2 * (4 * C₃ ^ 2 * ((N⁻¹ * u) ^ 2 * a + 2 * (N⁻¹ * u * (N⁻¹ * v)) * b +
            (N⁻¹ * v) ^ 2 * c)) = 4 * C₃ ^ 2 * (u ^ 2 * a + 2 * (u * v) * b + v ^ 2 * c) := by
          rw [← e1 a b c]; ring
        rw [e1, e2] at h2
        exact h2.trans_eq (by ring))
  rw [div_pow, div_le_iff₀ (by positivity)]
  calc D ^ 2 ≤ a' * c' - b' ^ 2 := hdet
    _ ≤ _ := key
    _ = _ := by ring

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
