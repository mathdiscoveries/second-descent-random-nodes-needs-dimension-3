/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Trace

/-!
# The regime in rescaled coordinates and the small trace (Lemma 22)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

/-- `ρ → ∞` with `m / ρ² → |Ω| / γ`. -/
structure Reg (Ω : Set (Fin 2 → ℝ)) (γ : ℝ) (ρ : ℕ → ℝ) (m : ℕ → ℕ) : Prop where
  top : Tendsto ρ atTop atTop
  dens : Tendsto (fun j => (m j : ℝ) / ρ j ^ 2) atTop (𝓝 ((volume Ω).toReal / γ))

lemma tendsto_pc (hΩ : IsBody Ω) {ρ : ℕ → ℝ} (h : Tendsto ρ atTop atTop) :
    Tendsto (fun j => (pc Ω (ρ j) : ℝ) / ρ j ^ 2) atTop (𝓝 (volume Ω).toReal) := by
  obtain ⟨C, hC, hp⟩ := pc_asymptotic hΩ
  have h0 : Tendsto (fun j => C * (ρ j)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp h).const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
    norm_nonneg _) ?_ h0)
  filter_upwards [h.eventually_ge_atTop 1] with j hj
  have hj0 : 0 < ρ j := by linarith
  have h1 := hp (ρ j) hj
  rw [show 2 - 1 = 1 from rfl, pow_one] at h1
  have h2 : (pc Ω (ρ j) : ℝ) / ρ j ^ 2 - (volume Ω).toReal =
      ((pc Ω (ρ j) : ℝ) - (volume Ω).toReal * ρ j ^ 2) / ρ j ^ 2 := by field_simp
  rw [h2, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hj0 2), div_le_iff₀ (pow_pos hj0 2)]
  refine h1.trans_eq ?_
  field_simp

lemma Reg.of_node (hΩ : IsBody Ω) {γ : ℝ} (hγ : 0 < γ) {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (h : NodeRegime Ω γ ρ m) : Reg Ω γ ρ m := by
  refine ⟨h.top, ((tendsto_pc hΩ h.top).div h.ratio hγ.ne').congr' ?_⟩
  filter_upwards [h.top.eventually_gt_atTop 0, h.ratio.eventually_ne hγ.ne'] with j hj h1
  have h2 : (pc Ω (ρ j) : ℝ) ≠ 0 := (Nat.cast_pos.2 (pc_pos hΩ _)).ne'
  have h3 : (m j : ℝ) ≠ 0 := fun h0 => h1 (by rw [h0, div_zero])
  simp only [Pi.div_apply]
  field_simp

lemma Reg.node (hΩ : IsBody Ω) {γ : ℝ} (hγ : 0 < γ) {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (h : Reg Ω γ ρ m) : NodeRegime Ω γ ρ m := by
  have hV := vol_pos hΩ
  have h1 := (tendsto_pc hΩ h.top).div h.dens (div_pos hV hγ).ne'
  rw [div_div_cancel₀ hV.ne'] at h1
  refine ⟨h.top, h1.congr' ?_⟩
  filter_upwards [h.top.eventually_gt_atTop 0] with j hj
  simp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ (pow_pos hj 2).ne']

lemma tendsto_inv_sq {ρ : ℕ → ℝ} (h : Tendsto ρ atTop atTop) :
    Tendsto (fun j => (ρ j ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp h)

lemma Reg.succ {γ : ℝ} {ρ : ℕ → ℝ} {m : ℕ → ℕ} (h : Reg Ω γ ρ m) :
    Reg Ω γ ρ fun j => m j + 1 := by
  refine ⟨h.top, ?_⟩
  have := h.dens.add (tendsto_inv_sq h.top)
  rw [add_zero] at this
  refine this.congr fun j => ?_
  push_cast; rw [add_div, one_div]

lemma Reg.pred {γ : ℝ} {ρ : ℕ → ℝ} {m m' : ℕ → ℕ} (h : Reg Ω γ ρ m)
    (hm : ∀ᶠ j in atTop, m j = m' j + 1) : Reg Ω γ ρ m' := by
  refine ⟨h.top, ?_⟩
  have := h.dens.sub (tendsto_inv_sq h.top)
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [hm] with j hj
  rw [hj]; push_cast; rw [add_div, one_div]; ring

lemma mid_gt {γ : ℝ} (hγ : 1 < γ) : 1 < (1 + γ) / 2 := by linarith

/-- For large scales the number of nodes stays below the critical number with a fixed margin. -/
lemma Reg.count (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (h : Reg Ω γ ρ m) : ∀ᶠ j in atTop, (m j + 1 : ℝ) ≤ pc Ω (ρ j) / ((1 + γ) / 2) := by
  have hV := vol_pos hΩ
  have hlt : (volume Ω).toReal / γ < (volume Ω).toReal / ((1 + γ) / 2) :=
    div_lt_div_of_pos_left hV (by linarith) (by linarith)
  have h1 := h.succ.dens
  have h2 := (tendsto_pc hΩ h.top).div_const ((1 + γ) / 2)
  filter_upwards [h1.eventually_lt h2 hlt, h.top.eventually_gt_atTop 0] with j hj hj0
  rw [div_right_comm, div_lt_div_iff_of_pos_right (pow_pos hj0 2)] at hj
  push_cast at hj
  exact hj.le

lemma Reg.dens_le (hΩ : IsBody Ω) {γ : ℝ} (hγ : 0 < γ) {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (h : Reg Ω γ ρ m) : ∀ᶠ j in atTop, (m j : ℝ) / ρ j ^ 2 ≤ 2 * ((volume Ω).toReal / γ) ∧
      (volume Ω).toReal / γ / 2 ≤ (m j : ℝ) / ρ j ^ 2 := by
  have hV := div_pos (vol_pos hΩ) hγ
  filter_upwards [h.dens.eventually_le_const (show _ < 2 * ((volume Ω).toReal / γ) by linarith),
    h.dens.eventually_const_le (show (volume Ω).toReal / γ / 2 < _ by linarith)] with j h1 h2
  exact ⟨h1, h2⟩

lemma Reg.m_top (hΩ : IsBody Ω) {γ : ℝ} (hγ : 0 < γ) {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (h : Reg Ω γ ρ m) : Tendsto m atTop atTop := by
  have hV := div_pos (vol_pos hΩ) hγ
  have h1 : Tendsto (fun j => ((volume Ω).toReal / γ / 2) * ρ j ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp h.top).const_mul_atTop (by positivity)
  refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' _ ?_ h1)
  filter_upwards [h.dens_le hΩ hγ, h.top.eventually_gt_atTop 0] with j hj hj0
  exact (le_div_iff₀ (pow_pos hj0 2)).1 hj.2

/-- Polynomial expressions in the number of nodes stay below `exp (c ρ)`. -/
lemma Reg.exp_large (hΩ : IsBody Ω) {γ : ℝ} (hγ : 0 < γ) {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (h : Reg Ω γ ρ m) (K : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ j in atTop, K * ((m j : ℝ) + 1) ^ 2 ≤ Real.exp (c * ρ j) := by
  set V := (volume Ω).toReal / γ
  have hV : 0 < V := div_pos (vol_pos hΩ) hγ
  have h1 : Tendsto (fun x : ℝ => x ^ 4 * Real.exp (-(c * x))) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
    have h2 := (this.comp (tendsto_id.const_mul_atTop hc)).const_mul ((c ^ 4)⁻¹)
    rw [mul_zero] at h2
    refine h2.congr fun x => ?_
    simp only [Function.comp, id]; field_simp
  have h2 : ∀ᶠ j in atTop, (|K| + 1) * (2 * V + 1) ^ 2 * (ρ j ^ 4 * Real.exp (-(c * ρ j))) < 1 := by
    have := (h1.comp h.top).const_mul ((|K| + 1) * (2 * V + 1) ^ 2)
    rw [mul_zero] at this
    exact this.eventually_lt_const one_pos
  filter_upwards [h2, h.dens_le hΩ hγ, h.top.eventually_ge_atTop 1] with j hj hd h1
  have h0 : 0 < ρ j := by linarith
  have h3 : (m j : ℝ) + 1 ≤ (2 * V + 1) * ρ j ^ 2 := by
    have := (div_le_iff₀ (pow_pos h0 2)).1 hd.1
    nlinarith
  have h4 : ((m j : ℝ) + 1) ^ 2 ≤ ((2 * V + 1) * ρ j ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h3 2
  rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)] at hj
  refine le_trans ?_ hj.le
  calc K * ((m j : ℝ) + 1) ^ 2 ≤ (|K| + 1) * ((2 * V + 1) * ρ j ^ 2) ^ 2 :=
        mul_le_mul (by linarith [le_abs_self K]) h4 (by positivity) (by positivity)
    _ = _ := by ring

lemma exists_reg (Ω : Set (Fin 2 → ℝ)) {γ : ℝ} (hγ : 0 < γ) : ∃ ρ m, Reg Ω γ ρ m := by
  set V := (volume Ω).toReal / γ
  have hV : 0 ≤ V := div_nonneg ENNReal.toReal_nonneg hγ.le
  refine ⟨fun j => j, fun j => ⌊V * (j : ℝ) ^ 2⌋₊, tendsto_natCast_atTop_atTop, ?_⟩
  have h1 : Tendsto (fun j : ℕ => (j : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  exact (tendsto_nat_floor_mul_div_atTop hV).comp h1

/-- **Lemma 22**: the nodes outside a large box have a small effect on the trace. -/
lemma trace_small (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℕ, ∀ (ρ : ℕ → ℝ) (m : ℕ → ℕ), Reg Ω γ ρ m → ∀ᶠ j in atTop,
      ∫ w : Smp 2 (m j), trD (Qf Ω (ρ j)) (ρ j) L (range w.1) w.2 ≤ η := by
  have hγ0 : 0 < γ := by linarith
  obtain ⟨C, hC, hT⟩ := mean_trace hΩ
  set V := (volume Ω).toReal / γ with hVd
  have hV : 0 < V := div_pos (vol_pos hΩ) hγ0
  obtain ⟨h, hh, hh2, hh3⟩ : ∃ h : ℝ, 0 < h ∧ h ≤ 1 / 2 ∧ C * h ^ 2 ≤ η / 2 := by
    refine ⟨min (1 / 2) (η / (2 * C)), by positivity, min_le_left _ _, ?_⟩
    have h1 : min (1 / 2) (η / (2 * C)) ^ 2 ≤ 1 * (η / (2 * C)) := by
      rw [sq]; exact mul_le_mul ((min_le_left _ _).trans (by norm_num)) (min_le_right _ _)
        (by positivity) zero_le_one
    calc C * min (1 / 2) (η / (2 * C)) ^ 2 ≤ C * (1 * (η / (2 * C))) := by gcongr
      _ = η / 2 := by field_simp
  set B := Real.exp (16 * V) with hB
  have hB0 : 0 < B := Real.exp_pos _
  set A := C * (2 / V) / h ^ 4 with hA
  have hA0 : 0 < A := by positivity
  set κ := η / (4 * A * B) with hκ
  have hκ0 : 0 < κ := by positivity
  obtain ⟨L₀, hL⟩ := delta_small le_rfl hΩ hγ (η := η * κ / (4 * A)) (by positivity)
  refine ⟨L₀ + 1, fun ρ m hr => ?_⟩
  filter_upwards [hL L₀ le_rfl ρ (fun j => m j + 1) (hr.succ.node hΩ hγ0),
    hr.succ.dens_le hΩ hγ0, hr.top.eventually_ge_atTop (2 * (L₀ + 1 : ℝ))] with j h1 h2 h3
  have hL0 : (0 : ℝ) ≤ L₀ := Nat.cast_nonneg L₀
  have hρ : 0 < ρ j := by linarith
  push_cast at h2
  have h4 := hT (ρ j) h L₀ (m j) h3 hh hh2
  have h5 : ρ j ^ 2 / ((m j : ℝ) + 1) ≤ 2 / V := by
    have := inv_anti₀ (by positivity) h2.2
    rwa [inv_div, inv_div] at this
  have hD : Integrable fun z : Smp 2 (m j + 1) => Dl (Qf Ω (ρ j)) (ρ j) L₀ (range z.1) z.2 :=
    Integrable.of_bound (measurable_Dl _ _ _ _).aestronglyMeasurable 1 (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Dl_nonneg _ _ _ _ _)]; exact Dl_le_one _ _ _ _ _)
  have hE : Integrable fun z : Smp 2 (m j + 1) => Real.exp (2 * cnt (h / ρ j) z) :=
    Integrable.of_bound ((measurable_cnt _ _ _).const_mul 2).exp.aestronglyMeasurable
      (Real.exp (2 * ((m j + 1 : ℕ) : ℝ))) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (cnt_le _ _) (by norm_num)))
  have h6 : ∫ z : Smp 2 (m j + 1), cnt (h / ρ j) z * Dl (Qf Ω (ρ j)) (ρ j) L₀ (range z.1) z.2 ≤
      κ * B + κ⁻¹ * (η * κ / (4 * A)) := by
    calc _ ≤ ∫ z : Smp 2 (m j + 1), (κ * Real.exp (2 * cnt (h / ρ j) z) +
          κ⁻¹ * Dl (Qf Ω (ρ j)) (ρ j) L₀ (range z.1) z.2) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun z =>
            mul_nonneg (cnt_nonneg _ _) (Dl_nonneg _ _ _ _ _))
            ((hE.const_mul κ).add (hD.const_mul κ⁻¹)) (ae_of_all _ fun z => ?_)
          simp only
          set a := cnt (h / ρ j) z
          set b := Dl (Qf Ω (ρ j)) (ρ j) L₀ (range z.1) z.2
          have ha : 0 ≤ a := cnt_nonneg _ _
          have hb : 0 ≤ b := Dl_nonneg _ _ _ _ _
          have hb1 : b ≤ 1 := Dl_le_one _ _ _ _ _
          have e1 : a ^ 2 ≤ Real.exp (2 * a) := by
            have := Real.add_one_le_exp a
            rw [show 2 * a = a + a by ring, Real.exp_add]; nlinarith
          have e2 : b ^ 2 ≤ b := by nlinarith
          have e3 : a * b ≤ κ * a ^ 2 + κ⁻¹ * b ^ 2 := by
            have : 0 ≤ κ⁻¹ * (κ * a - b) ^ 2 := by positivity
            have e4 : κ⁻¹ * (κ * a - b) ^ 2 = κ * a ^ 2 - 2 * (a * b) + κ⁻¹ * b ^ 2 := by
              field_simp
              ring
            nlinarith [mul_nonneg ha hb]
          refine e3.trans (add_le_add ?_ ?_) <;> gcongr
      _ ≤ _ := by
          rw [integral_add (hE.const_mul κ) (hD.const_mul κ⁻¹), integral_const_mul,
            integral_const_mul]
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_left ((exp_cnt 2 (m j + 1) (by positivity)).trans ?_) hκ0.le
            refine Real.exp_le_exp.2 ?_
            have e : 8 * (((m j + 1 : ℕ) : ℝ) * (2 * (h / ρ j)) ^ 2) =
                8 * (((m j : ℝ) + 1) / ρ j ^ 2) * (2 * h) ^ 2 := by
              push_cast; field_simp
            rw [e]
            have h7 : (2 * h) ^ 2 ≤ 1 := by nlinarith
            calc _ ≤ 8 * (2 * V) * 1 := by gcongr; exact h2.1
              _ = _ := by ring
          · exact mul_le_mul_of_nonneg_left h1 (by positivity)
  refine h4.trans ?_
  have h8 : C * (ρ j ^ 2 / ((m j : ℝ) + 1)) / h ^ 4 ≤ A := by rw [hA]; gcongr
  have h9 : 0 ≤ ∫ z : Smp 2 (m j + 1), cnt (h / ρ j) z *
      Dl (Qf Ω (ρ j)) (ρ j) L₀ (range z.1) z.2 :=
    integral_nonneg fun z => mul_nonneg (cnt_nonneg _ _) (Dl_nonneg _ _ _ _ _)
  calc _ ≤ η / 2 + A * (κ * B + κ⁻¹ * (η * κ / (4 * A))) :=
        add_le_add hh3 (mul_le_mul h8 h6 h9 hA0.le)
    _ = η := by rw [hκ]; field_simp; ring

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
