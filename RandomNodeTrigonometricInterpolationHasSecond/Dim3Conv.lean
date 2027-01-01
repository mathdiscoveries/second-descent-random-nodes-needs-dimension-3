/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim3Aux
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Truncation and second moment for a finite number of nodes (Section 12)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim3

open MeasureTheory Filter Topology Set PoissonLimit FarPairs
open scoped Classical ENNReal NNReal InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-! ## One node and the other nodes -/

/-- Node `i` and the others, as a sample of `m` nodes and one further node. -/
def nodeEquiv (d : ℕ) {m : ℕ} (i : Fin (m + 1)) : (Fin (m + 1) → Tor d) ≃ᵐ Smp d m :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Tor d) i).trans MeasurableEquiv.prodComm

lemma nodeEquiv_mp {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (nodeEquiv d i) volume volume := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Tor d) i
  have h2 : MeasurePreserving (MeasurableEquiv.prodComm : Tor d × (Fin m → Tor d) ≃ᵐ _)
      volume volume := Measure.measurePreserving_swap
  exact h2.comp h1

lemma nodeEquiv_fst {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 1) → Tor d) :
    range (nodeEquiv d i x).1 = x '' {i}ᶜ := by
  rw [← Fin.range_succAbove, ← range_comp]; rfl

lemma nodeEquiv_snd {m : ℕ} (i : Fin (m + 1)) (x : Fin (m + 1) → Tor d) :
    (nodeEquiv d i x).2 = x i := rfl

lemma integral_node {m : ℕ} (i : Fin (m + 1)) (G : Set (Tor d) → Tor d → ℝ) :
    ∫ x : Fin (m + 1) → Tor d, G (x '' {i}ᶜ) (x i) = ∫ z : Smp d m, G (range z.1) z.2 := by
  rw [← (nodeEquiv_mp i).integral_comp (MeasurableEquiv.measurableEmbedding _)]
  simp_rw [nodeEquiv_fst, nodeEquiv_snd]

lemma measureReal_node {m : ℕ} (i : Fin (m + 1)) (p : Set (Tor d) → Tor d → Prop) :
    volume.real {x : Fin (m + 1) → Tor d | p (x '' {i}ᶜ) (x i)} =
      volume.real {z : Smp d m | p (range z.1) z.2} := by
  have h := (nodeEquiv_mp (d := d) i).measure_preimage_equiv {z : Smp d m | p (range z.1) z.2}
  rw [measureReal_def, measureReal_def, ← h]
  congr 2
  ext x
  simp only [mem_setOf_eq, mem_preimage, nodeEquiv_fst, nodeEquiv_snd]

lemma measurable_node (Q : Finset (Fin d → ℤ)) {n : ℕ} (i : Fin n) :
    Measurable fun x : Fin n → Tor d => wT Q (x '' {i}ᶜ) (x i) :=
  measurable_wT_image (fun l => continuous_apply l) (continuous_apply i) _

lemma measurable_smp (Q : Finset (Fin d → ℤ)) (m : ℕ) :
    Measurable fun z : Smp d m => wT Q (range z.1) z.2 :=
  measurable_wT_range (fun l => (continuous_apply l).comp continuous_fst) continuous_snd

instance (m : ℕ) : IsProbabilityMeasure (volume : Measure (Fin m → Tor d)) := by
  rw [volume_pi]; infer_instance

instance (m : ℕ) : IsProbabilityMeasure (volume : Measure (Smp d m)) := by
  rw [Measure.volume_eq_prod]; infer_instance

lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (h : ∀ a, |f a| ≤ C) : Integrable f μ :=
  Integrable.of_bound (C := C) hf.aestronglyMeasurable (ae_of_all _ fun a => by simpa using h a)

/-! ## Truncation -/

/-- The part of the reciprocal between two levels, in the mean. -/
lemma integral_cut_sub_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {W : α → ℝ} (hW : Measurable W) {C T N q : ℝ} (hC : 0 ≤ C) (hq : 1 < q) (hT : 0 < T)
    (hTN : T ≤ N) (h : ∀ t, T ≤ t → t ≤ N → μ.real {a | W a < 1 / t} ≤ C * t ^ (-q)) :
    ∫ a, (cut N (W a) - cut T (W a)) ∂μ ≤ C / (q - 1) * T ^ (1 - q) := by
  have hN : 0 < N := hT.trans_le hTN
  have hg0 : ∀ a, 0 ≤ cut N (W a) - cut T (W a) := fun a => sub_nonneg.2 (cut_mono hT hTN _)
  have hint : Integrable (fun a => cut N (W a) - cut T (W a)) μ :=
    (integrable_of_abs_le ((continuous_cut hN).measurable.comp hW)
      fun a => abs_cut_le hN _).sub
    (integrable_of_abs_le ((continuous_cut hT).measurable.comp hW) fun a => abs_cut_le hT _)
  rw [hint.integral_eq_integral_meas_lt (ae_of_all _ hg0)]
  have hI : IntegrableOn (fun s : ℝ => C * (s + T) ^ (-q)) (Ioi 0) :=
    (integrableOn_add_rpow_Ioi_of_lt (by linarith) (by linarith)).const_mul C
  have hval : ∫ s in Ioi (0 : ℝ), C * (s + T) ^ (-q) = C / (q - 1) * T ^ (1 - q) := by
    rw [integral_const_mul]
    have h1 : ∫ s in Ioi (0 : ℝ), (s + T) ^ (-q) = ∫ s in Ioi T, s ^ (-q) := by
      have h0 : (fun s : ℝ => s + T) ⁻¹' Ioi T = Ioi 0 := by
        ext s; simp
      rw [← h0]
      exact (measurePreserving_add_right volume T).setIntegral_preimage_emb
        (measurableEmbedding_addRight T) (fun s : ℝ => s ^ (-q)) (Ioi T)
    rw [h1, integral_Ioi_rpow_of_lt (by linarith) hT]
    have h2 : -q + 1 = 1 - q := by ring
    have h3 : (1 - q) ≠ 0 := by linarith
    have h4 : (q - 1) ≠ 0 := by linarith
    rw [h2]
    have h5 : q - 1 = -(1 - q) := by ring
    rw [h5, div_neg, neg_div]; ring
  rw [← hval]
  refine integral_mono_of_nonneg (ae_of_all _ fun s => measureReal_nonneg) hI ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 : 0 < s := hs
  rcases le_or_gt (s + T) N with h1 | h1
  · refine (measureReal_mono ?_).trans (h (s + T) (by linarith) h1)
    intro a ha
    simp only [mem_setOf_eq] at ha ⊢
    by_contra hc
    push Not at hc
    have hsT : 0 < s + T := by linarith
    have h2 : W a < T⁻¹ := by
      by_contra h3
      push Not at h3
      rw [cut_eq hT h3, cut_eq hN ((inv_anti₀ hT hTN).trans h3), sub_self] at ha
      linarith
    rw [cut_eq_of_le hT h2.le] at ha
    have h4 : cut N (W a) ≤ s + T := by
      rw [one_div] at hc
      rw [cut_eq hN ((inv_anti₀ hsT h1).trans hc), inv_le_comm₀ ((inv_pos.2 hsT).trans_le hc) hsT]
      exact hc
    linarith
  · have h2 : {a | s < cut N (W a) - cut T (W a)} = ∅ := by
      ext a
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      rcases le_total T⁻¹ (W a) with h3 | h3
      · rw [cut_eq hT h3, cut_eq hN ((inv_anti₀ hT hTN).trans h3), sub_self]; exact hs0.le
      · rw [cut_eq_of_le hT h3]; linarith [cut_le hN (W a)]
    simp only [h2, measureReal_empty]
    positivity

/-! ## The local functional -/

/-- The torus point with the rescaled coordinate `v`. -/
def projR (ρ : ℝ) (v : Fin d → ℝ) : Tor d := fun a => ((v a / ρ : ℝ) : UnitAddCircle)

lemma projR_liftR {ρ : ℝ} (hρ : 0 < ρ) (t : Tor d) : projR ρ (liftR ρ t) = t := by
  funext a
  simp only [projR, liftR]
  rw [mul_div_cancel_left₀ _ hρ.ne', coe_repC]

/-- Truncated reciprocal of the residual at the centre of a configuration. -/
def locF (Q : Finset (Fin d → ℤ)) (ρ T : ℝ) (S : Set (Fin d → ℝ)) : ℝ :=
  cut T (wT Q (projR ρ '' S) 0)

lemma continuous_projR (ρ : ℝ) : Continuous (projR ρ : (Fin d → ℝ) → Tor d) := by
  have h0 : Continuous fun t : ℝ => (t : UnitAddCircle) := QuotientAddGroup.continuous_mk
  refine continuous_pi fun a => ?_
  have h1 : Continuous fun v : Fin d → ℝ => v a / ρ := by fun_prop
  exact h0.comp h1

lemma adm_wT_proj (Q : Finset (Fin d → ℤ)) (ρ : ℝ) :
    Adm (fun S => wT Q (projR ρ '' S) (0 : Tor d)) 1 := by
  refine ⟨fun S => by rw [abs_of_nonneg (wT_nonneg _ _ _)]; exact wT_le_one _ _ _, fun k => ?_⟩
  have h1 : ∀ u : Fin k → Fin d → ℝ, projR ρ '' range u = range fun i => projR ρ (u i) :=
    fun u => by rw [← range_comp]; rfl
  simp_rw [h1]
  exact measurable_wT_range (X := Fin k → Fin d → ℝ) (x := fun u i => projR ρ (u i))
    (y := fun _ => 0) (fun i => (continuous_projR ρ).comp (continuous_apply i)) continuous_const

lemma adm_locF (Q : Finset (Fin d → ℤ)) (ρ : ℝ) {T : ℝ} (hT : 0 < T) : Adm (locF Q ρ T) T :=
  ⟨fun S => abs_cut_le hT _, fun k =>
    (continuous_cut hT).measurable.comp ((adm_wT_proj Q ρ).meas k)⟩

/-- The points of `S` that are seen in the box from `y`. -/
def locS (ρ : ℝ) (L : ℕ) (S : Set (Tor d)) (y : Tor d) : Set (Tor d) :=
  {x | x ∈ S ∧ liftR ρ (x - y) ∈ boxS d L}

lemma wT_proj_cfg (Q : Finset (Fin d → ℤ)) {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ) (S : Set (Tor d))
    (y : Tor d) : wT Q (projR ρ '' cfg ρ L S y) 0 = wT Q (locS ρ L S y) y := by
  have h1 : projR ρ '' cfg ρ L S y = (fun x => x - y) '' locS ρ L S y := by
    rw [cfg_eq, image_image]
    simp_rw [projR_liftR hρ]; rfl
  have h2 := wT_sub_right Q (locS ρ L S y) y y
  rw [sub_self] at h2
  rw [h1, h2]

lemma locF_cfg (Q : Finset (Fin d → ℤ)) {ρ : ℝ} (hρ : 0 < ρ) (T : ℝ) (L : ℕ) (S : Set (Tor d))
    (y : Tor d) : locF Q ρ T (cfg ρ L S y) = cut T (wT Q (locS ρ L S y) y) := by
  rw [locF, wT_proj_cfg Q hρ]

lemma locF_ge (Q : Finset (Fin d → ℤ)) {ρ : ℝ} (hρ : 0 < ρ) {T : ℝ} (hT : 0 < T) (L : ℕ)
    (S : Set (Tor d)) (y : Tor d) : locF Q ρ T (cfg ρ L S y) ≤ cut T (wT Q S y) := by
  rw [locF_cfg Q hρ]
  exact cut_anti hT (wT_anti (fun x hx => hx.1) y)

/-- The mean of a local functional does not depend on the centre. -/
lemma integral_cfg_smp {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} (hL : 2 * (L : ℝ) ≤ ρ)
    {Φ : Set (Fin d → ℝ) → ℝ} {M : ℝ} (h : Adm Φ M) (m : ℕ) :
    ∫ z : Smp d m, Φ (cfg ρ L (range z.1) z.2) = ∫ x : Fin m → Tor d, Φ (cfg ρ L (range x) 0) := by
  have hm : Measurable fun z : Smp d m => Φ (cfg ρ L (range z.1) z.2) :=
    measurable_cfg h ρ L (fun i => (measurable_pi_apply i).comp measurable_fst) measurable_snd
  have hint : Integrable (fun z : Smp d m => Φ (cfg ρ L (range z.1) z.2))
      ((volume : Measure (Fin m → Tor d)).prod (volume : Measure (Tor d))) :=
    integrable_of_abs_le hm fun z => h.bd _
  rw [Measure.volume_eq_prod, integral_prod_symm _ hint]
  simp_rw [integral_cfg hρ hL _ h]
  simp

/-- Two nodes are rarely close. -/
lemma integral_near_le {ρ : ℝ} (hρ : 0 < ρ) {L m : ℕ} (hL : 2 * ((2 * L + 1 : ℕ) : ℝ) ≤ ρ)
    (j j' : Fin (m + 2)) (hj : j ≠ j') :
    ∫ x : Fin (m + 2) → Tor d, (if 2 * L / ρ < ‖x j - x j'‖ then (0 : ℝ) else 1) ≤
      (2 * ((2 * L + 1 : ℕ) : ℝ) / ρ) ^ d := by
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj.symm
  have e1 : Measurable fun x : Fin (m + 2) → Tor d => x j := measurable_pi_apply _
  have e2 : Measurable fun x : Fin (m + 2) → Tor d => x (j.succAbove i) := measurable_pi_apply _
  have e3 : Measurable fun x : Fin (m + 2) → Tor d => ‖x j - x (j.succAbove i)‖ := (e1.sub e2).norm
  refine integral_insertNth_le (H := fun x : Fin (m + 2) → Tor d =>
    if 2 * L / ρ < ‖x j - x (j.succAbove i)‖ then (0 : ℝ) else 1) j
    (Measurable.ite (measurableSet_lt measurable_const e3) measurable_const measurable_const)
    (C := 1) (fun x => by split_ifs <;> simp) fun y => ?_
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have h1 := measurePreserving_eval (fun _ : Fin (m + 1) => (volume : Measure (Tor d))) i
  have e4 : Measurable fun v : Tor d => ‖y - v‖ := (measurable_const.sub measurable_id).norm
  have e5 : Measurable fun v : Tor d => if 2 * L / ρ < ‖y - v‖ then (0 : ℝ) else 1 :=
    Measurable.ite (measurableSet_lt measurable_const e4) measurable_const measurable_const
  have h2 : ∫ z : Fin (m + 1) → Tor d, (if 2 * L / ρ < ‖y - z i‖ then (0 : ℝ) else 1) =
      ∫ v : Tor d, if 2 * L / ρ < ‖y - v‖ then (0 : ℝ) else 1 := by
    rw [← h1.map_eq, integral_map h1.measurable.aemeasurable e5.aestronglyMeasurable]
    rfl
  rw [h2, ← measureReal_seen hρ hL y, ← integral_indicator_one (measurableSet_seen ρ _ y)]
  refine integral_mono (integrable_of_abs_le (C := 1) e5 fun v => by split_ifs <;> simp)
    ((integrable_const (1 : ℝ)).indicator (measurableSet_seen ρ _ y)) fun v => ?_
  simp only
  split_ifs with h3
  · exact indicator_nonneg (fun _ _ => zero_le_one) _
  · have h4 : v ∈ seen ρ (2 * L + 1) y := by
      intro a
      have h5 : ‖(v - y) a‖ ≤ 2 * L / ρ := by
        refine (norm_le_pi_norm (v - y) a).trans ?_
        rw [norm_sub_rev]; exact not_lt.1 h3
      have h6 : |repC ((v - y) a)| = ‖(v - y) a‖ := by
        conv_rhs => rw [← coe_repC ((v - y) a)]
        have h7 := repC_mem ((v - y) a)
        refine ((AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2 ?_).symm
        rw [abs_one, abs_le]
        exact ⟨by linarith [h7.1], by linarith [h7.2]⟩
      rw [← h6, le_div_iff₀ hρ] at h5
      have h8 : |ρ * repC ((v - y) a)| ≤ 2 * L := by
        rwa [abs_mul, abs_of_pos hρ, mul_comm]
      have h9 := abs_le.1 h8
      simp only [liftR]
      push_cast
      exact ⟨by linarith [h9.1], by linarith [h9.2]⟩
    rw [indicator_of_mem h4]; rfl

/-! ## The second moment of the average -/

/-- Second moment of the average of the local functionals. -/
lemma second_moment_local {ρ T B : ℝ} {L m : ℕ} (hρ : 0 < ρ) (hL : 2 * ((2 * L + 1 : ℕ) : ℝ) ≤ ρ)
    (hB : 0 ≤ B) (hT : 0 < T) {F : Set (Fin d → ℝ) → ℝ} (hF : Adm F T) (hF0 : ∀ S, 0 ≤ F S)
    (hfar : ∀ j j' : Fin (m + 2), j ≠ j' → ∫ x : Fin (m + 2) → Tor d,
      (if 2 * L / ρ < ‖x j - x j'‖ then
        F (cfg ρ L (x '' {j}ᶜ) (x j)) * F (cfg ρ L (x '' {j'}ᶜ) (x j')) else 0) ≤ B) :
    ∫ x : Fin (m + 2) → Tor d,
      (((m + 2 : ℕ) : ℝ)⁻¹ * ∑ i, F (cfg ρ L (x '' {i}ᶜ) (x i))) ^ 2 ≤
      T ^ 2 / ((m + 2 : ℕ) : ℝ) + (B + T ^ 2 * (2 * ((2 * L + 1 : ℕ) : ℝ) / ρ) ^ d) := by
  set n : ℕ := m + 2 with hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by rw [hn]; positivity
  set f : Fin n → (Fin n → Tor d) → ℝ := fun i x => F (cfg ρ L (x '' {i}ᶜ) (x i)) with hf
  set P : ℝ := (2 * ((2 * L + 1 : ℕ) : ℝ) / ρ) ^ d with hP
  have hP0 : 0 ≤ P := by positivity
  have hmF : ∀ l, Measurable (f l) := fun l => by
    have h1 : ∀ x : Fin (m + 2) → Tor d, x '' {l}ᶜ = range fun i => x (l.succAbove i) :=
      fun x => by rw [← Fin.range_succAbove, ← range_comp]; rfl
    simp only [hf, h1]
    exact measurable_cfg hF ρ L (fun i => measurable_pi_apply _) (measurable_pi_apply l)
  have hfT : ∀ l x, f l x ≤ T := fun l x => (le_abs_self _).trans (hF.bd _)
  have hf0 : ∀ l x, 0 ≤ f l x := fun l x => hF0 _
  have hprod : ∀ i i' x, f i x * f i' x ≤ T ^ 2 := fun i i' x => by
    rw [sq]; exact mul_le_mul (hfT _ _) (hfT _ _) (hf0 _ _) hT.le
  have hint : ∀ i i', Integrable (fun x => f i x * f i' x) := fun i i' =>
    integrable_of_abs_le (C := T ^ 2) ((hmF i).mul (hmF i')) fun x => by
      rw [abs_of_nonneg (mul_nonneg (hf0 _ _) (hf0 _ _))]; exact hprod _ _ _
  have hpair : ∀ i i', ∫ x, f i x * f i' x ≤ (if i = i' then T ^ 2 else 0) + (B + T ^ 2 * P) := by
    intro i i'
    split_ifs with hii
    · have : ∫ x, f i x * f i' x ≤ ∫ _ : Fin n → Tor d, T ^ 2 :=
        integral_mono (hint i i') (integrable_const _) fun x => hprod i i' x
      simp only [integral_const, probReal_univ, one_smul] at this
      have h2 : 0 ≤ T ^ 2 * P := by positivity
      linarith
    · have e3 : Measurable fun x : Fin n → Tor d => ‖x i - x i'‖ :=
        ((measurable_pi_apply i).sub (measurable_pi_apply i')).norm
      have e4 := measurableSet_lt (measurable_const (a := 2 * (L : ℝ) / ρ)) e3
      have i1 : Integrable fun x : Fin n → Tor d =>
          if 2 * L / ρ < ‖x i - x i'‖ then f i x * f i' x else 0 :=
        integrable_of_abs_le (C := T ^ 2)
          (Measurable.ite e4 ((hmF i).mul (hmF i')) measurable_const) fun x => by
            split_ifs
            · rw [abs_of_nonneg (mul_nonneg (hf0 _ _) (hf0 _ _))]; exact hprod _ _ _
            · rw [abs_zero]; positivity
      have i2 : Integrable fun x : Fin n → Tor d =>
          if 2 * L / ρ < ‖x i - x i'‖ then (0 : ℝ) else 1 :=
        integrable_of_abs_le (C := 1) (Measurable.ite e4 measurable_const measurable_const)
          fun x => by split_ifs <;> simp
      have h1 : ∫ x, f i x * f i' x ≤ ∫ x : Fin n → Tor d,
          ((if 2 * L / ρ < ‖x i - x i'‖ then f i x * f i' x else 0) +
            T ^ 2 * if 2 * L / ρ < ‖x i - x i'‖ then (0 : ℝ) else 1) := by
        refine integral_mono (hint i i') (i1.add (i2.const_mul _)) fun x => ?_
        simp only
        split_ifs
        · simp
        · simpa using hprod i i' x
      rw [integral_add i1 (i2.const_mul _), integral_const_mul] at h1
      have h2 := hfar i i' hii
      have h3 := mul_le_mul_of_nonneg_left (integral_near_le (d := d) hρ hL i i' hii)
        (sq_nonneg T)
      rw [zero_add]
      exact h1.trans (add_le_add h2 h3)
  have hexp : ∀ x, (((n : ℕ) : ℝ)⁻¹ * ∑ i, f i x) ^ 2 =
      ((n : ℝ)⁻¹) ^ 2 * ∑ i, ∑ i', f i x * f i' x := fun x => by
    rw [mul_pow, sq (∑ i, f i x), Finset.sum_mul_sum]
  change ∫ x, (((n : ℕ) : ℝ)⁻¹ * ∑ i, f i x) ^ 2 ≤ _
  simp_rw [hexp]
  rw [integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hint i i']
  simp_rw [integral_finsetSum Finset.univ fun i' _ => hint _ i']
  calc _ ≤ ((n : ℝ)⁻¹) ^ 2 * ∑ i : Fin n, ∑ i' : Fin n,
        ((if i = i' then T ^ 2 else 0) + (B + T ^ 2 * P)) := by
        gcongr with i _ i' _
        exact hpair i i'
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim3
