/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Limit

/-!
# The gradient form of the Poisson process as a limit in law (Lemma 22, local part)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

instance prob_ppp (d : ℕ) (lam : ℝ≥0) : IsProbabilityMeasure (pppMeasure d lam) := by
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)) := ⟨by simp⟩
  haveI : IsProbabilityMeasure (unitCubeMeasure d) := by unfold unitCubeMeasure; infer_instance
  unfold pppMeasure; infer_instance

/-! ## Measurability of functionals of the Poisson process -/

/-- The unit cells that make up the box `[-L, L)^d`. -/
def cellsL (d L : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ico (-(L : ℤ)) L

/-- The points of the process in the cells of the box. -/
def boxPts (L : ℕ) (ω : PPPSpace d) : Set (Fin d → ℝ) :=
  {x | ∃ z : cellsL d L, ∃ i < (ω z).1, x = cellShift z.1 ((ω z).2 i)}

lemma boxPts_eq {ω : PPPSpace d} (hω : ω ∈ pppGoodEvent d) (L : ℕ) :
    pppPoints ω ∩ boxS d L = boxPts L ω := by
  have h01 : ∀ z i a, 0 ≤ (ω z).2 i a ∧ (ω z).2 i a < 1 := fun z i a => by
    have := (hω z).1 i a (mem_univ a)
    simpa using this
  ext x
  constructor
  · rintro ⟨⟨z, i, hi, hx⟩, hb⟩
    refine ⟨⟨z, ?_⟩, i, hi, funext hx⟩
    refine Fintype.mem_piFinset.2 fun a => Finset.mem_Ico.2 ?_
    have h1 := h01 z i a
    have h2 := hb a
    rw [hx a] at h2
    constructor
    · have : (-(L : ℤ) : ℝ) < (z a : ℝ) + 1 := by push_cast; linarith
      exact_mod_cast Int.lt_add_one_iff.1 (by exact_mod_cast this)
    · have : (z a : ℝ) < (L : ℤ) := by push_cast; linarith
      exact_mod_cast this
  · rintro ⟨⟨z, hz⟩, i, hi, rfl⟩
    refine ⟨⟨z, i, hi, fun a => rfl⟩, fun a => ?_⟩
    have h1 := h01 z i a
    have h2 := Finset.mem_Ico.1 (Fintype.mem_piFinset.1 hz a)
    have h3 : (-(L : ℤ) : ℝ) ≤ z a := by exact_mod_cast h2.1
    have h4 : (z a : ℝ) + 1 ≤ (L : ℤ) := by exact_mod_cast h2.2
    push_cast at h3 h4
    simp only [cellShift]
    constructor <;> linarith

lemma measurable_boxPts {F : Set (Fin d → ℝ) → ℝ}
    (hF : ∀ k, Measurable fun u : Fin k → Fin d → ℝ => F (range u)) (L : ℕ) :
    Measurable fun ω : PPPSpace d => F (boxPts L ω) := by
  intro B hB
  let e : ∀ n : cellsL d L → ℕ, Fin (Fintype.card (Σ z, Fin (n z))) ≃ Σ z, Fin (n z) :=
    fun n => (Fintype.equivFin _).symm
  let g : (cellsL d L → ℕ) → PPPSpace d → ℝ := fun n ω =>
    F (range fun k => cellShift (e n k).1.1 ((ω (e n k).1).2 (e n k).2))
  have hg : ∀ n, Measurable (g n) := fun n => by
    refine (hF _).comp (measurable_pi_iff.2 fun k => ?_)
    refine measurable_pi_iff.2 fun a => ?_
    have h1 : Measurable fun ω : PPPSpace d => (ω (e n k).1.1).2 (e n k).2 a :=
      (measurable_pi_apply a).comp ((measurable_pi_apply ((e n k).2 : ℕ)).comp
        (measurable_snd.comp (measurable_pi_apply (e n k).1.1)))
    exact measurable_const.add h1
  have hN : ∀ n : cellsL d L → ℕ, MeasurableSet {ω : PPPSpace d | ∀ z : cellsL d L, (ω z.1).1 = n z} := fun n => by
    rw [setOf_forall]
    refine MeasurableSet.iInter fun z => ?_
    exact (measurable_fst.comp (measurable_pi_apply z.1)) (measurableSet_singleton (n z))
  have hset : (fun ω : PPPSpace d => F (boxPts L ω)) ⁻¹' B =
      ⋃ n, {ω : PPPSpace d | ∀ z : cellsL d L, (ω z.1).1 = n z} ∩ g n ⁻¹' B := by
    have key : ∀ (n : cellsL d L → ℕ) (ω : PPPSpace d), (∀ z : cellsL d L, (ω z.1).1 = n z) →
        g n ω = F (boxPts L ω) := fun n ω h => by
      simp only [g]
      congr 1
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨(e n k).1, (e n k).2, by rw [h]; exact (e n k).2.2, rfl⟩
      · rintro ⟨z, i, hi, rfl⟩
        have hi' : i < n z := by rwa [h] at hi
        exact ⟨(e n).symm ⟨z, ⟨i, hi'⟩⟩, congrArg
          (fun s : Σ z, Fin (n z) => cellShift s.1.1 ((ω s.1.1).2 s.2))
          ((e n).apply_symm_apply ⟨z, ⟨i, hi'⟩⟩)⟩
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨fun z => (ω z.1).1, fun z => rfl, by rw [key _ _ fun z => rfl]; exact h⟩
    · rintro ⟨n, hn, h⟩
      rwa [key _ _ hn] at h
  rw [hset]
  exact MeasurableSet.iUnion fun n => (hN n).inter (hg n hB)

lemma aemeasurable_box (hd : 1 ≤ d) (lam : ℝ≥0) {F : Set (Fin d → ℝ) → ℝ}
    (hF : ∀ k, Measurable fun u : Fin k → Fin d → ℝ => F (range u)) (L : ℕ) :
    AEMeasurable (fun ω => F (pppPoints ω ∩ boxS d L)) (pppMeasure d lam) :=
  ⟨_, measurable_boxPts hF L, by
    filter_upwards [pppGoodEvent_ae hd lam] with ω hω
    rw [boxPts_eq hω]⟩

lemma aemeasurable_full (hd : 1 ≤ d) (lam : ℝ≥0) {F : Set (Fin d → ℝ) → ℝ}
    (hF : ∀ k, Measurable fun u : Fin k → Fin d → ℝ => F (range u))
    (hlim : ∀ Λ, Tendsto (fun L => F (Λ ∩ boxS d L)) atTop (𝓝 (F Λ))) :
    AEMeasurable (fun ω => F (pppPoints ω)) (pppMeasure d lam) :=
  aemeasurable_of_tendsto_metrizable_ae atTop (fun L => aemeasurable_box hd lam hF L)
    (ae_of_all _ fun ω => hlim (pppPoints ω))

lemma boxS_mono (d : ℕ) : Monotone (boxS d) := fun L L' h x hx a => by
  have h1 : (L : ℝ) ≤ L' := by exact_mod_cast h
  have := hx a
  constructor <;> linarith

lemma iUnion_inter_boxS (Λ : Set (Fin d → ℝ)) : ⋃ L, Λ ∩ boxS d L = Λ := by
  rw [← inter_iUnion, inter_eq_left]
  intro x _
  obtain ⟨L, hL⟩ := exists_nat_gt ‖x‖
  refine mem_iUnion.2 ⟨L, fun a => ?_⟩
  have := abs_lt.1 (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm x a)).trans_lt hL)
  exact ⟨this.1.le, this.2⟩

lemma tendsto_resid_box (Λ : Set (Fin d → ℝ)) (B : Set (Fin d → ℝ)) (w : HP Ω) :
    Tendsto (fun L => resid (kP Ω '' (B ∪ Λ ∩ boxS d L)) w) atTop
      (𝓝 (resid (kP Ω '' (B ∪ Λ)) w)) := by
  have h := tendsto_resid_iUnion (A := fun L => kP Ω '' (B ∪ Λ ∩ boxS d L)) (fun L L' h => by
    exact image_mono (union_subset_union_right _ (inter_subset_inter_right _ (boxS_mono d h)))) w
  rwa [← image_iUnion, ← union_iUnion, iUnion_inter_boxS] at h

lemma measurable_residP (hΩ : IsBody Ω) (w : HP Ω) (k : ℕ) :
    Measurable fun u : Fin k → Fin d → ℝ => resid (kP Ω '' range u) w := by
  simp_rw [← image_univ]
  exact measurable_resid_image (continuous_kP hΩ) (fun i => continuous_apply i) continuous_const _

lemma measurable_residP_insert (hΩ : IsBody Ω) (w : HP Ω) (k : ℕ) :
    Measurable fun u : Fin k → Fin d → ℝ => resid (kP Ω '' insert 0 (range u)) w := by
  simp_rw [← image_univ]
  exact measurable_resid_insert (continuous_kP hΩ) (fun i => continuous_apply i) continuous_const
    continuous_const _

/-- Residuals of fixed vectors are measurable in the process. -/
lemma aemeasurable_residP (hd : 1 ≤ d) (hΩ : IsBody Ω) (lam : ℝ≥0) (w : HP Ω) :
    AEMeasurable (fun ω => resid (kP Ω '' pppPoints ω) w) (pppMeasure d lam) :=
  aemeasurable_full hd lam (F := fun T => resid (kP Ω '' T) w) (measurable_residP hΩ w) fun Λ => by
    simpa using tendsto_resid_box Λ ∅ w

lemma aemeasurable_wP (hd : 1 ≤ d) (hΩ : IsBody Ω) (lam : ℝ≥0) (x : Fin d → ℝ) :
    AEMeasurable (fun ω => wP Ω (pppPoints ω) x) (pppMeasure d lam) :=
  aemeasurable_residP hd hΩ lam _

section plane

variable {Ω : Set (Fin 2 → ℝ)}

lemma measurable_det_gP (hΩ : IsBody Ω) (k : ℕ) :
    Measurable fun u : Fin k → Fin 2 → ℝ => (gP Ω (range u)).det := by
  simp only [gP, gradForm_det_eq]
  have h := fun w => measurable_residP_insert hΩ w k
  exact ((h _).mul (h _)).sub (((((h _).sub (h _)).sub (h _)).div_const 2).pow_const 2)

lemma tendsto_det_gP (Λ : Set (Fin 2 → ℝ)) :
    Tendsto (fun L => (gP Ω (Λ ∩ boxS 2 L)).det) atTop (𝓝 (gP Ω Λ).det) := by
  simp only [gP, gradForm_det_eq]
  have h : ∀ w, Tendsto (fun L => resid (kP Ω '' insert 0 (Λ ∩ boxS 2 L)) w) atTop
      (𝓝 (resid (kP Ω '' insert 0 Λ) w)) := fun w => tendsto_resid_box Λ {0} w
  exact ((h _).mul (h _)).sub (((((h _).sub (h _)).sub (h _)).div_const 2).pow 2)

lemma det_gP_anti {Λ Λ' : Set (Fin 2 → ℝ)} (h : Λ ⊆ Λ') : (gP Ω Λ').det ≤ (gP Ω Λ).det :=
  det_anti (image_mono (insert_subset_insert h)) _

lemma det_gP_nonneg (Λ : Set (Fin 2 → ℝ)) : 0 ≤ (gP Ω Λ).det := det_nonneg _ _

lemma aemeasurable_det_gP (hΩ : IsBody Ω) (lam : ℝ≥0) :
    AEMeasurable (fun ω => (gP Ω (pppPoints ω)).det) (pppMeasure 2 lam) :=
  aemeasurable_full one_le_two lam (F := fun T => (gP Ω T).det) (measurable_det_gP hΩ)
    tendsto_det_gP

lemma aemeasurable_det_box (hΩ : IsBody Ω) (lam : ℝ≥0) (L : ℕ) :
    AEMeasurable (fun ω => (gP Ω (pppPoints ω ∩ boxS 2 L)).det) (pppMeasure 2 lam) :=
  aemeasurable_box one_le_two lam (F := fun T => (gP Ω T).det) (measurable_det_gP hΩ) L

lemma ae_distinct (k : ℕ) :
    ∀ᵐ u : Fin k → Fin 2 → ℝ, Function.Injective u ∧ ∀ i, u i ≠ 0 := by
  have key : ∀ f : (Fin k → Fin 2 → ℝ) →ₗ[ℝ] ℝ, f ≠ 0 →
      ∀ᵐ u : Fin k → Fin 2 → ℝ, f u ≠ 0 := fun f hf => by
    have := Measure.addHaar_submodule (volume : Measure (Fin k → Fin 2 → ℝ)) (LinearMap.ker f)
      (fun h => hf (LinearMap.ker_eq_top.1 h))
    rw [ae_iff]
    convert this using 2
    ext u; simp
  let c : Fin k → (Fin k → Fin 2 → ℝ) →ₗ[ℝ] ℝ := fun i =>
    { toFun := fun u => u i 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : ∀ i, ∀ᵐ u : Fin k → Fin 2 → ℝ, c i u ≠ 0 := fun i => key _ fun h => by
    have := LinearMap.congr_fun h fun _ _ => 1
    simp [c] at this
  have h2 : ∀ i i', i ≠ i' → ∀ᵐ u : Fin k → Fin 2 → ℝ, (c i - c i') u ≠ 0 := fun i i' hii =>
    key _ fun h => by
      have := LinearMap.congr_fun h fun l _ => if l = i then 1 else 0
      simp [c, hii.symm] at this
  have h2' : ∀ᵐ u : Fin k → Fin 2 → ℝ, ∀ i i', i ≠ i' → (c i - c i') u ≠ 0 := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro i'
    by_cases h : i = i'
    · exact ae_of_all _ fun _ h' => absurd h h'
    · filter_upwards [h2 i i' h] with u hu _ using hu
  filter_upwards [ae_all_iff.2 h1, h2'] with u hu1 hu2
  refine ⟨fun i i' h => ?_, fun i h => hu1 i (by simp [c, h])⟩
  by_contra hne
  exact hu2 i i' hne (by simp [c, h])

/-- Lemma 22 for the points of a fixed box: convergence in law of the determinant. -/
lemma law_box (hΩ : IsBody Ω) {lam : ℝ≥0} {ρ : ℕ → ℝ} {m : ℕ → ℕ} (hρ : Tendsto ρ atTop atTop)
    (hm : Tendsto (fun j => (m j : ℝ) / ρ j ^ 2) atTop (𝓝 (lam : ℝ))) (L : ℕ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {M : ℝ} (hM : ∀ x, |φ x| ≤ M) :
    Tendsto (fun j => ∫ z : Smp 2 (m j),
        φ (gT stdE (Qf Ω (ρ j)) (ρ j) (locS (ρ j) L (range z.1) z.2) z.2).det) atTop
      (𝓝 (∫ ω, φ (gP Ω (pppPoints ω ∩ boxS 2 L)).det ∂(pppMeasure 2 lam))) := by
  have key := poisson_limit one_le_two L hρ hm (M := M)
    (Ψ := fun j T => φ (gT stdE (Qf Ω (ρ j)) (ρ j) (toT (ρ j) '' T) 0).det)
    (Ψ' := fun T => φ (gP Ω T).det) (fun j T => hM _) (fun j k => ?_)
    (fun k => hφ.measurable.comp (measurable_det_gP hΩ k)) (fun k => ?_) 0
  · refine key.congr' ?_
    filter_upwards [hρ.eventually_gt_atTop 0] with j hj
    let f : (Fin (m j) → Tor 2) → ℝ := fun x =>
      φ (gT stdE (Qf Ω (ρ j)) (ρ j) (toT (ρ j) '' cfg (ρ j) L (range x) 0) 0).det
    have hf : Measurable f := by
      have : f = (fun z : Smp 2 (m j) =>
          φ (gT stdE (Qf Ω (ρ j)) (ρ j) (locS (ρ j) L (range z.1) z.2) z.2).det) ∘
          fun x => (x, 0) := by
        ext x; simp only [f, gT_cfg hj.ne', Function.comp]
      rw [this]
      exact (hφ.measurable.comp (measurable_det_loc _ _ _ _)).comp
        (measurable_id.prodMk measurable_const)
    have hp := mp_center 2 (m j)
    change ∫ x, f x = _
    rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [f]
    rw [← cfg_center, gT_cfg hj.ne']
  · refine hφ.measurable.comp ?_
    have h : ∀ u : Fin k → Fin 2 → ℝ, toT (ρ j) '' range u = (fun i => toT (ρ j) (u i)) '' univ :=
      fun u => by rw [image_univ, ← range_comp]; rfl
    simp_rw [h]
    exact measurable_det_gT _ _ (fun i => (continuous_toT _).comp (continuous_apply i))
      continuous_const _
  · filter_upwards [ae_distinct k] with u hu
    have h := tendsto_gT hΩ hu.1 hu.2 hρ
    have h2 := (hφ.comp (Continuous.matrix_det continuous_id)).tendsto (gP Ω (range u))
    refine (h2.comp h).congr fun j => ?_
    simp only [Function.comp, id]
    rw [← range_comp]
    rfl

end plane

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
