/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarMoments
public import RandomNodeTrigonometricInterpolationHasSecond.DeadRare

/-!
# Passing from the nodes to a local configuration of independent points
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

/-! ## Selection of coordinates and translation -/

lemma measurePreserving_comp_inj {n m : ℕ} {E : Type*} [MeasureSpace E]
    [IsProbabilityMeasure (volume : Measure E)] {e : Fin n → Fin m} (he : Function.Injective e) :
    MeasurePreserving (fun v : Fin m → E => fun j => v (e j)) volume volume := by
  have hm : Measurable fun v : Fin m → E => fun j => v (e j) :=
    measurable_pi_iff.2 fun j => measurable_pi_apply (e j)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let s' : Fin m → Set E := Function.extend e s fun _ => univ
  have h1 : ∀ j, s' (e j) = s j := fun j => he.extend_apply _ _ j
  have h2 : ∀ i, i ∉ range e → s' i = univ := fun i hi =>
    Function.extend_apply' _ _ _ (by simpa using hi)
  have h3 : (fun v : Fin m → E => fun j => v (e j)) ⁻¹' (univ.pi s) = univ.pi s' := by
    ext v
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i ∈ range e
      · obtain ⟨j, rfl⟩ := hi; rw [h1]; exact h j
      · rw [h2 i hi]; trivial
    · intro h j; rw [← h1]; exact h _
  rw [h3, volume_pi_pi, ← Finset.prod_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.prod_image fun a _ b _ h => he h]
  · exact Finset.prod_congr rfl fun j _ => by rw [h1]
  · intro i _ hi
    rw [h2 i (by simpa using hi), measure_univ]

instance leftInv_circle : (volume : Measure UnitAddCircle).IsAddLeftInvariant := inferInstance

instance leftInv_tor (d : ℕ) : (volume : Measure (Tor d)).IsAddLeftInvariant :=
  Measure.pi.isAddLeftInvariant _

instance leftInv_nodes (m d : ℕ) : (volume : Measure (Fin m → Tor d)).IsAddLeftInvariant :=
  Measure.pi.isAddLeftInvariant _

lemma volume_sub_mem {n : ℕ} {E : Set (Fin n → Tor 2)} (hE : MeasurableSet E) :
    volume {z : Smp 2 n | (fun i => z.1 i - z.2) ∈ E} = volume E := by
  have hc : Measurable fun z : Smp 2 n => fun i => z.1 i - z.2 := by
    refine measurable_pi_iff.2 fun i => ?_
    have : Continuous fun z : Smp 2 n => z.1 i - z.2 := by fun_prop
    exact this.measurable
  have hm : MeasurableSet {z : Smp 2 n | (fun i => z.1 i - z.2) ∈ E} := hc hE
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  have h1 : ∀ y : Tor 2, volume ((fun x : Fin n → Tor 2 => (x, y)) ⁻¹'
      {z : Smp 2 n | (fun i => z.1 i - z.2) ∈ E}) = volume E := fun y => by
    have h2 : ((fun x : Fin n → Tor 2 => (x, y)) ⁻¹'
        {z : Smp 2 n | (fun i => z.1 i - z.2) ∈ E}) =
        (fun x : Fin n → Tor 2 => (fun _ => -y) + x) ⁻¹' E := by
      ext x
      have : (fun i => x i - y) = (fun _ => -y) + x := by
        funext i; rw [Pi.add_apply]; abel
      simp only [mem_preimage, ← this]; rfl
    rw [h2, measure_preimage_add]
  simp_rw [h1]
  simp

/-! ## Configurations for which deleting few points does not help -/

/-- No deletion of at most `k` points of `I` raises the value at `0` above `e`. -/
def TailJ (Q : Finset (Fin 2 → ℤ)) (k e : ℝ) {m : ℕ} (I : Finset (Fin m)) :
    Set (Fin m → Tor 2) :=
  {v | ∀ J : Finset (Fin m), J ⊆ I → (J.card : ℝ) ≤ k →
    wT Q (v '' ((I \ J : Finset _) : Set (Fin m))) 0 ≤ e}

lemma measurableSet_TailJ (Q : Finset (Fin 2 → ℤ)) (k e : ℝ) {m : ℕ} (I : Finset (Fin m)) :
    MeasurableSet (TailJ Q k e I) := by
  simp only [TailJ, setOf_forall]
  refine MeasurableSet.iInter fun J => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (measurable_wT_image (x := fun v : Fin m → Tor 2 => v)
    (fun i => continuous_apply i) continuous_const _) measurable_const

lemma volume_TailJ_le {Q : Finset (Fin 2 → ℤ)} {k e b : ℝ} {m : ℕ} (I : Finset (Fin m))
    (h : volume.real {z : Smp 2 I.card | ∀ J : Finset (Fin I.card), (J.card : ℝ) ≤ k →
      wT Q (z.1 '' (J : Set (Fin I.card))ᶜ) z.2 ≤ e} ≤ b) :
    volume (TailJ Q k e I) ≤ ENNReal.ofReal b := by
  let ι : Fin I.card → Fin m := fun j => (I.equivFin.symm j : Fin m)
  have hι : Function.Injective ι := Subtype.val_injective.comp I.equivFin.symm.injective
  have hιI : ∀ j, ι j ∈ I := fun j => (I.equivFin.symm j).2
  have hιs : ∀ i ∈ I, ∃ j, ι j = i := fun i hi => ⟨I.equivFin ⟨i, hi⟩, by simp [ι]⟩
  let E₀ : Set (Fin I.card → Tor 2) := {x | ∀ J : Finset (Fin I.card), (J.card : ℝ) ≤ k →
    wT Q (x '' (J : Set (Fin I.card))ᶜ) 0 ≤ e}
  have hE₀ : MeasurableSet E₀ := by
    simp only [E₀, setOf_forall]
    refine MeasurableSet.iInter fun J => MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (measurable_wT_image (x := fun v : Fin I.card → Tor 2 => v)
      (fun i => continuous_apply i) continuous_const _) measurable_const
  have h1 : TailJ Q k e I ⊆ (fun v : Fin m → Tor 2 => fun j => v (ι j)) ⁻¹' E₀ := by
    intro v hv J hJ
    have h2 := hv (J.image ι) (fun i hi => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hi; exact hιI j)
      (by rwa [Finset.card_image_of_injective _ hι])
    convert h2 using 2
    ext c
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨ι j, ?_, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sdiff]
      refine ⟨hιI j, fun h3 => hj ?_⟩
      obtain ⟨j', hj', h4⟩ := Finset.mem_image.1 h3
      rwa [← hι h4]
    · rintro ⟨i, hi, rfl⟩
      rw [Finset.mem_coe, Finset.mem_sdiff] at hi
      obtain ⟨j, rfl⟩ := hιs i hi.1
      exact ⟨j, fun hj => hi.2 (Finset.mem_image_of_mem _ hj), rfl⟩
  have h2 : {z : Smp 2 I.card | ∀ J : Finset (Fin I.card), (J.card : ℝ) ≤ k →
      wT Q (z.1 '' (J : Set (Fin I.card))ᶜ) z.2 ≤ e} =
      {z : Smp 2 I.card | (fun i => z.1 i - z.2) ∈ E₀} := by
    ext z
    refine forall_congr' fun J => imp_congr_right fun _ => ?_
    have := wT_sub_right Q (z.1 '' (J : Set (Fin I.card))ᶜ) z.2 z.2
    rw [image_image, sub_self] at this
    rw [← this]
  rw [h2] at h
  calc _ ≤ volume ((fun v : Fin m → Tor 2 => fun j => v (ι j)) ⁻¹' E₀) := measure_mono h1
    _ = volume E₀ := (measurePreserving_comp_inj hι).measure_preimage hE₀.nullMeasurableSet
    _ = volume {z : Smp 2 I.card | (fun i => z.1 i - z.2) ∈ E₀} := (volume_sub_mem hE₀).symm
    _ ≤ _ := by
      rw [← ofReal_measureReal (measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal h

/-! ## The near nodes -/

lemma measurableSet_nearI {m : ℕ} (K : ℕ) (I : Finset (Fin m)) :
    MeasurableSet {z : Smp 2 m | nearI K z.1 z.2 = I} := by
  have : {z : Smp 2 m | nearI K z.1 z.2 = I} =
      ⋂ i, {z : Smp 2 m | ‖z.1 i - z.2‖ < 1 / 2 / K ↔ i ∈ I} := by
    ext z; simp [nearI, Finset.ext_iff]
  rw [this]
  refine MeasurableSet.iInter fun i => ?_
  have h1 : MeasurableSet {z : Smp 2 m | ‖z.1 i - z.2‖ < 1 / 2 / K} := by
    have : Continuous fun z : Smp 2 m => ‖z.1 i - z.2‖ := by fun_prop
    exact measurableSet_lt this.measurable measurable_const
  by_cases hi : i ∈ I
  · simpa [hi] using h1
  · have : {z : Smp 2 m | ‖z.1 i - z.2‖ < 1 / 2 / K ↔ i ∈ I} =
        {z : Smp 2 m | ‖z.1 i - z.2‖ < 1 / 2 / K}ᶜ := by ext z; simp only [hi, iff_false]; rfl
    rw [this]; exact h1.compl

lemma sum_near_weights {m K : ℕ} (hK : 1 ≤ K) :
    ∑ I : Finset (Fin m), ENNReal.ofReal (((K : ℝ) ^ 2)⁻¹ ^ I.card *
      (1 - ((K : ℝ) ^ 2)⁻¹) ^ (m - I.card)) = 1 := by
  have h := near_law (d := 2) (m := m) hK 0 (fun _ _ => 1) (fun _ => measurable_const)
  simp only [lintegral_const, measure_univ, mul_one] at h
  exact h.symm

/-- An event of the magnified near nodes has at most the largest conditional probability, up to the
probability of too many near nodes. -/
lemma near_transfer {m K : ℕ} (hK : 1 ≤ K) {NN β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ)
    (E : Finset (Fin m) → Set (Fin m → Tor 2)) (hE : ∀ I, MeasurableSet (E I))
    (hb : ∀ I : Finset (Fin m), (I.card : ℝ) + 1 ≤ NN → volume (E I) ≤ ENNReal.ofReal β)
    (hc : ∀ y : Tor 2, volume.real {x : Fin m → Tor 2 | NN < (nearI K x y).card + 1} ≤ δ) :
    volume.real {z : Smp 2 m | (fun i => K • (z.1 i - z.2)) ∈ E (nearI K z.1 z.2)} ≤ β + δ := by
  have hcont : Measurable fun z : Smp 2 m => fun i => K • (z.1 i - z.2) := by
    refine measurable_pi_iff.2 fun i => ?_
    have : Continuous fun z : Smp 2 m => K • (z.1 i - z.2) := by fun_prop
    exact this.measurable
  have hmeas : ∀ P : Finset (Fin m) → Prop, MeasurableSet {z : Smp 2 m | P (nearI K z.1 z.2) ∧
      (fun i => K • (z.1 i - z.2)) ∈ E (nearI K z.1 z.2)} := by
    intro P
    have : {z : Smp 2 m | P (nearI K z.1 z.2) ∧
        (fun i => K • (z.1 i - z.2)) ∈ E (nearI K z.1 z.2)} =
        ⋃ I : Finset (Fin m), ⋃ (_ : P I), ({z : Smp 2 m | nearI K z.1 z.2 = I} ∩
          (fun z : Smp 2 m => fun i => K • (z.1 i - z.2)) ⁻¹' E I) := by
      ext z; simp
    rw [this]
    exact MeasurableSet.iUnion fun I => MeasurableSet.iUnion fun _ =>
      (measurableSet_nearI K I).inter (hcont (hE I))
  have hA : MeasurableSet {z : Smp 2 m |
      (fun i => K • (z.1 i - z.2)) ∈ E (nearI K z.1 z.2)} := by
    simpa using hmeas fun _ => True
  have hsec : ∀ y : Tor 2, volume ((fun x : Fin m → Tor 2 => (x, y)) ⁻¹'
      {z : Smp 2 m | (fun i => K • (z.1 i - z.2)) ∈ E (nearI K z.1 z.2)}) ≤
      ENNReal.ofReal (β + δ) := by
    intro y
    let A' : Set (Fin m → Tor 2) := (fun x : Fin m → Tor 2 => (x, y)) ⁻¹'
      {z : Smp 2 m | ((nearI K z.1 z.2).card : ℝ) + 1 ≤ NN ∧
        (fun i => K • (z.1 i - z.2)) ∈ E (nearI K z.1 z.2)}
    have hA' : MeasurableSet A' := measurable_prodMk_right
      (hmeas fun I => (I.card : ℝ) + 1 ≤ NN)
    let f : Finset (Fin m) → (Fin m → Tor 2) → ℝ≥0∞ := fun I w =>
      if (I.card : ℝ) + 1 ≤ NN then (E I).indicator 1 w else 0
    have hf : ∀ I, Measurable (f I) := fun I => by
      by_cases h : (I.card : ℝ) + 1 ≤ NN
      · simp only [f, if_pos h]; exact measurable_one.indicator (hE I)
      · simp only [f, if_neg h]; exact measurable_const
    have hAf : volume A' = ∫⁻ x : Fin m → Tor 2, f (nearI K x y) (fun i => K • (x i - y)) := by
      rw [← lintegral_indicator_one hA']
      refine lintegral_congr fun x => ?_
      by_cases h1 : ((nearI K x y).card : ℝ) + 1 ≤ NN
      · by_cases h2 : (fun i => K • (x i - y)) ∈ E (nearI K x y)
        · rw [indicator_of_mem (show x ∈ A' from ⟨h1, h2⟩)]
          simp only [f, if_pos h1, indicator_of_mem h2, Pi.one_apply]
        · rw [indicator_of_notMem (show x ∉ A' from fun h => h2 h.2)]
          simp only [f, if_pos h1, indicator_of_notMem h2]
      · rw [indicator_of_notMem (show x ∉ A' from fun h => h1 h.1)]
        simp only [f, if_neg h1]
    have hfb : ∀ I, ∫⁻ w : Fin m → Tor 2, f I w ≤ ENNReal.ofReal β := fun I => by
      by_cases h : (I.card : ℝ) + 1 ≤ NN
      · simp only [f, if_pos h]
        rw [lintegral_indicator_one (hE I)]; exact hb I h
      · simp only [f, if_neg h, lintegral_zero]; exact zero_le
    have hA'b : volume A' ≤ ENNReal.ofReal β := by
      rw [hAf, near_law hK y f hf]
      calc _ ≤ ∑ I : Finset (Fin m), ENNReal.ofReal (((K : ℝ) ^ 2)⁻¹ ^ I.card *
            (1 - ((K : ℝ) ^ 2)⁻¹) ^ (m - I.card)) * ENNReal.ofReal β :=
            Finset.sum_le_sum fun I _ => mul_le_mul' le_rfl (hfb I)
        _ = _ := by rw [← Finset.sum_mul, sum_near_weights hK, one_mul]
    have hsub : ((fun x : Fin m → Tor 2 => (x, y)) ⁻¹'
        {z : Smp 2 m | (fun i => K • (z.1 i - z.2)) ∈ E (nearI K z.1 z.2)}) ⊆
        A' ∪ {x : Fin m → Tor 2 | NN < (nearI K x y).card + 1} := by
      intro x hx
      rcases le_or_gt (((nearI K x y).card : ℝ) + 1) NN with h | h
      · exact Or.inl ⟨h, hx⟩
      · exact Or.inr h
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
    rw [ENNReal.ofReal_add hβ hδ]
    refine add_le_add hA'b ?_
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal (hc y)
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hA]
  calc _ ≤ ∫⁻ _ : Tor 2, ENNReal.ofReal (β + δ) := lintegral_mono hsec
    _ = _ := by simp

lemma norm_nsmul_of_near {K : ℕ} (hK : 1 ≤ K) {c : Tor 2} (hc : ‖c‖ < 1 / 2 / K) :
    ‖K • c‖ = K * ‖c‖ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∀ a, ‖(K • c) a‖ = K * ‖c a‖ := fun a => by
    have h2 : (K • c) a = ((K * lf (c a) : ℝ) : UnitAddCircle) := by
      rw [Pi.smul_apply, ← nsmul_eq_mul, AddCircle.coe_nsmul, coe_lf]
    have h3 : |K * lf (c a)| = K * ‖c a‖ := by rw [abs_mul, abs_lf, abs_of_pos hK0]
    rw [h2, ← h3]
    refine (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 ?_
    rw [h3, abs_one]
    have h4 : ‖c a‖ ≤ 1 / 2 / K := (norm_le_pi_norm c a).trans hc.le
    rw [le_div_iff₀ hK0] at h4
    linarith
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun a => by rw [h1]; gcongr; exact norm_le_pi_norm c a
  · rw [← le_div_iff₀' hK0, pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun a => by rw [le_div_iff₀' hK0, ← h1]; exact norm_le_pi_norm (K • c) a

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
