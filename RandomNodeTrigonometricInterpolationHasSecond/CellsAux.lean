/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Product measures for the splitting of independent points into cells

General facts on finite products of a probability measure: projections to some coordinates,
independence of disjoint blocks of coordinates, and the joint law of cell indices and positions.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Cells

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

section Generic

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Used to read an event on some coordinates as an event on fewer points. -/
lemma measurePreserving_comp_inj {α β : Type*} [Fintype α] [Fintype β] {e : α → β}
    (he : Function.Injective e) (ν : Measure Y) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun w : β → Y => w ∘ e) (Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have hm : Measurable fun w : β → Y => w ∘ e :=
    measurable_pi_iff.2 fun a => measurable_pi_apply (e a)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  have h1 : (fun w : β → Y => w ∘ e) ⁻¹' (univ.pi s) =
      univ.pi fun b => {y | ∀ a, e a = b → y ∈ s a} := by
    ext w
    simp only [mem_preimage, mem_univ_pi, Function.comp_apply]
    exact ⟨fun h b a hab => hab ▸ h a, fun h a => h (e a) a rfl⟩
  rw [h1, Measure.pi_pi]
  symm
  refine Fintype.prod_of_injective e he _ _ (fun b hb => ?_) (fun a => ?_)
  · have : {y : Y | ∀ a, e a = b → y ∈ s a} = univ :=
      eq_univ_of_forall fun y a hab => absurd ⟨a, hab⟩ hb
    rw [this, measure_univ]
  · congr 1
    ext y
    exact ⟨fun h a' ha' => he ha' ▸ h, fun h => h a rfl⟩

/-- The fibres of `σ` as a product of products. -/
lemma measurePreserving_fibres {m : ℕ} {ι : Type*} [Fintype ι] (σ : Fin m → ι) (ν : Measure Y)
    [IsProbabilityMeasure ν] :
    MeasurePreserving (fun (u : (κ : ι) → {i // σ i = κ} → Y) i => u (σ i) ⟨i, rfl⟩)
      (Measure.pi fun _ => Measure.pi fun _ => ν) (Measure.pi fun _ => ν) := by
  have hm : Measurable (fun (u : (κ : ι) → {i // σ i = κ} → Y) i => u (σ i) ⟨i, rfl⟩) :=
    measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_pi_apply (σ i))
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (.univ_pi hs)]
  have h1 : (fun (u : (κ : ι) → {i // σ i = κ} → Y) i => u (σ i) ⟨i, rfl⟩) ⁻¹' (univ.pi s) =
      univ.pi fun κ => univ.pi fun i : {i // σ i = κ} => s i := by
    ext u
    simp only [mem_preimage, mem_univ_pi]
    refine ⟨fun h κ i => ?_, fun h i => h (σ i) ⟨i, rfl⟩⟩
    obtain ⟨i, rfl⟩ := i
    exact h i
  rw [h1, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact Fintype.prod_fiberwise σ fun i => ν (s i)

/-- Independence of disjoint blocks of coordinates. -/
lemma lintegral_blocks {m : ℕ} {ι : Type*} [Fintype ι] (σ : Fin m → ι) (ν : Measure Y)
    [IsProbabilityMeasure ν] (G : ι → (Fin m → Y) → ℝ≥0∞) (hG : ∀ κ, Measurable (G κ))
    (hdep : ∀ κ w w', (∀ i, σ i = κ → w i = w' i) → G κ w = G κ w') :
    ∫⁻ w, ∏ κ, G κ w ∂(Measure.pi fun _ => ν) =
      ∏ κ, ∫⁻ w, G κ w ∂(Measure.pi fun _ : Fin m => ν) := by
  obtain ⟨y₀⟩ : Nonempty Y := by
    by_contra h
    haveI := not_nonempty_iff.1 h
    have h1 : ν univ = 1 := measure_univ
    rw [univ_eq_empty_iff.2 this, measure_empty] at h1
    exact zero_ne_one h1
  have hP := measurePreserving_fibres σ ν
  let P : ((κ : ι) → {i // σ i = κ} → Y) → Fin m → Y := fun u i => u (σ i) ⟨i, rfl⟩
  let E : (κ : ι) → ({i // σ i = κ} → Y) → Fin m → Y :=
    fun κ v i => if h : σ i = κ then v ⟨i, h⟩ else y₀
  have hE : ∀ κ, Measurable (E κ) := fun κ => measurable_pi_iff.2 fun i => by
    by_cases h : σ i = κ
    · simpa [E, h] using measurable_pi_apply (⟨i, h⟩ : {i // σ i = κ})
    · simp [E, h]
  have h1 : ∀ κ u, G κ (P u) = G κ (E κ (u κ)) := fun κ u => hdep κ _ _ fun i hi => by
    subst hi; simp [P, E]
  have hind : ProbabilityTheory.iIndepFun
      (fun κ (u : (κ : ι) → {i // σ i = κ} → Y) => G κ (E κ (u κ)))
      (Measure.pi fun _ => Measure.pi fun _ => ν) :=
    ProbabilityTheory.iIndepFun_pi (X := fun κ v => G κ (E κ v))
      fun κ => ((hG κ).comp (hE κ)).aemeasurable
  rw [← hP.lintegral_comp (Finset.measurable_prod _ fun κ _ => hG κ)]
  change ∫⁻ u, ∏ κ, G κ (P u) ∂_ = _
  simp_rw [h1]
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind
    fun κ => ((hG κ).comp (hE κ)).comp (measurable_pi_apply κ)]
  refine Finset.prod_congr rfl fun κ _ => ?_
  rw [← hP.lintegral_comp (hG κ)]
  exact lintegral_congr fun u => (h1 κ u).symm

/-- Joint law of the cell indices and of the positions inside the cells. -/
lemma lintegral_cells {m : ℕ} {ι : Type*} [Fintype ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}
    [IsProbabilityMeasure ν] {c : X → ι} {T : X → Y} (hc : Measurable c) (hT : Measurable T)
    {q : ι → ℝ≥0∞} (hlaw : ∀ κ A, MeasurableSet A → μ (c ⁻¹' {κ} ∩ T ⁻¹' A) = q κ * ν A)
    (F : (Fin m → ι) → (Fin m → Y) → ℝ≥0∞) (hF : ∀ σ, Measurable (F σ)) :
    ∫⁻ x, F (fun i => c (x i)) (fun i => T (x i)) ∂(Measure.pi fun _ => μ) =
      ∑ σ : Fin m → ι, (∏ i, q (σ i)) * ∫⁻ w, F σ w ∂(Measure.pi fun _ => ν) := by
  have hTm : Measurable fun (x : Fin m → X) i => T (x i) :=
    measurable_pi_iff.2 fun i => hT.comp (measurable_pi_apply i)
  have hcs : ∀ σ : Fin m → ι, MeasurableSet (univ.pi fun i => c ⁻¹' {σ i}) := fun σ =>
    MeasurableSet.univ_pi fun i => hc (measurableSet_singleton _)
  have h1 : ∀ x : Fin m → X, F (fun i => c (x i)) (fun i => T (x i)) =
      ∑ σ : Fin m → ι, (univ.pi fun i => c ⁻¹' {σ i}).indicator
        (fun x => F σ fun i => T (x i)) x := fun x => by
    rw [Finset.sum_eq_single fun i => c (x i)]
    · rw [indicator_of_mem]; simp
    · intro σ _ hσ
      refine indicator_of_notMem (fun h => hσ ?_) _
      funext i; exact (mem_univ_pi.1 h i).symm
    · simp
  have hm : ∀ σ ∈ (Finset.univ : Finset (Fin m → ι)), Measurable
      ((univ.pi fun i => c ⁻¹' {σ i}).indicator fun x : Fin m → X => F σ fun i => T (x i)) :=
    fun σ _ => ((hF σ).comp hTm).indicator (hcs σ)
  simp_rw [h1]
  rw [lintegral_finsetSum _ hm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hq : ∀ κ, q κ ≤ 1 := fun κ => by
    have := hlaw κ univ .univ
    rw [measure_univ, mul_one] at this
    rw [← this]; exact prob_le_one
  haveI : ∀ i, IsFiniteMeasure (q (σ i) • ν) := fun i =>
    ν.smul_finite ((hq _).trans_lt ENNReal.one_lt_top).ne
  have h2 : ∀ i, (μ.restrict (c ⁻¹' {σ i})).map T = q (σ i) • ν := fun i => by
    ext A hA
    rw [Measure.map_apply hT hA, Measure.restrict_apply (hT hA), inter_comm, hlaw _ _ hA]
    rfl
  have h3 : (Measure.pi fun i => q (σ i) • ν) = (∏ i, q (σ i)) • Measure.pi fun _ => ν := by
    refine Measure.pi_eq fun s _ => ?_
    simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib]
  rw [lintegral_indicator (hcs σ), Measure.restrict_pi_pi]
  change ∫⁻ x, F σ ((fun (x : Fin m → X) i => T (x i)) x) ∂_ = _
  rw [← lintegral_map (hF σ) hTm, Measure.pi_map_pi fun i => hT.aemeasurable]
  simp_rw [h2]
  rw [h3, lintegral_smul_measure, smul_eq_mul]

/-- Cell index for finitely many disjoint cells of total mass one. -/
lemma exists_index {ι : Type*} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    {μ : Measure X} [IsProbabilityMeasure μ] {U : ι → Set X} (hU : ∀ κ, MeasurableSet (U κ))
    (hd : Pairwise fun κ κ' => Disjoint (U κ) (U κ')) (h1 : ∑ κ, μ (U κ) = 1) :
    ∃ c : X → ι, Measurable c ∧ ∀ᵐ x ∂μ, ∀ κ, x ∈ U κ ↔ c x = κ := by
  obtain ⟨κ₀⟩ : Nonempty ι := by
    by_contra h
    haveI := not_nonempty_iff.1 h
    simp at h1
  have huniq : ∀ x κ κ', x ∈ U κ → x ∈ U κ' → κ = κ' := fun x κ κ' h h' => by
    by_contra hne
    exact Set.disjoint_left.1 (hd hne) h h'
  let c : X → ι := fun x => if h : ∃ κ, x ∈ U κ then h.choose else κ₀
  have hc : ∀ x κ, x ∈ U κ → c x = κ := fun x κ h => by
    have h' : ∃ κ, x ∈ U κ := ⟨κ, h⟩
    simp only [c, dif_pos h']
    exact huniq x _ _ h'.choose_spec h
  have hun : MeasurableSet (⋃ κ, U κ) := MeasurableSet.iUnion hU
  refine ⟨c, measurable_to_countable' fun κ => ?_, ?_⟩
  · have : c ⁻¹' {κ} = U κ ∪ ((⋃ κ, U κ)ᶜ ∩ {_x | κ₀ = κ}) := by
      ext x
      constructor
      · intro hx
        by_cases h : ∃ κ, x ∈ U κ
        · obtain ⟨κ', h'⟩ := h
          have := hc x κ' h'
          rw [← show c x = κ from hx, this]; exact Or.inl h'
        · refine Or.inr ⟨fun h' => h (mem_iUnion.1 h'), ?_⟩
          have hx' : c x = κ := hx
          simp only [c, dif_neg h] at hx'
          exact hx'
      · rintro (h | ⟨h, h'⟩)
        · exact hc x κ h
        · change c x = κ
          simp only [c]
          rw [dif_neg fun h'' => h (mem_iUnion.2 h'')]; exact h'
    rw [this]
    exact (hU κ).union (hun.compl.inter (MeasurableSet.const _))
  · have hfull : μ (⋃ κ, U κ)ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff hun, measure_iUnion hd hU, tsum_fintype, h1]
    have : ∀ᵐ x ∂μ, x ∈ ⋃ κ, U κ := by rw [ae_iff]; exact hfull
    filter_upwards [this] with x hx κ
    obtain ⟨κ', h'⟩ := mem_iUnion.1 hx
    exact ⟨hc x κ, fun h => by rwa [← h, hc x κ' h']⟩

/-- Exponential moment of the number of points in the cells of `A`. -/
lemma sum_assign_exp {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ} (hq : 0 ≤ q)
    (h1 : (Fintype.card ι : ℝ) * q = 1) (A : Finset ι) {θ : ℝ} :
    ∑ σ : Fin m → ι, q ^ m * ∏ κ ∈ A, Real.exp (θ * (Finset.univ.filter fun i => σ i = κ).card) ≤
      Real.exp (m * q * (Real.exp θ - 1)) ^ A.card := by
  have h2 : ∀ σ : Fin m → ι,
      q ^ m * ∏ κ ∈ A, Real.exp (θ * (Finset.univ.filter fun i => σ i = κ).card) =
        ∏ i : Fin m, q * (if σ i ∈ A then Real.exp θ else 1) := fun σ => by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 1
    rw [← Finset.mul_sum, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      ← Real.exp_nat_mul]
    congr 1
    rw [mul_comm]
    congr 1
    rw [Finset.card_eq_sum_card_fiberwise (f := σ) (t := A) (fun i hi => by simpa using hi)]
    push_cast
    refine Finset.sum_congr rfl fun κ hκ => ?_
    congr 2
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => ⟨h ▸ hκ, h⟩, fun h => h.2⟩
  simp_rw [h2]
  rw [← Fintype.prod_sum fun (_ : Fin m) κ => q * (if κ ∈ A then Real.exp θ else 1),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h3 : ∑ κ, q * (if κ ∈ A then Real.exp θ else 1) = q * A.card * (Real.exp θ - 1) + 1 := by
    have : ∀ κ, q * (if κ ∈ A then Real.exp θ else 1) =
        q + q * (if κ ∈ A then (Real.exp θ - 1) else 0) := fun κ => by split_ifs <;> ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1,
      ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have h0 : 0 ≤ ∑ κ, q * (if κ ∈ A then Real.exp θ else 1) :=
    Finset.sum_nonneg fun κ _ => mul_nonneg hq (by split_ifs <;> positivity)
  calc _ ≤ Real.exp (q * A.card * (Real.exp θ - 1)) ^ m :=
        pow_le_pow_left₀ h0 (h3.trans_le (Real.add_one_le_exp _)) m
    _ = _ := by rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring

end Generic

end

end RandomNodeTrigonometricInterpolationHasSecond.Cells
