/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Homogeneous Poisson Point Process Construction and Characterization (**C7**)

Proves `pppMeasure_is_homogeneous_ppp`: for every `d ≥ 1`, intensity `ρ : ℝ≥0`, and finite family
of pairwise disjoint measurable sets `A : Fin k → Set (Fin d → ℝ)` of finite Lebesgue measure,
the counts `ω ↦ #(pppPoints ω ∩ A i)` are mutually independent under `pppMeasure d ρ` and each has
law `poissonMeasure (ρ * (volume (A i)).toNNReal)`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped Classical ENNReal NNReal BigOperators

noncomputable section

/-! ## 1. Unit cube tiling and basic probability instances -/

/-- Integer unit cube `z + [0, 1)^d`. -/
def unitCell {d : ℕ} (z : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun a : Fin d => Set.Ico (z a : ℝ) ((z a : ℝ) + 1)

/-- Shift map `x ↦ z + x` mapping `[0, 1)^d` onto `unitCell z`. -/
def cellShift {d : ℕ} (z : Fin d → ℤ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun a => (z a : ℝ) + x a

lemma unitCell_measurable {d : ℕ} (z : Fin d → ℤ) : MeasurableSet (unitCell z) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma unitCell_pairwise_disjoint {d : ℕ} :
    Pairwise fun z₁ z₂ : Fin d → ℤ => Disjoint (unitCell z₁) (unitCell z₂) := by
  intro z₁ z₂ hne
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  ext a
  have h1 := hx₁ a (mem_univ a)
  have h2 := hx₂ a (mem_univ a)
  simp only [mem_Ico] at h1 h2
  have hlt1 : (z₁ a : ℝ) < (z₂ a : ℝ) + 1 := lt_of_le_of_lt h1.1 h2.2
  have hlt2 : (z₂ a : ℝ) < (z₁ a : ℝ) + 1 := lt_of_le_of_lt h2.1 h1.2
  have h1' : z₁ a < z₂ a + 1 := by exact_mod_cast hlt1
  have h2' : z₂ a < z₁ a + 1 := by exact_mod_cast hlt2
  omega

lemma iUnion_unitCell {d : ℕ} : (⋃ z : Fin d → ℤ, unitCell z) = Set.univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun a => ⌊x a⌋, fun a _ => ?_⟩
  simp only [mem_Ico]
  exact ⟨Int.floor_le (x a), Int.lt_floor_add_one (x a)⟩

lemma unitCubeMeasure_eq_restrict (d : ℕ) :
    unitCubeMeasure d = (volume : Measure (Fin d → ℝ)).restrict (unitCell 0) := by
  unfold unitCubeMeasure unitCell
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) =
    (Measure.pi fun _ : Fin d => (volume : Measure ℝ)).restrict
      (Set.pi Set.univ fun a : Fin d => Set.Ico ((0 : Fin d → ℤ) a : ℝ) (((0 : Fin d → ℤ) a : ℝ) + 1))
  rw [Measure.restrict_pi_pi]
  congr 1
  funext a
  simp

instance unitCubeMeasure_isProb (d : ℕ) : IsProbabilityMeasure (unitCubeMeasure d) := by
  constructor
  rw [unitCubeMeasure_eq_restrict]
  simp only [Measure.restrict_apply_univ, unitCell, Pi.zero_apply, Int.cast_zero, zero_add]
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Ico]

instance pppCellMeasure_isProb (d : ℕ) (ρ : ℝ≥0) :
    IsProbabilityMeasure
      ((poissonMeasure ρ).prod (Measure.infinitePi fun _ : ℕ => unitCubeMeasure d)) :=
  inferInstance

instance pppMeasure_isProb (d : ℕ) (ρ : ℝ≥0) : IsProbabilityMeasure (pppMeasure d ρ) := by
  unfold pppMeasure
  infer_instance

lemma unitCubeMeasure_preimage_cellShift {d : ℕ} (z : Fin d → ℤ) {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) :
    unitCubeMeasure d (cellShift z ⁻¹' S) = volume (S ∩ unitCell z) := by
  rw [unitCubeMeasure_eq_restrict, Measure.restrict_apply' (unitCell_measurable 0)]
  let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := MeasurableEquiv.addRight (fun a => (z a : ℝ))
  have hmp : MeasurePreserving e volume volume :=
    measurePreserving_add_right volume (fun a => (z a : ℝ))
  have he_eq : ∀ x, e x = cellShift z x := fun x => by
    funext a; simp [e, cellShift, add_comm]
  have hpre : e ⁻¹' (S ∩ unitCell z) = cellShift z ⁻¹' S ∩ unitCell 0 := by
    ext x
    simp only [mem_preimage, mem_inter_iff, he_eq, unitCell, Set.mem_pi, mem_univ, true_implies,
      mem_Ico, Pi.zero_apply, Int.cast_zero, zero_add, cellShift]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun a => ⟨by linarith [(h2 a).1], by linarith [(h2 a).2]⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun a => ⟨by linarith [(h2 a).1], by linarith [(h2 a).2]⟩⟩
  rw [← hpre, hmp.measure_preimage (hS.inter (unitCell_measurable z)).nullMeasurableSet]

lemma unitCubeMeasure_nullSingleton {d : ℕ} (hd : 1 ≤ d) : NullSingletonClass (unitCubeMeasure d) := by
  constructor
  intro x
  rw [unitCubeMeasure_eq_restrict, Measure.restrict_apply (measurableSet_singleton x)]
  refine measure_mono_null Set.inter_subset_left ?_
  haveI : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact measure_singleton x

/-! ## 2. Almost-sure disjointness and injectivity of `pppPoints` -/

/-- Good event for `PPPSpace d`: all points lie in `[0, 1)^d` and within each cell they are
pairwise distinct. -/
def pppGoodEvent (d : ℕ) : Set (PPPSpace d) :=
  {ω | ∀ z : Fin d → ℤ, (∀ i : ℕ, (ω z).2 i ∈ unitCell 0) ∧ Function.Injective (ω z).2}

lemma pppGoodEvent_ae {d : ℕ} (hd : 1 ≤ d) (ρ : ℝ≥0) :
    ∀ᵐ ω ∂(pppMeasure d ρ), ω ∈ pppGoodEvent d := by
  haveI : NullSingletonClass (unitCubeMeasure d) := unitCubeMeasure_nullSingleton hd
  -- First prove for a single cell measure `μ_cell`
  let μ_pts : Measure (ℕ → Fin d → ℝ) := Measure.infinitePi fun _ : ℕ => unitCubeMeasure d
  have hae_pts : ∀ᵐ u ∂μ_pts, (∀ i : ℕ, u i ∈ unitCell 0) ∧ Function.Injective u := by
    have h1 : ∀ᵐ u ∂μ_pts, ∀ i : ℕ, u i ∈ unitCell 0 := by
      rw [ae_all_iff]
      intro i
      have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ => unitCubeMeasure d) i
      have hfull : unitCubeMeasure d (unitCell 0)ᶜ = 0 := by
        rw [measure_compl (unitCell_measurable 0) (measure_ne_top _ _), measure_univ]
        have h1 : unitCubeMeasure d (unitCell 0) = 1 := by
          rw [unitCubeMeasure_eq_restrict, Measure.restrict_apply_self]
          simp only [unitCell, Pi.zero_apply, Int.cast_zero, zero_add]
          rw [MeasureTheory.volume_pi_pi]
          simp [Real.volume_Ico]
        rw [h1, tsub_self]
      have hpre : μ_pts {u | u i ∈ unitCell 0}ᶜ = 0 := by
        change μ_pts ((fun u : ℕ → Fin d → ℝ => u i) ⁻¹' (unitCell 0)ᶜ) = 0
        rw [hmp.measure_preimage (unitCell_measurable 0).compl.nullMeasurableSet, hfull]
      exact mem_ae_iff.2 hpre
    have h2 : ∀ᵐ u ∂μ_pts, Function.Injective u := by
      suffices h : ∀ᵐ u ∂μ_pts, ∀ i j : ℕ, i ≠ j → u i ≠ u j by
        filter_upwards [h] with u hu i j hij
        by_contra hne
        exact hu i j hne hij
      rw [ae_all_iff]
      intro i
      rw [ae_all_iff]
      intro j
      by_cases hij : i = j
      · exact ae_of_all _ fun _ h => absurd hij h
      · filter_upwards [compl_mem_ae_iff.2 (by
          have hind : IndepFun (fun u : ℕ → Fin d → ℝ => u i) (fun u : ℕ → Fin d → ℝ => u j) μ_pts :=
            (iIndepFun_infinitePi (P := fun _ : ℕ => unitCubeMeasure d)
              (X := fun _ x => x) (fun _ => measurable_id)).indepFun hij
          have hmap : μ_pts.map (fun u => (u i, u j)) =
              (unitCubeMeasure d).prod (unitCubeMeasure d) := by
            rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
              (measurable_pi_apply j).aemeasurable] at hind
            rw [hind, (measurePreserving_eval_infinitePi _ i).map_eq,
              (measurePreserving_eval_infinitePi _ j).map_eq]
          have hdiag_meas : MeasurableSet {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 = p.2} :=
            measurableSet_eq_fun measurable_fst measurable_snd
          have hdiag_zero : ((unitCubeMeasure d).prod (unitCubeMeasure d))
              {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 = p.2} = 0 := by
            rw [Measure.prod_apply hdiag_meas]
            have hsec : ∀ x : Fin d → ℝ,
                unitCubeMeasure d (Prod.mk x ⁻¹' {p | p.1 = p.2}) = 0 := by
              intro x
              have heq : Prod.mk x ⁻¹' {p : (Fin d → ℝ) × (Fin d → ℝ) | p.1 = p.2} = {x} := by
                ext y; simp [eq_comm]
              rw [heq]
              exact measure_singleton x
            simp_rw [hsec, lintegral_zero]
          have hpre_eq : {u : ℕ → Fin d → ℝ | u i = u j} =
              (fun u => (u i, u j)) ⁻¹' {p | p.1 = p.2} := rfl
          rw [hpre_eq, ← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
            hdiag_meas, hmap, hdiag_zero] : μ_pts {u | u i = u j} = 0)] with u hu _
        exact hu
    filter_upwards [h1, h2] with u hu1 hu2
    exact ⟨hu1, hu2⟩
  -- Lift to `pppMeasure d ρ` across countable `z : Fin d → ℤ`
  change ∀ᵐ ω ∂pppMeasure d ρ, ∀ z : Fin d → ℤ,
    (∀ i : ℕ, (ω z).2 i ∈ unitCell 0) ∧ Function.Injective (ω z).2
  rw [ae_all_iff]
  intro z
  have hmp_z : MeasurePreserving (fun ω : PPPSpace d => (ω z).2) (pppMeasure d ρ) μ_pts := by
    have h1 := measurePreserving_eval_infinitePi
      (fun _ : Fin d → ℤ => (poissonMeasure ρ).prod μ_pts) z
    have h2 : MeasurePreserving Prod.snd ((poissonMeasure ρ).prod μ_pts) μ_pts :=
      MeasureTheory.measurePreserving_snd
    exact h2.comp h1
  exact hmp_z.quasiMeasurePreserving.ae hae_pts

/-- Cell count of points from cell `z` landing in `S`. -/
def cellCount {d : ℕ} (z : Fin d → ℤ) (S : Set (Fin d → ℝ)) (ω : PPPSpace d) : ℕ :=
  ((Finset.range (ω z).1).filter fun i => cellShift z ((ω z).2 i) ∈ S).card

lemma cellCount_measurable {d : ℕ} (z : Fin d → ℤ) {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    Measurable (cellCount z S) := by
  refine measurable_to_countable' fun c => ?_
  have hset : cellCount z S ⁻¹' {c} =
      ⋃ m : ℕ, ({ω : PPPSpace d | (ω z).1 = m} ∩
        {ω : PPPSpace d | (∑ i ∈ Finset.range m, if cellShift z ((ω z).2 i) ∈ S then (1 : ℕ) else 0) = c}) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq, cellCount]
    rw [Finset.card_filter]
    exact ⟨fun h => ⟨(ω z).1, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
  rw [hset]
  refine MeasurableSet.iUnion fun m => MeasurableSet.inter ?_ ?_
  · exact (measurableSet_singleton m).preimage
      (measurable_fst.comp (f := fun ω : PPPSpace d => ω z) (measurable_pi_apply z))
  · have hsum_meas : Measurable (fun ω : PPPSpace d =>
        ∑ i ∈ Finset.range m, if cellShift z ((ω z).2 i) ∈ S then (1 : ℕ) else 0) := by
      refine Finset.measurable_sum _ fun i _ => ?_
      have hshift_meas : Measurable (fun ω : PPPSpace d => cellShift z ((ω z).2 i)) := by
        have hadd : cellShift z = fun x : Fin d → ℝ => x + (fun a => (z a : ℝ)) := by
          funext x a; simp [cellShift, add_comm]
        rw [hadd]
        exact (measurable_pi_apply i |>.comp
          (measurable_snd.comp (f := fun ω : PPPSpace d => ω z) (measurable_pi_apply z))).add
          measurable_const
      exact Measurable.ite (hS.preimage hshift_meas) measurable_const measurable_const
    exact (measurableSet_singleton c).preimage hsum_meas

lemma pppPoints_inter_ncard_eq_tsum {d : ℕ} {ω : PPPSpace d} (hgood : ω ∈ pppGoodEvent d)
    (S : Set (Fin d → ℝ)) (hfin : (Function.support fun z => cellCount z S ω).Finite) :
    (pppPoints ω ∩ S).ncard = ∑' z : Fin d → ℤ, cellCount z S ω := by
  -- Bijection between `pppPoints ω ∩ S` and `Σ z : hfin.toFinset, {i ∈ range (ω z).1 | shift z ((ω z).2 i) ∈ S}`
  let F := hfin.toFinset
  have hmem_cell : ∀ z i, cellShift z ((ω z).2 i) ∈ unitCell z := by
    intro z i a _
    have h0 := (hgood z).1 i a (mem_univ a)
    simp only [unitCell, Pi.zero_apply, Int.cast_zero, zero_add, mem_Ico] at h0
    simp only [cellShift, mem_Ico]
    constructor <;> linarith
  -- Show `pppPoints ω ∩ S` is the disjoint union over `z ∈ F` of the images of the cell filters
  let G (z : Fin d → ℤ) : Finset (Fin d → ℝ) :=
    ((Finset.range (ω z).1).filter fun i => cellShift z ((ω z).2 i) ∈ S).image
      (fun i => cellShift z ((ω z).2 i))
  have hG_card : ∀ z, (G z).card = cellCount z S ω := by
    intro z
    unfold G cellCount
    rw [Finset.card_image_of_injective]
    intro i j hij
    apply (hgood z).2
    funext a
    have := congrFun hij a
    simp only [cellShift] at this
    linarith
  have hG_disj : PairwiseDisjoint (F : Set (Fin d → ℤ)) G := by
    intro z₁ _ z₂ _ hne
    change Disjoint (G z₁) (G z₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₁ hx₂
    obtain ⟨i₁, _, rfl⟩ := hx₁
    obtain ⟨i₂, _, heq⟩ := hx₂
    have h1 := hmem_cell z₁ i₁
    have h2 : cellShift z₁ ((ω z₁).2 i₁) ∈ unitCell z₂ := heq ▸ hmem_cell z₂ i₂
    exact Set.disjoint_left.1 (unitCell_pairwise_disjoint hne) h1 h2
  have hunion : pppPoints ω ∩ S = ((F.biUnion G : Finset (Fin d → ℝ)) : Set (Fin d → ℝ)) := by
    ext x
    simp only [mem_inter_iff, pppPoints, mem_setOf_eq, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_filter, Finset.mem_range, G]
    constructor
    · rintro ⟨⟨z, i, hi, hx⟩, hSx⟩
      have hshift : cellShift z ((ω z).2 i) = x := funext fun a => (hx a).symm
      have hpos : cellCount z S ω ≠ 0 := by
        unfold cellCount
        rw [Finset.card_ne_zero]
        exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hshift.symm ▸ hSx⟩⟩
      exact ⟨z, hfin.mem_toFinset.2 hpos, i, ⟨hi, hshift.symm ▸ hSx⟩, hshift⟩
    · rintro ⟨z, _, i, ⟨hi, hS⟩, rfl⟩
      exact ⟨⟨z, i, hi, fun _ => rfl⟩, hS⟩
  rw [hunion, Set.ncard_coe_finset, Finset.card_biUnion hG_disj]
  simp_rw [hG_card]
  rw [tsum_eq_sum]
  intro z hz
  by_contra hne
  exact hz (hfin.mem_toFinset.2 hne)

/-! ## 3. Multinomial cardinality and single-cell Poisson thinning -/

/-- Exact multinomial counting lemma for functions `Fin m → Option (Fin k)`. -/
lemma card_assignments_option_fin :
    ∀ (k m : ℕ) (c : Fin k → ℕ),
      (∑ i : Fin k, c i) ≤ m →
      ((Finset.univ.filter fun f : Fin m → Option (Fin k) =>
        ∀ i : Fin k, (Finset.univ.filter fun j : Fin m => f j = some i).card = c i).card : ℝ) =
      (m.factorial : ℝ) /
        (((m - ∑ i : Fin k, c i).factorial : ℝ) * ∏ i : Fin k, ((c i).factorial : ℝ))
  | 0, m, c, _ => by
    have hcard : (Finset.univ.filter fun f : Fin m → Option (Fin 0) =>
        ∀ i : Fin 0, (Finset.univ.filter fun j : Fin m => f j = some i).card = c i).card = 1 := by
      have hsub : Unique (Fin m → Option (Fin 0)) :=
        { default := fun _ => none
          uniq := fun f => funext fun j => by cases f j with
            | none => rfl
            | some i => exact i.elim0 }
      rw [Finset.filter_true_of_mem (fun _ _ i => i.elim0)]
      exact Fintype.card_unique
    rw [hcard]
    simp [Nat.factorial_ne_zero]
  | k + 1, m, c, hle => by
    let c0 := c 0
    let c' : Fin k → ℕ := fun i => c i.succ
    have hsum_split : ∑ i : Fin (k + 1), c i = c0 + ∑ i : Fin k, c' i := Fin.sum_univ_succ c
    have hc0_le : c0 ≤ m := le_trans (by omega) hle
    -- Group assignments `f` by the subset `T = {j : Fin m | f j = some 0}` of cardinality `c0`
    let good : Finset (Fin m → Option (Fin (k + 1))) :=
      Finset.univ.filter fun f =>
        ∀ i : Fin (k + 1), (Finset.univ.filter fun j : Fin m => f j = some i).card = c i
    let subs : Finset (Finset (Fin m)) := Finset.powersetCard c0 Finset.univ
    have hmaps : ∀ f ∈ good, (Finset.univ.filter fun j : Fin m => f j = some 0) ∈ subs := by
      intro f hf
      simp only [subs, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.1 hf).2 0⟩
    have hcard_eq : good.card =
        ∑ T ∈ subs, (good.filter fun f => (Finset.univ.filter fun j => f j = some 0) = T).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext f
        simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hf => ⟨_, hmaps f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
      · intro T₁ _ T₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro f hf₁ hf₂
        exact hne ((Finset.mem_filter.1 hf₁).2.symm.trans (Finset.mem_filter.1 hf₂).2)
    -- For each `T ∈ subs`, the fiber has the same cardinality as assignments on `Fin (m - c0) → Option (Fin k)`!
    let good' : Finset (Fin (m - c0) → Option (Fin k)) :=
      Finset.univ.filter fun g =>
        ∀ i : Fin k, (Finset.univ.filter fun j : Fin (m - c0) => g j = some i).card = c' i
    have hfiber : ∀ T ∈ subs,
        (good.filter fun f => (Finset.univ.filter fun j => f j = some 0) = T).card = good'.card := by
      intro T hT
      have hTcard : T.card = c0 := (Finset.mem_powersetCard.1 hT).2
      have hcomp_card : (Tᶜ : Finset (Fin m)).card = m - c0 := by
        rw [Finset.card_compl, Fintype.card_fin, hTcard]
      let e : Fin (m - c0) ≃ {j : Fin m // j ∉ T} :=
        (Fintype.equivFinOfCardEq (by simp [hTcard])).symm
      -- Bijection between fiber and `good'`
      refine Finset.card_bij
        (fun f _ j => match f (e j).1 with
          | none => none
          | some i => i.cases none some)
        ?_ ?_ ?_
      · intro f hf
        have hfg := (Finset.mem_filter.1 hf).1
        have hfT := (Finset.mem_filter.1 hf).2
        have hfc := (Finset.mem_filter.1 hfg).2
        simp only [good', Finset.mem_filter, Finset.mem_univ, true_and]
        intro i
        have hbij : (Finset.univ.filter fun j : Fin (m - c0) =>
            (match f (e j).1 with | none => none | some a => a.cases none some) = some i).card =
            (Finset.univ.filter fun j : Fin m => f j = some i.succ).card := by
          refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            cases hfj : f (e j).1 with
            | none => simp [hfj] at hj
            | some a =>
              rw [hfj] at hj
              cases a using Fin.cases with
              | zero => simp at hj
              | succ a' =>
                simp only [Fin.cases_succ, Option.some.injEq] at hj
                rw [hj]
          · intro j₁ _ j₂ _ h; exact e.injective (Subtype.ext h)
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hj_notT : j ∉ T := by
              rw [← hfT]; simp [hj]
            refine ⟨e.symm ⟨j, hj_notT⟩, ?_, by simp⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply, hj]
            rfl
        rw [hbij, hfc i.succ]
      · intro f₁ hf₁ f₂ hf₂ heq
        have hf₁T := (Finset.mem_filter.1 hf₁).2
        have hf₂T := (Finset.mem_filter.1 hf₂).2
        funext j
        by_cases hj : j ∈ T
        · have h1 : f₁ j = some 0 := by
            have : j ∈ Finset.univ.filter (fun j => f₁ j = some 0) := hf₁T.symm ▸ hj
            exact (Finset.mem_filter.1 this).2
          have h2 : f₂ j = some 0 := by
            have : j ∈ Finset.univ.filter (fun j => f₂ j = some 0) := hf₂T.symm ▸ hj
            exact (Finset.mem_filter.1 this).2
          rw [h1, h2]
        · have h1_ne : f₁ j ≠ some 0 := by
            intro h; exact hj (hf₁T ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
          have h2_ne : f₂ j ≠ some 0 := by
            intro h; exact hj (hf₂T ▸ Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩)
          have hstep := congrFun heq (e.symm ⟨j, hj⟩)
          simp only [e.apply_symm_apply] at hstep
          cases hf1 : f₁ j with
          | none =>
            cases hf2 : f₂ j with
            | none => rfl
            | some b =>
              rw [hf1, hf2] at hstep
              cases b using Fin.cases with
              | zero => exact absurd hf2 h2_ne
              | succ b' => simp at hstep
          | some a =>
            cases hf2 : f₂ j with
            | none =>
              rw [hf1, hf2] at hstep
              cases a using Fin.cases with
              | zero => exact absurd hf1 h1_ne
              | succ a' => simp at hstep
            | some b =>
              rw [hf1, hf2] at hstep
              cases a using Fin.cases with
              | zero => exact absurd hf1 h1_ne
              | succ a' =>
                cases b using Fin.cases with
                | zero => exact absurd hf2 h2_ne
                | succ b' =>
                  simp only [Fin.cases_succ, Option.some.injEq] at hstep
                  rw [hstep]
      · intro g hg
        have hgc := (Finset.mem_filter.1 hg).2
        let f : Fin m → Option (Fin (k + 1)) := fun j =>
          if hj : j ∈ T then some 0 else Option.map Fin.succ (g (e.symm ⟨j, hj⟩))
        have hfT : (Finset.univ.filter fun j : Fin m => f j = some 0) = T := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
          split_ifs with hj
          · simp [hj]
          · simp only [hj, iff_false]
            cases g (e.symm ⟨j, hj⟩) <;> simp
        refine ⟨f, ?_, ?_⟩
        · simp only [Finset.mem_filter, good, Finset.mem_univ, true_and]
          refine ⟨fun i => Fin.cases ?_ ?_ i, hfT⟩
          · rw [hfT, hTcard]
          · intro i'
            have hbij : (Finset.univ.filter fun j : Fin m => f j = some i'.succ).card =
                (Finset.univ.filter fun j : Fin (m - c0) => g j = some i').card := by
              refine Finset.card_bij (fun j hj => e.symm ⟨j, by
                intro hT'; simp only [Finset.mem_filter, f, hT', ↓reduceDIte] at hj
                exact Fin.succ_ne_zero i' (Option.some.inj hj.2).symm⟩) ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                have hj' : j ∉ T := by
                  intro hT'; simp [f, hT'] at hj; exact Fin.succ_ne_zero i' hj.symm
                simp only [f, hj', ↓reduceDIte] at hj
                cases hgj : g (e.symm ⟨j, hj'⟩) with
                | none => simp [hgj] at hj
                | some a => simp [hgj] at hj; simp [hgj, hj]
              · intro j₁ hj₁ j₂ hj₂ h
                have hsub : j₁ = j₂ := congrArg Subtype.val (e.symm.injective h)
                exact hsub
              · intro l hl
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
                refine ⟨(e l).1, ?_, by simp⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, (e l).2, ↓reduceDIte,
                  e.symm_apply_apply, hl, Option.map_some]
            rw [hbij, hgc i']
        · funext l
          simp only [f, (e l).2, ↓reduceDIte, e.symm_apply_apply]
          cases g l <;> rfl
    have hsubs_card : subs.card = m.choose c0 := by
      simp [subs, Finset.card_powersetCard]
    have hIH := card_assignments_option_fin k (m - c0) c' (by omega)
    rw [show (good.card : ℝ) = (subs.card : ℝ) * (good'.card : ℝ) by
      rw [hcard_eq, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]; push_cast; rfl]
    rw [hsubs_card, hIH, hsum_split, Fin.prod_univ_succ]
    have hchoose : (m.choose c0 : ℝ) * (c0.factorial : ℝ) * ((m - c0).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hc0_le
    have hc0_ne : (c0.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hmc0_ne : ((m - c0).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hrem_ne : ((m - (c0 + ∑ i : Fin k, c' i)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hprod_ne : (∏ i : Fin k, ((c' i).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have hsub_eq : m - c0 - ∑ i : Fin k, c' i = m - (c0 + ∑ i : Fin k, c' i) := by omega
    rw [hsub_eq]
    have hch_eq : (m.choose c0 : ℝ) =
        (m.factorial : ℝ) / ((c0.factorial : ℝ) * ((m - c0).factorial : ℝ)) := by
      rw [eq_div_iff (mul_ne_zero hc0_ne hmc0_ne)]
      linarith
    rw [hch_eq]
    field_simp [hc0_ne, hmc0_ne, hrem_ne, hprod_ne]
    ring

/-- Single-cell Poisson thinning: in one unit cube `unitCell z`, the vector of counts in pairwise
disjoint measurable sets `A : Fin k → Set (Fin d → ℝ)` has joint law
`Measure.pi (fun i => poissonMeasure (ρ * (volume (A i ∩ unitCell z)).toNNReal))`. -/
lemma cellCount_joint_hasLaw {d k : ℕ} (ρ : ℝ≥0) (z : Fin d → ℤ)
    (A : Fin k → Set (Fin d → ℝ)) (hmeas : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) :
    HasLaw (fun ω : PPPSpace d => fun i : Fin k => cellCount z (A i) ω)
      (Measure.pi fun i : Fin k => poissonMeasure (ρ * (volume (A i ∩ unitCell z)).toNNReal))
      (pppMeasure d ρ) := by
  have hX_meas : Measurable (fun ω : PPPSpace d => fun i : Fin k => cellCount z (A i) ω) :=
    measurable_pi_iff.2 fun i => cellCount_measurable z (hmeas i)
  refine ⟨hX_meas.aemeasurable, ?_⟩
  apply Measure.ext_of_singleton
  intro c
  -- Right-hand side: product of Poisson probabilities
  have hrhs : (Measure.pi fun i : Fin k =>
      poissonMeasure (ρ * (volume (A i ∩ unitCell z)).toNNReal)) {c} =
      ∏ i : Fin k, ENNReal.ofReal
        (Real.exp (-((ρ : ℝ) * (volume (A i ∩ unitCell z)).toReal)) *
          ((ρ : ℝ) * (volume (A i ∩ unitCell z)).toReal) ^ (c i) / ((c i).factorial : ℝ)) := by
    have hsing : ({c} : Set (Fin k → ℕ)) = Set.pi Set.univ fun i => {c i} := by
      ext f; simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [poissonMeasure_singleton]
    have hvol_cell : volume (unitCell z) = 1 := by
      unfold unitCell; rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Ico]
    have hfin_z : volume (A i ∩ unitCell z) ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [hvol_cell]; exact ENNReal.one_ne_top)
        (measure_mono inter_subset_right)
    simp only [NNReal.coe_mul, ENNReal.coe_toNNReal hfin_z, ENNReal.toReal_eq_toReal_iff]
    rfl
  rw [hrhs]
  -- Left-hand side: push forward along coordinate `z` to `(poissonMeasure ρ).prod μ_pts`
  let μ_pts : Measure (ℕ → Fin d → ℝ) := Measure.infinitePi fun _ : ℕ => unitCubeMeasure d
  let cellVec : ℕ × (ℕ → Fin d → ℝ) → Fin k → ℕ := fun p i =>
    ((Finset.range p.1).filter fun j => cellShift z (p.2 j) ∈ A i).card
  have hmp_z : MeasurePreserving (fun ω : PPPSpace d => ω z) (pppMeasure d ρ)
      ((poissonMeasure ρ).prod μ_pts) :=
    measurePreserving_eval_infinitePi (fun _ : Fin d → ℤ => (poissonMeasure ρ).prod μ_pts) z
  have hcell_meas : Measurable cellVec := by
    refine measurable_pi_iff.2 fun i => ?_
    refine measurable_to_countable' fun m' => ?_
    have hset : (fun p : ℕ × (ℕ → Fin d → ℝ) => cellVec p i) ⁻¹' {m'} =
        ⋃ m : ℕ, ({p : ℕ × (ℕ → Fin d → ℝ) | p.1 = m} ∩
          {p | ((Finset.range m).filter fun j => cellShift z (p.2 j) ∈ A i).card = m'}) := by
      ext p; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_setOf_eq,
        cellVec]
      exact ⟨fun h => ⟨p.1, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
    rw [hset]
    refine MeasurableSet.iUnion fun m => MeasurableSet.inter
      ((measurableSet_singleton m).preimage measurable_fst) ?_
    have hcard_meas : Measurable (fun p : ℕ × (ℕ → Fin d → ℝ) =>
        ∑ j ∈ Finset.range m, if cellShift z (p.2 j) ∈ A i then (1 : ℕ) else 0) := by
      refine Finset.measurable_sum _ fun j _ => ?_
      have hsh : Measurable (fun p : ℕ × (ℕ → Fin d → ℝ) => cellShift z (p.2 j)) := by
        have hadd : cellShift z = fun x : Fin d → ℝ => x + (fun a => (z a : ℝ)) := by
          funext x a; simp [cellShift, add_comm]
        rw [hadd]
        exact ((measurable_pi_apply j).comp measurable_snd).add measurable_const
      exact Measurable.ite ((hmeas i).preimage hsh) measurable_const measurable_const
    have heq_f : {p : ℕ × (ℕ → Fin d → ℝ) |
        ((Finset.range m).filter fun j => cellShift z (p.2 j) ∈ A i).card = m'} =
        (fun p => ∑ j ∈ Finset.range m, if cellShift z (p.2 j) ∈ A i then (1 : ℕ) else 0) ⁻¹' {m'} := by
      ext p; simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff]; rw [Finset.card_filter]
    rw [heq_f]
    exact (measurableSet_singleton m').preimage hcard_meas
  rw [Measure.map_apply hX_meas (measurableSet_singleton c)]
  have hpre_eq : (fun ω : PPPSpace d => fun i : Fin k => cellCount z (A i) ω) ⁻¹' {c} =
      (fun ω : PPPSpace d => ω z) ⁻¹' (cellVec ⁻¹' {c}) := rfl
  rw [hpre_eq, hmp_z.measure_preimage (hcell_meas (measurableSet_singleton c)).nullMeasurableSet]
  -- Evaluate `((poissonMeasure ρ).prod μ_pts) (cellVec ⁻¹' {c})` by Tonelli over `m : ℕ`
  rw [Measure.prod_apply (hcell_meas (measurableSet_singleton c))]
  -- Define probabilities `p i = volume.real (A i ∩ unitCell z)` and `p_rest = 1 - ∑ i, p i`
  let p : Fin k → ℝ := fun i => (volume (A i ∩ unitCell z)).toReal
  have hp_nonneg : ∀ i, 0 ≤ p i := fun _ => ENNReal.toReal_nonneg
  have hvol_cell : volume (unitCell z) = 1 := by
    unfold unitCell; rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Ico]
  have hvol_fin : ∀ i, volume (A i ∩ unitCell z) ≠ ⊤ := fun i =>
    ne_top_of_le_ne_top (by rw [hvol_cell]; exact ENNReal.one_ne_top) (measure_mono inter_subset_right)
  have hsum_le : ∑ i : Fin k, p i ≤ 1 := by
    have hdisj_i : Pairwise fun i j : Fin k => Disjoint (A i ∩ unitCell z) (A j ∩ unitCell z) :=
      fun i j hij => (hdisj hij).mono inter_subset_left inter_subset_left
    have hunion : volume (⋃ i : Fin k, (A i ∩ unitCell z)) = ∑ i : Fin k, volume (A i ∩ unitCell z) := by
      rw [measure_iUnion hdisj_i (fun i => (hmeas i).inter (unitCell_measurable z)), tsum_fintype]
    have hle1 : ∑ i : Fin k, volume (A i ∩ unitCell z) ≤ 1 := by
      rw [← hunion, ← hvol_cell]
      exact measure_mono (iUnion_subset fun _ => inter_subset_right)
    have htoReal := ENNReal.toReal_mono ENNReal.one_ne_top hle1
    rw [ENNReal.toReal_sum (fun i _ => hvol_fin i), ENNReal.toReal_one] at htoReal
    exact htoReal
  let p_rest : ℝ := 1 - ∑ i : Fin k, p i
  have hp_rest_nonneg : 0 ≤ p_rest := sub_nonneg.2 hsum_le
  -- Compute the conditional probability for fixed `m : ℕ`
  have hslice : ∀ m : ℕ,
      μ_pts (Prod.mk m ⁻¹' (cellVec ⁻¹' {c})) =
      if ∑ i : Fin k, c i ≤ m then
        ENNReal.ofReal (((m.factorial : ℝ) /
          (((m - ∑ i : Fin k, c i).factorial : ℝ) * ∏ i : Fin k, ((c i).factorial : ℝ))) *
          p_rest ^ (m - ∑ i : Fin k, c i) * ∏ i : Fin k, (p i) ^ (c i))
      else 0 := by
    intro m
    -- Classify each `u j` (`j : Fin m`) into `Option (Fin k)`
    let cls (x : Fin d → ℝ) : Option (Fin k) :=
      if h : ∃ i : Fin k, cellShift z x ∈ A i then some h.choose else none
    have hcls_some : ∀ (x : Fin d → ℝ) (i : Fin k), cls x = some i ↔ cellShift z x ∈ A i := by
      intro x i
      simp only [cls]
      split_ifs with h
      · simp only [Option.some.injEq]
        constructor
        · rintro rfl; exact h.choose_spec
        · intro hi
          by_contra hne
          exact Set.disjoint_left.1 (hdisj hne) h.choose_spec hi
      · simp only [reduceCtorEq, false_iff]
        intro hi; exact h ⟨i, hi⟩
    have hcls_none : ∀ (x : Fin d → ℝ), cls x = none ↔ ∀ i : Fin k, cellShift z x ∉ A i := by
      intro x
      simp only [cls]
      split_ifs with h
      · simp only [reduceCtorEq, false_iff, not_forall, not_not]; exact h
      · simp only [true_iff]; push_neg at h; exact h
    letI : MeasurableSpace (Option (Fin k)) := ⊤
    haveI : DiscreteMeasurableSpace (Option (Fin k)) := ⟨fun _ => trivial⟩
    have hcls_meas : Measurable cls := by
      refine measurable_to_countable' fun o => ?_
      cases o with
      | some i =>
        have heq : cls ⁻¹' {some i} = cellShift z ⁻¹' A i := by ext x; exact hcls_some x i
        rw [heq]
        have hsh : Measurable (cellShift z) := by
          have hadd : cellShift z = fun x : Fin d → ℝ => x + (fun a => (z a : ℝ)) := by
            funext x a; simp [cellShift, add_comm]
          rw [hadd]; exact measurable_id.add measurable_const
        exact hmeas i |>.preimage hsh
      | none =>
        have heq : cls ⁻¹' {none} = (⋃ i : Fin k, cellShift z ⁻¹' A i)ᶜ := by
          ext x; simp [hcls_none]
        rw [heq]
        have hsh : Measurable (cellShift z) := by
          have hadd : cellShift z = fun x : Fin d → ℝ => x + (fun a => (z a : ℝ)) := by
            funext x a; simp [cellShift, add_comm]
          rw [hadd]; exact measurable_id.add measurable_const
        exact (MeasurableSet.iUnion fun i => (hmeas i).preimage hsh).compl
    have hcls_prob : ∀ o : Option (Fin k),
        unitCubeMeasure d (cls ⁻¹' {o}) =
          ENNReal.ofReal (match o with | some i => p i | none => p_rest) := by
      intro o
      cases o with
      | some i =>
        have heq : cls ⁻¹' {some i} = cellShift z ⁻¹' A i := by ext x; exact hcls_some x i
        rw [heq, unitCubeMeasure_preimage_cellShift z (hmeas i),
          ENNReal.ofReal_toReal (hvol_fin i)]
      | none =>
        have heq : cls ⁻¹' {none} = (⋃ i : Fin k, cellShift z ⁻¹' A i)ᶜ := by
          ext x; simp [hcls_none]
        have hdisj_pre : Pairwise fun i j : Fin k =>
            Disjoint (cellShift z ⁻¹' A i) (cellShift z ⁻¹' A j) :=
          fun i j hij => (hdisj hij).preimage _
        have hsh : Measurable (cellShift z) := by
          have hadd : cellShift z = fun x : Fin d → ℝ => x + (fun a => (z a : ℝ)) := by
            funext x a; simp [cellShift, add_comm]
          rw [hadd]; exact measurable_id.add measurable_const
        have hu_meas : MeasurableSet (⋃ i : Fin k, cellShift z ⁻¹' A i) :=
          MeasurableSet.iUnion fun i => (hmeas i).preimage hsh
        rw [heq, measure_compl hu_meas (measure_ne_top _ _), measure_univ,
          measure_iUnion hdisj_pre (fun i => (hmeas i).preimage hsh), tsum_fintype]
        simp_rw [unitCubeMeasure_preimage_cellShift z (hmeas _)]
        have hsum_eq : ∑ i : Fin k, volume (A i ∩ unitCell z) =
            ENNReal.ofReal (∑ i : Fin k, p i) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hp_nonneg i)]
          refine Finset.sum_congr rfl fun i _ => (ENNReal.ofReal_toReal (hvol_fin i)).symm
        rw [hsum_eq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Finset.sum_nonneg fun i _ => hp_nonneg i)]
    -- Partition the event by the assignment `f : Fin m → Option (Fin k)` given by `j ↦ cls (u j)`
    let good : Finset (Fin m → Option (Fin k)) :=
      Finset.univ.filter fun f =>
        ∀ i : Fin k, (Finset.univ.filter fun j : Fin m => f j = some i).card = c i
    have hevent : Prod.mk m ⁻¹' (cellVec ⁻¹' {c}) =
        ⋃ f ∈ good, {u : ℕ → Fin d → ℝ | ∀ j : Fin m, cls (u j.1) = f j} := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_setOf_eq, good, Finset.mem_filter,
        Finset.mem_univ, true_and, cellVec]
      constructor
      · intro hc_eq
        refine ⟨fun j => cls (u j.1), ?_, fun _ => rfl⟩
        intro i
        have hi := congrFun hc_eq i
        rw [← hi]
        refine Finset.card_bij (fun j _ => j.1) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_filter.2 ⟨Finset.mem_range.2 j.2, (hcls_some (u j.1) i).1 hj⟩
        · intro j₁ _ j₂ _ h; exact Fin.ext h
        · intro j hj
          have h1 := (Finset.mem_filter.1 hj).1
          have h2 := (Finset.mem_filter.1 hj).2
          exact ⟨⟨j, Finset.mem_range.1 h1⟩,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, (hcls_some (u j) i).2 h2⟩, rfl⟩
      · rintro ⟨f, hf, hfu⟩
        funext i
        rw [← hf i]
        refine Finset.card_bij (fun j hj => ⟨j, Finset.mem_range.1 (Finset.mem_filter.1 hj).1⟩) ?_ ?_ ?_
        · intro j hj
          have h2 := (Finset.mem_filter.1 hj).2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
          rw [← hfu ⟨j, Finset.mem_range.1 (Finset.mem_filter.1 hj).1⟩]
          exact (hcls_some (u j) i).2 h2
        · intro j₁ _ j₂ _ h; exact congrArg Fin.val h
        · intro j hj
          have h2 := (Finset.mem_filter.1 hj).2
          refine ⟨j.1, Finset.mem_filter.2 ⟨Finset.mem_range.2 j.2, ?_⟩, rfl⟩
          exact (hcls_some (u j.1) i).1 ((hfu j).trans h2)
    rw [hevent, measure_biUnion_finset]
    · -- Compute measure of `{u | ∀ j : Fin m, cls (u j.1) = f j}` via `infinitePi`!
      have hterm : ∀ f ∈ good,
          μ_pts {u : ℕ → Fin d → ℝ | ∀ j : Fin m, cls (u j.1) = f j} =
          ENNReal.ofReal (p_rest ^ (m - ∑ i : Fin k, c i) * ∏ i : Fin k, (p i) ^ (c i)) := by
        intro f hf
        have hfc := (Finset.mem_filter.1 hf).2
        -- Express as a finite cylinder in `Measure.infinitePi` over `Finset.range m`
        let S_cyl : ℕ → Set (Fin d → ℝ) := fun j =>
          if h : j < m then cls ⁻¹' {f ⟨j, h⟩} else Set.univ
        have hcyl_eq : {u : ℕ → Fin d → ℝ | ∀ j : Fin m, cls (u j.1) = f j} =
            Set.pi (Finset.range m : Set ℕ) S_cyl := by
          ext u
          simp only [mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_range, S_cyl]
          constructor
          · intro h j hj
            simp only [hj, ↓reduceDIte, mem_preimage, mem_singleton_iff]
            exact h ⟨j, hj⟩
          · intro h j
            have := h j.1 j.2
            simpa [j.2] using this
        rw [hcyl_eq]
        have hpi := Measure.infinitePi_pi (μ := fun _ : ℕ => unitCubeMeasure d)
          (s := Finset.range m) (t := S_cyl) (fun j _ => by
            simp only [S_cyl]
            split_ifs
            · exact hcls_meas (measurableSet_singleton _)
            · exact MeasurableSet.univ)
        rw [hpi]
        -- Reindex `∏ j ∈ range m` to `∏ j : Fin m`
        have hprod_fin : ∏ j ∈ Finset.range m, unitCubeMeasure d (S_cyl j) =
            ∏ j : Fin m, unitCubeMeasure d (cls ⁻¹' {f j}) := by
          refine Finset.prod_bij (fun (j : ℕ) (hj : j ∈ Finset.range m) =>
            (⟨j, Finset.mem_range.1 hj⟩ : Fin m)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro _ _ _ _ h; exact congrArg Fin.val h
          · intro j _; exact ⟨j.1, Finset.mem_range.2 j.2, rfl⟩
          · intro j hj; simp [S_cyl, Finset.mem_range.1 hj]
        rw [hprod_fin]
        simp_rw [hcls_prob]
        rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => by cases f j <;> simp [hp_nonneg, hp_rest_nonneg])]
        congr 1
        -- Group factors by `Option (Fin k)`
        have hgroup : ∏ j : Fin m, (match f j with | some i => p i | none => p_rest) =
            (∏ o : Option (Fin k),
              (match o with | some i => p i | none => p_rest) ^
                (Finset.univ.filter fun j : Fin m => f j = o).card) := by
          let val : Option (Fin k) → ℝ := fun o => match o with | some i => p i | none => p_rest
          change ∏ j : Fin m, val (f j) =
            ∏ o : Option (Fin k), val o ^ (Finset.univ.filter fun j : Fin m => f j = o).card
          rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ) (g := f)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.prod_congr rfl fun o _ => ?_
          have hcongr : ∀ j ∈ Finset.univ.filter (fun j : Fin m => f j = o), val (f j) = val o :=
            fun j hj => congrArg val (Finset.mem_filter.1 hj).2
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
        rw [hgroup, Fintype.prod_option]
        -- Count `{j | f j = none}` = `m - ∑ i, c i`
        have hnone_card : (Finset.univ.filter fun j : Fin m => f j = none).card =
            m - ∑ i : Fin k, c i := by
          have htot : m = (Finset.univ.filter fun j : Fin m => f j = none).card +
              ∑ i : Fin k, (Finset.univ.filter fun j : Fin m => f j = some i).card := by
            have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)
            rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_option] at this
            exact this
          simp_rw [hfc] at htot
          omega
        rw [hnone_card]
        congr 1
        refine Finset.prod_congr rfl fun i _ => by rw [hfc i]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      split_ifs with hle
      · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          card_assignments_option_fin k m c hle]
        ring_nf
      · have hgood_emp : good = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro f hf
          have hfc := (Finset.mem_filter.1 hf).2
          have htot : ∑ i : Fin k, c i ≤ m := by
            have := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
              (fun _ _ => Finset.mem_univ _)
            rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_option] at this
            simp_rw [hfc] at this
            omega
          exact hle htot
        simp [hgood_emp]
    · intro f₁ _ f₂ _ hne
      change Disjoint _ _
      rw [Set.disjoint_left]
      intro u hu₁ hu₂
      exact hne (funext fun j => (hu₁ j).symm.trans (hu₂ j))
    · intro f _
      have heq_inter : {u : ℕ → Fin d → ℝ | ∀ j : Fin m, cls (u j.1) = f j} =
          ⋂ j : Fin m, (fun u : ℕ → Fin d → ℝ => cls (u j.1)) ⁻¹' {f j} := by
        ext u; simp
      rw [heq_inter]
      exact MeasurableSet.iInter fun j : Fin m =>
        (hcls_meas.comp (measurable_pi_apply j.1)) (measurableSet_singleton _)
  simp_rw [hslice]
  -- Evaluate the `lintegral` against `poissonMeasure ρ`
  rw [poissonMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac]
  -- Reindex `m = S + r` where `S = ∑ i, c i`
  let S : ℕ := ∑ i : Fin k, c i
  have hshift :
      (∑' m : ℕ, ENNReal.ofReal (Real.exp (-↑ρ) * (↑ρ : ℝ) ^ m / (m.factorial : ℝ)) *
        if S ≤ m then
          ENNReal.ofReal (((m.factorial : ℝ) /
            (((m - S).factorial : ℝ) * ∏ i : Fin k, ((c i).factorial : ℝ))) *
            p_rest ^ (m - S) * ∏ i : Fin k, (p i) ^ (c i))
        else 0) =
      ∑' r : ℕ, ENNReal.ofReal (Real.exp (-↑ρ) * ((↑ρ : ℝ) * p_rest) ^ r / (r.factorial : ℝ)) *
        ENNReal.ofReal (∏ i : Fin k, (((ρ : ℝ) * p i) ^ (c i) / ((c i).factorial : ℝ))) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun r => S + r.1) ?_ ?_ ?_
    · intro r₁ r₂ h; exact Subtype.ext (Nat.add_left_cancel h)
    · intro m hm
      simp only [Function.mem_support, ne_eq] at hm
      have hle : S ≤ m := by
        by_contra hlt
        simp [hlt] at hm
      refine ⟨⟨m - S, ?_⟩, Nat.add_sub_of_le hle⟩
      simp only [Function.mem_support, ne_eq]
      intro h0
      apply hm
      have hterm_eq :
          ENNReal.ofReal (Real.exp (-↑ρ) * (↑ρ : ℝ) ^ m / (m.factorial : ℝ)) *
            (if S ≤ m then
              ENNReal.ofReal (((m.factorial : ℝ) /
                (((m - S).factorial : ℝ) * ∏ i : Fin k, ((c i).factorial : ℝ))) *
                p_rest ^ (m - S) * ∏ i : Fin k, (p i) ^ (c i))
            else 0) =
          ENNReal.ofReal (Real.exp (-↑ρ) * ((↑ρ : ℝ) * p_rest) ^ (m - S) / ((m - S).factorial : ℝ)) *
            ENNReal.ofReal (∏ i : Fin k, (((ρ : ℝ) * p i) ^ (c i) / ((c i).factorial : ℝ))) := by
        simp only [hle, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hr_ne : ((m - S).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hprod_ne : (∏ i : Fin k, ((c i).factorial : ℝ)) ≠ 0 :=
          Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
        have hpow_split : (ρ : ℝ) ^ m = (∏ i : Fin k, (ρ : ℝ) ^ (c i)) * (ρ : ℝ) ^ (m - S) := by
          rw [Finset.prod_pow_eq_pow_sum, ← pow_add, Nat.add_sub_of_le hle]
        have hprod_eq : ∏ i : Fin k, (((ρ : ℝ) * p i) ^ (c i) / ((c i).factorial : ℝ)) =
            ((∏ i : Fin k, (ρ : ℝ) ^ (c i)) * (∏ i : Fin k, (p i) ^ (c i))) /
              (∏ i : Fin k, ((c i).factorial : ℝ)) := by
          rw [Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun i _ => mul_pow _ _ _
        rw [hpow_split, hprod_eq, mul_pow]
        field_simp [hm_ne, hr_ne, hprod_ne]
      rw [hterm_eq, h0]
    · intro r
      set r' : ℕ := r.1
      simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hm_ne : (((S + r').factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hr_ne : (r'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hprod_ne : (∏ i : Fin k, ((c i).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      have hpow_split : (ρ : ℝ) ^ (S + r') = (∏ i : Fin k, (ρ : ℝ) ^ (c i)) * (ρ : ℝ) ^ r' := by
        rw [pow_add, Finset.prod_pow_eq_pow_sum]
      have hprod_eq : ∏ i : Fin k, (((ρ : ℝ) * p i) ^ (c i) / ((c i).factorial : ℝ)) =
          ((∏ i : Fin k, (ρ : ℝ) ^ (c i)) * (∏ i : Fin k, (p i) ^ (c i))) /
            (∏ i : Fin k, ((c i).factorial : ℝ)) := by
        rw [Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
        congr 1; refine Finset.prod_congr rfl fun i _ => mul_pow _ _ _
      rw [hpow_split, hprod_eq, mul_pow]
      field_simp [hm_ne, hr_ne, hprod_ne]
  have htsum_eq :
      (∑' m : ℕ, ENNReal.ofReal (Real.exp (-↑ρ) * (↑ρ : ℝ) ^ m / (m.factorial : ℝ)) *
        if ∑ i : Fin k, c i ≤ m then
          ENNReal.ofReal (((m.factorial : ℝ) /
            (((m - ∑ i : Fin k, c i).factorial : ℝ) * ∏ i : Fin k, ((c i).factorial : ℝ))) *
            p_rest ^ (m - ∑ i : Fin k, c i) * ∏ i : Fin k, (p i) ^ (c i))
        else 0) =
      ∑' r : ℕ, ENNReal.ofReal (Real.exp (-↑ρ) * ((↑ρ : ℝ) * p_rest) ^ r / (r.factorial : ℝ)) *
        ENNReal.ofReal (∏ i : Fin k, (((ρ : ℝ) * p i) ^ (c i) / ((c i).factorial : ℝ))) := hshift
  simp_rw [smul_eq_mul]
  rw [show (∑' m : ℕ, ENNReal.ofReal (Real.exp (-↑ρ) * (↑ρ : ℝ) ^ m / (m.factorial : ℝ)) *
        if ∑ i : Fin k, c i ≤ m then
          ENNReal.ofReal (((m.factorial : ℝ) /
            (((m - ∑ i : Fin k, c i).factorial : ℝ) * ∏ i : Fin k, ((c i).factorial : ℝ))) *
            p_rest ^ (m - ∑ i : Fin k, c i) * ∏ i : Fin k, (p i) ^ (c i))
        else 0) =
      ∑' r : ℕ, ENNReal.ofReal (Real.exp (-↑ρ) * ((↑ρ : ℝ) * p_rest) ^ r / (r.factorial : ℝ)) *
        ENNReal.ofReal (∏ i : Fin k, (((ρ : ℝ) * p i) ^ (c i) / ((c i).factorial : ℝ))) from htsum_eq]
  rw [ENNReal.tsum_mul_right]
  have hexp_sum :
      (∑' r : ℕ, ENNReal.ofReal (Real.exp (-↑ρ) * ((↑ρ : ℝ) * p_rest) ^ r / (r.factorial : ℝ))) =
      ENNReal.ofReal (Real.exp (-↑ρ) * Real.exp ((ρ : ℝ) * p_rest)) := by
    have hhas : HasSum (fun r : ℕ => Real.exp (-↑ρ) * ((↑ρ : ℝ) * p_rest) ^ r / (r.factorial : ℝ))
        (Real.exp (-↑ρ) * Real.exp ((ρ : ℝ) * p_rest)) := by
      have h1 := (NormedSpace.expSeries_div_hasSum_exp ((ρ : ℝ) * p_rest)).mul_left
        (Real.exp (-↑ρ))
      rw [← Real.exp_eq_exp_ℝ] at h1
      convert h1 using 1
      ext r; ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r => by positivity) hhas.summable, hhas.tsum_eq]
  rw [hexp_sum, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
  congr 1
  have hexp_prod : Real.exp (-↑ρ) * Real.exp ((ρ : ℝ) * p_rest) =
      ∏ i : Fin k, Real.exp (-((ρ : ℝ) * p i)) := by
    rw [← Real.exp_add, ← Real.exp_sum]
    congr 1
    simp only [p_rest, Finset.sum_neg_distrib, ← Finset.mul_sum]
    ring
  rw [hexp_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => by ring

/-! ## 4. Finite and countable sums of independent Poisson vectors and **C7** -/

/-- Sum of `cellCount` over a finite set `F` of cells has joint independent Poisson law. -/
lemma finset_sum_cellCount_hasLaw {d k : ℕ} (ρ : ℝ≥0) (F : Finset (Fin d → ℤ))
    (A : Fin k → Set (Fin d → ℝ)) (hmeas : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) :
    HasLaw (fun ω : PPPSpace d => fun i : Fin k => ∑ z ∈ F, cellCount z (A i) ω)
      (Measure.pi fun i : Fin k =>
        poissonMeasure (∑ z ∈ F, ρ * (volume (A i ∩ unitCell z)).toNNReal))
      (pppMeasure d ρ) := by
  induction F using Finset.induction_on with
  | empty =>
    have hconst : (fun (_ : PPPSpace d) (_ : Fin k) => (0 : ℕ)) = fun _ => 0 := rfl
    simp only [Finset.sum_empty]
    refine ⟨measurable_const.aemeasurable, ?_⟩
    apply Measure.ext_of_singleton
    intro c
    rw [Measure.map_apply measurable_const (measurableSet_singleton c)]
    have hsing : ({c} : Set (Fin k → ℕ)) = Set.pi Set.univ fun i => {c i} := by
      ext f; simp [funext_iff]
    rw [hsing, Measure.pi_pi]
    by_cases hc : c = 0
    · subst hc
      simp only [Set.mem_singleton_iff, Pi.zero_apply]
      have hpre : (fun (_ : PPPSpace d) (_ : Fin k) => (0 : ℕ)) ⁻¹'
          Set.pi Set.univ (fun _ : Fin k => ({0} : Set ℕ)) = Set.univ := by
        ext ω; simp
      rw [hpre, measure_univ]
      symm
      exact Finset.prod_eq_one fun i _ => by simp [poissonMeasure_singleton]
    · have hpre : (fun (_ : PPPSpace d) (_ : Fin k) => (0 : ℕ)) ⁻¹'
          Set.pi Set.univ (fun i : Fin k => ({c i} : Set ℕ)) = ∅ := by
        ext ω
        simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_singleton_iff,
          mem_empty_iff_false, iff_false]
        intro h
        exact hc (funext fun i => (h i).symm)
      rw [hpre, measure_empty]
      obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
        by_contra h; push Not at h; exact hc (funext h)
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [poissonMeasure_singleton, hi])
  | @insert z₀ F hz₀ ih =>
    -- Split `∑ z ∈ insert z₀ F = cellCount z₀ + ∑ z ∈ F` using independence of `ω z₀` and `(ω z)_{z ∈ F}`!
    let X : PPPSpace d → Fin k → ℕ := fun ω i => cellCount z₀ (A i) ω
    let Y : PPPSpace d → Fin k → ℕ := fun ω i => ∑ z ∈ F, cellCount z (A i) ω
    have hX_law := cellCount_joint_hasLaw ρ z₀ A hmeas hdisj
    have hX_meas : Measurable X := measurable_pi_iff.2 fun i => cellCount_measurable z₀ (hmeas i)
    have hY_meas : Measurable Y :=
      measurable_pi_iff.2 fun i => Finset.measurable_sum _ fun z _ => cellCount_measurable z (hmeas i)
    have hXY_eq : (fun ω : PPPSpace d => fun i : Fin k => ∑ z ∈ insert z₀ F, cellCount z (A i) ω) =
        fun ω => X ω + Y ω := by
      funext ω i; simp [X, Y, Finset.sum_insert hz₀]
    rw [hXY_eq]
    -- Show `IndepFun X Y (pppMeasure d ρ)` because `X` depends only on `{z₀}` and `Y` only on `F` (`z₀ ∉ F`)!
    have hind : IndepFun X Y (pppMeasure d ρ) := by
      have hcoord : iIndepFun (fun (z : Fin d → ℤ) (ω : PPPSpace d) => ω z) (pppMeasure d ρ) :=
        iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
      have hdisj_set : Disjoint ({z₀} : Finset (Fin d → ℤ)) F :=
        Finset.disjoint_singleton_left.2 hz₀
      have hfin_ind := hcoord.indepFun_finset ({z₀} : Finset (Fin d → ℤ)) F hdisj_set
        (fun z => (measurable_pi_apply z))
      let fX : ((z : ({z₀} : Finset (Fin d → ℤ))) → ℕ × (ℕ → Fin d → ℝ)) → Fin k → ℕ := fun g i =>
        ((Finset.range (g ⟨z₀, Finset.mem_singleton_self z₀⟩).1).filter fun j =>
          cellShift z₀ ((g ⟨z₀, Finset.mem_singleton_self z₀⟩).2 j) ∈ A i).card
      let fY : ((z : (F : Finset (Fin d → ℤ))) → ℕ × (ℕ → Fin d → ℝ)) → Fin k → ℕ := fun g i =>
        ∑ z : F, ((Finset.range (g z).1).filter fun j => cellShift z.1 ((g z).2 j) ∈ A i).card
      have hfX_meas : Measurable fX := by
        refine measurable_pi_iff.2 fun i => ?_
        have hcomp : (fun g : ((z : ({z₀} : Finset (Fin d → ℤ))) → ℕ × (ℕ → Fin d → ℝ)) => fX g i) =
            (fun p : ℕ × (ℕ → Fin d → ℝ) =>
              ((Finset.range p.1).filter fun j => cellShift z₀ (p.2 j) ∈ A i).card) ∘
            (fun g => g ⟨z₀, Finset.mem_singleton_self z₀⟩) := rfl
        rw [hcomp]
        have hproj : Measurable (fun g : ((z : ({z₀} : Finset (Fin d → ℤ))) → ℕ × (ℕ → Fin d → ℝ)) =>
            g ⟨z₀, Finset.mem_singleton_self z₀⟩) :=
          measurable_pi_apply (⟨z₀, Finset.mem_singleton_self z₀⟩ : ({z₀} : Finset (Fin d → ℤ)))
        refine Measurable.comp ?_ hproj
        refine measurable_to_countable' fun m' => ?_
        have hset : (fun p : ℕ × (ℕ → Fin d → ℝ) =>
            ((Finset.range p.1).filter fun j => cellShift z₀ (p.2 j) ∈ A i).card) ⁻¹' {m'} =
            ⋃ m : ℕ, ({p : ℕ × (ℕ → Fin d → ℝ) | p.1 = m} ∩
              {p | (∑ j ∈ Finset.range m, if cellShift z₀ (p.2 j) ∈ A i then (1 : ℕ) else 0) = m'}) := by
          ext p; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
          rw [Finset.card_filter]; exact ⟨fun h => ⟨p.1, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
        rw [hset]
        refine MeasurableSet.iUnion fun m => MeasurableSet.inter
          ((measurableSet_singleton m).preimage measurable_fst) ?_
        refine (measurableSet_singleton m').preimage (Finset.measurable_sum _ fun j _ => ?_)
        have hsh : Measurable (fun p : ℕ × (ℕ → Fin d → ℝ) => cellShift z₀ (p.2 j)) := by
          have hadd : cellShift z₀ = fun x : Fin d → ℝ => x + (fun a => (z₀ a : ℝ)) := by
            funext x a; simp [cellShift, add_comm]
          rw [hadd]
          exact ((measurable_pi_apply j).comp measurable_snd).add measurable_const
        exact Measurable.ite ((hmeas i).preimage hsh) measurable_const measurable_const
      have hfY_meas : Measurable fY := by
        refine measurable_pi_iff.2 fun i => Finset.measurable_sum _ fun z _ => ?_
        have hcomp : (fun g : ((z : (F : Finset (Fin d → ℤ))) → ℕ × (ℕ → Fin d → ℝ)) =>
            ((Finset.range (g z).1).filter fun j => cellShift z.1 ((g z).2 j) ∈ A i).card) =
            (fun p : ℕ × (ℕ → Fin d → ℝ) =>
              ((Finset.range p.1).filter fun j => cellShift z.1 (p.2 j) ∈ A i).card) ∘
            (fun g => g z) := rfl
        rw [hcomp]
        have hproj : Measurable (fun g : ((z : (F : Finset (Fin d → ℤ))) → ℕ × (ℕ → Fin d → ℝ)) => g z) :=
          measurable_pi_apply z
        refine Measurable.comp ?_ hproj
        refine measurable_to_countable' fun m' => ?_
        have hset : (fun p : ℕ × (ℕ → Fin d → ℝ) =>
            ((Finset.range p.1).filter fun j => cellShift z.1 (p.2 j) ∈ A i).card) ⁻¹' {m'} =
            ⋃ m : ℕ, ({p : ℕ × (ℕ → Fin d → ℝ) | p.1 = m} ∩
              {p | (∑ j ∈ Finset.range m, if cellShift z.1 (p.2 j) ∈ A i then (1 : ℕ) else 0) = m'}) := by
          ext p; simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
          rw [Finset.card_filter]; exact ⟨fun h => ⟨p.1, rfl, h⟩, fun ⟨m, hm, h⟩ => hm ▸ h⟩
        rw [hset]
        refine MeasurableSet.iUnion fun m => MeasurableSet.inter
          ((measurableSet_singleton m).preimage measurable_fst) ?_
        refine (measurableSet_singleton m').preimage (Finset.measurable_sum _ fun j _ => ?_)
        have hsh : Measurable (fun p : ℕ × (ℕ → Fin d → ℝ) => cellShift z.1 (p.2 j)) := by
          have hadd : cellShift z.1 = fun x : Fin d → ℝ => x + (fun a => (z.1 a : ℝ)) := by
            funext x a; simp [cellShift, add_comm]
          rw [hadd]
          exact ((measurable_pi_apply j).comp measurable_snd).add measurable_const
        exact Measurable.ite ((hmeas i).preimage hsh) measurable_const measurable_const
      have hX_eq : X = fX ∘ (fun ω (z : ({z₀} : Finset (Fin d → ℤ))) => ω z.1) := rfl
      have hY_eq : Y = fY ∘ (fun ω (z : (F : Finset (Fin d → ℤ))) => ω z.1) := by
        funext ω i; simp only [Function.comp_apply, Y, fY, cellCount]
        exact (Finset.sum_coe_sort F (fun z => ((Finset.range (ω z).1).filter fun j => cellShift z ((ω z).2 j) ∈ A i).card)).symm
      rw [hX_eq, hY_eq]
      exact hfin_ind.comp hfX_meas hfY_meas
    -- Now compute the law of `X + Y` directly from `IndepFun X Y` and `poissonMeasure_conv_poissonMeasure`!
    refine ⟨(hX_meas.add hY_meas).aemeasurable, ?_⟩
    have hmap_add : (pppMeasure d ρ).map (fun ω => X ω + Y ω) =
        ((pppMeasure d ρ).map X).conv ((pppMeasure d ρ).map Y) := by
      have hprod := (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable).1 hind
      rw [Measure.conv, ← hprod, Measure.map_map measurable_add (hX_meas.prodMk hY_meas)]
      rfl
    rw [hmap_add, hX_law.map_eq, ih.map_eq]
    -- Check on singletons `c : Fin k → ℕ` that `(pi μ₁).conv (pi μ₂) = pi (μ₁ * μ₂)`!
    apply Measure.ext_of_singleton
    intro c
    let r₁ : Fin k → ℝ≥0 := fun i => ρ * (volume (A i ∩ unitCell z₀)).toNNReal
    let r₂ : Fin k → ℝ≥0 := fun i => ∑ z ∈ F, ρ * (volume (A i ∩ unitCell z)).toNNReal
    have hr_ins : ∀ i, ∑ z ∈ insert z₀ F, ρ * (volume (A i ∩ unitCell z)).toNNReal = r₁ i + r₂ i :=
      fun i => Finset.sum_insert hz₀
    simp_rw [hr_ins]
    let sw : (Fin k → ℕ × ℕ) ≃ᵐ (Fin k → ℕ) × (Fin k → ℕ) :=
      { toFun := fun g => (fun i => (g i).1, fun i => (g i).2)
        invFun := fun p i => (p.1 i, p.2 i)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        measurable_toFun :=
          (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i))
        measurable_invFun := measurable_pi_iff.2 fun i =>
          ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd) }
    have hmp_sw : MeasurePreserving sw
        (Measure.pi fun i : Fin k => (poissonMeasure (r₁ i)).prod (poissonMeasure (r₂ i)))
        ((Measure.pi fun i : Fin k => poissonMeasure (r₁ i)).prod
          (Measure.pi fun i : Fin k => poissonMeasure (r₂ i))) := by
      refine ⟨sw.measurable, ?_⟩
      apply Measure.ext_of_singleton
      intro ⟨a, b⟩
      rw [Measure.map_apply sw.measurable (measurableSet_singleton (a, b))]
      have hpre : sw ⁻¹' {(a, b)} = Set.pi Set.univ fun i => {(a i, b i)} := by
        ext g
        simp only [sw, mem_preimage, mem_singleton_iff, Set.mem_pi, mem_univ, true_implies,
          funext_iff, Prod.ext_iff]
        exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
      have hsing_a : ({a} : Set (Fin k → ℕ)) = Set.pi Set.univ fun i => {a i} := by
        ext f; simp [funext_iff]
      have hsing_b : ({b} : Set (Fin k → ℕ)) = Set.pi Set.univ fun i => {b i} := by
        ext f; simp [funext_iff]
      rw [hpre, Measure.pi_pi, ← Set.singleton_prod_singleton, Measure.prod_prod,
        hsing_a, hsing_b, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Set.singleton_prod_singleton, Measure.prod_prod]
    rw [Measure.conv, ← hmp_sw.map_eq, Measure.map_map measurable_add sw.measurable]
    have hadd_sw : (fun p : (Fin k → ℕ) × (Fin k → ℕ) => p.1 + p.2) ∘ sw =
        fun g : Fin k → ℕ × ℕ => fun i : Fin k => (g i).1 + (g i).2 := rfl
    have hmeas_add_g : Measurable (fun g : Fin k → ℕ × ℕ => fun i : Fin k => (g i).1 + (g i).2) :=
      measurable_pi_iff.2 fun i =>
        (measurable_fst.comp (measurable_pi_apply i)).add (measurable_snd.comp (measurable_pi_apply i))
    rw [hadd_sw, Measure.map_apply hmeas_add_g (measurableSet_singleton c)]
    have hpre_c : (fun g : Fin k → ℕ × ℕ => fun i : Fin k => (g i).1 + (g i).2) ⁻¹' {c} =
        Set.pi Set.univ fun i : Fin k => {p : ℕ × ℕ | p.1 + p.2 = c i} := by
      ext g; simp [funext_iff]
    have hsing_c : ({c} : Set (Fin k → ℕ)) = Set.pi Set.univ fun i => {c i} := by
      ext f; simp [funext_iff]
    rw [hpre_c, Measure.pi_pi, hsing_c, Measure.pi_pi]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← poissonMeasure_conv_poissonMeasure (r₁ i) (r₂ i), Measure.conv,
      Measure.map_apply measurable_add (measurableSet_singleton (c i))]
    rfl

lemma lintegral_poissonMeasure_id (r : ℝ≥0) :
    ∫⁻ n : ℕ, (n : ℝ≥0∞) ∂(poissonMeasure r) = (r : ℝ≥0∞) := by
  rw [poissonMeasure, lintegral_sum_measure]
  simp_rw [lintegral_smul_measure, lintegral_dirac]
  have hshift :
      (∑' n : ℕ, ENNReal.ofReal (Real.exp (-↑r) * (↑r : ℝ) ^ n / (n.factorial : ℝ)) * (n : ℝ≥0∞)) =
      ∑' n : ℕ, (r : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-↑r) * (↑r : ℝ) ^ n / (n.factorial : ℝ)) := by
    refine tsum_eq_tsum_of_ne_zero_bij (fun n => n.1 + 1) ?_ ?_ ?_
    · intro a b h; exact Subtype.ext (Nat.succ.inj h)
    · intro m hm
      simp only [Function.mem_support, ne_eq] at hm
      cases m with
      | zero => simp at hm
      | succ n =>
        refine ⟨⟨n, ?_⟩, rfl⟩
        simp only [Function.mem_support, ne_eq]
        intro h0
        apply hm
        have hstep :
            ENNReal.ofReal (Real.exp (-↑r) * (↑r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
              ((n + 1 : ℕ) : ℝ≥0∞) =
            (r : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-↑r) * (↑r : ℝ) ^ n / (n.factorial : ℝ)) := by
          rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]
          congr 1
          rw [Nat.factorial_succ, pow_succ]
          push_cast
          have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
          have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
          field_simp [hn1, hnf]
        rw [hstep, h0]
    · intro n
      set n' : ℕ := n.1
      rw [← ENNReal.ofReal_natCast (n' + 1), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]
      congr 1
      rw [Nat.factorial_succ, pow_succ]
      push_cast
      have hn1 : ((n' : ℝ) + 1) ≠ 0 := by positivity
      have hnf : (n'.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      field_simp [hn1, hnf]
  simp_rw [smul_eq_mul]
  rw [hshift, ENNReal.tsum_mul_left]
  have h1 : (∑' n : ℕ, ENNReal.ofReal (Real.exp (-↑r) * (↑r : ℝ) ^ n / (n.factorial : ℝ))) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (hasSum_one_poissonMeasure r).summable, (hasSum_one_poissonMeasure r).tsum_eq,
      ENNReal.ofReal_one]
  rw [h1, mul_one]

/-- **C7 (Homogeneous Poisson point process characterization of `pppMeasure`).** -/
theorem pppMeasure_is_homogeneous_ppp {d : ℕ} (hd : 1 ≤ d) (ρ : ℝ≥0) {k : ℕ}
    (A : Fin k → Set (Fin d → ℝ)) (hmeas : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, volume (A i) ≠ ⊤) (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) :
    (∀ i : Fin k,
      HasLaw (fun ω : PPPSpace d => (pppPoints ω ∩ A i).ncard)
        (poissonMeasure (ρ * (volume (A i)).toNNReal))
        (pppMeasure d ρ)) ∧
    iIndepFun
      (fun (i : Fin k) (ω : PPPSpace d) => (pppPoints ω ∩ A i).ncard)
      (pppMeasure d ρ) := by
  -- Define total count `N i ω = ∑' z, cellCount z (A i) ω` (a.s. finite support and equals `(pppPoints ω ∩ A i).ncard`)
  let N : Fin k → PPPSpace d → ℕ := fun i ω => ∑' z : Fin d → ℤ, cellCount z (A i) ω
  -- Exhaust `Fin d → ℤ` by boxes `B m = [-m, m]^d`
  let B (m : ℕ) : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d => Finset.Icc (-(m : ℤ)) (m : ℤ)
  have hB_cover : ∀ z : Fin d → ℤ, ∃ m : ℕ, z ∈ B m := by
    intro z
    let M : ℕ := Finset.univ.sup (fun b : Fin d => (z b).natAbs)
    refine ⟨M, ?_⟩
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc]
    intro a
    have hle : (z a).natAbs ≤ M := Finset.le_sup (f := fun b : Fin d => (z b).natAbs) (Finset.mem_univ a)
    have hle_z : ((z a).natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.2 hle
    have habs : |z a| ≤ (M : ℤ) := by rwa [← Int.natCast_natAbs]
    exact abs_le.1 habs
  have hB_mono : Monotone B := by
    intro m₁ m₂ hm z hz
    simp only [B, Fintype.mem_piFinset, Finset.mem_Icc] at hz ⊢
    intro a
    exact ⟨le_trans (by omega) (hz a).1, le_trans (hz a).2 (by omega)⟩
  -- For each `i`, `∑' z, volume (A i ∩ unitCell z) = volume (A i)`
  have hvol_sum : ∀ i : Fin k,
      HasSum (fun z : Fin d → ℤ => (volume (A i ∩ unitCell z)).toNNReal)
        (volume (A i)).toNNReal := by
    intro i
    have hvol_cell : ∀ z : Fin d → ℤ, volume (unitCell z) = 1 := fun z => by
      unfold unitCell; rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Ico]
    have hfin_z : ∀ z : Fin d → ℤ, volume (A i ∩ unitCell z) ≠ ⊤ := fun z =>
      ne_top_of_le_ne_top (by rw [hvol_cell z]; exact ENNReal.one_ne_top)
        (measure_mono inter_subset_right)
    have hdisj_z : Pairwise fun z₁ z₂ : Fin d → ℤ =>
        Disjoint (A i ∩ unitCell z₁) (A i ∩ unitCell z₂) :=
      fun z₁ z₂ hne => (unitCell_pairwise_disjoint hne).mono inter_subset_right inter_subset_right
    have hunion : (⋃ z : Fin d → ℤ, A i ∩ unitCell z) = A i := by
      rw [← Set.inter_iUnion, iUnion_unitCell, Set.inter_univ]
    have htsum_enn : ∑' z : Fin d → ℤ, volume (A i ∩ unitCell z) = volume (A i) := by
      rw [← measure_iUnion hdisj_z (fun z => (hmeas i).inter (unitCell_measurable z)), hunion]
    have hsum_enn : HasSum (fun z : Fin d → ℤ => volume (A i ∩ unitCell z)) (volume (A i)) :=
      htsum_enn ▸ ENNReal.summable.hasSum
    have hconv : ∀ z : Fin d → ℤ, ((volume (A i ∩ unitCell z)).toNNReal : ℝ≥0∞) = volume (A i ∩ unitCell z) :=
      fun z => ENNReal.coe_toNNReal (hfin_z z)
    rw [← ENNReal.hasSum_coe]
    simpa [hconv, ENNReal.coe_toNNReal (hfin i)] using hsum_enn
  -- Expected total count in `A i` is `ρ * volume (A i) < ∞`, so a.s. only finitely many `z` have `cellCount z (A i) ω ≠ 0`
  have h_ae_fin : ∀ i : Fin k, ∀ᵐ ω ∂(pppMeasure d ρ),
      (Function.support fun z : Fin d → ℤ => cellCount z (A i) ω).Finite := by
    intro i
    -- Show `∫⁻ ω, ∑' z, (cellCount z (A i) ω : ℝ≥0∞) < ⊤`!
    have hlint_z : ∀ z : Fin d → ℤ,
        ∫⁻ ω, (cellCount z (A i) ω : ℝ≥0∞) ∂(pppMeasure d ρ) =
        (ρ : ℝ≥0∞) * volume (A i ∩ unitCell z) := by
      intro z
      have hlaw1 : HasLaw (fun ω : PPPSpace d => cellCount z (A i) ω)
          (poissonMeasure (ρ * (volume (A i ∩ unitCell z)).toNNReal)) (pppMeasure d ρ) := by
        have hjoint := cellCount_joint_hasLaw ρ z A hmeas hdisj
        have heval : MeasurePreserving (fun f : Fin k → ℕ => f i)
            (Measure.pi fun j => poissonMeasure (ρ * (volume (A j ∩ unitCell z)).toNNReal))
            (poissonMeasure (ρ * (volume (A i ∩ unitCell z)).toNNReal)) :=
          measurePreserving_eval _ i
        exact ⟨(cellCount_measurable z (hmeas i)).aemeasurable, by
          have : (fun ω : PPPSpace d => cellCount z (A i) ω) =
              (fun f : Fin k → ℕ => f i) ∘ (fun ω j => cellCount z (A j) ω) := rfl
          rw [this, ← Measure.map_map (measurable_pi_apply i)
            (measurable_pi_iff.2 fun j => cellCount_measurable z (hmeas j)),
            hjoint.map_eq, heval.map_eq]⟩
      rw [← lintegral_map (f := fun n : ℕ => (n : ℝ≥0∞)) measurable_from_top
        (cellCount_measurable z (hmeas i)), hlaw1.map_eq]
      let r := ρ * (volume (A i ∩ unitCell z)).toNNReal
      have hvol_cell : volume (unitCell z) = 1 := by
        unfold unitCell; rw [MeasureTheory.volume_pi_pi]; simp [Real.volume_Ico]
      have hfin_z : volume (A i ∩ unitCell z) ≠ ⊤ :=
        ne_top_of_le_ne_top (by rw [hvol_cell]; exact ENNReal.one_ne_top)
          (measure_mono inter_subset_right)
      have hconv : ∫⁻ x : ℕ, (x : ℝ≥0∞) ∂(poissonMeasure r) = (r : ℝ≥0∞) :=
        lintegral_poissonMeasure_id r
      simpa [r, ENNReal.coe_mul, ENNReal.coe_toNNReal hfin_z] using hconv
    have hsum_lint : ∫⁻ ω, (∑' z : Fin d → ℤ, (cellCount z (A i) ω : ℝ≥0∞)) ∂(pppMeasure d ρ) < ⊤ := by
      rw [lintegral_tsum (f := fun z ω => (cellCount z (A i) ω : ℝ≥0∞))
        (fun z => (measurable_from_top.comp (cellCount_measurable z (hmeas i))).aemeasurable)]
      simp_rw [hlint_z]
      rw [ENNReal.tsum_mul_left]
      have htsum_v : ∑' z : Fin d → ℤ, volume (A i ∩ unitCell z) = volume (A i) := by
        have hdisj_z : Pairwise fun z₁ z₂ : Fin d → ℤ =>
            Disjoint (A i ∩ unitCell z₁) (A i ∩ unitCell z₂) :=
          fun z₁ z₂ hne => (unitCell_pairwise_disjoint hne).mono inter_subset_right inter_subset_right
        rw [← measure_iUnion hdisj_z (fun z => (hmeas i).inter (unitCell_measurable z)),
          ← Set.inter_iUnion, iUnion_unitCell, Set.inter_univ]
      rw [htsum_v]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top (lt_top_iff_ne_top.2 (hfin i))
    filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun z =>
      measurable_from_top.comp (cellCount_measurable z (hmeas i))) hsum_lint.ne] with ω hω
    -- If `∑' z, (cellCount z (A i) ω : ℝ≥0∞) < ⊤`, then only finitely many `z` have `cellCount ≥ 1`!
    by_contra hinf
    have hinf_set : (Function.support fun z : Fin d → ℤ => cellCount z (A i) ω).Infinite := hinf
    -- For every `M : ℕ`, there is a finset `F` of size `M` inside the support, so `∑' ≥ M`, contradiction!
    have hge_all : ∀ M : ℕ, (M : ℝ≥0∞) ≤ ∑' z : Fin d → ℤ, (cellCount z (A i) ω : ℝ≥0∞) := by
      intro M
      obtain ⟨F, hFsub, hFcard⟩ := hinf_set.exists_subset_card_eq M
      calc (M : ℝ≥0∞) = ∑ _ ∈ F, (1 : ℝ≥0∞) := by simp [hFcard]
        _ ≤ ∑ z ∈ F, (cellCount z (A i) ω : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hpos : 0 < cellCount z (A i) ω := Nat.pos_of_ne_zero (hFsub hz)
            exact_mod_cast hpos
        _ ≤ ∑' z : Fin d → ℤ, (cellCount z (A i) ω : ℝ≥0∞) := ENNReal.sum_le_tsum F
    have htop : ∑' z : Fin d → ℤ, (cellCount z (A i) ω : ℝ≥0∞) = ⊤ :=
      eq_top_iff.2 (le_of_forall_lt fun b hb => by
        obtain ⟨M, hM⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hb)
        exact lt_of_lt_of_le hM (hge_all M))
    exact hω.ne htop
  -- Hence a.s., `∀ i, (pppPoints ω ∩ A i).ncard = N i ω`, and `N i ω = lim_{m → ∞} ∑ z ∈ B m, cellCount z (A i) ω`
  have hae_eq : ∀ᵐ ω ∂(pppMeasure d ρ),
      (fun i : Fin k => (pppPoints ω ∩ A i).ncard) = (fun i : Fin k => N i ω) := by
    have hall_fin : ∀ᵐ ω ∂(pppMeasure d ρ),
        ∀ i : Fin k, (Function.support fun z : Fin d → ℤ => cellCount z (A i) ω).Finite :=
      ae_all_iff.2 h_ae_fin
    filter_upwards [pppGoodEvent_ae hd ρ, hall_fin] with ω hgood hfinω
    funext i
    exact pppPoints_inter_ncard_eq_tsum hgood (A i) (hfinω i)
  -- Show `N` is measurable and has joint law `Measure.pi (fun i => poissonMeasure (ρ * (volume (A i)).toNNReal))`!
  let S_m (m : ℕ) : PPPSpace d → Fin k → ℕ := fun ω i => ∑ z ∈ B m, cellCount z (A i) ω
  have hS_meas : ∀ m, Measurable (S_m m) := fun m =>
    measurable_pi_iff.2 fun i => Finset.measurable_sum _ fun z _ => cellCount_measurable z (hmeas i)
  -- On the full-measure event `hall_fin`, `S_m m ω` is eventually constant and equal to `fun i => N i ω`!
  have hae_tendsto : ∀ᵐ ω ∂(pppMeasure d ρ),
      ∃ m₀ : ℕ, ∀ m ≥ m₀, S_m m ω = (fun i : Fin k => N i ω) := by
    have hall_fin : ∀ᵐ ω ∂(pppMeasure d ρ),
        ∀ i : Fin k, (Function.support fun z : Fin d → ℤ => cellCount z (A i) ω).Finite :=
      ae_all_iff.2 h_ae_fin
    filter_upwards [hall_fin] with ω hfinω
    let U : Finset (Fin d → ℤ) := Finset.univ.biUnion fun i : Fin k => (hfinω i).toFinset
    have hU : ∃ m₀ : ℕ, U ⊆ B m₀ := by
      refine ⟨U.sup fun z => (hB_cover z).choose, fun z hz => ?_⟩
      exact hB_mono (Finset.le_sup hz) (hB_cover z).choose_spec
    obtain ⟨m₀, hm₀⟩ := hU
    refine ⟨m₀, fun m hm => funext fun i => ?_⟩
    simp only [S_m, N]
    rw [tsum_eq_sum]
    intro z hz
    by_contra hne
    have hzU : z ∈ U := Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, (hfinω i).mem_toFinset.2 hne⟩
    exact hz (hB_mono hm (hm₀ hzU))
  have hN_aemeas : AEMeasurable (fun ω : PPPSpace d => fun i : Fin k => N i ω) (pppMeasure d ρ) := by
    refine aemeasurable_of_tendsto_metrizable_ae atTop (fun m => (hS_meas m).aemeasurable) ?_
    filter_upwards [hae_tendsto] with ω ⟨m₀, hm₀⟩
    exact tendsto_atTop_of_eventually_const (i₀ := m₀) hm₀
  have hjoint_law : HasLaw (fun ω : PPPSpace d => fun i : Fin k => (pppPoints ω ∩ A i).ncard)
      (Measure.pi fun i : Fin k => poissonMeasure (ρ * (volume (A i)).toNNReal))
      (pppMeasure d ρ) := by
    refine HasLaw.congr ?_ hae_eq
    refine ⟨hN_aemeas, ?_⟩
    apply Measure.ext_of_singleton
    intro c
    -- Compute `((pppMeasure d ρ).map N) {c}` as `lim_{m → ∞} P(S_m m = c)` by dominated convergence!
    have hlim_prob : Tendsto (fun m : ℕ => pppMeasure d ρ (S_m m ⁻¹' {c})) atTop
        (𝓝 (pppMeasure d ρ ((fun ω i => N i ω) ⁻¹' {c}))) := by
      -- Indicator functions converge a.e. to `1_{N = c}`, bounded by `1`!
      have hconv_ind : ∀ᵐ ω ∂(pppMeasure d ρ),
          Tendsto (fun m : ℕ => ({c} : Set (Fin k → ℕ)).indicator (fun _ => (1 : ℝ≥0∞)) (S_m m ω))
            atTop (𝓝 (({c} : Set (Fin k → ℕ)).indicator (fun _ => (1 : ℝ≥0∞)) (fun i => N i ω))) := by
        filter_upwards [hae_tendsto] with ω ⟨m₀, hm₀⟩
        exact tendsto_atTop_of_eventually_const (i₀ := m₀) fun m hm => by rw [hm₀ m hm]
      have hl_eq : ∀ m, pppMeasure d ρ (S_m m ⁻¹' {c}) =
          ∫⁻ ω, ({c} : Set (Fin k → ℕ)).indicator (fun _ => (1 : ℝ≥0∞)) (S_m m ω) ∂(pppMeasure d ρ) := by
        intro m
        rw [← lintegral_indicator_one (hS_meas m (measurableSet_singleton c))]
        rfl
      have hl_lim : pppMeasure d ρ ((fun ω i => N i ω) ⁻¹' {c}) =
          ∫⁻ ω, ({c} : Set (Fin k → ℕ)).indicator (fun _ => (1 : ℝ≥0∞)) (fun i => N i ω) ∂(pppMeasure d ρ) := by
        have hnull : NullMeasurableSet ((fun ω i => N i ω) ⁻¹' {c}) (pppMeasure d ρ) :=
          hN_aemeas.nullMeasurable (measurableSet_singleton c)
        rw [← lintegral_indicator_one₀ hnull]
        rfl
      simp_rw [hl_eq]
      rw [hl_lim]
      exact tendsto_lintegral_of_dominated_convergence (fun _ => (1 : ℝ≥0∞))
        (fun m => (measurable_const.indicator (hS_meas m (measurableSet_singleton c))))
        (fun m => ae_of_all _ fun ω => by
          change Set.indicator {c} (fun _ => (1 : ℝ≥0∞)) (S_m m ω) ≤ 1
          by_cases h : S_m m ω ∈ ({c} : Set (Fin k → ℕ))
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_notMem h])
        (by simp)
        hconv_ind
    -- On the other hand, `pppMeasure d ρ (S_m m ⁻¹' {c}) = ∏ i, poisson_pmf(r_m i, c i)`
    have hlim_rhs : Tendsto (fun m : ℕ => pppMeasure d ρ (S_m m ⁻¹' {c})) atTop
        (𝓝 ((Measure.pi fun i : Fin k => poissonMeasure (ρ * (volume (A i)).toNNReal)) {c})) := by
      have hval : ∀ m : ℕ, pppMeasure d ρ (S_m m ⁻¹' {c}) =
          ENNReal.ofReal (∏ i : Fin k,
            (Real.exp (-((∑ z ∈ B m, ρ * (volume (A i ∩ unitCell z)).toNNReal : ℝ≥0) : ℝ)) *
              ((∑ z ∈ B m, ρ * (volume (A i ∩ unitCell z)).toNNReal : ℝ≥0) : ℝ) ^ (c i) /
              ((c i).factorial : ℝ))) := by
        intro m
        have hlaw_m := finset_sum_cellCount_hasLaw ρ (B m) A hmeas hdisj
        rw [← Measure.map_apply (hS_meas m) (measurableSet_singleton c), hlaw_m.map_eq]
        have hsing : ({c} : Set (Fin k → ℕ)) = Set.pi Set.univ fun i => {c i} := by
          ext f; simp [funext_iff]
        rw [hsing, Measure.pi_pi]
        rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
        refine Finset.prod_congr rfl fun i _ => by rw [poissonMeasure_singleton]
      have hrhs_eq : (Measure.pi fun i : Fin k => poissonMeasure (ρ * (volume (A i)).toNNReal)) {c} =
          ENNReal.ofReal (∏ i : Fin k,
            (Real.exp (-((ρ * (volume (A i)).toNNReal : ℝ≥0) : ℝ)) *
              ((ρ * (volume (A i)).toNNReal : ℝ≥0) : ℝ) ^ (c i) / ((c i).factorial : ℝ))) := by
        have hsing : ({c} : Set (Fin k → ℕ)) = Set.pi Set.univ fun i => {c i} := by
          ext f; simp [funext_iff]
        rw [hsing, Measure.pi_pi]
        rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]
        refine Finset.prod_congr rfl fun i _ => by rw [poissonMeasure_singleton]
      simp_rw [hval]
      rw [hrhs_eq]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      refine tendsto_finsetProd _ fun i _ => ?_
      have hrate : Tendsto (fun m : ℕ => ((∑ z ∈ B m, ρ * (volume (A i ∩ unitCell z)).toNNReal : ℝ≥0) : ℝ))
          atTop (𝓝 ((ρ * (volume (A i)).toNNReal : ℝ≥0) : ℝ)) := by
        have hhs : HasSum (fun z : Fin d → ℤ => ρ * (volume (A i ∩ unitCell z)).toNNReal)
            (ρ * (volume (A i)).toNNReal) := (hvol_sum i).mul_left ρ
        have hfilt : Tendsto B atTop atTop := by
          rw [tendsto_atTop_atTop]
          intro F
          refine ⟨F.sup fun z => (hB_cover z).choose, fun m hm z hz => ?_⟩
          exact hB_mono (le_trans (Finset.le_sup hz) hm) (hB_cover z).choose_spec
        exact (NNReal.continuous_coe.continuousAt.tendsto).comp (hhs.comp hfilt)
      have hcont : Continuous (fun r : ℝ =>
          Real.exp (-r) * r ^ (c i) / ((c i).factorial : ℝ)) := by
        fun_prop
      exact (hcont.continuousAt.tendsto).comp hrate
    rw [Measure.map_apply_of_aemeasurable hN_aemeas (measurableSet_singleton c)]
    exact tendsto_nhds_unique hlim_prob hlim_rhs
  -- Deduce marginals and mutual independence from `hjoint_law`!
  constructor
  · intro i
    have heval : MeasurePreserving (fun f : Fin k → ℕ => f i)
        (Measure.pi fun j => poissonMeasure (ρ * (volume (A j)).toNNReal))
        (poissonMeasure (ρ * (volume (A i)).toNNReal)) :=
      measurePreserving_eval _ i
    have hcomp : (fun ω : PPPSpace d => (pppPoints ω ∩ A i).ncard) =
        (fun f : Fin k → ℕ => f i) ∘ (fun ω j => (pppPoints ω ∩ A j).ncard) := rfl
    rw [hcomp]
    exact ⟨(measurable_pi_apply i).comp_aemeasurable hjoint_law.aemeasurable, by
      rw [← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
        hjoint_law.aemeasurable, hjoint_law.map_eq, heval.map_eq]⟩
  · have hX_aemeas : ∀ i : Fin k,
        AEMeasurable (fun ω : PPPSpace d => (pppPoints ω ∩ A i).ncard) (pppMeasure d ρ) :=
      fun i => (measurable_pi_apply i).comp_aemeasurable hjoint_law.aemeasurable
    rw [iIndepFun_iff_map_fun_eq_pi_map hX_aemeas, hjoint_law.map_eq]
    congr 1
    funext i
    have heval : MeasurePreserving (fun f : Fin k → ℕ => f i)
        (Measure.pi fun j => poissonMeasure (ρ * (volume (A j)).toNNReal))
        (poissonMeasure (ρ * (volume (A i)).toNNReal)) :=
      measurePreserving_eval _ i
    have hcomp : (fun ω : PPPSpace d => (pppPoints ω ∩ A i).ncard) =
        (fun f : Fin k → ℕ => f i) ∘ (fun ω j => (pppPoints ω ∩ A j).ncard) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
      hjoint_law.aemeasurable, hjoint_law.map_eq, heval.map_eq]

end

end RandomNodeTrigonometricInterpolationHasSecond
