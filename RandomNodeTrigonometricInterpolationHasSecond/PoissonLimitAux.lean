/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Bounded functionals of finite random configurations

Expansion of `∫ Φ(range u) d(μ + ν)^m(u)` by the number of points with law `μ`, and the functional
`Poi lam ν Φ`, the mean of `Φ` of a Poisson process with intensity measure `lam ν`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.PoissonLimit

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal

noncomputable section

variable {X : Type*} [MeasurableSpace X]

/-- A functional of configurations that is bounded by `M` and measurable on finite families. -/
structure Adm (Φ : Set X → ℝ) (M : ℝ) : Prop where
  bd : ∀ T, |Φ T| ≤ M
  meas : ∀ k, Measurable fun u : Fin k → X => Φ (range u)

namespace Adm

variable {Φ : Set X → ℝ} {M : ℝ}

lemma nonneg (h : Adm Φ M) : 0 ≤ M := (abs_nonneg _).trans (h.bd ∅)

lemma meas' (h : Adm Φ M) (ι : Type*) [Fintype ι] :
    Measurable fun u : ι → X => Φ (range u) := by
  let e := (Fintype.equivFin ι).symm
  have h1 : (fun u : ι → X => Φ (range u)) = fun u => Φ (range fun i => u (e i)) := by
    funext u; congr 1; exact (e.surjective.range_comp u).symm
  rw [h1]
  exact (h.meas _).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)

lemma meas_union (h : Adm Φ M) (ι κ : Type*) [Fintype ι] [Fintype κ] :
    Measurable fun p : (ι → X) × (κ → X) => Φ (range p.1 ∪ range p.2) := by
  have h1 : (fun p : (ι → X) × (κ → X) => Φ (range p.1 ∪ range p.2)) =
      fun p => Φ (range (Sum.elim p.1 p.2)) := by
    funext p; rw [Set.Sum.elim_range]
  rw [h1]
  refine (h.meas' (ι ⊕ κ)).comp (measurable_pi_iff.2 fun i => ?_)
  rcases i with i | i
  · exact (measurable_pi_apply i).comp measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

lemma union_range (h : Adm Φ M) {ι : Type*} [Fintype ι] (u : ι → X) :
    Adm (fun T => Φ (range u ∪ T)) M :=
  ⟨fun _ => h.bd _, fun k => (h.meas_union ι (Fin k)).comp
    (measurable_const.prodMk measurable_id)⟩

lemma integrable (h : Adm Φ M) {ι : Type*} [Fintype ι] (μ : Measure (ι → X)) [IsFiniteMeasure μ] :
    Integrable (fun u => Φ (range u)) μ :=
  Integrable.of_bound (C := M) (h.meas' ι).aestronglyMeasurable
    (ae_of_all _ fun u => by simpa using h.bd _)

lemma abs_integral_le (h : Adm Φ M) {ι : Type*} [Fintype ι] (μ : Measure X) [IsFiniteMeasure μ] :
    |∫ u : ι → X, Φ (range u) ∂(Measure.pi fun _ => μ)| ≤
      M * μ.real univ ^ Fintype.card ι := by
  have := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : ι => μ) (C := M)
    (f := fun u => Φ (range u)) (ae_of_all _ fun u => by simpa using h.bd _)
  simpa [measureReal_def, Measure.pi_univ] using this

end Adm

lemma integral_reindex {ι κ : Type*} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (μ : Measure X)
    [IsFiniteMeasure μ] (F : Set X → ℝ) :
    ∫ u : ι → X, F (range u) ∂(Measure.pi fun _ => μ) =
      ∫ u : κ → X, F (range u) ∂(Measure.pi fun _ => μ) := by
  have h := (measurePreserving_piCongrLeft (fun _ : ι => μ) e).integral_comp
    (MeasurableEquiv.measurableEmbedding _) (fun u : ι → X => F (range u))
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change F (range (Equiv.piCongrLeft (fun _ : ι => X) e u)) = F (range u)
  congr 1
  rw [← e.surjective.range_comp]
  congr 1
  funext i
  exact Equiv.piCongrLeft_apply_apply (fun _ : ι => X) e u i

/-- Law `μ` for the coordinates in `I` and law `ν` for the others. -/
def mix {ι : Type*} (I : Finset ι) (μ ν : Measure X) (i : ι) : Measure X := if i ∈ I then μ else ν

instance {ι : Type*} (I : Finset ι) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (i : ι) : IsFiniteMeasure (mix I μ ν i) := by
  unfold mix; split_ifs <;> infer_instance

/-- Product of a sum of two measures. -/
lemma pi_add_eq (ι : Type*) [Fintype ι] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Measure.pi (fun _ : ι => μ + ν) =
      ∑ I ∈ (Finset.univ : Finset ι).powerset, Measure.pi (mix I μ ν) := by
  refine Measure.pi_eq fun s _ => ?_
  rw [Measure.finsetSum_apply]
  simp only [Measure.add_apply]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Measure.pi_pi, ← Finset.prod_mul_prod_compl I, ← Finset.compl_eq_univ_sdiff]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by rw [mix, if_pos hi]
  · exact Finset.prod_congr rfl fun i hi => by rw [mix, if_neg (Finset.mem_compl.1 hi)]

/-- Splitting of the coordinates into those with law `μ` and those with law `ν`. -/
lemma integral_split {ι : Type*} [Fintype ι] {m : ℕ} (hcard : Fintype.card ι = m) (I : Finset ι) (μ ν : Measure X) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {H : Set X → Set X → ℝ} {M : ℝ} (hb : ∀ S T, |H S T| ≤ M)
    (hm : ∀ i j, Measurable fun p : (Fin i → X) × (Fin j → X) => H (range p.1) (range p.2)) :
    ∫ u : ι → X, H (u '' I) (u '' (I : Set ι)ᶜ) ∂(Measure.pi (mix I μ ν)) =
      ∫ a : Fin I.card → X, ∫ b : Fin (m - I.card) → X, H (range a) (range b)
        ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => μ) := by
  have h1 := (measurePreserving_piEquivPiSubtypeProd (mix I μ ν)
    (fun i => i ∈ I)).integral_comp (MeasurableEquiv.measurableEmbedding _)
    (fun p : ({i // i ∈ I} → X) × ({i // ¬ i ∈ I} → X) => H (range p.1) (range p.2))
  have h2 : ∀ u : ι → X, H (range (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
      (fun i => i ∈ I) u).1) (range (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => X)
      (fun i => i ∈ I) u).2) = H (u '' I) (u '' (I : Set ι)ᶜ) := fun u => by
    congr 1
    · rw [image_eq_range]; rfl
    · rw [image_eq_range]; rfl
  simp_rw [h2] at h1
  rw [h1]
  have h3 : (Measure.pi fun i : {i // i ∈ I} => mix I μ ν (i : ι)) =
      Measure.pi fun _ => μ := by
    congr 1; funext i; rw [mix, if_pos i.2]
  have h4 : (Measure.pi fun i : {i // ¬ i ∈ I} => mix I μ ν (i : ι)) =
      Measure.pi fun _ => ν := by
    congr 1; funext i; rw [mix, if_neg i.2]
  have h34 : (Measure.pi fun i : {i // i ∈ I} => mix I μ ν (i : ι)).prod
      (Measure.pi fun i : {i // ¬ i ∈ I} => mix I μ ν (i : ι)) =
      (Measure.pi fun _ => μ).prod (Measure.pi fun _ => ν) := by rw [h3, h4]
  refine Eq.trans (b := ∫ y : ({i // i ∈ I} → X) × ({i // ¬ i ∈ I} → X),
    H (range y.1) (range y.2) ∂((Measure.pi fun _ => μ).prod (Measure.pi fun _ => ν))) ?_ ?_
  · rw [← h34]; congr!
  let e : Fin I.card ≃ {i // i ∈ I} := I.equivFin.symm
  let e' : Fin (m - I.card) ≃ {i // ¬ i ∈ I} := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin, Fintype.card_subtype_compl, Fintype.card_coe, hcard])
  have h5 : Measurable fun p : ({i // i ∈ I} → X) × ({i // ¬ i ∈ I} → X) =>
      H (range p.1) (range p.2) := by
    have : (fun p : ({i // i ∈ I} → X) × ({i // ¬ i ∈ I} → X) => H (range p.1) (range p.2)) =
        fun p => H (range fun i => p.1 (e i)) (range fun i => p.2 (e' i)) := by
      funext p
      rw [← e.surjective.range_comp p.1, ← e'.surjective.range_comp p.2]; rfl
    rw [this]
    refine (hm _ _).comp (f := fun p : ({i // i ∈ I} → X) × ({i // ¬ i ∈ I} → X) =>
      ((fun i => p.1 (e i)), fun i => p.2 (e' i))) (Measurable.prodMk ?_ ?_)
    · exact measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_fst
    · exact measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp measurable_snd
  rw [integral_prod _ (Integrable.of_bound (C := M) h5.aestronglyMeasurable
    (ae_of_all _ fun u => by simpa using hb _ _))]
  simp_rw [fun a : {i // i ∈ I} → X => integral_reindex e' ν (H (range a))]
  exact integral_reindex e μ (fun S => ∫ b : Fin (m - I.card) → X, H S (range b)
        ∂(Measure.pi fun _ => ν))

/-- Expansion of a functional of `m` points with law `μ + ν` by the number of points of law `μ`. -/
lemma integral_pi_add (m : ℕ) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H : Set X → Set X → ℝ} {M : ℝ} (hb : ∀ S T, |H S T| ≤ M)
    (hm : ∀ i j, Measurable fun p : (Fin i → X) × (Fin j → X) => H (range p.1) (range p.2))
    {G : (Fin m → X) → ℝ} (hG : Measurable G) (hGb : ∀ u, |G u| ≤ M)
    (hGH : ∀ I : Finset (Fin m), ∀ᵐ u ∂(Measure.pi (mix I μ ν)),
      G u = H (u '' I) (u '' (I : Set (Fin m))ᶜ)) :
    ∫ u, G u ∂(Measure.pi fun _ : Fin m => μ + ν) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
        ∫ a : Fin k → X, ∫ b : Fin (m - k) → X, H (range a) (range b)
          ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => μ) := by
  rw [pi_add_eq, integral_finsetSum_measure fun I _ => Integrable.of_bound (C := M)
    hG.aestronglyMeasurable (ae_of_all _ fun u => by simpa using hGb u)]
  rw [Finset.sum_congr rfl fun I _ =>
    (integral_congr_ae (hGH I)).trans (integral_split (Fintype.card_fin m) I μ ν hb hm)]
  have := Finset.sum_powerset_apply_card (fun k => ∫ a : Fin k → X, ∫ b : Fin (m - k) → X,
    H (range a) (range b) ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => μ))
    (x := (Finset.univ : Finset (Fin m)))
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this ⊢
  exact this

/-! ## Points inside and outside a set -/

/-- Measurability from a countable measurable partition. -/
lemma measurable_of_partition {α ι β : Type*} [MeasurableSpace α] [MeasurableSpace β] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {c : α → ι} (hc : Measurable c) {g : α → β}
    {g' : ι → α → β} (hg' : ∀ i, Measurable (g' i)) (h : ∀ a, g a = g' (c a) a) :
    Measurable g := by
  have h1 : Measurable fun p : ι × α => g' p.1 p.2 := measurable_from_prod_countable_right hg'
  have h2 : g = (fun p : ι × α => g' p.1 p.2) ∘ fun a => (c a, a) := funext h
  rw [h2]
  exact h1.comp (hc.prodMk measurable_id)

lemma Adm.inter {Φ : Set X → ℝ} {M : ℝ} (h : Adm Φ M) {B : Set X} (hB : MeasurableSet B) :
    Adm (fun T => Φ (T ∩ B)) M := by
  refine ⟨fun _ => h.bd _, fun k => ?_⟩
  letI : MeasurableSpace (Finset (Fin k)) := ⊤
  haveI : MeasurableSingletonClass (Finset (Fin k)) := ⟨fun _ => trivial⟩
  refine measurable_of_partition (ι := Finset (Fin k))
    (c := fun u => Finset.univ.filter fun i => u i ∈ B)
    (g' := fun I u => Φ (range fun i : I => u i)) ?_ (fun I => ?_) fun u => ?_
  · refine measurable_to_countable' fun I => ?_
    have : (fun u : Fin k → X => Finset.univ.filter fun i => u i ∈ B) ⁻¹' {I} =
        ⋂ i, {u : Fin k → X | u i ∈ B ↔ i ∈ I} := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, Finset.ext_iff, Finset.mem_filter,
        Finset.mem_univ, true_and]
      rfl
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ I
    · simp only [hi, iff_true]; exact measurable_pi_apply i hB
    · simp only [hi, iff_false]; exact (measurable_pi_apply i hB).compl
  · exact (h.meas' I).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
  · congr 1
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, hi⟩
      exact ⟨⟨i, by simpa using hi⟩, rfl⟩
    · rintro ⟨⟨i, hi⟩, rfl⟩
      exact ⟨⟨i, rfl⟩, by simpa using hi⟩

lemma Adm.comp_image {Y : Type*} [MeasurableSpace Y] {Φ : Set Y → ℝ} {M : ℝ} (h : Adm Φ M)
    {g : X → Y} (hg : Measurable g) : Adm (fun T : Set X => Φ (g '' T)) M := by
  refine ⟨fun _ => h.bd _, fun k => ?_⟩
  simp_rw [← range_comp]
  exact (h.meas k).comp (measurable_pi_iff.2 fun i => hg.comp (measurable_pi_apply i))

/-- The points inside `B` and the points outside `B` of `m` independent points. -/
lemma integral_inside_outside (m : ℕ) (μ : Measure X) [IsFiniteMeasure μ] {B : Set X}
    (hB : MeasurableSet B) {Φ Φ' : Set X → ℝ} {M M' : ℝ} (h : Adm Φ M) (h' : Adm Φ' M') :
    ∫ u : Fin m → X, Φ (range u ∩ B) * Φ' (range u ∩ Bᶜ) ∂(Measure.pi fun _ => μ) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
        ((∫ a : Fin k → X, Φ (range a) ∂(Measure.pi fun _ => μ.restrict B)) *
          ∫ b : Fin (m - k) → X, Φ' (range b) ∂(Measure.pi fun _ => μ.restrict Bᶜ)) := by
  have hbd : ∀ S T, |Φ S * Φ' T| ≤ M * M' := fun S T => by
    rw [abs_mul]; exact mul_le_mul (h.bd _) (h'.bd _) (abs_nonneg _) h.nonneg
  conv_lhs => rw [← Measure.restrict_add_restrict_compl (μ := μ) hB]
  rw [integral_pi_add m _ _ (H := fun S T => Φ S * Φ' T)
    (G := fun u => Φ (range u ∩ B) * Φ' (range u ∩ Bᶜ)) hbd
    (fun i j => ((h.meas i).comp measurable_fst).mul ((h'.meas j).comp measurable_snd))
    (((h.inter hB).meas m).mul ((h'.inter hB.compl).meas m)) (fun _ => hbd _ _) fun I => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [integral_const_mul, integral_mul_const]
  · have hae : ∀ᵐ u ∂(Measure.pi (mix I (μ.restrict B) (μ.restrict Bᶜ))),
        ∀ i, u i ∈ B ↔ i ∈ I := by
      rw [ae_all_iff]
      intro i
      refine (Measure.quasiMeasurePreserving_eval (μ := mix I (μ.restrict B) (μ.restrict Bᶜ))
        i).ae (p := fun x => x ∈ B ↔ i ∈ I) ?_
      unfold mix
      split_ifs with hi
      · filter_upwards [ae_restrict_mem hB] with x hx using by simp [hi, hx]
      · filter_upwards [ae_restrict_mem hB.compl] with x hx using by simpa [hi] using hx
    filter_upwards [hae] with u hu
    have h1 : range u ∩ B = u '' I := by
      ext x
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, (hu i).1 hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, (hu i).2 hi⟩
    have h2 : range u ∩ Bᶜ = u '' (I : Set (Fin m))ᶜ := by
      ext x
      constructor
      · rintro ⟨⟨i, rfl⟩, hi⟩; exact ⟨i, fun h => hi ((hu i).2 h), rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, rfl⟩, fun h => hi ((hu i).1 h)⟩
    rw [h1, h2]

/-- Binomial number of points inside `B`. -/
lemma integral_inside (m : ℕ) (μ : Measure X) [IsFiniteMeasure μ] {B : Set X}
    (hB : MeasurableSet B) {Φ : Set X → ℝ} {M : ℝ} (h : Adm Φ M) :
    ∫ u : Fin m → X, Φ (range u ∩ B) ∂(Measure.pi fun _ => μ) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (μ.real Bᶜ ^ (m - k) *
        ∫ a : Fin k → X, Φ (range a) ∂(Measure.pi fun _ => μ.restrict B)) := by
  have h1 := integral_inside_outside m μ hB h (Φ' := fun _ => 1) (M' := 1)
    ⟨fun _ => by simp, fun _ => measurable_const⟩
  simp only [mul_one] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (μ.real Bᶜ ^ (m - k))]
  simp [measureReal_def, Measure.pi_univ]

/-- Powers of a scaled measure. -/
lemma pi_smul_eq (ι : Type*) [Fintype ι] (c : ℝ≥0) (μ : Measure X) [IsFiniteMeasure μ] :
    Measure.pi (fun _ : ι => c • μ) = (c ^ Fintype.card ι) • Measure.pi fun _ : ι => μ := by
  refine Measure.pi_eq fun s _ => ?_
  simp only [Measure.smul_apply, Measure.pi_pi]
  simp only [ENNReal.smul_def, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ENNReal.coe_pow]

/-! ## The Poisson functional -/

/-- Mean of `Φ` of a Poisson process with the finite intensity measure `lam ν`, written as a sum
over the number of points. -/
def Poi (lam : ℝ≥0) (ν : Measure X) (Φ : Set X → ℝ) : ℝ :=
  ∑' k : ℕ, Real.exp (-(lam * ν.real univ)) * ((lam : ℝ) ^ k / k.factorial) *
    ∫ u : Fin k → X, Φ (range u) ∂(Measure.pi fun _ => ν)

lemma abs_poi_term_le {Φ : Set X → ℝ} {M : ℝ} (h : Adm Φ M) (lam : ℝ≥0) (ν : Measure X)
    [IsFiniteMeasure ν] (k : ℕ) :
    |((lam : ℝ) ^ k / k.factorial) * ∫ u : Fin k → X, Φ (range u) ∂(Measure.pi fun _ => ν)| ≤
      M * ((lam * ν.real univ) ^ k / k.factorial) := by
  rw [abs_mul, abs_of_nonneg (by positivity)]
  have := h.abs_integral_le (ι := Fin k) ν
  rw [Fintype.card_fin] at this
  calc _ ≤ ((lam : ℝ) ^ k / k.factorial) * (M * ν.real univ ^ k) := by gcongr
    _ = _ := by rw [mul_pow]; ring

lemma summable_poi {Φ : Set X → ℝ} {M : ℝ} (h : Adm Φ M) (lam : ℝ≥0) (ν : Measure X)
    [IsFiniteMeasure ν] : Summable fun k : ℕ => ((lam : ℝ) ^ k / k.factorial) *
      ∫ u : Fin k → X, Φ (range u) ∂(Measure.pi fun _ => ν) :=
  Summable.of_norm_bounded ((Real.summable_pow_div_factorial _).mul_left M)
    fun k => by rw [Real.norm_eq_abs]; exact abs_poi_term_le h lam ν k

/-- The sum over `(i, j)` in the superposition of two Poisson processes. -/
lemma summable_poi₂ {Φ : Set X → ℝ} {M : ℝ} (h : Adm Φ M) (lam : ℝ≥0) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Summable fun p : ℕ × ℕ =>
      ((lam : ℝ) ^ p.1 / p.1.factorial) * (((lam : ℝ) ^ p.2 / p.2.factorial) *
        ∫ a : Fin p.1 → X, ∫ b : Fin p.2 → X, Φ (range a ∪ range b)
          ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => μ)) := by
  refine Summable.of_norm_bounded ((((Real.summable_pow_div_factorial (lam * μ.real univ)).mul_of_nonneg
    (Real.summable_pow_div_factorial (lam * ν.real univ)) (fun _ => ?_) (fun _ => ?_)).mul_left M))
    fun p => ?_
  · simp only [Pi.zero_apply]; positivity
  · simp only [Pi.zero_apply]; positivity
  have h1 : ∀ a : Fin p.1 → X, ‖∫ b : Fin p.2 → X, Φ (range a ∪ range b)
          ∂(Measure.pi fun _ => ν)‖ ≤ M * ν.real univ ^ p.2 := fun a => by
    simpa using (h.union_range a).abs_integral_le (ι := Fin p.2) ν
  have h2 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin p.1 => μ)
    (ae_of_all _ h1)
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have h3 : (Measure.pi fun _ : Fin p.1 => μ).real univ = μ.real univ ^ p.1 := by
    simp [measureReal_def, Measure.pi_univ]
  rw [h3] at h2
  calc _ ≤ ((lam : ℝ) ^ p.1 / p.1.factorial) * (((lam : ℝ) ^ p.2 / p.2.factorial) *
        (M * ν.real univ ^ p.2 * μ.real univ ^ p.1)) := by gcongr
    _ = _ := by rw [mul_pow, mul_pow]; ring

/-- Superposition: the union of two independent Poisson processes. -/
lemma poi_add {Φ : Set X → ℝ} {M : ℝ} (h : Adm Φ M) (lam : ℝ≥0) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Poi lam (μ + ν) Φ = ∑' i : ℕ, Real.exp (-(lam * μ.real univ)) * ((lam : ℝ) ^ i / i.factorial) *
      ∫ a : Fin i → X, Poi lam ν (fun T => Φ (range a ∪ T)) ∂(Measure.pi fun _ => μ) := by
  set c : ℕ → ℕ → ℝ := fun i j => ∫ a : Fin i → X, ∫ b : Fin j → X, Φ (range a ∪ range b)
          ∂(Measure.pi fun _ => ν) ∂(Measure.pi fun _ => μ) with hc
  have hs := summable_poi₂ h lam μ ν
  have hL : ∀ k : ℕ, ((lam : ℝ) ^ k / k.factorial) *
      ∫ u : Fin k → X, Φ (range u) ∂(Measure.pi fun _ => μ + ν) =
      ∑ p ∈ Finset.antidiagonal k,
        ((lam : ℝ) ^ p.1 / p.1.factorial) * (((lam : ℝ) ^ p.2 / p.2.factorial) * c p.1 p.2) := by
    intro k
    rw [integral_pi_add k μ ν (H := fun S T => Φ (S ∪ T)) (fun _ _ => h.bd _)
      (fun i j => h.meas_union _ _) (h.meas k) (fun _ => h.bd _) (fun I => ae_of_all _ fun u => by
        rw [← image_union, union_compl_self, image_univ]),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => ((lam : ℝ) ^ i / i.factorial) * (((lam : ℝ) ^ j / j.factorial) * c i j)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [Nat.cast_choose ℝ hik]
    have h1 : (lam : ℝ) ^ k = lam ^ i * lam ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
    rw [h1]
    have := Nat.factorial_ne_zero k
    field_simp
    rfl
  have hR : ∀ i : ℕ, Real.exp (-(lam * μ.real univ)) * ((lam : ℝ) ^ i / i.factorial) *
      ∫ a : Fin i → X, Poi lam ν (fun T => Φ (range a ∪ T)) ∂(Measure.pi fun _ => μ) =
      Real.exp (-(lam * μ.real univ)) * Real.exp (-(lam * ν.real univ)) *
        ∑' j : ℕ, ((lam : ℝ) ^ i / i.factorial) * (((lam : ℝ) ^ j / j.factorial) * c i j) := by
    intro i
    have h1 : ∀ a : Fin i → X, Poi lam ν (fun T => Φ (range a ∪ T)) =
        Real.exp (-(lam * ν.real univ)) * ∑' j : ℕ, ((lam : ℝ) ^ j / j.factorial) *
          ∫ b : Fin j → X, Φ (range a ∪ range b) ∂(Measure.pi fun _ => ν) := fun a => by
      rw [Poi, ← tsum_mul_left]
      exact tsum_congr fun j => by ring
    simp_rw [h1]
    rw [integral_const_mul, tsum_mul_left]
    have h2 : ∫ a : Fin i → X, ∑' j : ℕ, ((lam : ℝ) ^ j / j.factorial) *
          ∫ b : Fin j → X, Φ (range a ∪ range b) ∂(Measure.pi fun _ => ν)
          ∂(Measure.pi fun _ => μ) = ∑' j : ℕ, ((lam : ℝ) ^ j / j.factorial) * c i j := by
      have hmeas : ∀ j, StronglyMeasurable fun a : Fin i → X =>
          ∫ b : Fin j → X, Φ (range a ∪ range b) ∂(Measure.pi fun _ => ν) := fun j =>
        (h.meas_union (Fin i) (Fin j)).stronglyMeasurable.integral_prod_right'
      rw [← integral_tsum_of_summable_integral_norm]
      · exact tsum_congr fun j => integral_const_mul _ _
      · intro j
        exact (Integrable.of_bound (C := M * ν.real univ ^ j) (hmeas j).aestronglyMeasurable
          (ae_of_all _ fun a => by
            simpa using (h.union_range a).abs_integral_le (ι := Fin j) ν)).const_mul _
      · refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _)
          (fun j => ?_) (((Real.summable_pow_div_factorial (lam * ν.real univ)).mul_left M).mul_right
            ((Measure.pi fun _ : Fin i => μ).real univ))
        have hb : ∀ a : Fin i → X, ‖‖((lam : ℝ) ^ j / j.factorial) *
          ∫ b : Fin j → X, Φ (range a ∪ range b) ∂(Measure.pi fun _ => ν)‖‖ ≤
            M * ((lam * ν.real univ) ^ j / j.factorial) := fun a => by
          rw [norm_norm]; exact abs_poi_term_le (h.union_range a) lam ν j
        exact (le_abs_self _).trans (norm_integral_le_of_norm_le_const (ae_of_all _ hb))
    rw [h2]; ring
  rw [tsum_congr hR, tsum_mul_left, Poi]
  have h3 : ∀ k : ℕ, Real.exp (-(lam * (μ + ν).real univ)) * ((lam : ℝ) ^ k / k.factorial) *
      ∫ u : Fin k → X, Φ (range u) ∂(Measure.pi fun _ => μ + ν) =
      Real.exp (-(lam * μ.real univ)) * Real.exp (-(lam * ν.real univ)) *
      ∑ p ∈ Finset.antidiagonal k,
        ((lam : ℝ) ^ p.1 / p.1.factorial) * (((lam : ℝ) ^ p.2 / p.2.factorial) * c p.1 p.2) := by
    intro k
    rw [← hL, ← Real.exp_add, measureReal_add_apply]
    have : -((lam : ℝ) * μ.real univ) + -(lam * ν.real univ) =
      -(lam * (μ.real univ + ν.real univ)) := by ring
    rw [this]; ring
  rw [tsum_congr h3, tsum_mul_left]
  congr 1
  rw [← hs.tsum_prod, ← Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.tsum_eq]
  refine Eq.trans ?_
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).summable_iff.2 hs).tsum_sigma.symm
  refine tsum_congr fun k => ?_
  rw [tsum_fintype, ← Finset.sum_coe_sort]
  rfl

end

end RandomNodeTrigonometricInterpolationHasSecond.PoissonLimit
