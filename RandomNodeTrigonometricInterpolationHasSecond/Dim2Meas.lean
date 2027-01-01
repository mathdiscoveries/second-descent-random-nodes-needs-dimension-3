/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Local
public import Mathlib.MeasureTheory.Group.Prod

/-!
# Exchangeability and measurability of local functionals (Sections 13 to 15)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-! ## Changes of variables -/

instance borel_tor (d : ℕ) : BorelSpace (Tor d) := Pi.borelSpace

instance borel_nodes (d m : ℕ) : BorelSpace (Fin m → Tor d) := Pi.borelSpace

instance prob_tor (d : ℕ) : IsProbabilityMeasure (volume : Measure (Tor d)) :=
  ⟨volume_torus_univ_eq_one d⟩

instance prob_nodes (d m : ℕ) : IsProbabilityMeasure (volume : Measure (Fin m → Tor d)) :=
  ⟨volume_nodes_univ_eq_one m d⟩

instance inv_nodes (d m : ℕ) : (volume : Measure (Fin m → Tor d)).IsAddRightInvariant := by
  haveI h1 : (volume : Measure (Tor d)).IsAddLeftInvariant :=
    Measure.pi.isAddLeftInvariant (fun _ : Fin d => (volume : Measure UnitAddCircle))
  haveI h2 : (volume : Measure (Fin m → Tor d)).IsAddLeftInvariant :=
    Measure.pi.isAddLeftInvariant (fun _ : Fin m => (volume : Measure (Tor d)))
  exact IsAddLeftInvariant.isAddRightInvariant

instance prob_smp (d m : ℕ) : IsProbabilityMeasure (volume : Measure (Smp d m)) := by
  have : (volume : Measure (Smp d m)) = (volume : Measure (Fin m → Tor d)).prod volume := rfl
  rw [this]; infer_instance

/-- One of `m + 1` nodes as the distinguished point of a sample. -/
def nodeMap {m : ℕ} (j : Fin (m + 1)) (x : Fin (m + 1) → Tor d) : Smp d m :=
  (fun k => x (j.succAbove k), x j)

lemma mp_node {m : ℕ} (j : Fin (m + 1)) :
    MeasurePreserving (nodeMap j : (Fin (m + 1) → Tor d) → Smp d m) := by
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Tor d) j
  have h2 := (Measure.measurePreserving_swap (μ := (volume : Measure (Tor d)))
    (ν := (volume : Measure (Fin m → Tor d)))).comp h1
  exact h2

lemma range_nodeMap {m : ℕ} (j : Fin (m + 1)) (x : Fin (m + 1) → Tor d) :
    range (nodeMap j x).1 = x '' {j}ᶜ := by
  have : (nodeMap j x).1 = x ∘ j.succAbove := rfl
  rw [this, range_comp, Fin.range_succAbove]

lemma range_eq_insert {m : ℕ} (j : Fin (m + 1)) (x : Fin (m + 1) → Tor d) :
    range x = insert (nodeMap j x).2 (range (nodeMap j x).1) := by
  rw [range_nodeMap, ← image_univ]
  change _ = insert (x j) (x '' {j}ᶜ)
  rw [← image_insert_eq]
  congr 1
  ext k; simp [em]

/-- The sample seen from its `i`-th node: the other nodes, the node, the displacement of the
further point. -/
def palmMap {m : ℕ} (i : Fin (m + 1)) (z : Smp d (m + 1)) : Smp d m × Tor d :=
  (nodeMap i z.1, z.2 - z.1 i)

lemma mp_palm {m : ℕ} (i : Fin (m + 1)) :
    MeasurePreserving (palmMap i : Smp d (m + 1) → Smp d m × Tor d) := by
  refine MeasurePreserving.skew_product (f := nodeMap i)
    (g := fun (x : Fin (m + 1) → Tor d) (y : Tor d) => y - x i) (mp_node i) ?_ ?_
  · exact (continuous_snd.sub ((continuous_apply i).comp continuous_fst)).measurable
  · exact ae_of_all _ fun x => (measurePreserving_sub_right volume (x i)).map_eq

/-- The configuration seen from the further point. -/
lemma mp_center (d m : ℕ) :
    MeasurePreserving (fun (z : Smp d m) (i : Fin m) => z.1 i - z.2) := by
  have h1 : MeasurePreserving (fun p : Tor d × (Fin m → Tor d) => (p.1, fun i => p.2 i - p.1))
      volume volume := by
    refine MeasurePreserving.skew_product (f := id)
      (g := fun (y : Tor d) (x : Fin m → Tor d) (i : Fin m) => x i - y) (MeasurePreserving.id _)
      ?_ ?_
    · exact (by fun_prop :
        Continuous fun p : Tor d × (Fin m → Tor d) => fun i => p.2 i - p.1).measurable
    · exact ae_of_all _ fun y =>
        (measurePreserving_sub_right (volume : Measure (Fin m → Tor d)) fun _ => y).map_eq
  exact (measurePreserving_snd.comp h1).comp Measure.measurePreserving_swap

lemma mp_drop (d m : ℕ) :
    MeasurePreserving (fun (x : Fin (m + 1) → Tor d) (k : Fin m) => x ((Fin.last m).succAbove k)) :=
  measurePreserving_fst.comp (mp_node (Fin.last m))

/-- The sample put together from its view from one node. -/
def joinMap {m : ℕ} (p : Smp d m × Tor d) : Smp d (m + 1) :=
  (Fin.cons p.1.2 p.1.1, p.1.2 + p.2)

lemma continuous_joinMap (d m : ℕ) : Continuous (joinMap : Smp d m × Tor d → Smp d (m + 1)) := by
  refine Continuous.prodMk (continuous_pi fun i => ?_) (by fun_prop)
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Fin.cons_zero]; fun_prop
  · simp only [Fin.cons_succ]; fun_prop

lemma range_joinMap {m : ℕ} (p : Smp d m × Tor d) :
    range (joinMap p).1 = insert p.1.2 (range p.1.1) := Fin.range_cons _ _

lemma join_palm {m : ℕ} (i : Fin (m + 1)) (z : Smp d (m + 1)) :
    range (joinMap (palmMap i z)).1 = range z.1 ∧ (joinMap (palmMap i z)).2 = z.2 := by
  refine ⟨?_, ?_⟩
  · rw [range_joinMap, range_eq_insert i z.1]; rfl
  · change z.1 i + (z.2 - z.1 i) = z.2
    abel

lemma cfg_center (ρ : ℝ) (L : ℕ) {m : ℕ} (z : Smp d m) :
    cfg ρ L (range z.1) z.2 = cfg ρ L (range fun i => z.1 i - z.2) 0 := by
  unfold cfg
  congr 1
  rw [← range_comp, ← range_comp]
  congr 1
  ext i; simp

/-! ## Measurability -/

lemma measurable_finite_select {Z ι : Type*} [MeasurableSpace Z] [Finite ι] {I : Z → Set ι}
    (hI : ∀ i, MeasurableSet {z | i ∈ I z}) {g : Set ι → Z → ℝ} (hg : ∀ J, Measurable (g J)) :
    Measurable fun z => g (I z) z := by
  intro B hB
  have h1 : ∀ J : Set ι, MeasurableSet {z | I z = J} := fun J => by
    have : {z | I z = J} = ⋂ i, {z | i ∈ I z ↔ i ∈ J} := by ext z; simp [Set.ext_iff]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : i ∈ J
    · simpa [hi] using hI i
    · have e : {z | i ∈ I z ↔ i ∈ J} = {z | i ∈ I z}ᶜ := by
        ext z; simp only [hi, iff_false]; rfl
      rw [e]; exact (hI i).compl
  have h2 : (fun z => g (I z) z) ⁻¹' B = ⋃ J, {z | I z = J} ∩ g J ⁻¹' B := by
    ext z; simp
  rw [h2]
  exact MeasurableSet.iUnion fun J => (h1 J).inter (hg J hB)

lemma continuous_dv (Q : Finset (Fin d → ℤ)) (ρ : ℝ) (u : Fin d → ℝ) :
    Continuous fun x => dv Q ρ x u := by
  unfold dv
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  exact continuous_const.mul (Complex.continuous_conj.comp
    (continuous_const.mul (continuous_chr _)))

variable {X ι : Type*} [Finite ι] [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

lemma measurable_resid_image {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace E] {κ : E → H} (hκ : Continuous κ) {p : X → ι → E}
    (hp : ∀ i, Continuous fun a => p a i) {w : X → H} (hw : Continuous w) (J : Set ι) :
    Measurable fun a => resid (κ '' (p a '' J)) (w a) := by
  haveI := Fintype.ofFinite J
  have h : ∀ a, resid (κ '' (p a '' J)) (w a) =
      resid (range fun i : J => κ (p a i)) (w a) := fun a => by
    rw [image_image, image_eq_range]
  simp_rw [h]
  exact measurable_resid_range (fun i => hκ.comp (hp i)) hw

lemma measurable_resid_insert {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace E] {κ : E → H} (hκ : Continuous κ) {p : X → ι → E}
    (hp : ∀ i, Continuous fun a => p a i) {q : X → E} (hq : Continuous q) {w : X → H}
    (hw : Continuous w) (J : Set ι) :
    Measurable fun a => resid (κ '' insert (q a) (p a '' J)) (w a) := by
  let p' : X → Option ι → E := fun a o => o.elim (q a) (p a)
  have h : ∀ a, insert (q a) (p a '' J) = p' a '' insert none (some '' J) := fun a => by
    rw [image_insert_eq, image_image]; rfl
  simp_rw [h]
  refine measurable_resid_image hκ (fun o => ?_) hw _
  cases o with
  | none => exact hq
  | some i => exact hp i

/-- Joint measurability of the determinant of the gradient form. -/
lemma measurable_det_gT (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) {p : X → ι → Tor 2}
    (hp : ∀ i, Continuous fun a => p a i) {q : X → Tor 2} (hq : Continuous q) (J : Set ι) :
    Measurable fun a => (gT stdE Q ρ (p a '' J) (q a)).det := by
  have h : ∀ w : X → HQ Q, Continuous w →
      Measurable fun a => resid (kv Q '' insert (q a) (p a '' J)) (w a) :=
    fun w hw => measurable_resid_insert (continuous_kv Q) hp hq hw J
  have hd : ∀ u, Continuous fun a => dv Q ρ (q a) u := fun u => (continuous_dv Q ρ u).comp hq
  simp only [gT, gradForm_det_eq]
  have h0 := h _ (hd (stdE 0))
  have h1 := h _ (hd (stdE 1))
  have h2 := h _ ((hd (stdE 0)).add (hd (stdE 1)))
  exact (h0.mul h1).sub ((((h2.sub h0).sub h1).div_const 2).pow_const 2)

lemma measurableSet_boxS (d L : ℕ) : MeasurableSet (boxS d L) := by
  have : boxS d L = Set.pi univ fun _ => Ico (-(L : ℝ)) L := by
    ext x; simp [boxS, Set.mem_pi]
  rw [this]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma locS_range (ρ : ℝ) (L : ℕ) {m : ℕ} (z : Smp d m) :
    locS ρ L (range z.1) z.2 = z.1 '' {i | liftR ρ (z.1 i - z.2) ∈ boxS d L} := by
  ext s
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩; exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩; exact ⟨⟨i, rfl⟩, h⟩

lemma measurableSet_loc (ρ : ℝ) (L m : ℕ) (i : Fin m) :
    MeasurableSet {z : Smp d m | i ∈ {i | liftR ρ (z.1 i - z.2) ∈ boxS d L}} := by
  have h : Measurable fun z : Smp d m => z.1 i - z.2 :=
    (by fun_prop : Continuous fun z : Smp d m => z.1 i - z.2).measurable
  exact ((measurable_liftR ρ).comp h) (measurableSet_boxS d L)

lemma continuous_node (d m : ℕ) (i : Fin m) : Continuous fun z : Smp d m => z.1 i := by fun_prop

lemma measurable_wT_loc (Q : Finset (Fin d → ℤ)) (ρ : ℝ) (L m : ℕ) :
    Measurable fun z : Smp d m => wT Q (locS ρ L (range z.1) z.2) z.2 := by
  simp_rw [locS_range]
  exact measurable_finite_select (g := fun J z => wT Q (z.1 '' J) z.2) (measurableSet_loc ρ L m)
    fun J => measurable_wT_image (continuous_node d m) continuous_snd J

/-- Integrals over the points close to the `i`-th node, seen from that node. -/
lemma palm_integral {m : ℕ} {F : Set (Tor d) → Tor d → ℝ}
    (hF : Measurable fun z : Smp d (m + 1) => F (range z.1) z.2) (r : ℝ) (i : Fin (m + 1)) :
    ∫ p : Smp d m × Tor d,
        (if ‖p.2‖ ≤ r then F (insert p.1.2 (range p.1.1)) (p.1.2 + p.2) else 0) =
      ∫ z : Smp d (m + 1), if ‖z.1 i - z.2‖ ≤ r then F (range z.1) z.2 else 0 := by
  have hp := mp_palm (d := d) i
  have hm : Measurable fun p : Smp d m × Tor d =>
      if ‖p.2‖ ≤ r then F (insert p.1.2 (range p.1.1)) (p.1.2 + p.2) else 0 := by
    refine Measurable.ite (measurableSet_le measurable_snd.norm measurable_const) ?_
      measurable_const
    have := hF.comp (continuous_joinMap d m).measurable
    have e : (fun p : Smp d m × Tor d => F (insert p.1.2 (range p.1.1)) (p.1.2 + p.2)) =
        (fun z : Smp d (m + 1) => F (range z.1) z.2) ∘ joinMap := by
      ext p; simp only [Function.comp, range_joinMap]; rfl
    rw [e]; exact this
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have h := join_palm i z
  rw [range_joinMap] at h
  have h2 : (palmMap i z).1.2 + (palmMap i z).2 = z.2 := h.2
  have h3 : ‖(palmMap i z).2‖ = ‖z.1 i - z.2‖ := norm_sub_rev _ _
  simp only [h.1, h2, h3]

lemma measurable_wT_smp (Q : Finset (Fin d → ℤ)) (m : ℕ) :
    Measurable fun z : Smp d m => wT Q (range z.1) z.2 :=
  measurable_wT_range (continuous_node d m) continuous_snd

lemma measurable_det_loc (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (L m : ℕ) :
    Measurable fun z : Smp 2 m => (gT stdE Q ρ (locS ρ L (range z.1) z.2) z.2).det := by
  simp_rw [locS_range]
  exact measurable_finite_select (g := fun J z => (gT stdE Q ρ (z.1 '' J) z.2).det)
    (measurableSet_loc ρ L m) fun J => measurable_det_gT Q ρ (continuous_node 2 m) continuous_snd J

lemma measurable_det_smp (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (m : ℕ) :
    Measurable fun z : Smp 2 m => (gT stdE Q ρ (range z.1) z.2).det := by
  simp_rw [← image_univ]
  exact measurable_det_gT Q ρ (continuous_node 2 m) continuous_snd univ

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
