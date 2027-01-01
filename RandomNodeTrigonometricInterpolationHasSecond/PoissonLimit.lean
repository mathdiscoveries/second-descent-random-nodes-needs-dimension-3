/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import RandomNodeTrigonometricInterpolationHasSecond.PoissonLimitPPP

/-!
# Local convergence of independent uniform nodes to the Poisson process
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- Representative in `[-1/2, 1/2)` of a point of the circle. -/
def repC (t : UnitAddCircle) : ℝ :=
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) t : ℝ)

/-- The rescaled lift `ρ t ∈ [-ρ/2, ρ/2)^d` of a point of the torus. -/
def liftR (ρ : ℝ) (t : Tor d) : Fin d → ℝ := fun a => ρ * repC (t a)

/-- The box `[-L, L)^d`. -/
def boxS (d L : ℕ) : Set (Fin d → ℝ) := {x | ∀ a, -(L : ℝ) ≤ x a ∧ x a < L}

/-- Rescaled configuration of `S` seen from `y`, in the box `[-L, L)^d`. -/
def cfg (ρ : ℝ) (L : ℕ) (S : Set (Tor d)) (y : Tor d) : Set (Fin d → ℝ) :=
  (fun x => liftR ρ (x - y)) '' S ∩ boxS d L

namespace PoissonLimit

/-! ## The box as a union of unit cells -/

/-- The unit cells of the box `[-L, L)^d`. -/
def boxCells (d L : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Ico (-(L : ℤ)) L

lemma measurableSet_boxS (d L : ℕ) : MeasurableSet (boxS d L) := by
  have : boxS d L = Set.pi univ fun _ => Ico (-(L : ℝ)) L := by ext x; simp [boxS]
  rw [this]; exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma volume_boxS (d L : ℕ) : (volume (boxS d L)).toReal = (2 * (L : ℝ)) ^ d := by
  have : boxS d L = Set.pi univ fun _ => Ico (-(L : ℝ)) L := by ext x; simp [boxS]
  rw [this, volume_pi_pi]
  simp only [Real.volume_Ico, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  rw [ENNReal.toReal_ofReal (by linarith [Nat.cast_nonneg (α := ℝ) L])]
  ring

instance (d L : ℕ) : IsFiniteMeasure ((volume : Measure (Fin d → ℝ)).restrict (boxS d L)) := by
  refine ⟨?_⟩
  have : boxS d L = Set.pi univ fun _ => Ico (-(L : ℝ)) L := by ext x; simp [boxS]
  rw [Measure.restrict_apply_univ, this, volume_pi_pi]
  exact ENNReal.prod_lt_top fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top

lemma mem_boxCells {L : ℕ} {z : Fin d → ℤ} {x : Fin d → ℝ} (hx : x ∈ unitCell z) :
    x ∈ boxS d L ↔ z ∈ boxCells d L := by
  simp only [boxCells, Fintype.mem_piFinset, Finset.mem_Ico, boxS]
  refine forall_congr' fun a => ?_
  have h := hx a (mem_univ a)
  simp only [mem_Ico] at h
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (-(L : ℤ) : ℝ) < (z a : ℝ) + 1 := by push_cast; linarith
    have h4 : (z a : ℝ) < (L : ℤ) := by push_cast; linarith
    have h3' : -(L : ℤ) < z a + 1 := by exact_mod_cast h3
    have h4' : z a < (L : ℤ) := by exact_mod_cast h4
    omega
  · rintro ⟨h1, h2⟩
    have h3 : (-(L : ℤ) : ℝ) ≤ (z a : ℝ) := by exact_mod_cast h1
    have h4 : (z a : ℝ) + 1 ≤ (L : ℤ) := by exact_mod_cast h2
    push_cast at h3 h4
    exact ⟨by linarith, by linarith⟩

lemma iUnion_boxCells (d L : ℕ) : (⋃ z ∈ boxCells d L, unitCell z) = boxS d L := by
  ext x
  constructor
  · intro h
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 h
    exact (mem_boxCells hx).2 hz
  · intro h
    have hx : x ∈ ⋃ z : Fin d → ℤ, unitCell z := by rw [iUnion_unitCell]; trivial
    obtain ⟨z, hz⟩ := mem_iUnion.1 hx
    exact mem_iUnion₂.2 ⟨z, (mem_boxCells hz).1 h, hz⟩

/-- Almost surely the part of the process in the box comes from the cells of the box. -/
lemma ae_pppPoints_box (hd : 1 ≤ d) (lam : ℝ≥0) (L : ℕ) :
    ∀ᵐ ω ∂(pppMeasure d lam), pppPoints ω ∩ boxS d L = regPts (boxCells d L) ω := by
  filter_upwards [pppGoodEvent_ae hd lam] with ω hω
  have hc : ∀ z, ∀ x ∈ cellPts z (ω z), x ∈ unitCell z := by
    rintro z _ ⟨i, rfl⟩ a -
    have := (hω z).1 i a (mem_univ a)
    simp only [Pi.zero_apply, Int.cast_zero, zero_add, mem_Ico] at this
    exact ⟨by simp only [cellShift]; linarith, by simp only [cellShift]; linarith⟩
  ext x
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨z, hz⟩ := mem_pppPoints.1 h1
    exact mem_iUnion₂.2 ⟨z, (mem_boxCells (hc z x hz)).1 h2, hz⟩
  · intro h
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 h
    exact ⟨mem_pppPoints.2 ⟨z, hx⟩, (mem_boxCells (hc z x hx)).2 hz⟩

/-- A bounded functional of the Poisson process in a box. -/
lemma integral_ppp_box (hd : 1 ≤ d) (lam : ℝ≥0) (L : ℕ) {Φ : Set (Fin d → ℝ) → ℝ} {M : ℝ}
    (h : Adm Φ M) :
    ∫ ω, Φ (pppPoints ω ∩ boxS d L) ∂(pppMeasure d lam) =
      Poi lam (volume.restrict (boxS d L)) Φ := by
  rw [← iUnion_boxCells, ← integral_reg lam _ h, iUnion_boxCells]
  refine integral_congr_ae ?_
  filter_upwards [ae_pppPoints_box hd lam L] with ω hω
  rw [hω]

lemma aemeasurable_ppp_box (hd : 1 ≤ d) (lam : ℝ≥0) (L : ℕ) {Φ : Set (Fin d → ℝ) → ℝ} {M : ℝ}
    (h : Adm Φ M) : AEMeasurable (fun ω => Φ (pppPoints ω ∩ boxS d L)) (pppMeasure d lam) := by
  refine ⟨_, measurable_reg h (boxCells d L), ?_⟩
  filter_upwards [ae_pppPoints_box hd lam L] with ω hω
  rw [hω]

/-! ## The rescaled lift of a uniform point -/

instance isProb_circle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

instance isProb_tor (d : ℕ) : IsProbabilityMeasure (volume : Measure (Tor d)) := by
  rw [volume_pi]; infer_instance

lemma measurable_repC : Measurable repC := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) (-(1 / 2))).measurable

lemma measurable_liftR (ρ : ℝ) : Measurable (liftR ρ : Tor d → Fin d → ℝ) :=
  measurable_pi_iff.2 fun a => (measurable_repC.comp (measurable_pi_apply a)).const_mul _

lemma repC_coe {t : ℝ} (ht : t ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) : repC (t : UnitAddCircle) = t := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h : t ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) := by norm_num at ht ⊢; exact ht
  unfold repC
  rw [AddCircle.equivIco_coe_eq (p := (1 : ℝ)) h]

lemma coe_repC (t : UnitAddCircle) : ((repC t : ℝ) : UnitAddCircle) = t := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact (AddCircle.equivIco (1 : ℝ) (-(1 / 2))).symm_apply_apply t

lemma repC_mem (t : UnitAddCircle) : repC t ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) t).2
  norm_num at this ⊢; exact this

lemma map_repC : (volume : Measure UnitAddCircle).map repC =
    volume.restrict (Ico (-(1 / 2) : ℝ) (1 / 2)) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h := UnitAddCircle.measurePreserving_mk (-(1 / 2))
  rw [← h.map_eq, Measure.map_map measurable_repC h.measurable]
  have h1 : (-(1 / 2) : ℝ) + 1 = 1 / 2 := by norm_num
  rw [h1, ← Measure.restrict_congr_set (Ico_ae_eq_Ioc (μ := volume))]
  have h2 : ∀ᵐ t ∂(volume.restrict (Ico (-(1 / 2) : ℝ) (1 / 2))),
      (repC ∘ fun t : ℝ => (t : UnitAddCircle)) t = id t := by
    filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht using repC_coe ht
  rw [Measure.map_congr h2, Measure.map_id]

/-- Law of the rescaled lift, inside a box. -/
lemma map_liftR {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} (hL : 2 * (L : ℝ) ≤ ρ) :
    ((volume : Measure (Tor d)).map (liftR ρ)).restrict (boxS d L) =
      (Real.toNNReal (ρ ^ d)⁻¹) • volume.restrict (boxS d L) := by
  have h1 : (volume : Measure (Tor d)).map (fun t a => repC (t a)) =
      volume.restrict (Set.pi univ fun _ : Fin d => Ico (-(1 / 2) : ℝ) (1 / 2)) := by
    rw [volume_pi, volume_pi, Measure.pi_map_pi fun _ => measurable_repC.aemeasurable,
      Measure.restrict_pi_pi]
    simp_rw [map_repC]
  have h2 : (liftR ρ : Tor d → Fin d → ℝ) = (fun x => ρ • x) ∘ fun t a => repC (t a) := by
    funext t a; simp [liftR]
  have hm : Measurable fun (t : Tor d) a => repC (t a) :=
    measurable_pi_iff.2 fun a => measurable_repC.comp (measurable_pi_apply a)
  rw [h2, ← Measure.map_map (measurable_const_smul ρ) hm, h1]
  have hB := measurableSet_boxS d L
  rw [Measure.restrict_map (measurable_const_smul ρ) hB, Measure.restrict_restrict
    (measurable_const_smul ρ hB)]
  have h3 : (fun x : Fin d → ℝ => ρ • x) ⁻¹' boxS d L ∩
      Set.pi univ (fun _ : Fin d => Ico (-(1 / 2) : ℝ) (1 / 2)) =
      (fun x : Fin d → ℝ => ρ • x) ⁻¹' boxS d L := by
    refine inter_eq_left.2 fun x hx a _ => ?_
    have := hx a
    simp only [Pi.smul_apply, smul_eq_mul] at this
    constructor
    · by_contra hc; push Not at hc; nlinarith
    · by_contra hc; push Not at hc; nlinarith
  rw [h3, ← Measure.restrict_map (measurable_const_smul ρ) hB,
    Measure.map_addHaar_smul volume hρ.ne']
  rw [Measure.restrict_smul, Module.finrank_fintype_fun_eq_card, Fintype.card_fin,
    abs_of_pos (by positivity)]
  rfl

/-! ## The configuration seen from a point -/

/-- The torus points that are seen in the box from `y`. -/
def seen (ρ : ℝ) (L : ℕ) (y : Tor d) : Set (Tor d) := {x | liftR ρ (x - y) ∈ boxS d L}

lemma measurable_liftR_sub (ρ : ℝ) (y : Tor d) : Measurable fun x : Tor d => liftR ρ (x - y) :=
  (measurable_liftR ρ).comp (measurable_id.sub_const y)

lemma measurableSet_seen (ρ : ℝ) (L : ℕ) (y : Tor d) : MeasurableSet (seen ρ L y) :=
  measurable_liftR_sub ρ y (measurableSet_boxS d L)

lemma cfg_eq (ρ : ℝ) (L : ℕ) (S : Set (Tor d)) (y : Tor d) :
    cfg ρ L S y = (fun x => liftR ρ (x - y)) '' (S ∩ seen ρ L y) := by
  ext v
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hv⟩; exact ⟨x, ⟨hx, hv⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hv⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hv⟩

/-- Integrals over points of `seen ρ L y` in the rescaled coordinate. -/
lemma integral_seen {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} (hL : 2 * (L : ℝ) ≤ ρ) (y : Tor d)
    {Φ : Set (Fin d → ℝ) → ℝ} {M : ℝ} (h : Adm Φ M) (k : ℕ) :
    ∫ u : Fin k → Tor d, Φ ((fun x => liftR ρ (x - y)) '' range u)
      ∂(Measure.pi fun _ => volume.restrict (seen ρ L y)) =
      ((ρ ^ d)⁻¹) ^ k * ∫ u : Fin k → Fin d → ℝ, Φ (range u)
        ∂(Measure.pi fun _ => volume.restrict (boxS d L)) := by
  have hm := measurable_liftR_sub ρ y
  have h1 : (volume.restrict (seen ρ L y)).map (fun x => liftR ρ (x - y)) =
      (Real.toNNReal (ρ ^ d)⁻¹) • volume.restrict (boxS d L) := by
    rw [← map_liftR hρ hL, seen]
    change ((volume : Measure (Tor d)).restrict ((fun x => liftR ρ (x - y)) ⁻¹' boxS d L)).map _ = _
    rw [← Measure.restrict_map hm (measurableSet_boxS d L)]
    have h2 : (fun x : Tor d => liftR ρ (x - y)) = liftR ρ ∘ fun x => x - y := rfl
    rw [h2, ← Measure.map_map (measurable_liftR ρ) (measurePreserving_sub_right volume y).measurable,
      (measurePreserving_sub_right volume y).map_eq]
  haveI : IsFiniteMeasure ((volume.restrict (seen ρ L y)).map (fun x => liftR ρ (x - y))) :=
    Measure.isFiniteMeasure_map _ _
  have h3 : (Measure.pi fun _ : Fin k => volume.restrict (seen ρ L y)).map
      (fun u i => liftR ρ (u i - y)) =
      Measure.pi fun _ => (Real.toNNReal (ρ ^ d)⁻¹) • volume.restrict (boxS d L) := by
    rw [Measure.pi_map_pi fun _ => hm.aemeasurable, h1]
  rw [pi_smul_eq] at h3
  have h4 : Measurable fun (u : Fin k → Tor d) (i : Fin k) => liftR ρ (u i - y) :=
    measurable_pi_iff.2 fun i => hm.comp (measurable_pi_apply i)
  have h5 := integral_map h4.aemeasurable (f := fun u => Φ (range u))
    (μ := Measure.pi fun _ : Fin k => volume.restrict (seen ρ L y)) (h.meas k).aestronglyMeasurable
  rw [h3] at h5
  simp_rw [← range_comp]
  refine h5.symm.trans ?_
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul, Fintype.card_fin, NNReal.coe_pow,
    Real.coe_toNNReal _ (by positivity)]

lemma measureReal_seen {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} (hL : 2 * (L : ℝ) ≤ ρ) (y : Tor d) :
    (volume : Measure (Tor d)).real (seen ρ L y) = (2 * L / ρ) ^ d := by
  have h := integral_seen hρ hL y (Φ := fun _ => 1) (M := 1)
    ⟨fun _ => by simp, fun _ => measurable_const⟩ 1
  simp only [integral_const, smul_eq_mul, mul_one, pow_one, measureReal_def, Measure.pi_univ,
    Finset.univ_unique, Finset.prod_singleton, Measure.restrict_apply_univ, volume_boxS] at h
  rw [measureReal_def, h, div_pow]; ring

/-- The mean of a bounded functional of the configuration, by the number of points in the box. -/
lemma integral_cfg {ρ : ℝ} (hρ : 0 < ρ) {L : ℕ} (hL : 2 * (L : ℝ) ≤ ρ) (y : Tor d)
    {Φ : Set (Fin d → ℝ) → ℝ} {M : ℝ} (h : Adm Φ M) (m : ℕ) :
    ∫ x : Fin m → Tor d, Φ (cfg ρ L (range x) y) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((1 - (2 * L / ρ) ^ d) ^ (m - k) *
        (((ρ ^ d)⁻¹) ^ k * ∫ u : Fin k → Fin d → ℝ, Φ (range u)
          ∂(Measure.pi fun _ => volume.restrict (boxS d L)))) := by
  simp_rw [cfg_eq]
  rw [volume_pi, integral_inside m volume (measurableSet_seen ρ L y)
    (h.comp_image (measurable_liftR_sub ρ y))]
  simp_rw [integral_seen hρ hL y h]
  rw [probReal_compl_eq_one_sub (measurableSet_seen ρ L y), measureReal_seen hρ hL]

/-! ## The Poisson limit of the binomial weights -/

lemma tendsto_sub_mul {m : ℕ → ℕ} {r : ℕ → ℝ} {l : ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hr0 : ∀ᶠ j in atTop, 0 ≤ r j) (h : Tendsto (fun j => (m j : ℝ) * r j) atTop (𝓝 l)) (k : ℕ) :
    Tendsto (fun j => ((m j - k : ℕ) : ℝ) * r j) atTop (𝓝 l) := by
  have h1 : Tendsto (fun j => (m j : ℝ) * r j - k * r j) atTop (𝓝 l) := by
    simpa using h.sub (hr.const_mul (k : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h ?_ ?_
  · filter_upwards [hr0] with j hj
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ hj
    rw [sub_le_iff_le_add]
    have : m j ≤ m j - k + k := by omega
    exact_mod_cast this
  · filter_upwards [hr0] with j hj
    refine mul_le_mul_of_nonneg_right ?_ hj
    exact_mod_cast Nat.sub_le _ _

lemma tendsto_choose {m : ℕ → ℕ} {r : ℕ → ℝ} {l : ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hr0 : ∀ᶠ j in atTop, 0 ≤ r j) (h : Tendsto (fun j => (m j : ℝ) * r j) atTop (𝓝 l)) (k : ℕ) :
    Tendsto (fun j => ((m j).choose k : ℝ) * r j ^ k) atTop (𝓝 (l ^ k / k.factorial)) := by
  have h1 : ∀ k : ℕ, Tendsto (fun j => ((m j).descFactorial k : ℝ) * r j ^ k) atTop
      (𝓝 (l ^ k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have := (tendsto_sub_mul hr hr0 h k).mul ih
      rw [pow_succ']
      refine this.congr fun j => ?_
      rw [Nat.descFactorial_succ]; push_cast; ring
  refine ((h1 k).div_const (k.factorial : ℝ)).congr fun j => ?_
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; field_simp

lemma tendsto_one_sub_pow {m : ℕ → ℕ} {q : ℕ → ℝ} {c : ℝ} (hq : Tendsto q atTop (𝓝 0))
    (hq0 : ∀ᶠ j in atTop, 0 ≤ q j) (h : Tendsto (fun j => (m j : ℝ) * q j) atTop (𝓝 c)) (k : ℕ) :
    Tendsto (fun j => (1 - q j) ^ (m j - k)) atTop (𝓝 (Real.exp (-c))) := by
  have h1 := tendsto_sub_mul hq hq0 h k
  have h2 : Tendsto (fun j => Real.exp (-(((m j - k : ℕ) : ℝ) * q j) / (1 - q j))) atTop
      (𝓝 (Real.exp (-c))) := by
    refine (Real.continuous_exp.tendsto _).comp ?_
    have := h1.neg.div (tendsto_const_nhds.sub hq) (by norm_num : (1 : ℝ) - 0 ≠ 0)
    simp only [sub_zero, div_one] at this
    exact this
  have h3 : Tendsto (fun j => Real.exp (-(((m j - k : ℕ) : ℝ) * q j))) atTop
      (𝓝 (Real.exp (-c))) := (Real.continuous_exp.tendsto _).comp h1.neg
  have h4 : ∀ᶠ j in atTop, q j < 1 / 2 := hq.eventually (gt_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h2 h3 ?_ ?_
  · filter_upwards [hq0, h4] with j h0 h5
    have h6 : 0 < 1 - q j := by linarith
    have h7 : Real.exp (-q j / (1 - q j)) ≤ 1 - q j := by
      rw [← Real.le_log_iff_exp_le h6]
      refine le_trans (le_of_eq ?_) (Real.one_sub_inv_le_log_of_pos h6)
      field_simp; ring
    calc _ = Real.exp (-q j / (1 - q j)) ^ (m j - k) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le h7 _
  · filter_upwards [hq0, h4] with j h0 h5
    calc (1 - q j) ^ (m j - k) ≤ Real.exp (-q j) ^ (m j - k) :=
          pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg _) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma ae_pi_box {L k : ℕ} {p : (Fin k → Fin d → ℝ) → Prop} (h : ∀ᵐ u, p u) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin k => (volume : Measure (Fin d → ℝ)).restrict (boxS d L)),
      p u := by
  rw [← Measure.restrict_pi_pi]
  exact ae_restrict_of_ae h

/-- The local limit theorem for functionals with a bounded limit. -/
lemma poisson_limit_aux {lam : ℝ≥0} (L : ℕ) {ρ : ℕ → ℝ} {m : ℕ → ℕ} (hd : 1 ≤ d)
    (hρ : Tendsto ρ atTop atTop)
    (hm : Tendsto (fun j => (m j : ℝ) / ρ j ^ d) atTop (𝓝 (lam : ℝ)))
    {Ψ : ℕ → Set (Fin d → ℝ) → ℝ} {Ψ' : Set (Fin d → ℝ) → ℝ} {M : ℝ}
    (hΨ : ∀ j, Adm (Ψ j) M)
    (hlim : ∀ k, ∀ᵐ u : Fin k → Fin d → ℝ,
      Tendsto (fun j => Ψ j (range u)) atTop (𝓝 (Ψ' (range u)))) (y : Tor d) :
    Tendsto (fun j => ∫ x : Fin (m j) → Tor d, Ψ j (cfg (ρ j) L (range x) y)) atTop
      (𝓝 (Poi lam (volume.restrict (boxS d L)) Ψ')) := by
  set ν : Measure (Fin d → ℝ) := volume.restrict (boxS d L) with hν
  set V : ℝ := (2 * (L : ℝ)) ^ d with hV
  have hV0 : 0 ≤ V := by positivity
  have hνV : ν.real univ = V := by
    rw [measureReal_def, hν, Measure.restrict_apply_univ, volume_boxS]
  have hM0 : 0 ≤ M := (hΨ 0).nonneg
  set b : ℕ → ℕ → ℝ := fun j k => ∫ u : Fin k → Fin d → ℝ, Ψ j (range u) ∂(Measure.pi fun _ => ν)
  set t : ℕ → ℕ → ℝ := fun j k => ((m j).choose k : ℝ) *
    ((1 - (2 * L / ρ j) ^ d) ^ (m j - k) * (((ρ j ^ d)⁻¹) ^ k * b j k)) with ht
  have hρd : Tendsto (fun j => ρ j ^ d) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp hρ
  have hr : Tendsto (fun j => (ρ j ^ d)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hρd
  have hr0 : ∀ᶠ j in atTop, 0 ≤ (ρ j ^ d)⁻¹ := by
    filter_upwards [hρ.eventually_ge_atTop 0] with j hj; positivity
  have hqeq : ∀ j, (2 * (L : ℝ) / ρ j) ^ d = V * (ρ j ^ d)⁻¹ := fun j => by
    rw [div_pow, div_eq_mul_inv]
  have hq : Tendsto (fun j => (2 * (L : ℝ) / ρ j) ^ d) atTop (𝓝 0) := by
    simp_rw [hqeq]; simpa using hr.const_mul V
  have hq0 : ∀ᶠ j in atTop, 0 ≤ (2 * (L : ℝ) / ρ j) ^ d := by
    filter_upwards [hρ.eventually_ge_atTop 0] with j hj; positivity
  have hmr : Tendsto (fun j => (m j : ℝ) * (ρ j ^ d)⁻¹) atTop (𝓝 (lam : ℝ)) := by
    simpa [div_eq_mul_inv] using hm
  have hmq : Tendsto (fun j => (m j : ℝ) * (2 * (L : ℝ) / ρ j) ^ d) atTop (𝓝 (lam * V)) := by
    simp_rw [hqeq]
    refine (hmr.mul_const V).congr fun j => by ring
  have h1 : (fun j => ∑' k, t j k) =ᶠ[atTop]
      fun j => ∫ x : Fin (m j) → Tor d, Ψ j (cfg (ρ j) L (range x) y) := by
    filter_upwards [hρ.eventually_ge_atTop (max 1 (2 * L))] with j hj
    rw [integral_cfg (lt_of_lt_of_le one_pos ((le_max_left _ _).trans hj))
      ((le_max_right _ _).trans hj) y (hΨ j)]
    refine tsum_eq_sum fun k hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    simp only [ht]
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  refine Tendsto.congr' h1 ?_
  rw [Poi]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k => M * (((lam + 1) * V) ^ k / k.factorial))
    ((Real.summable_pow_div_factorial _).mul_left M) (fun k => ?_) ?_
  · have hb : Tendsto (fun j => b j k) atTop
        (𝓝 (∫ u : Fin k → Fin d → ℝ, Ψ' (range u) ∂(Measure.pi fun _ => ν))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => M)
        (fun j => ((hΨ j).meas k).aestronglyMeasurable) (integrable_const _)
        (fun j => ae_of_all _ fun u => by simpa using (hΨ j).bd _) (ae_pi_box (hlim k))
    have := ((tendsto_choose hr hr0 hmr k).mul (tendsto_one_sub_pow hq hq0 hmq k)).mul hb
    refine (this.congr fun j => ?_).trans_eq ?_
    · simp only [ht]; ring
    · rw [hνV]; congr 1; ring
  · have h2 : ∀ᶠ j in atTop, (m j : ℝ) * (ρ j ^ d)⁻¹ < lam + 1 :=
      hmr.eventually (gt_mem_nhds (by linarith))
    have h3 : ∀ᶠ j in atTop, (2 * (L : ℝ) / ρ j) ^ d < 1 := hq.eventually (gt_mem_nhds one_pos)
    filter_upwards [hr0, hq0, h2, h3] with j hj1 hj2 hj3 hj4 k
    have hbk : ‖b j k‖ ≤ M * V ^ k := by
      have := (hΨ j).abs_integral_le (ι := Fin k) ν
      rwa [hνV, Fintype.card_fin] at this
    have hpow : ‖(1 - (2 * (L : ℝ) / ρ j) ^ d) ^ (m j - k)‖ ≤ 1 := by
      rw [Real.norm_of_nonneg (pow_nonneg (by linarith) _)]
      exact pow_le_one₀ (by linarith) (by linarith)
    have hch : ((m j).choose k : ℝ) ≤ (m j : ℝ) ^ k / k.factorial := Nat.choose_le_pow_div k (m j)
    simp only [ht]
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (pow_nonneg hj1 k)]
    calc ((m j).choose k : ℝ) * (‖(1 - (2 * (L : ℝ) / ρ j) ^ d) ^ (m j - k)‖ *
          (((ρ j ^ d)⁻¹) ^ k * ‖b j k‖))
        ≤ ((m j : ℝ) ^ k / k.factorial) * (1 * (((ρ j ^ d)⁻¹) ^ k * (M * V ^ k))) := by gcongr
      _ = M * V ^ k / k.factorial * ((m j : ℝ) * (ρ j ^ d)⁻¹) ^ k := by rw [mul_pow]; ring
      _ ≤ M * V ^ k / k.factorial * (lam + 1) ^ k := by gcongr
      _ = _ := by rw [mul_pow]; ring

end PoissonLimit

open PoissonLimit

/-- Local limit theorem: the means of uniformly bounded functionals `Ψ j` of the nodes in a fixed box
converge to the mean of `Ψ'` of the Poisson process in this box, when `Ψ j` converges to `Ψ'` at
almost every finite configuration. -/
theorem poisson_limit (hd : 1 ≤ d) {lam : ℝ≥0} (L : ℕ) {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (hρ : Tendsto ρ atTop atTop)
    (hm : Tendsto (fun j => (m j : ℝ) / ρ j ^ d) atTop (𝓝 (lam : ℝ)))
    {Ψ : ℕ → Set (Fin d → ℝ) → ℝ} {Ψ' : Set (Fin d → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ j T, |Ψ j T| ≤ M)
    (hmeas : ∀ j k, Measurable fun u : Fin k → Fin d → ℝ => Ψ j (range u))
    (hmeas' : ∀ k, Measurable fun u : Fin k → Fin d → ℝ => Ψ' (range u))
    (hlim : ∀ k, ∀ᵐ u : Fin k → Fin d → ℝ,
      Tendsto (fun j => Ψ j (range u)) atTop (𝓝 (Ψ' (range u)))) (y : Tor d) :
    Tendsto (fun j => ∫ x : Fin (m j) → Tor d, Ψ j (cfg (ρ j) L (range x) y)) atTop
      (𝓝 (∫ ω, Ψ' (pppPoints ω ∩ boxS d L) ∂(pppMeasure d lam))) := by
  have hΨ : ∀ j, Adm (Ψ j) M := fun j => ⟨hM j, hmeas j⟩
  have hM0 : 0 ≤ M := (hΨ 0).nonneg
  set Ψc : Set (Fin d → ℝ) → ℝ := fun T => max (-M) (min M (Ψ' T)) with hc
  have hΨc : Adm Ψc M := by
    refine ⟨fun T => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      fun k => measurable_const.max (measurable_const.min (hmeas' k))⟩
  have hae : ∀ k, ∀ᵐ u : Fin k → Fin d → ℝ, Ψ' (range u) = Ψc (range u) := fun k => by
    filter_upwards [hlim k] with u hu
    have h1 : Ψ' (range u) ≤ M := le_of_tendsto hu
      (Eventually.of_forall fun j => (abs_le.1 (hM j _)).2)
    have h2 : -M ≤ Ψ' (range u) := ge_of_tendsto hu
      (Eventually.of_forall fun j => (abs_le.1 (hM j _)).1)
    simp only [hc]; rw [min_eq_right h1, max_eq_right h2]
  have h0 : Adm (fun T => if Ψ' T = Ψc T then (0 : ℝ) else 1) 1 := by
    refine ⟨fun T => by split_ifs <;> simp, fun k => ?_⟩
    exact Measurable.ite (measurableSet_eq_fun (hmeas' k) (hΨc.meas k)) measurable_const
      measurable_const
  have h1 : ∀ᵐ ω ∂(pppMeasure d lam), Ψ' (pppPoints ω ∩ boxS d L) = Ψc (pppPoints ω ∩ boxS d L) := by
    have h2 := integral_ppp_box hd lam L h0
    have h3 : Poi lam (volume.restrict (boxS d L))
        (fun T => if Ψ' T = Ψc T then (0 : ℝ) else 1) = 0 := by
      rw [Poi]
      convert tsum_zero with k
      rw [integral_eq_zero_of_ae, mul_zero]
      filter_upwards [ae_pi_box (hae k)] with u hu
      simp [hu]
    rw [h3, integral_eq_zero_iff_of_nonneg_ae] at h2
    · filter_upwards [h2] with ω hω
      by_contra hne
      simp [hne] at hω
    · exact ae_of_all _ fun ω => by simp only [Pi.zero_apply]; split_ifs <;> simp
    · exact Integrable.of_bound (C := 1) (aemeasurable_ppp_box hd lam L h0).aestronglyMeasurable
        (ae_of_all _ fun ω => by simpa using h0.bd _)
  rw [integral_congr_ae h1, integral_ppp_box hd lam L hΨc]
  refine poisson_limit_aux L hd hρ hm hΨ (fun k => ?_) y
  filter_upwards [hlim k, hae k] with u hu1 hu2
  rwa [← hu2]

/-- Monotone coupling of the Poisson processes of two intensities (thinning). -/
theorem ppp_coupling (d : ℕ) {lam lam' : ℝ≥0} (h : lam ≤ lam') :
    ∃ P : Measure (PPPSpace d × PPPSpace d), IsProbabilityMeasure P ∧
      P.map Prod.fst = pppMeasure d lam ∧ P.map Prod.snd = pppMeasure d lam' ∧
      ∀ᵐ w ∂P, pppPoints w.1 ⊆ pppPoints w.2 := by
  let σ : Measure (ℕ → Fin d → ℝ) := Measure.infinitePi fun _ : ℕ => unitCubeMeasure d
  let Q : Measure (ℕ × ℕ × (ℕ → Fin d → ℝ)) := (ProbabilityTheory.poissonMeasure lam).prod
    ((ProbabilityTheory.poissonMeasure (lam' - lam)).prod σ)
  let f1 : ℕ × ℕ × (ℕ → Fin d → ℝ) → Cell d := Prod.map id Prod.snd
  let f2 : ℕ × ℕ × (ℕ → Fin d → ℝ) → Cell d := fun a => (a.1 + a.2.1, a.2.2)
  have hf1 : Measurable f1 := measurable_id.prodMap measurable_snd
  have hf2 : Measurable f2 := (measurable_fst.add (measurable_fst.comp measurable_snd)).prodMk
    (measurable_snd.comp measurable_snd)
  have h1 : Q.map f1 = cellLaw d lam := by
    rw [← Measure.map_prod_map _ _ measurable_id measurable_snd, Measure.map_id,
      measurePreserving_snd.map_eq]
    rfl
  have h2 : Q.map f2 = cellLaw d lam' := by
    have h3 : Q = (((ProbabilityTheory.poissonMeasure lam).prod
        (ProbabilityTheory.poissonMeasure (lam' - lam))).prod σ).map MeasurableEquiv.prodAssoc :=
      (measurePreserving_prodAssoc _ _ _).map_eq.symm
    have h4 : f2 ∘ (MeasurableEquiv.prodAssoc : (ℕ × ℕ) × (ℕ → Fin d → ℝ) ≃ᵐ _) =
        Prod.map (fun p : ℕ × ℕ => p.1 + p.2) id := rfl
    rw [h3, Measure.map_map hf2 (MeasurableEquiv.measurable _), h4,
      ← Measure.map_prod_map _ _ measurable_add measurable_id, Measure.map_id]
    change ((ProbabilityTheory.poissonMeasure lam).conv
      (ProbabilityTheory.poissonMeasure (lam' - lam))).prod σ = _
    rw [ProbabilityTheory.poissonMeasure_conv_poissonMeasure, add_tsub_cancel_of_le h]
    rfl
  let W : Measure ((Fin d → ℤ) → ℕ × ℕ × (ℕ → Fin d → ℝ)) := Measure.infinitePi fun _ => Q
  have hg1 : Measurable fun (w : (Fin d → ℤ) → ℕ × ℕ × (ℕ → Fin d → ℝ)) z => f1 (w z) :=
    measurable_pi_iff.2 fun z => hf1.comp (measurable_pi_apply z)
  have hg2 : Measurable fun (w : (Fin d → ℤ) → ℕ × ℕ × (ℕ → Fin d → ℝ)) z => f2 (w z) :=
    measurable_pi_iff.2 fun z => hf2.comp (measurable_pi_apply z)
  let g : ((Fin d → ℤ) → ℕ × ℕ × (ℕ → Fin d → ℝ)) → PPPSpace d × PPPSpace d :=
    fun w => (fun z => f1 (w z), fun z => f2 (w z))
  have hg : Measurable g := hg1.prodMk hg2
  refine ⟨W.map g, (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).2 inferInstance,
    ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hg]
    change W.map (fun w z => f1 (w z)) = _
    rw [Measure.infinitePi_map_pi _ fun _ => hf1]
    simp_rw [h1]; rfl
  · rw [Measure.map_map measurable_snd hg]
    change W.map (fun w z => f2 (w z)) = _
    rw [Measure.infinitePi_map_pi _ fun _ => hf2]
    simp_rw [h2]; rfl
  · have hsub : ∀ w, pppPoints (g w).1 ⊆ pppPoints (g w).2 := by
      rintro w x ⟨z, i, hi, hx⟩
      exact ⟨z, i, lt_of_lt_of_le hi (Nat.le_add_right _ _), hx⟩
    obtain ⟨S, hS, hS2⟩ : ∃ S : Set (PPPSpace d × PPPSpace d), MeasurableSet S ∧
        (∀ w, g w ∈ S) ∧ ∀ p ∈ S, pppPoints p.1 ⊆ pppPoints p.2 := by
      refine ⟨{p | ∀ z, (p.1 z).1 ≤ (p.2 z).1 ∧ (p.1 z).2 = (p.2 z).2}, ?_, ?_, ?_⟩
      · simp only [setOf_forall]
        refine MeasurableSet.iInter fun z => ?_
        have m1 : Measurable fun p : PPPSpace d × PPPSpace d => p.1 z :=
          (measurable_pi_apply z).comp measurable_fst
        have m2 : Measurable fun p : PPPSpace d × PPPSpace d => p.2 z :=
          (measurable_pi_apply z).comp measurable_snd
        exact (measurableSet_le (measurable_fst.comp m1) (measurable_fst.comp m2)).inter
          (measurableSet_eq_fun (measurable_snd.comp m1) (measurable_snd.comp m2))
      · exact fun w z => ⟨Nat.le_add_right _ _, rfl⟩
      · rintro p hp x ⟨z, i, hi, hx⟩
        exact ⟨z, i, hi.trans_le (hp z).1, fun a => by rw [hx a, (hp z).2]⟩
    have h5 : ∀ᵐ p ∂(W.map g), p ∈ S :=
      (ae_map_iff hg.aemeasurable hS).2 (ae_of_all _ hS2.1)
    filter_upwards [h5] with p hp using hS2.2 p hp

end

end RandomNodeTrigonometricInterpolationHasSecond
