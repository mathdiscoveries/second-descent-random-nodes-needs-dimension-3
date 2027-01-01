/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.CellsAux
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Independent uniform nodes seen at a smaller scale

A uniform point `x` of the torus is a uniform cell of side `1 / K` together with an independent
uniform point `K • x`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- Indices of the nodes in the open cube of side `1 / K` about `y`. -/
def nearI {m : ℕ} (K : ℕ) (x : Fin m → Tor d) (y : Tor d) : Finset (Fin m) :=
  Finset.univ.filter fun i => ‖x i - y‖ < 1 / 2 / K

namespace Cells

instance isProbabilityMeasure_circle : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  ⟨UnitAddCircle.measure_univ⟩

/-! ### One point -/

/-- One coordinate of the law of a point in the cell about the origin. -/
lemma circ_law {K : ℕ} (hK : 1 ≤ K) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    volume ({t : UnitAddCircle | ‖t‖ < 1 / 2 / K} ∩ (fun t => K • t) ⁻¹' A) =
      ENNReal.ofReal (K : ℝ)⁻¹ * volume A := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hU : MeasurableSet ({t : UnitAddCircle | ‖t‖ < 1 / 2 / K} ∩ (fun t => K • t) ⁻¹' A) :=
    (measurableSet_lt measurable_norm measurable_const).inter
      ((continuous_nsmul K).measurable hA)
  have hnorm : ∀ x : ℝ, |x| ≤ 1 / 2 → ‖(x : UnitAddCircle)‖ = |x| := fun x hx =>
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using hx)
  rw [AddCircle.add_projection_respects_measure 1 (-(1 / 2)) hU,
    AddCircle.add_projection_respects_measure 1 (-(1 / 2)) hA]
  have h1 : QuotientAddGroup.mk ⁻¹' ({t : UnitAddCircle | ‖t‖ < 1 / 2 / K} ∩
        (fun t => K • t) ⁻¹' A) ∩ Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) =
      ((K : ℝ) * ·) ⁻¹' ({u : ℝ | |u| < 1 / 2} ∩ {u : ℝ | (u : UnitAddCircle) ∈ A}) := by
    ext x
    have hsm : K • (x : UnitAddCircle) = (((K : ℝ) * x : ℝ) : UnitAddCircle) := by
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
    have habs : |(K : ℝ) * x| = K * |x| := by rw [abs_mul, abs_of_pos hK0]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      have hx : |x| ≤ 1 / 2 := abs_le.2 ⟨h3.le, by linarith⟩
      have h1' : ‖(x : UnitAddCircle)‖ < 1 / 2 / K := h1
      rw [hnorm x hx, lt_div_iff₀ hK0] at h1'
      refine ⟨?_, ?_⟩
      · change |(K : ℝ) * x| < 1 / 2
        rw [habs]; linarith
      · change (((K : ℝ) * x : ℝ) : UnitAddCircle) ∈ A
        rw [← hsm]; exact h2
    · rintro ⟨h1, h2⟩
      have h1' : |(K : ℝ) * x| < 1 / 2 := h1
      rw [habs] at h1'
      have hx : |x| < 1 / 2 := by nlinarith [abs_nonneg x]
      have h2' : (((K : ℝ) * x : ℝ) : UnitAddCircle) ∈ A := h2
      rw [← hsm] at h2'
      refine ⟨⟨?_, h2'⟩, ?_, ?_⟩
      · change ‖(x : UnitAddCircle)‖ < 1 / 2 / K
        rw [hnorm x hx.le, lt_div_iff₀ hK0]; linarith
      · linarith [(abs_lt.1 hx).1]
      · linarith [(abs_lt.1 hx).2]
  rw [h1, Real.volume_preimage_mul_left hK0.ne', abs_of_pos (inv_pos.2 hK0)]
  congr 1
  refine measure_congr ?_
  have h2 : ∀ᵐ u : ℝ, u ≠ 1 / 2 := by simp [ae_iff]
  filter_upwards [h2] with u hu
  refine propext ⟨fun h => ⟨h.2, ?_, ?_⟩, fun h => ⟨?_, h.1⟩⟩
  · have h3 : |u| < 1 / 2 := h.1
    linarith [(abs_lt.1 h3).1]
  · have h3 : |u| < 1 / 2 := h.1
    linarith [(abs_lt.1 h3).2]
  · have h3 := h.2.1
    have h4 := h.2.2
    exact abs_lt.2 ⟨h3, lt_of_le_of_ne (by linarith) hu⟩

lemma measurable_nsmul_sub (K : ℕ) (b : Tor d) : Measurable fun x : Tor d => K • (x - b) :=
  (Continuous.const_smul (continuous_id.sub continuous_const) K).measurable

/-- Law of a point in the cell about `b`. -/
lemma cell_law {K : ℕ} (hK : 1 ≤ K) (b : Tor d) {A : Set (Tor d)} (hA : MeasurableSet A) :
    volume ({x : Tor d | ‖x - b‖ < 1 / 2 / K} ∩ (fun x => K • (x - b)) ⁻¹' A) =
      ENNReal.ofReal ((K : ℝ) ^ d)⁻¹ * volume A := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hr : (0 : ℝ) < 1 / 2 / K := by positivity
  have hb : MeasurableSet {x : Tor d | ‖x‖ < 1 / 2 / K} :=
    measurableSet_lt measurable_norm measurable_const
  have hT : Measurable fun x : Tor d => K • x := by
    simpa using measurable_nsmul_sub K (0 : Tor d)
  have h0 : volume ({x : Tor d | ‖x‖ < 1 / 2 / K} ∩ (fun x => K • x) ⁻¹' A) =
      ENNReal.ofReal ((K : ℝ) ^ d)⁻¹ * volume A := by
    have hT1 : Measurable fun t : UnitAddCircle => K • t := (continuous_nsmul K).measurable
    have hb1 : MeasurableSet {t : UnitAddCircle | ‖t‖ < 1 / 2 / K} :=
      measurableSet_lt measurable_norm measurable_const
    have h1 : ((volume : Measure UnitAddCircle).restrict {t | ‖t‖ < 1 / 2 / K}).map
        (fun t => K • t) = ENNReal.ofReal (K : ℝ)⁻¹ • volume := by
      ext B hB
      rw [Measure.map_apply hT1 hB, Measure.restrict_apply (hT1 hB), inter_comm, circ_law hK hB]
      rfl
    haveI : IsFiniteMeasure (ENNReal.ofReal (K : ℝ)⁻¹ • (volume : Measure UnitAddCircle)) :=
      Measure.smul_finite _ ENNReal.ofReal_ne_top
    have h2 : ((volume : Measure (Tor d)).restrict {x | ‖x‖ < 1 / 2 / K}).map (fun x => K • x) =
        ENNReal.ofReal ((K : ℝ) ^ d)⁻¹ • volume := by
      have h3 : {x : Tor d | ‖x‖ < 1 / 2 / K} =
          univ.pi fun _ => {t : UnitAddCircle | ‖t‖ < 1 / 2 / K} := by
        ext x; rw [mem_univ_pi]; exact pi_norm_lt_iff hr
      rw [h3, volume_pi, Measure.restrict_pi_pi]
      have h4 : (fun x : Tor d => K • x) = fun x a => K • x a := rfl
      rw [h4, Measure.pi_map_pi fun _ => hT1.aemeasurable]
      simp_rw [h1]
      refine Measure.pi_eq fun s _ => ?_
      simp only [Measure.smul_apply, Measure.pi_pi, smul_eq_mul, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow (inv_nonneg.2 hK0.le), inv_pow]
    have h5 := congrArg (fun μ : Measure (Tor d) => μ A) h2
    simp only [Measure.map_apply hT hA, Measure.restrict_apply (hT hA)] at h5
    rw [inter_comm, h5]; rfl
  rw [← h0, ← (measurePreserving_sub_right (volume : Measure (Tor d)) b).measure_preimage
    (hb.inter (hT hA)).nullMeasurableSet]
  rfl

lemma measurePreserving_nsmul_sub {K : ℕ} (hK : 1 ≤ K) (b : Tor d) :
    MeasurePreserving (fun x : Tor d => K • (x - b)) := by
  have h1 : MeasurePreserving fun t : UnitAddCircle => K • t := by
    have := Measure.measurePreserving_zsmul (volume : Measure UnitAddCircle)
      (n := (K : ℤ)) (by exact_mod_cast (by omega : K ≠ 0))
    simpa using this
  have h2 : MeasurePreserving fun x : Tor d => K • x := by
    have := measurePreserving_pi (fun _ : Fin d => (volume : Measure UnitAddCircle))
      (fun _ => volume) fun _ => h1
    exact this
  exact h2.comp (measurePreserving_sub_right (volume : Measure (Tor d)) b)

/-! ### A grid of disjoint cells -/

/-- Centres of the cells: the points with coordinates `j / K`. -/
def cen (K : ℕ) (κ : Fin d → Fin K) : Tor d := fun a => ((((κ a : ℕ) : ℝ) / K : ℝ) : UnitAddCircle)

lemma nsmul_cen {K : ℕ} (hK : 1 ≤ K) (κ : Fin d → Fin K) : K • cen K κ = 0 := by
  have hK0 : (K : ℝ) ≠ 0 := by exact_mod_cast (by omega : K ≠ 0)
  funext a
  change K • ((((κ a : ℕ) : ℝ) / K : ℝ) : UnitAddCircle) = 0
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ hK0]
  have := AddCircle.coe_nsmul (p := (1 : ℝ)) (n := (κ a : ℕ)) (x := 1)
  rw [AddCircle.coe_period, smul_zero, nsmul_eq_mul, mul_one] at this
  exact this

lemma cen_sep {K : ℕ} (hK : 1 ≤ K) {κ κ' : Fin d → Fin K} (h : κ ≠ κ') :
    1 / (K : ℝ) ≤ ‖cen K κ - cen K κ'‖ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h
  refine le_trans ?_ (norm_le_pi_norm (cen K κ - cen K κ') a)
  have h1 : (cen K κ - cen K κ') a =
      ((((κ a : ℕ) : ℝ) / K - ((κ' a : ℕ) : ℝ) / K : ℝ) : UnitAddCircle) := by
    simp [cen, AddCircle.coe_sub]
  rw [h1, UnitAddCircle.norm_eq]
  set z : ℤ := round (((κ a : ℕ) : ℝ) / K - ((κ' a : ℕ) : ℝ) / K) with hz
  have h2 : ((κ a : ℕ) : ℝ) / K - ((κ' a : ℕ) : ℝ) / K - z =
      (((κ a : ℕ) : ℤ) - ((κ' a : ℕ) : ℤ) - K * z : ℤ) / (K : ℝ) := by
    push_cast; field_simp
  rw [h2, abs_div, abs_of_pos hK0]
  gcongr
  have h3 : (((κ a : ℕ) : ℤ) - ((κ' a : ℕ) : ℤ) - K * z : ℤ) ≠ 0 := by
    intro h0
    have h4 : (((κ a : ℕ) : ℤ)) = ((κ' a : ℕ) : ℤ) := by
      have e1 : (((κ a : ℕ) : ℤ) - ((κ' a : ℕ) : ℤ)) = K * z := by linarith
      have b1 := (κ a).2
      have b2 := (κ' a).2
      have hz0 : z = 0 := by
        by_contra hne
        have hKz : (0 : ℤ) < K := by exact_mod_cast hK
        rcases lt_or_gt_of_ne hne with h | h
        · have : (K : ℤ) * z ≤ K * (-1) := by gcongr; omega
          omega
        · have : (K : ℤ) * 1 ≤ K * z := by gcongr; omega
          omega
      rw [hz0, mul_zero] at e1; linarith
    exact ha (Fin.ext (by exact_mod_cast h4))
  exact_mod_cast Int.one_le_abs h3

/-- The open cells of the grid about `y`. -/
def gcell (K : ℕ) (y : Tor d) (κ : Fin d → Fin K) : Set (Tor d) :=
  {x | ‖x - (y + cen K κ)‖ < 1 / 2 / K}

lemma measurableSet_gcell (K : ℕ) (y : Tor d) (κ : Fin d → Fin K) :
    MeasurableSet (gcell K y κ) :=
  measurableSet_lt (measurable_id.sub_const _).norm measurable_const

lemma gcell_disjoint {K : ℕ} (hK : 1 ≤ K) (y : Tor d) :
    Pairwise fun κ κ' => Disjoint (gcell K y κ) (gcell K y κ') := by
  intro κ κ' h
  refine Set.disjoint_left.2 fun x h1 h2 => ?_
  have h1' : ‖x - (y + cen K κ)‖ < 1 / 2 / K := h1
  have h2' : ‖x - (y + cen K κ')‖ < 1 / 2 / K := h2
  have h3 := cen_sep hK h
  have h4 : cen K κ - cen K κ' = (x - (y + cen K κ')) - (x - (y + cen K κ)) := by abel
  rw [h4] at h3
  have h5 := h3.trans (norm_sub_le _ _)
  have h6 : (1 : ℝ) / 2 / K + 1 / 2 / K = 1 / K := by ring
  linarith

lemma gcell_law {K : ℕ} (hK : 1 ≤ K) (y : Tor d) (κ : Fin d → Fin K) {A : Set (Tor d)}
    (hA : MeasurableSet A) :
    volume (gcell K y κ ∩ (fun x => K • (x - y)) ⁻¹' A) =
      ENNReal.ofReal ((K : ℝ) ^ d)⁻¹ * volume A := by
  rw [← cell_law hK (y + cen K κ) hA]
  congr 2
  ext x
  have : K • (x - (y + cen K κ)) = K • (x - y) := by
    rw [← sub_sub, smul_sub, nsmul_cen hK, sub_zero]
  simp only [mem_preimage, this]

lemma sum_volume_gcell {K : ℕ} (hK : 1 ≤ K) (y : Tor d) :
    ∑ κ : Fin d → Fin K, volume (gcell K y κ) = 1 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∀ κ : Fin d → Fin K, volume (gcell K y κ) = ENNReal.ofReal ((K : ℝ) ^ d)⁻¹ :=
    fun κ => by simpa using gcell_law hK y κ MeasurableSet.univ
  simp_rw [h1]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  rw [mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one]

/-- Splitting of independent uniform nodes over the cells of a grid: given the cell indices, the
configurations in different cells are independent. -/
theorem grid_lintegral {m : ℕ} {K : ℕ} (hK : 1 ≤ K) (y : Tor d)
    (G : (Fin d → Fin K) → Finset (Fin m) → (Fin m → Tor d) → ℝ≥0∞)
    (hG : ∀ κ I, Measurable (G κ I))
    (hdep : ∀ κ I w w', (∀ i ∈ I, w i = w' i) → G κ I w = G κ I w') :
    ∫⁻ x : Fin m → Tor d, ∏ κ, G κ (nearI K x (y + cen K κ)) (fun i => K • (x i - y)) =
      ∑ σ : Fin m → Fin d → Fin K, ENNReal.ofReal ((K : ℝ) ^ d)⁻¹ ^ m *
        ∏ κ, ∫⁻ w : Fin m → Tor d, G κ (Finset.univ.filter fun i => σ i = κ) w := by
  obtain ⟨c, hc, hcU⟩ := exists_index (measurableSet_gcell K y) (gcell_disjoint hK y)
    (sum_volume_gcell hK y)
  have hae : ∀ᵐ x : Fin m → Tor d, ∀ i κ, x i ∈ gcell K y κ ↔ c (x i) = κ :=
    ae_all_iff.2 fun i => (measurePreserving_eval (fun _ : Fin m => (volume : Measure (Tor d)))
      i).quasiMeasurePreserving.ae hcU
  have hlaw : ∀ κ (A : Set (Tor d)), MeasurableSet A →
      volume (c ⁻¹' {κ} ∩ (fun x => K • (x - y)) ⁻¹' A) =
        ENNReal.ofReal ((K : ℝ) ^ d)⁻¹ * volume A := fun κ A hA => by
    rw [← gcell_law hK y κ hA]
    refine measure_congr ?_
    filter_upwards [hcU] with x hx
    exact propext (and_congr (hx κ).symm Iff.rfl)
  have h1 := lintegral_cells (m := m) hc (measurable_nsmul_sub K y) hlaw
    (fun σ w => ∏ κ, G κ (Finset.univ.filter fun i => σ i = κ) w)
    fun σ => Finset.measurable_prod _ fun κ _ => hG κ _
  calc _ = _ := lintegral_congr_ae (by
        filter_upwards [hae] with x hx
        refine Finset.prod_congr rfl fun κ _ => ?_
        congr 1
        ext i; simp only [nearI, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx i κ)
    _ = _ := h1
    _ = _ := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1
        exact lintegral_blocks σ volume _ (fun κ => hG κ _) fun κ w w' h =>
          hdep κ _ w w' fun i hi => h i (by simpa using hi)

end Cells

lemma nearS_range {m : ℕ} (K : ℕ) (x : Fin m → Tor d) (y : Tor d) :
    nearS K (1 / 2) (range x) y = (fun i => K • x i) '' (nearI K x y : Set (Fin m)) := by
  ext z
  simp only [nearS, nearI, mem_image, Finset.coe_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨⟨i, rfl⟩, h⟩, rfl⟩
    exact ⟨i, h, rfl⟩
  · rintro ⟨i, h, rfl⟩
    exact ⟨x i, ⟨⟨i, rfl⟩, h⟩, rfl⟩

/-- Joint law of the set of near indices and of the magnified positions of all nodes. -/
theorem near_law {m : ℕ} {K : ℕ} (hK : 1 ≤ K) (y : Tor d)
    (f : Finset (Fin m) → (Fin m → Tor d) → ℝ≥0∞) (hf : ∀ I, Measurable (f I)) :
    ∫⁻ x : Fin m → Tor d, f (nearI K x y) (fun i => K • (x i - y)) =
      ∑ I : Finset (Fin m), ENNReal.ofReal (((K : ℝ) ^ d)⁻¹ ^ I.card *
        (1 - ((K : ℝ) ^ d)⁻¹) ^ (m - I.card)) * ∫⁻ w : Fin m → Tor d, f I w := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set q : ℝ := ((K : ℝ) ^ d)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hK1)
  have hU : MeasurableSet {x : Tor d | ‖x - y‖ < 1 / 2 / K} :=
    measurableSet_lt (measurable_id.sub_const _).norm measurable_const
  let c : Tor d → Bool := fun x => decide (‖x - y‖ < 1 / 2 / K)
  have hcT : c ⁻¹' {true} = {x : Tor d | ‖x - y‖ < 1 / 2 / K} := by ext x; simp [c]
  have hcF : c ⁻¹' {false} = {x : Tor d | ‖x - y‖ < 1 / 2 / K}ᶜ := by ext x; simp [c]
  have hc : Measurable c := measurable_to_countable' fun b => by
    cases b
    · rw [hcF]; exact hU.compl
    · rw [hcT]; exact hU
  have hlaw : ∀ (b : Bool) (A : Set (Tor d)), MeasurableSet A →
      volume (c ⁻¹' {b} ∩ (fun x => K • (x - y)) ⁻¹' A) =
        ENNReal.ofReal (if b then q else 1 - q) * volume A := by
    intro b A hA
    have h1 := Cells.cell_law hK y hA
    cases b
    · have h2 := (Cells.measurePreserving_nsmul_sub hK y).measure_preimage hA.nullMeasurableSet
      have h3 := measure_inter_add_diff (μ := (volume : Measure (Tor d)))
        ((fun x => K • (x - y)) ⁻¹' A) hU
      rw [h2, inter_comm, h1] at h3
      rw [hcF, inter_comm, ← diff_eq]
      have h4 : volume A = ENNReal.ofReal q * volume A + ENNReal.ofReal (1 - q) * volume A := by
        rw [← add_mul, ← ENNReal.ofReal_add hq0 (by linarith), add_sub_cancel, ENNReal.ofReal_one,
          one_mul]
      have h5 : ENNReal.ofReal q * volume A ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
      simpa using (ENNReal.add_right_inj h5).1 (h3.trans h4)
    · rw [hcT, h1]; simp [hq]
  have h1 := Cells.lintegral_cells (m := m) hc (Cells.measurable_nsmul_sub K y) hlaw
    (fun σ w => f (Finset.univ.filter fun i => σ i = true) w) fun σ => hf _
  have h2 : ∀ x : Fin m → Tor d, nearI K x y = Finset.univ.filter fun i => c (x i) = true :=
    fun x => by ext i; simp [nearI, c]
  simp_rw [h2]
  refine h1.trans ?_
  let e : (Fin m → Bool) ≃ Finset (Fin m) :=
    { toFun := fun σ => Finset.univ.filter fun i => σ i = true
      invFun := fun I i => decide (i ∈ I)
      left_inv := fun σ => by funext i; simp
      right_inv := fun I => by ext i; simp }
  refine Fintype.sum_equiv e _ _ fun σ => ?_
  congr 1
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by split_ifs <;> linarith, Finset.prod_ite,
    Finset.prod_const, Finset.prod_const]
  congr 3
  have h3 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
    fun i => σ i = true
  rw [Finset.card_univ, Fintype.card_fin] at h3
  change _ = m - (Finset.univ.filter fun i => σ i = true).card
  omega

namespace Cells

/-- Exponential moment of the number of near nodes. -/
lemma near_exp {m K : ℕ} (hK : 1 ≤ K) (y : Tor d) (θ : ℝ) :
    ∫⁻ x : Fin m → Tor d, ENNReal.ofReal (Real.exp (θ * (nearI K x y).card)) ≤
      ENNReal.ofReal (Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp θ - 1))) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  rw [near_law hK y (fun I _ => ENNReal.ofReal (Real.exp (θ * I.card))) fun _ => measurable_const]
  set q : ℝ := ((K : ℝ) ^ d)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : 0 ≤ 1 - q := sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_pow₀ hK1))
  simp only [lintegral_const, measure_univ, mul_one]
  have h1 : ∀ I : Finset (Fin m), ENNReal.ofReal (q ^ I.card * (1 - q) ^ (m - I.card)) *
      ENNReal.ofReal (Real.exp (θ * I.card)) =
      ENNReal.ofReal ((q * Real.exp θ) ^ I.card * (1 - q) ^ (m - I.card)) := fun I => by
    rw [← ENNReal.ofReal_mul (by positivity), mul_comm θ, Real.exp_nat_mul]
    congr 1; ring
  simp_rw [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg fun I _ => by positivity]
  refine ENNReal.ofReal_le_ofReal ?_
  have h2 := Fintype.sum_pow_mul_eq_add_pow (Fin m) (q * Real.exp θ) (1 - q)
  rw [Fintype.card_fin] at h2
  rw [h2]
  calc (q * Real.exp θ + (1 - q)) ^ m ≤ Real.exp (q * (Real.exp θ - 1)) ^ m := by
        refine pow_le_pow_left₀ (by positivity) ?_ m
        have := Real.add_one_le_exp (q * (Real.exp θ - 1))
        linarith
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring

lemma vol_pos (hΩ : IsBody Ω) : 0 < (volume Ω).toReal :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ hΩ.int).ne'
    hΩ.compact.measure_lt_top.ne

/-- The constants of all Chernoff bounds for the number of nodes in a cell. -/
lemma chernoff_gap (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ γ₁ δ : ℝ} (hγ₁ : 0 < γ₁) (hδ : 0 ≤ δ)
    (hδ1 : δ < 1) (h : γ₁ < γ * (1 - δ) ^ d) :
    ∃ θ η₀ c ℓ₀ : ℝ, 0 < θ ∧ 0 < η₀ ∧ 0 < c ∧ 1 ≤ ℓ₀ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₀ * K ≤ ρ →
      ∀ m : ℕ, (m : ℝ) ≤ pc Ω ρ / γ → ∀ η, 0 ≤ η → η ≤ η₀ →
        m * ((K : ℝ) ^ d)⁻¹ * (Real.exp (θ + η) - 1) -
          θ * ((pc Ω ((1 - δ) * (ρ / K)) : ℝ) / γ₁ - 1) ≤ -c * (ρ / K) ^ d := by
  obtain ⟨C, hC, hpc⟩ := pc_asymptotic hΩ
  set v := (volume Ω).toReal with hv
  have hv0 : 0 < v := vol_pos hΩ
  have hδ2 : 0 < 1 - δ := by linarith
  have hδd : 0 < (1 - δ) ^ d := by positivity
  have hγ : 0 < γ := by
    by_contra h0
    have : γ * (1 - δ) ^ d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h0) hδd.le
    linarith
  set a := v / γ with ha
  set b := v * (1 - δ) ^ d / γ₁ with hb
  have ha0 : 0 < a := by positivity
  have hab : a < b := by
    rw [ha, hb, div_lt_div_iff₀ hγ hγ₁]; nlinarith
  set θ := min 1 ((b - a) / (2 * a)) with hθ
  have hθ0 : 0 < θ := lt_min one_pos (div_pos (by linarith) (by positivity))
  have hθ1 : θ ≤ 1 := min_le_left _ _
  have hθ2 : a * θ ≤ (b - a) / 2 := by
    have := min_le_right 1 ((b - a) / (2 * a))
    rw [← hθ, le_div_iff₀ (by positivity)] at this; linarith
  have hexp : Real.exp θ - 1 ≤ θ + θ ^ 2 := by
    have := Real.abs_exp_sub_one_sub_id_le (x := θ) (by rw [abs_of_pos hθ0]; exact hθ1)
    linarith [(abs_le.1 this).2]
  set c := θ * (b - a) / 4 with hc
  have hc0 : 0 < c := by have : 0 < b - a := by linarith
                         positivity
  let h' : ℝ × ℝ → ℝ := fun z => (v + C * z.1) / γ * (Real.exp (θ + z.2) - 1) -
    θ * ((v * (1 - δ) ^ d - C * z.1) / γ₁) + θ * z.1
  have h'c : Continuous h' := by fun_prop
  have h'0 : h' (0, 0) < -c := by
    have e1 : h' (0, 0) = a * (Real.exp θ - 1) - θ * b := by simp [h', ha, hb]
    rw [e1]
    have e2 : a * (Real.exp θ - 1) ≤ a * (θ + θ ^ 2) := by gcongr
    have e3 : a * (θ + θ ^ 2) - θ * b ≤ -(2 * c) := by
      rw [hc]; nlinarith [mul_le_mul_of_nonneg_left hθ2 hθ0.le]
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1
    ((h'c.tendsto (0, 0)).eventually (gt_mem_nhds h'0))
  refine ⟨θ, r / 2, c, max (1 / (1 - δ)) (2 / r), hθ0, by positivity, hc0, ?_, ?_⟩
  · exact le_max_of_le_left ((one_le_div hδ2).2 (by linarith))
  intro K ρ hK hρ m hm η hη hη'
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set l := ρ / K with hl
  have hl1 : max (1 / (1 - δ)) (2 / r) ≤ l := (le_div_iff₀ hK0).2 hρ
  have hlδ : 1 ≤ (1 - δ) * l := by
    have := (le_max_left _ _).trans hl1
    rw [div_le_iff₀ hδ2] at this; linarith
  have hl0 : 1 ≤ l := by nlinarith
  have hlr : 1 / l ≤ r / 2 := by
    have := (le_max_right _ _).trans hl1
    rw [div_le_iff₀ hr] at this
    rw [div_le_iff₀ (by linarith)]; linarith
  have hρl : ρ = l * K := by rw [hl]; field_simp
  have hρ1 : 1 ≤ ρ := by nlinarith
  have hlow := (abs_le.1 (hpc ((1 - δ) * l) hlδ)).1
  have hup := (abs_le.1 (hpc ρ hρ1)).2
  have hpowl : ∀ x : ℝ, 0 < x → x ^ (d - 1) = x ^ d / x := fun x hx => by
    rw [eq_div_iff hx.ne', ← pow_succ, Nat.sub_add_cancel hd]
  have hmq : m * ((K : ℝ) ^ d)⁻¹ ≤ l ^ d * ((v + C * (1 / l)) / γ) := by
    have e1 : (pc Ω ρ : ℝ) ≤ v * ρ ^ d + C * ρ ^ (d - 1) := by linarith
    rw [hpowl ρ (by linarith)] at e1
    have e2 : C * (ρ ^ d / ρ) ≤ C * (ρ ^ d * (1 / l)) := by
      rw [div_eq_mul_one_div]
      have : 1 / ρ ≤ 1 / l := one_div_le_one_div_of_le (by linarith) (by rw [hρl]; nlinarith)
      gcongr
    have e3 : (m : ℝ) ≤ ρ ^ d * ((v + C * (1 / l)) / γ) := by
      refine hm.trans ?_
      rw [← mul_div_assoc]
      gcongr
      linarith
    calc m * ((K : ℝ) ^ d)⁻¹ ≤ ρ ^ d * ((v + C * (1 / l)) / γ) * ((K : ℝ) ^ d)⁻¹ := by gcongr
      _ = _ := by rw [hρl, mul_pow]; field_simp
  have hp1 : l ^ d * ((v * (1 - δ) ^ d - C * (1 / l)) / γ₁) ≤ pc Ω ((1 - δ) * l) / γ₁ := by
    rw [← mul_div_assoc]
    gcongr
    have e1 : ((1 - δ) * l) ^ (d - 1) ≤ l ^ d * (1 / l) := by
      rw [← div_eq_mul_one_div, ← hpowl l (by linarith)]
      have e0 : (1 - δ) * l ≤ l := mul_le_of_le_one_left (by linarith) (by linarith)
      exact pow_le_pow_left₀ (by positivity) e0 _
    have e2 := mul_le_mul_of_nonneg_left e1 hC.le
    have e3 : ((1 - δ) * l) ^ d = (1 - δ) ^ d * l ^ d := mul_pow _ _ _
    rw [e3] at hlow
    linarith
  have hld : 1 ≤ l ^ d * (1 / l) := by
    rw [← div_eq_mul_one_div, ← hpowl l (by linarith)]; exact one_le_pow₀ hl0
  have hz := hball (y := (1 / l, η)) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero,
      abs_of_nonneg (by positivity), abs_of_nonneg hη]
    exact max_lt (by linarith) (by linarith))
  have hl' : 0 < l ^ d := by positivity
  have hfin := mul_le_mul_of_nonneg_left hz.le hl'.le
  have he0 : 0 ≤ Real.exp (θ + η) - 1 := by
    have := Real.add_one_le_exp (θ + η); linarith
  have hA := mul_le_mul_of_nonneg_right hmq he0
  have hB := mul_le_mul_of_nonneg_left hp1 hθ0.le
  have hD := mul_le_mul_of_nonneg_left hld hθ0.le
  simp only [h'] at hfin
  linarith

/-- Markov's inequality for the exponential of the number of near nodes. -/
lemma near_markov {m K : ℕ} (hK : 1 ≤ K) (y : Tor d) {θ a : ℝ} (hθ : 0 < θ) :
    volume.real {x : Fin m → Tor d | a < (nearI K x y).card} ≤
      Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp θ - 1) - θ * a) := by
  have h1 := near_exp (m := m) hK y θ
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ?_
  have h2 : volume {x : Fin m → Tor d | a < (nearI K x y).card} ≤
      ENNReal.ofReal (Real.exp (-(θ * a))) *
        ∫⁻ x : Fin m → Tor d, ENNReal.ofReal (Real.exp (θ * (nearI K x y).card)) := by
    have hm : Measurable fun x : Fin m → Tor d => ENNReal.ofReal
        (Real.exp (θ * (nearI K x y).card)) := by
      have e1 : ∀ x : Fin m → Tor d, ((nearI K x y).card : ℝ) =
          ∑ i, if ‖x i - y‖ < 1 / 2 / K then (1 : ℝ) else 0 := fun x => by
        simp [nearI, Finset.sum_boole]
      simp_rw [e1]
      refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.const_mul ?_ _))
      refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const
        measurable_const
      exact measurableSet_lt ((measurable_pi_apply i).sub_const _).norm measurable_const
    rw [← lintegral_const_mul _ hm, ← setLIntegral_one]
    refine (setLIntegral_mono' ?_ fun x hx => ?_).trans (setLIntegral_le_lintegral _ _)
    · have e2 : {x : Fin m → Tor d | a < (nearI K x y).card} =
          {x | ENNReal.ofReal (Real.exp (θ * a)) <
            ENNReal.ofReal (Real.exp (θ * (nearI K x y).card))} := by
        ext x
        change a < ((nearI K x y).card : ℝ) ↔ ENNReal.ofReal (Real.exp (θ * a)) <
          ENNReal.ofReal (Real.exp (θ * (nearI K x y).card))
        rw [ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp,
          mul_lt_mul_iff_right₀ hθ]
      rw [e2]; exact measurableSet_lt measurable_const hm
    · have hx' : a < (nearI K x y).card := hx
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
      nlinarith
  refine h2.trans ((mul_le_mul_right h1 _).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2; ring

end Cells

/-- The number of near nodes rarely exceeds its mean by a factor. -/
theorem near_count (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ γ' : ℝ} (hγ' : 1 < γ') (h : γ' < γ) :
    ∃ c ℓ₀ : ℝ, 0 < c ∧ 1 ≤ ℓ₀ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₀ * K ≤ ρ → ∀ m : ℕ,
      (m : ℝ) ≤ pc Ω ρ / γ → ∀ y : Tor d,
        volume.real {x : Fin m → Tor d |
          (pc Ω (ρ / K) : ℝ) / γ' < (nearI K x y).card + 1} ≤ Real.exp (-c * (ρ / K) ^ d) := by
  obtain ⟨θ, η₀, c, ℓ₀, hθ, hη₀, hc, hℓ₀, H⟩ := Cells.chernoff_gap (δ := 0) (γ := γ) hd hΩ
    (by linarith : 0 < γ') le_rfl one_pos (by simpa using h)
  refine ⟨c, ℓ₀, hc, hℓ₀, fun K ρ hK hρ m hm y => ?_⟩
  have h1 := H K ρ hK hρ m hm 0 le_rfl hη₀.le
  rw [sub_zero, one_mul, add_zero] at h1
  have h2 := Cells.near_markov (m := m) hK y (a := (pc Ω (ρ / K) : ℝ) / γ' - 1) hθ
  simp_rw [sub_lt_iff_lt_add] at h2
  exact h2.trans (Real.exp_le_exp.2 h1)

end

end RandomNodeTrigonometricInterpolationHasSecond
