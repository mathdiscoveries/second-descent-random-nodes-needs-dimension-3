/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.CellsMoment
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Mean residual over the cells and absence of dead cubes

The deterministic part of the proof of Proposition 13: when few nodes were deleted, the residual
has a large mean over each cube that contains many cells, hence this cube is not dead.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.DeadRare

open MeasureTheory Filter Topology Set Cells
open scoped Classical ENNReal

noncomputable section

variable {d m : ℕ}

lemma volume_real_closedBall (b : Tor d) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    volume.real (Metric.closedBall b r) = (2 * r) ^ d := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  rw [Measure.real, volume_pi_closedBall _ hr]
  have h1 : ∀ i, volume (Metric.closedBall (b i) r) = ENNReal.ofReal (2 * r) := fun i => by
    have := AddCircle.volume_closedBall (T := 1) (x := b i) r
    rwa [min_eq_right (by linarith)] at this
  simp_rw [h1]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by positivity)]

/-- Integral form of `cell_law`. -/
lemma setIntegral_cell {K : ℕ} (hK : 1 ≤ K) (b : Tor d) {f : Tor d → ℝ} (hf : Measurable f) :
    ∫ x in {x : Tor d | ‖x - b‖ < 1 / 2 / K}, f (K • (x - b)) = ((K : ℝ) ^ d)⁻¹ * ∫ w, f w := by
  have hT := measurable_nsmul_sub K b
  have h1 : ((volume : Measure (Tor d)).restrict {x | ‖x - b‖ < 1 / 2 / K}).map
      (fun x => K • (x - b)) = ENNReal.ofReal ((K : ℝ) ^ d)⁻¹ • volume := by
    ext A hA
    rw [Measure.map_apply hT hA, Measure.restrict_apply (hT hA), inter_comm, cell_law hK b hA]
    rfl
  rw [← integral_map (φ := fun x : Tor d => K • (x - b)) hT.aemeasurable
    hf.aestronglyMeasurable, h1, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]

lemma nsmul_norm_of_lt {K : ℕ} (hK : 1 ≤ K) {z : Tor d} (hz : ‖z‖ < 1 / 2 / K) :
    (K : ℝ) * ‖z‖ ≤ ‖K • z‖ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [mul_comm, ← le_div_iff₀ hK0]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [le_div_iff₀ hK0]
  refine le_trans ?_ (norm_le_pi_norm (K • z) a)
  change ‖z a‖ * K ≤ ‖K • z a‖
  have hza : ‖z a‖ < 1 / 2 / K := (norm_le_pi_norm z a).trans_lt hz
  obtain ⟨r', hr'⟩ := QuotientAddGroup.mk_surjective (z a)
  change (r' : UnitAddCircle) = z a at hr'
  obtain ⟨r, hr, hrn⟩ : ∃ r : ℝ, (r : UnitAddCircle) = z a ∧ |r| = ‖z a‖ := by
    refine ⟨r' - round r', ?_, ?_⟩
    · have := AddCircle.coe_zsmul (p := (1 : ℝ)) (n := round r') (x := 1)
      rw [AddCircle.coe_period, smul_zero, zsmul_eq_mul, mul_one] at this
      rw [AddCircle.coe_sub, this, sub_zero, hr']
    · rw [← UnitAddCircle.norm_eq, hr']
  have h1 : |(K : ℝ) * r| = ‖z a‖ * K := by rw [abs_mul, abs_of_pos hK0, hrn, mul_comm]
  have h2 : |(K : ℝ) * r| ≤ 1 / 2 := by
    rw [h1]; rw [lt_div_iff₀ hK0] at hza; exact hza.le
  have h3 : ‖(((K : ℝ) * r : ℝ) : UnitAddCircle)‖ = |(K : ℝ) * r| :=
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using h2)
  rw [← h1, ← h3, ← nsmul_eq_mul, AddCircle.coe_nsmul, hr]

/-- Mean residual over one cell, from the comparison with the torus of the scale of the cell. -/
lemma cell_lower {Q Q₁ : Finset (Fin d → ℤ)} (hQ₁ : Q₁.Nonempty) {K : ℕ} (hK : 1 ≤ K)
    {β c e : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 2) (hc : 0 ≤ c) (he : 0 ≤ e) (S : Set (Tor d))
    (b : Tor d) (T : Finset (Tor d))
    (hT : ∀ s ∈ S, ‖s - b‖ < 1 / 2 / K → K • s ∈ T)
    (hlow : ∀ (y : Tor d) (T : Set (Tor d)), nearS K β S y ⊆ T →
      c * wT Q₁ T (K • y) - e ≤ wT Q S y) :
    ((K : ℝ) ^ d)⁻¹ * (c * ((1 - 2 * β) ^ d - (T.card : ℝ) / Q₁.card) - e) ≤
      ∫ y in {y : Tor d | ‖y - b‖ < 1 / 2 / K}, wT Q S y := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set r : ℝ := 1 / 2 - β with hr
  have hr0 : 0 ≤ r := by linarith
  let I : Tor d → ℝ := (Metric.closedBall (0 : Tor d) r).indicator fun _ => 1
  have hIm : Measurable I := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hI1 : ∀ w, I w = 0 ∨ I w = 1 := fun w => by
    by_cases h : w ∈ Metric.closedBall (0 : Tor d) r
    · right; simp only [I]; rw [indicator_of_mem h]
    · left; simp only [I]; rw [indicator_of_notMem h]
  have hIint : Integrable I := Integrable.of_bound (C := 1) hIm.aestronglyMeasurable
    (ae_of_all _ fun w => by rcases hI1 w with h | h <;> simp [h])
  have hwc : Continuous fun w : Tor d => wT Q₁ (T : Set (Tor d)) (w + K • b) :=
    (continuous_wT _ _).comp (continuous_id.add continuous_const)
  have hwint : Integrable fun w : Tor d => wT Q₁ (T : Set (Tor d)) (w + K • b) :=
    (measurePreserving_add_right volume (K • b)).integrable_comp_of_integrable (integrable_wT _ _)
  let h : Tor d → ℝ := fun w => c * (wT Q₁ (T : Set (Tor d)) (w + K • b) + I w - 1) - e
  have hhm : Measurable h :=
    (((hwc.measurable.add hIm).sub_const _).const_mul _).sub_const _
  have hint : ∫ w, h w = c * ((∫ w, wT Q₁ (T : Set (Tor d)) w) + (1 - 2 * β) ^ d - 1) - e := by
    have h1 : ∫ w, I w = (1 - 2 * β) ^ d := by
      simp only [I]
      rw [integral_indicator_const _ Metric.isClosed_closedBall.measurableSet,
        volume_real_closedBall _ hr0 (by linarith), smul_eq_mul, mul_one]
      congr 1; rw [hr]; ring
    have h2 : ∫ w, wT Q₁ (T : Set (Tor d)) (w + K • b) = ∫ w, wT Q₁ (T : Set (Tor d)) w :=
      integral_add_right_eq_self (μ := (volume : Measure (Tor d))) _ (K • b)
    have hi1 : Integrable fun w => wT Q₁ (T : Set (Tor d)) (w + K • b) + I w := hwint.add hIint
    have hi2 : Integrable fun w => c * (wT Q₁ (T : Set (Tor d)) (w + K • b) + I w - 1) :=
      (hi1.sub (integrable_const _)).const_mul _
    simp only [h]
    rw [integral_sub hi2 (integrable_const _), integral_const_mul]
    have h3 : ∫ w, (wT Q₁ (T : Set (Tor d)) (w + K • b) + I w - 1) =
        (∫ w, wT Q₁ (T : Set (Tor d)) (w + K • b)) + (∫ w, I w) - 1 := by
      rw [integral_sub hi1 (integrable_const _), integral_add hwint hIint]
      simp
    rw [h3, h1, h2]; simp
  have hF2 := one_sub_le_integral_wT hQ₁ T
  have h0 : c * ((1 - 2 * β) ^ d - (T.card : ℝ) / Q₁.card) - e ≤ ∫ w, h w := by
    rw [hint]
    have := mul_le_mul_of_nonneg_left hF2 hc
    nlinarith
  refine (mul_le_mul_of_nonneg_left h0 (by positivity)).trans ?_
  rw [← setIntegral_cell hK b hhm]
  have hms : MeasurableSet {y : Tor d | ‖y - b‖ < 1 / 2 / K} :=
    measurableSet_lt (measurable_id.sub_const _).norm measurable_const
  refine setIntegral_mono_on ?_ (integrable_wT _ _).integrableOn hms fun y hy => ?_
  · refine (Integrable.of_bound (C := c * 1 + e)
      (hhm.comp (measurable_nsmul_sub K b)).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)).integrableOn
    simp only [h, Function.comp_apply, Real.norm_eq_abs]
    have e1 := wT_nonneg Q₁ (T : Set (Tor d)) (K • (y - b) + K • b)
    have e2 := wT_le_one Q₁ (T : Set (Tor d)) (K • (y - b) + K • b)
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hc, abs_of_nonneg he]
    gcongr
    rcases hI1 (K • (y - b)) with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
  · have hy' : ‖y - b‖ < 1 / 2 / K := hy
    have e0 : K • (y - b) + K • b = K • y := by rw [smul_sub, sub_add_cancel]
    simp only [h]
    rw [e0]
    by_cases hin : K • (y - b) ∈ Metric.closedBall (0 : Tor d) r
    · have e1 : I (K • (y - b)) = 1 := by simp only [I]; rw [indicator_of_mem hin]
      rw [e1, add_sub_cancel_right]
      refine hlow y _ ?_
      rintro _ ⟨s, ⟨hs, hsn⟩, rfl⟩
      refine hT s hs ?_
      have e2 := (nsmul_norm_of_lt hK hy').trans (mem_closedBall_zero_iff.1 hin)
      have e3 : ‖y - b‖ ≤ r / K := by rw [le_div_iff₀ hK0]; linarith
      have e4 : s - b = (s - y) + (y - b) := by abel
      rw [e4]
      refine (norm_add_le _ _).trans_lt ?_
      have e5 : β / K + r / K = 1 / 2 / K := by rw [hr]; ring
      linarith
    · have e1 : I (K • (y - b)) = 0 := by simp only [I]; rw [indicator_of_notMem hin]
      rw [e1, add_zero]
      refine le_trans ?_ (wT_nonneg _ _ _)
      have e2 := wT_le_one Q₁ (T : Set (Tor d)) (K • y)
      nlinarith

/-- The cells inside a cube carry a fixed part of its volume. -/
lemma ball_lower {K N : ℕ} (hN : 1 ≤ N) (hNK : 4 * N ≤ K) (o b : Tor d) {f : Tor d → ℝ}
    (hf : Integrable f) (hf0 : ∀ y, 0 ≤ f y) {c : ℝ} (hc : 0 ≤ c)
    (hcell : ∀ κ : Fin d → Fin K, ((K : ℝ) ^ d)⁻¹ * c ≤ ∫ y in gcell K o κ, f y) :
    c * (1 / (2 * (N : ℝ))) ^ d ≤ ∫ y in Metric.closedBall b (1 / (2 * (N : ℝ))), f y := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hK1 : 1 ≤ K := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  have hNK' : 4 * (N : ℝ) ≤ K := by exact_mod_cast hNK
  set B := Metric.closedBall b (1 / (2 * (N : ℝ))) with hB
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  let 𝒦 : Finset (Fin d → Fin K) := Finset.univ.filter fun κ => gcell K o κ ⊆ B
  have hvc : ∀ κ : Fin d → Fin K, volume (gcell K o κ) = ENNReal.ofReal ((K : ℝ) ^ d)⁻¹ :=
    fun κ => by simpa using gcell_law hK1 o κ MeasurableSet.univ
  have h1 : (1 / (2 * (N : ℝ))) ^ d ≤ 𝒦.card * ((K : ℝ) ^ d)⁻¹ := by
    have e1 : volume (Metric.closedBall b (1 / (4 * (N : ℝ)))) ≤
        volume (⋃ κ ∈ 𝒦, gcell K o κ) := by
      obtain ⟨cc, _, hcU⟩ := exists_index (measurableSet_gcell K o) (gcell_disjoint hK1 o)
        (sum_volume_gcell hK1 o)
      refine measure_mono_ae ?_
      filter_upwards [hcU] with y hy hyb
      have hyc : y ∈ gcell K o (cc y) := (hy _).2 rfl
      refine mem_iUnion₂.2 ⟨cc y, Finset.mem_filter.2 ⟨Finset.mem_univ _, fun z hz => ?_⟩, hyc⟩
      have hyc' : ‖y - (o + cen K (cc y))‖ < 1 / 2 / K := hyc
      have hz' : ‖z - (o + cen K (cc y))‖ < 1 / 2 / K := hz
      have hyb' : ‖y - b‖ ≤ 1 / (4 * (N : ℝ)) := mem_closedBall_iff_norm.1 hyb
      refine mem_closedBall_iff_norm.2 ?_
      have e2 : z - b = (z - (o + cen K (cc y))) - (y - (o + cen K (cc y))) + (y - b) := by abel
      rw [e2]
      refine (norm_add_le _ _).trans ((add_le_add_left (norm_sub_le _ _) _).trans ?_)
      have e3 : (1 : ℝ) / 2 / K + 1 / 2 / K ≤ 1 / (4 * N) := by
        rw [← add_div, add_halves]
        exact one_div_le_one_div_of_le (by positivity) hNK'
      have e4 : (1 : ℝ) / (4 * N) + 1 / (4 * N) = 1 / (2 * N) := by field_simp; norm_num
      linarith
    have e5 := e1.trans (measure_biUnion_finset_le _ _)
    simp_rw [hvc] at e5
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)] at e5
    have e6 := ENNReal.toReal_le_of_le_ofReal (by positivity) e5
    have e7 := volume_real_closedBall b (r := 1 / (4 * (N : ℝ))) (by positivity) (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith)
    rw [Measure.real] at e7
    rw [e7] at e6
    refine le_trans (le_of_eq ?_) e6
    congr 1; field_simp; norm_num
  calc c * (1 / (2 * (N : ℝ))) ^ d ≤ c * (𝒦.card * ((K : ℝ) ^ d)⁻¹) := by gcongr
    _ = ∑ κ ∈ 𝒦, ((K : ℝ) ^ d)⁻¹ * c := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ κ ∈ 𝒦, ∫ y in gcell K o κ, f y := Finset.sum_le_sum fun κ _ => hcell κ
    _ = ∫ y in ⋃ κ ∈ 𝒦, gcell K o κ, f y :=
        (integral_biUnion_finset _ (fun κ _ => measurableSet_gcell K o κ)
          (fun κ _ κ' _ h => gcell_disjoint hK1 o h) fun κ _ => hf.integrableOn).symm
    _ ≤ _ := setIntegral_mono_set hf.integrableOn (ae_of_all _ fun y => hf0 y)
        (Eventually.of_forall (iUnion₂_subset fun κ hκ => (Finset.mem_filter.1 hκ).2))

/-- A dead cube forces many deleted nodes. -/
lemma dead_card {Q Q₁ : Finset (Fin d → ℤ)} (hQ : Q.Nonempty) (hQ₁ : Q₁.Nonempty) {K N : ℕ}
    (hN : 1 ≤ N) (hNK : 4 * N ≤ K) {β c e k₀ τ r c' : ℝ} (hβ : 0 ≤ β) (hβ1 : β ≤ 1 / 2)
    (hc : 0 ≤ c) (he : 0 ≤ e) (hk₀ : 0 ≤ k₀) (x : Fin m → Tor d) (hc' : 0 ≤ c')
    (hcc : c' ≤ c * ((1 - 2 * β) ^ d - k₀ / Q₁.card) - e)
    (hlow : ∀ (y : Tor d) (T : Set (Tor d)),
      nearS K β ((goodI Q₁ k₀ τ K x).image x : Finset (Tor d)) y ⊆ T →
        c * wT Q₁ T (K • y) - e ≤ wT Q ((goodI Q₁ k₀ τ K x).image x : Finset (Tor d)) y)
    (hdead : Dead Q N r (range x)) :
    c' * (1 / (2 * (N : ℝ))) ^ d ≤ (((goodI Q₁ k₀ τ K x)ᶜ).card : ℝ) / Q.card + Real.exp (-r) := by
  have hK1 : 1 ≤ K := by omega
  have hQ₁c : (0 : ℝ) < Q₁.card := Nat.cast_pos.2 hQ₁.card_pos
  have hQc : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ.card_pos
  set G := goodI Q₁ k₀ τ K x with hG
  set S : Set (Tor d) := ((G.image x : Finset (Tor d)) : Set (Tor d)) with hS
  obtain ⟨b, hb⟩ := hdead
  have hcell : ∀ κ : Fin d → Fin K,
      ((K : ℝ) ^ d)⁻¹ * c' ≤ ∫ y in gcell K (off K 0) κ, wT Q S y := by
    intro κ
    set b' := off K 0 + cen K κ with hb'
    let T : Finset (Tor d) := (G ∩ nearI K x b').image fun i => K • x i
    have hTc : (T.card : ℝ) ≤ k₀ := by
      have h1 : (T.card : ℝ) ≤ (G ∩ nearI K x b').card := by exact_mod_cast Finset.card_image_le
      rcases (G ∩ nearI K x b').eq_empty_or_nonempty with h0 | ⟨i, hi⟩
      · rw [h0] at h1; simpa using h1.trans (by simpa using hk₀)
      · obtain ⟨hi1, hi2⟩ := Finset.mem_inter.1 hi
        have h2 := (Finset.mem_filter.1 hi1).2 0 κ hi2
        have h3 : ((nearI K x b').card : ℝ) ≤ k₀ := not_lt.1 fun h => h2 (Or.inl h)
        refine h1.trans (le_trans ?_ h3)
        exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have h4 := cell_lower (Q := Q) hQ₁ hK1 hβ hβ1 hc he S b' T (fun s hs hsb => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
      refine Finset.mem_image.2 ⟨i, Finset.mem_inter.2 ⟨hi, ?_⟩, rfl⟩
      simpa [nearI] using hsb) hlow
    refine le_trans ?_ h4
    gcongr
    refine hcc.trans ?_
    gcongr
  have h5 := ball_lower hN hNK (off K 0) b (integrable_wT Q S) (fun y => wT_nonneg _ _ _) hc'
    hcell
  refine h5.trans ?_
  set B := Metric.closedBall b (1 / (2 * (N : ℝ)))
  have hBm : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  set J : Finset (Tor d) := (Gᶜ).image x with hJ
  have hun : S ∪ J = range x := by
    ext z
    constructor
    · rintro (hz | hz)
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz); exact ⟨i, rfl⟩
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz); exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      by_cases hi : i ∈ G
      · exact Or.inl (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_compl.2 hi)))
  have h6 := integral_wT_sub_le hQ S J
  rw [hun] at h6
  have hint : Integrable fun y => wT Q S y - wT Q (range x) y :=
    (integrable_wT _ _).sub (integrable_wT _ _)
  have h7 : ∫ y in B, wT Q S y ≤ ∫ y in B, ((wT Q S y - wT Q (range x) y) + Real.exp (-r)) := by
    refine setIntegral_mono_on (integrable_wT _ _).integrableOn
      (hint.add (integrable_const _)).integrableOn hBm fun y hy => ?_
    have := hb y hy
    linarith
  refine h7.trans ?_
  rw [integral_add hint.integrableOn (integrable_const _).integrableOn]
  gcongr
  · refine (setIntegral_le_integral hint (ae_of_all _ fun y => ?_)).trans (h6.trans ?_)
    · exact sub_nonneg.2 (wT_anti (hun ▸ subset_union_left) y)
    · gcongr; exact Finset.card_image_le
  · rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (Real.exp_nonneg _) measureReal_le_one

/-! ### Constants -/

/-- A slightly smaller band keeps the number of nodes subcritical. -/
lemma band_const (hd : 1 ≤ d) {γ : ℝ} (hγ : 1 < γ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ δ₀ ≤ 1 / 8 ∧ ∀ δ, 0 ≤ δ → δ ≤ δ₀ → (1 + γ) / 2 < γ * (1 - δ) ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  refine ⟨min (1 / 8) ((γ - 1) / (4 * γ * d)), lt_min (by norm_num)
    (div_pos (by linarith) (by positivity)), min_le_left _ _, fun δ h0 h1 => ?_⟩
  have h2 := h1.trans (min_le_left _ _)
  have h3 := h1.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 := one_add_mul_le_pow (a := -δ) (by linarith) d
  have h5 : γ * (1 + d * -δ) ≤ γ * (1 + -δ) ^ d := by gcongr
  rw [← sub_eq_add_neg] at h5
  nlinarith

lemma beta_const (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 4 ∧ 1 - c ≤ (1 - 2 * β) ^ d := by
  refine ⟨min (1 / 4) (c / (2 * (d + 1))), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  set β := min (1 / 4) (c / (2 * (d + 1))) with hβ
  have h2 : β ≤ 1 / 4 := min_le_left _ _
  have h0 : 0 < β := lt_min (by norm_num) (by positivity)
  have h3 : β ≤ c / (2 * (d + 1)) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 := one_add_mul_le_pow (a := -(2 * β)) (by linarith) d
  rw [← sub_eq_add_neg] at h4
  nlinarith

/-- Two-sided bounds of `p(ρ)` by powers. -/
lemma pc_bounds {Ω : Set (Fin d → ℝ)} (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ a C ρ₀ : ℝ, 0 < a ∧ 1 ≤ C ∧ 1 ≤ ρ₀ ∧ (∀ ρ, 1 ≤ ρ → (pc Ω ρ : ℝ) ≤ C * ρ ^ d) ∧
      ∀ ρ, ρ₀ ≤ ρ → a * ρ ^ d ≤ pc Ω ρ := by
  obtain ⟨C, hC, hpc⟩ := pc_asymptotic hΩ
  set v := (volume Ω).toReal with hv
  have hv0 : 0 < v := vol_pos hΩ
  refine ⟨v / 2, v + C + 1, max 1 (2 * C / v), by positivity, by linarith, le_max_left _ _,
    fun ρ hρ => ?_, fun ρ hρ => ?_⟩
  · have h1 := (abs_le.1 (hpc ρ hρ)).2
    have h2 : ρ ^ (d - 1) ≤ ρ ^ d := pow_le_pow_right₀ hρ (Nat.sub_le _ _)
    have h3 : 0 ≤ ρ ^ d := by positivity
    nlinarith
  · have h0 : 1 ≤ ρ := (le_max_left _ _).trans hρ
    have h1 := (abs_le.1 (hpc ρ h0)).1
    have h2 : 2 * C ≤ ρ * v := (div_le_iff₀ hv0).1 ((le_max_right _ _).trans hρ)
    have h3 : ρ ^ d = ρ ^ (d - 1) * ρ := by rw [← pow_succ, Nat.sub_add_cancel hd]
    have h4 : 0 ≤ ρ ^ (d - 1) := by positivity
    rw [h3] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h2 h4]

lemma pc_mono {Ω : Set (Fin d → ℝ)} (hΩ : IsBody Ω) {ρ ρ' : ℝ} (h0 : 0 ≤ ρ) (h : ρ ≤ ρ') :
    pc Ω ρ ≤ pc Ω ρ' := Finset.card_le_card (Qf_mono hΩ h0 h)

/-- The number of nodes is still subcritical in the smaller band `(1 - δ) ρ`. -/
lemma pc_band {Ω : Set (Fin d → ℝ)} (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 8 ∧ ∃ ρ₁ : ℝ, ∀ ρ, ρ₁ ≤ ρ →
      (pc Ω ρ : ℝ) / γ ≤ pc Ω ((1 - δ) * ρ) / ((1 + γ) / 2) := by
  obtain ⟨δ, hδ0, hδ8, hδ⟩ := band_const hd hγ
  have hδγ := hδ δ hδ0.le le_rfl
  refine ⟨δ, hδ0, hδ8, ?_⟩
  obtain ⟨C, hC, hpc⟩ := pc_asymptotic hΩ
  set v := (volume Ω).toReal with hv
  have hv0 : 0 < v := vol_pos hΩ
  set γ₁ := (1 + γ) / 2 with hγ₁
  have hγ₁0 : 0 < γ₁ := by rw [hγ₁]; linarith
  have hγ0 : 0 < γ := by linarith
  set g := v * (γ * (1 - δ) ^ d - γ₁) with hg
  have hg0 : 0 < g := mul_pos hv0 (by linarith)
  refine ⟨max 2 (C * (γ + γ₁) / g), fun ρ hρ => ?_⟩
  have hρ2 : 2 ≤ ρ := (le_max_left _ _).trans hρ
  have hρg : C * (γ + γ₁) ≤ ρ * g := (div_le_iff₀ hg0).1 ((le_max_right _ _).trans hρ)
  have h1 := (abs_le.1 (hpc ρ (by linarith))).2
  have h2 := (abs_le.1 (hpc ((1 - δ) * ρ) (by nlinarith))).1
  have h3 : ((1 - δ) * ρ) ^ (d - 1) ≤ ρ ^ (d - 1) :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith))
      (mul_le_of_le_one_left (by linarith) (by linarith)) _
  have h4 : ((1 - δ) * ρ) ^ d = (1 - δ) ^ d * ρ ^ d := mul_pow _ _ _
  have h5 : ρ ^ d = ρ ^ (d - 1) * ρ := by rw [← pow_succ, Nat.sub_add_cancel hd]
  have h6 : 0 ≤ ρ ^ (d - 1) := by positivity
  have h7 := mul_le_mul_of_nonneg_left hρg h6
  have h8 := mul_le_mul_of_nonneg_left h3 hC.le
  rw [div_le_div_iff₀ hγ0 hγ₁0]
  rw [h4] at h2
  have h9 : (pc Ω ρ : ℝ) ≤ v * ρ ^ d + C * ρ ^ (d - 1) := by linarith
  have h10 : v * ((1 - δ) ^ d * ρ ^ d) - C * ρ ^ (d - 1) ≤ pc Ω ((1 - δ) * ρ) := by linarith
  calc (pc Ω ρ : ℝ) * γ₁ ≤ (v * ρ ^ d + C * ρ ^ (d - 1)) * γ₁ := by gcongr
    _ ≤ (v * ((1 - δ) ^ d * ρ ^ d) - C * ρ ^ (d - 1)) * γ := by
        have h11 : ρ ^ (d - 1) * (ρ * g) = v * ((1 - δ) ^ d * ρ ^ d) * γ - v * ρ ^ d * γ₁ := by
          rw [h5, hg]; ring
        linarith
    _ ≤ _ := by gcongr

/-- The bound of Proposition 13 beats every exponential. -/
lemma exp_pow_le {B ρ : ℝ} (hB : 0 < B) (hρ1 : 1 ≤ ρ) (hρ : (B + 1) ^ 8 ≤ ρ) :
    Real.exp (-(B + 1) * ρ) + Real.exp (-ρ ^ (9 / 8 : ℝ)) ≤ Real.exp (-B * ρ) := by
  have hρ0 : 0 < ρ := by linarith
  have h1 : (ρ ^ (1 / 8 : ℝ)) ^ 8 = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; norm_num
  have h2 : B + 1 ≤ ρ ^ (1 / 8 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity) ?_
    rw [h1]; exact hρ
  have h3 : ρ ^ (9 / 8 : ℝ) = ρ ^ (1 / 8 : ℝ) * ρ := by
    rw [← Real.rpow_add_one hρ0.ne']; norm_num
  have h4 : Real.exp (-ρ ^ (9 / 8 : ℝ)) ≤ Real.exp (-(B + 1) * ρ) := by
    refine Real.exp_le_exp.2 ?_
    rw [h3]
    have := mul_le_mul_of_nonneg_right h2 hρ0.le
    linarith
  have h5 : Real.exp (-B * ρ) = Real.exp (-(B + 1) * ρ) * Real.exp ρ := by
    rw [← Real.exp_add]; congr 1; ring
  have h6 : 2 ≤ Real.exp ρ := by linarith [Real.add_one_le_exp ρ]
  rw [h5]
  nlinarith [Real.exp_pos (-(B + 1) * ρ)]

/-- Union bound for an outer probability. -/
lemma real_le_add {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {s u v : Set α} {a b : ℝ} (h : s ⊆ u ∪ v) (hu : μ.real u ≤ a) (hv : μ.real v ≤ b) :
    μ.real s ≤ a + b :=
  (measureReal_mono h (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hu hv))

end

end RandomNodeTrigonometricInterpolationHasSecond.DeadRare
