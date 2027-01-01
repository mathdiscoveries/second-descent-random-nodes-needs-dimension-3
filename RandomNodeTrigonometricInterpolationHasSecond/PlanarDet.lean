/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarFar
public import RandomNodeTrigonometricInterpolationHasSecond.PlanarTrans

/-!
# Tail of the inverse root determinant of the gradient form (Proposition 21 (ii))
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

/-! ## The nodes that are removed change little at an independent point -/

section
variable {m : ℕ} {Q : Finset (Fin 2 → ℤ)}

lemma continuous_del {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A' A : Set H) : Continuous (del A' A) := by unfold del; fun_prop

lemma measurableSet_diff (G : (Fin m → Tor 2) → Finset (Fin m))
    (hG : ∀ i, MeasurableSet {x | i ∈ G x}) {D : Tor 2 → HQ Q} (hDc : Continuous D) {η : ℝ}
    (hη : 0 ≤ η) :
    MeasurableSet {z : Smp 2 m |
      η < ‖del (kv Q '' (z.1 '' (G z.1 : Set (Fin m)))) (kv Q '' range z.1) (D z.2)‖} := by
  have h1 : {z : Smp 2 m |
      η < ‖del (kv Q '' (z.1 '' (G z.1 : Set (Fin m)))) (kv Q '' range z.1) (D z.2)‖} =
      ⋃ I : Finset (Fin m), ({z : Smp 2 m | G z.1 = I} ∩ {z : Smp 2 m | η ^ 2 <
        resid (range fun i : I => kv Q (z.1 i)) (D z.2) -
          resid (range fun i => kv Q (z.1 i)) (D z.2)}) := by
    ext z
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, exists_eq_left']
    have e1 : (range fun i : G z.1 => kv Q (z.1 i)) = kv Q '' (z.1 '' (G z.1 : Set (Fin m))) := by
      rw [image_image, image_eq_range]; rfl
    have e2 : (range fun i => kv Q (z.1 i)) = kv Q '' range z.1 := by rw [← range_comp]; rfl
    rw [e1, e2, ← norm_del_sq (image_mono (image_subset_range _ _)),
      sq_lt_sq₀ hη (norm_nonneg _)]
  rw [h1]
  refine MeasurableSet.iUnion fun I => MeasurableSet.inter ?_ ?_
  · have h2 : {x : Fin m → Tor 2 | G x = I} = ⋂ i, {x | i ∈ G x ↔ i ∈ I} := by
      ext x; simp [Finset.ext_iff]
    have h3 : MeasurableSet {x : Fin m → Tor 2 | G x = I} := by
      rw [h2]
      refine MeasurableSet.iInter fun i => ?_
      by_cases hi : i ∈ I
      · simpa [hi] using hG i
      · have : {x : Fin m → Tor 2 | i ∈ G x ↔ i ∈ I} = {x | i ∈ G x}ᶜ := by
          ext x; simp only [hi, iff_false]; rfl
        rw [this]; exact (hG i).compl
    exact measurable_fst h3
  · have hD : Continuous fun z : Smp 2 m => D z.2 := hDc.comp continuous_snd
    have hk : ∀ i, Continuous fun z : Smp 2 m => kv Q (z.1 i) := fun i =>
      (continuous_kv Q).comp ((continuous_apply i).comp continuous_fst)
    exact measurableSet_lt measurable_const
      ((measurable_resid_range (v := fun (z : Smp 2 m) (i : I) => kv Q (z.1 i))
        (fun i => hk i) hD).sub
      (measurable_resid_range (v := fun (z : Smp 2 m) (i : Fin m) => kv Q (z.1 i)) hk hD))

lemma diff_event_one (hQ : Q.Nonempty) (G : (Fin m → Tor 2) → Finset (Fin m))
    (hG : ∀ i, MeasurableSet {x | i ∈ G x}) {D : Tor 2 → HQ Q} (hDc : Continuous D) {B : ℝ}
    (hD : ∀ g : HQ Q, ∃ g' : HQ Q, ‖g'‖ ≤ B * ‖g‖ ∧ ∀ y, ⟪D y, g⟫_ℂ = ev g' y)
    {η : ℝ} (hη : 0 < η) :
    volume.real {z : Smp 2 m |
      η < ‖del (kv Q '' (z.1 '' (G z.1 : Set (Fin m)))) (kv Q '' range z.1) (D z.2)‖} ≤
      B ^ 2 / (Q.card * η ^ 2) * ∑ i, volume.real {x : Fin m → Tor 2 | i ∉ G x} := by
  have hc : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ.card_pos
  set κ := B ^ 2 / (Q.card * η ^ 2) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have hsec : ∀ x : Fin m → Tor 2, volume {y : Tor 2 |
      η < ‖del (kv Q '' (x '' (G x : Set (Fin m)))) (kv Q '' range x) (D y)‖} ≤
      ∑ i, ENNReal.ofReal κ * {x : Fin m → Tor 2 | i ∉ G x}.indicator 1 x := by
    intro x
    let T : Finset (Tor 2) := (Finset.univ \ G x).image x
    have hT : (T.card : ℝ) ≤ (Finset.univ \ G x).card := by exact_mod_cast Finset.card_image_le
    have hr : range x = x '' (G x : Set (Fin m)) ∪ (T : Set (Tor 2)) := by
      ext s
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i ∈ G x
        · exact Or.inl ⟨i, hi, rfl⟩
        · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (by simpa using hi)))
      · rintro (⟨i, _, rfl⟩ | hs)
        · exact ⟨i, rfl⟩
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs); exact ⟨i, rfl⟩
    have h1 := integral_del_le hQ (x '' (G x : Set (Fin m))) T hDc hD
    rw [← hr] at h1
    set f : Tor 2 → ℝ := fun y =>
      ‖del (kv Q '' (x '' (G x : Set (Fin m)))) (kv Q '' range x) (D y)‖ ^ 2 with hf
    have hfc : Continuous f := (((continuous_del _ _).comp hDc).norm).pow 2
    have hfi : Integrable f :=
      hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y => by
      simp only [hf]; positivity) hfi (η ^ 2)
    have h3 : volume.real {y : Tor 2 |
        η < ‖del (kv Q '' (x '' (G x : Set (Fin m)))) (kv Q '' range x) (D y)‖} ≤
        κ * (Finset.univ \ G x).card := by
      have h4 : volume.real {y : Tor 2 |
          η < ‖del (kv Q '' (x '' (G x : Set (Fin m)))) (kv Q '' range x) (D y)‖} ≤
          volume.real {y | η ^ 2 ≤ f y} := by
        refine measureReal_mono (fun y hy => ?_) (measure_ne_top _ _)
        exact pow_le_pow_left₀ hη.le (le_of_lt hy) 2
      have h5 : B ^ 2 * (T.card / Q.card) ≤ B ^ 2 * ((Finset.univ \ G x).card / Q.card) := by
        gcongr
      have h6 : volume.real {y | η ^ 2 ≤ f y} ≤
          B ^ 2 * ((Finset.univ \ G x).card / Q.card) / η ^ 2 := by
        rw [le_div_iff₀ (by positivity), mul_comm]; exact h2.trans (h1.trans h5)
      refine h4.trans (h6.trans_eq ?_)
      rw [hκ]; field_simp
    have h7 : ∑ i, ENNReal.ofReal κ * {x : Fin m → Tor 2 | i ∉ G x}.indicator 1 x =
        ENNReal.ofReal (κ * (Finset.univ \ G x).card) := by
      rw [← Finset.mul_sum, ENNReal.ofReal_mul hκ0, ENNReal.ofReal_natCast]
      congr 1
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ G x <;> simp [indicator, hi]
    rw [h7, ← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal h3
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply (measurableSet_diff G hG hDc hη.le)]
  have hm : ∀ i, MeasurableSet {x : Fin m → Tor 2 | i ∉ G x} := fun i => (hG i).compl
  calc _ ≤ ∫⁻ x, ∑ i, ENNReal.ofReal κ * {x : Fin m → Tor 2 | i ∉ G x}.indicator 1 x :=
        lintegral_mono hsec
    _ = ∑ i, ENNReal.ofReal κ * volume {x : Fin m → Tor 2 | i ∉ G x} := by
        rw [lintegral_finsetSum _ fun i _ => (measurable_one.indicator (hm i)).const_mul _]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hm i)), lintegral_indicator_one (hm i)]
    _ = _ := by
        rw [← Finset.mul_sum, ENNReal.ofReal_mul hκ0,
          ENNReal.ofReal_sum_of_nonneg fun i _ => measureReal_nonneg]
        congr 1
        exact Finset.sum_congr rfl fun i _ => (ofReal_measureReal (measure_ne_top _ _)).symm

end

/-- Values and gradients at `z.2` lost by the removed nodes are at most `η`. -/
def SmallDiff (Q : Finset (Fin 2 → ℤ)) (ρ η : ℝ) (S' S : Set (Tor 2)) (y : Tor 2) : Prop :=
  ‖del (kv Q '' S') (kv Q '' S) (kv Q y)‖ ≤ η ∧
    ∀ i, ‖del (kv Q '' S') (kv Q '' S) (dv Q ρ y (stdE i))‖ ≤ η

lemma norm_stdE (i : Fin 2) : ‖stdE i‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  by_cases h : j = i
  · subst h; simp [stdE]
  · simp [stdE, h]

lemma diff_event {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ (m : ℕ) (G : (Fin m → Tor 2) → Finset (Fin m)),
      (∀ i, MeasurableSet {x | i ∈ G x}) → ∀ e : ℝ,
        ∑ i, volume.real {x : Fin m → Tor 2 | i ∉ G x} ≤ ρ ^ 2 * e → ∀ η : ℝ, 0 < η →
          volume.real {z : Smp 2 m | ¬ SmallDiff (Qf Ω ρ) ρ η (z.1 '' (G z.1 : Set (Fin m)))
            (range z.1) z.2} ≤ C * e / η ^ 2 := by
  obtain ⟨B, hB, hfB⟩ := freq_bound hΩ
  obtain ⟨c, hc, hpc⟩ := le_pc hΩ
  refine ⟨3 * B ^ 2 / c, by positivity, fun ρ hρ m G hG e he η hη => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  have hQ : (Qf Ω ρ).Nonempty := ⟨0, zero_mem_Qf hΩ ρ⟩
  have hE0 : 0 ≤ ∑ i, volume.real {x : Fin m → Tor 2 | i ∉ G x} :=
    Finset.sum_nonneg fun i _ => measureReal_nonneg
  have he0 : 0 ≤ e := by
    have := hE0.trans he
    exact nonneg_of_mul_nonneg_right this (by positivity)
  have hp : (0 : ℝ) < (Qf Ω ρ).card := Nat.cast_pos.2 hQ.card_pos
  have hbd : ∀ b : ℝ, 0 ≤ b → b ≤ B → b ^ 2 / ((Qf Ω ρ).card * η ^ 2) *
      ∑ i, volume.real {x : Fin m → Tor 2 | i ∉ G x} ≤ B ^ 2 / c * e / η ^ 2 := by
    intro b hb0 hb
    have h1 : c * ρ ^ 2 ≤ ((Qf Ω ρ).card : ℝ) := hpc ρ hρ
    calc _ ≤ B ^ 2 / (c * ρ ^ 2 * η ^ 2) * (ρ ^ 2 * e) := by gcongr
      _ = _ := by field_simp
  have h0 := (diff_event_one hQ G hG (continuous_kv _) (B := 1) kv_op hη).trans
    (hbd 1 zero_le_one hB)
  have h1 : ∀ i, _ := fun i => (diff_event_one hQ G hG (continuous_dv ρ (stdE i)) (B := B)
    (dv_op (by linarith) fun k hk => (hfB ρ ρ hρ0.le le_rfl hρ0 (stdE i) k hk).trans
      (mul_le_of_le_one_right (by linarith) (norm_stdE i))) hη).trans (hbd B (by linarith) le_rfl)
  refine (measureReal_mono (s₂ := {z : Smp 2 m | η < ‖del (kv (Qf Ω ρ) ''
      (z.1 '' (G z.1 : Set (Fin m)))) (kv (Qf Ω ρ) '' range z.1) (kv (Qf Ω ρ) z.2)‖} ∪
      ({z : Smp 2 m | η < ‖del (kv (Qf Ω ρ) '' (z.1 '' (G z.1 : Set (Fin m))))
        (kv (Qf Ω ρ) '' range z.1) (dv (Qf Ω ρ) ρ z.2 (stdE 0))‖} ∪
       {z : Smp 2 m | η < ‖del (kv (Qf Ω ρ) '' (z.1 '' (G z.1 : Set (Fin m))))
        (kv (Qf Ω ρ) '' range z.1) (dv (Qf Ω ρ) ρ z.2 (stdE 1))‖}))
      ?_ (measure_ne_top _ _)).trans ?_
  · intro z hz
    by_contra hn
    simp only [mem_union, mem_setOf_eq, not_or, not_lt] at hn
    exact hz ⟨hn.1, Fin.forall_fin_two.2 hn.2⟩
  · refine (measureReal_union_le _ _).trans ((add_le_add h0 ((measureReal_union_le _ _).trans
      (add_le_add (h1 0) (h1 1)))).trans (le_of_eq ?_))
    ring

/-! ## One good configuration -/

lemma det_step {Ω : Set (Fin 2 → ℝ)} {ρ ℓ ε C₂ B η D w : ℝ} {K : ℕ} (hC₂ : 0 < C₂) (hB : 1 ≤ B)
    (hBA : ∀ (y : Tor 2) (u : Fin 2 → ℝ), ‖u‖ ≤ 1 → ‖dv (Qf Ω ρ) ρ y u‖ ≤ B)
    (hBB : ∀ (y : Tor 2) (u : Fin 2 → ℝ), ‖u‖ ≤ 1 → ‖dv (Qf Ω ((1 - ε) * ℓ)) ℓ y u‖ ≤ B)
    {S' S : Set (Tor 2)} (hS : S' ⊆ S) {y : Tor 2}
    (htr : ∀ f : HQ (Qf Ω ((1 - ε) * ℓ)), ‖f‖ ≤ 1 →
      (∀ s ∈ S', ‖s - y‖ < 1 / 2 / K → ev f (K • s) = 0) →
      ∃ F : HQ (Qf Ω ρ), (∀ s ∈ S', ev F s = 0) ∧ ‖ev F y - ev f (K • y)‖ ≤ η ∧
        (∀ u : Fin 2 → ℝ, ‖u‖ ≤ 1 →
          ‖⟪dv _ ρ y u, F⟫_ℂ - ⟪dv _ ℓ (K • y) u, f⟫_ℂ‖ ≤ η) ∧ ‖F‖ ≤ C₂)
    (hη : 0 ≤ η) (hd : SmallDiff (Qf Ω ρ) ρ η S' S y) (hw : 0 < w)
    (hW : w ^ 2 ≤ wT (Qf Ω ρ) S y) (hD : 0 < D) (hsmall : (η + C₂ * η) / w ≤ C₂ + 1)
    (herr : 2 * (η + 2 * C₂ * η + (η + C₂ * η) / w * B) * √(2 * B ^ 2) ≤ D)
    (hdet : D ^ 2 ≤ (gT stdE (Qf Ω ((1 - ε) * ℓ)) ℓ (nearS K (1 / 2) S y) (K • y)).det) :
    (D / (4 * (2 * C₂ + 1) ^ 2)) ^ 2 ≤ (gT stdE (Qf Ω ρ) ρ S y).det := by
  refine det_transfer (by positivity) (by positivity : 0 < B ^ 2) (fun u hu => ?_) hD herr
    (fun u hu => ?_) hdet
  · exact (resid_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) (hBB _ u hu) 2)
  · obtain ⟨f, hf0, hf1, hfs⟩ := exists_unit_extremal
      (kv (Qf Ω ((1 - ε) * ℓ)) '' insert (K • y) (nearS K (1 / 2) S y))
      (dv (Qf Ω ((1 - ε) * ℓ)) ℓ (K • y) u)
    have hf0' := mem_van_kv.1 hf0
    obtain ⟨F, hF0, hFy, hFu, hFn⟩ := htr f hf1 fun s hs hsy =>
      hf0' _ (mem_insert_of_mem _ ⟨s, ⟨hS hs, hsy⟩, rfl⟩)
    rw [hf0' _ (mem_insert _ _), sub_zero] at hFy
    have h1 := hFu u hu
    rw [hfs] at h1
    have hdu : ‖del (kv (Qf Ω ρ) '' S') (kv (Qf Ω ρ) '' S) (dv (Qf Ω ρ) ρ y u)‖ ≤ 2 * η := by
      have e1 : u = u 0 • stdE 0 + u 1 • stdE 1 := by
        ext i; fin_cases i <;> simp [stdE]
      have e2 : del (kv (Qf Ω ρ) '' S') (kv (Qf Ω ρ) '' S) (dv (Qf Ω ρ) ρ y u) =
          (u 0 : ℂ) • del (kv (Qf Ω ρ) '' S') (kv (Qf Ω ρ) '' S) (dv (Qf Ω ρ) ρ y (stdE 0)) +
          (u 1 : ℂ) • del (kv (Qf Ω ρ) '' S') (kv (Qf Ω ρ) '' S) (dv (Qf Ω ρ) ρ y (stdE 1)) := by
        conv_lhs => rw [e1, dv_add, dv_smul, dv_smul]
        simp only [del, map_add, map_smul, smul_sub]
        abel
      have e3 : ∀ i, ‖(u i : ℂ) •
          del (kv (Qf Ω ρ) '' S') (kv (Qf Ω ρ) '' S) (dv (Qf Ω ρ) ρ y (stdE i))‖ ≤ 1 * η :=
        fun i => by
          rw [norm_smul, Complex.norm_real]
          exact mul_le_mul ((norm_le_pi_norm u i).trans hu) (hd.2 i) (norm_nonneg _) zero_le_one
      rw [e2]
      refine (norm_add_le _ _).trans ((add_le_add (e3 0) (e3 1)).trans (le_of_eq (by ring)))
    exact (one_direction hF0 hFn hFy h1 hd.1 hdu hw hW (hBA y u hu)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

/-! ## Proposition 21 (ii) -/

/-- The errors of size `h⁻⁵` are negligible. -/
lemma small_errors {C₂ B h : ℝ} (hC₂ : 0 < C₂) (hB : 1 ≤ B) (h1 : 1 ≤ h)
    (hh : 2 * (1 + 2 * C₂ + (1 + C₂) * B) * √(2 * B ^ 2) ≤ h) :
    ((h ^ 5)⁻¹ + C₂ * (h ^ 5)⁻¹) / (h ^ 2)⁻¹ ≤ C₂ + 1 ∧
    2 * ((h ^ 5)⁻¹ + 2 * C₂ * (h ^ 5)⁻¹ + ((h ^ 5)⁻¹ + C₂ * (h ^ 5)⁻¹) / (h ^ 2)⁻¹ * B) *
      √(2 * B ^ 2) ≤ h⁻¹ := by
  have h0 : 0 < h := by linarith
  have e1 : ((h ^ 5)⁻¹ + C₂ * (h ^ 5)⁻¹) / (h ^ 2)⁻¹ = (1 + C₂) * (h ^ 3)⁻¹ := by field_simp
  have e2 : (h ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h1)
  have e3 : (h ^ 5)⁻¹ ≤ (h ^ 3)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h1 (by norm_num))
  have hs := Real.sqrt_nonneg (2 * B ^ 2)
  rw [e1]
  refine ⟨by nlinarith, ?_⟩
  calc _ ≤ 2 * ((h ^ 3)⁻¹ + 2 * C₂ * (h ^ 3)⁻¹ + (1 + C₂) * (h ^ 3)⁻¹ * B) * √(2 * B ^ 2) := by
        gcongr
    _ = 2 * (1 + 2 * C₂ + (1 + C₂) * B) * √(2 * B ^ 2) * (h ^ 3)⁻¹ := by ring
    _ ≤ h * (h ^ 3)⁻¹ := by gcongr
    _ = (h ^ 2)⁻¹ := by field_simp
    _ ≤ h⁻¹ := inv_anti₀ h0 (by nlinarith)

/-- The exponents of Proposition 21 (ii). -/
lemma det_exponent {h L : ℝ} (h1 : 1 ≤ h) (hL : 1 ≤ L) :
    L * h⁻¹ ≤ h ^ (-(1 / 18) : ℝ) *
      (h ^ (17 / 16 : ℝ) / L ^ (9 / 8 : ℝ)) ^ (-(8 / 9) : ℝ) := by
  have h0 : 0 < h := by linarith
  have hL0 : 0 < L := by linarith
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul h0.le, ← Real.rpow_mul hL0.le,
    ← mul_div_assoc, ← Real.rpow_add h0]
  have e1 : (-(1 / 18) + 17 / 16 * -(8 / 9) : ℝ) = -1 := by norm_num
  have e2 : (9 / 8 * -(8 / 9) : ℝ) = -1 := by norm_num
  rw [e1, e2, Real.rpow_neg_one, Real.rpow_neg_one, div_inv_eq_mul, mul_comm]

theorem tail_det {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C t₀ c : ℝ, 0 < C ∧ 1 ≤ t₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ m : ℕ,
      (m + 1 : ℝ) ≤ pc Ω ρ / γ → ∀ h : ℝ, t₀ ≤ h → h ≤ Real.exp (c * ρ) →
        volume.real {z : Smp 2 m |
          (gT stdE (Qf Ω ρ) ρ (range z.1) z.2).det < (h ^ 2)⁻¹} ≤
          C * h ^ (-(17 / 16) : ℝ) := by
  obtain ⟨γ', h1γ', hγ'⟩ := exists_between hγ
  obtain ⟨c₂, C₂, hc₂, hC₂, htr⟩ := transfer_loc (d := 2) (by norm_num) hΩ
  obtain ⟨ε₁, c₃, A, hε₁, hε₁', hc₃, hc₃', hA, hgood⟩ :=
    good_subset (d := 2) le_rfl hΩ hγ (half_pos hc₂)
  obtain ⟨B, hB, hfB⟩ := freq_bound hΩ
  obtain ⟨CD, hCD, hdiff⟩ := diff_event hΩ
  obtain ⟨CW, tW, cW, hCW, htW, hcW, hWt⟩ := W_tail (d := 2) le_rfl hΩ (q := 1 / 2) hγ
    (by norm_num) (by norm_num)
  obtain ⟨ε₀, hε₀, hε₀', hband⟩ := exists_eps h1γ'
  obtain ⟨ε, hε, e1, e2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₀ :=
    ⟨min ε₁ ε₀, by positivity, min_le_left _ _, min_le_right _ _⟩
  have hε8 : ε ≤ 1 / 8 := e2.trans hε₀'
  obtain ⟨ℓg, hℓg, hgood⟩ := hgood ε hε e1
  set ξ := c₃ * ε with hξ
  have hξ0 : 0 < ξ := by positivity
  obtain ⟨ℓt, hℓt, htr⟩ := htr ε (1 / 2) ξ A hε (by linarith) (by norm_num) le_rfl hξ0
    (by rw [hξ]; nlinarith) hA
  set H := 108 / ξ with hH
  have hH0 : 0 < H := by positivity
  obtain ⟨ℓ₁, hℓ₁, hev⟩ := local_event hΩ h1γ' hγ' hε hε8 (hband ε hε e2)
    (ϑ := 1 / 18 / (2 * H)) (B := 2 / H) (by positivity) (by positivity)
  set L := 4 * (2 * C₂ + 1) ^ 2 with hL
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith
  have hL0 : 0 < L := by linarith
  set L₀ := L ^ (9 / 8 : ℝ) with hL₀
  have hL₀1 : 1 ≤ L₀ := Real.one_le_rpow hL1 (by norm_num)
  set E₀ := 2 * (1 + 2 * C₂ + (1 + C₂) * B) * √(2 * B ^ 2) with hE₀
  set ℓm := max ℓg (max ℓt ℓ₁) with hℓm
  refine ⟨CD + CW + 2 + 2 * L₀, max (max 1 L₀) (max (max E₀ tW) (Real.exp (ℓm / H))),
    min (1 / H) (cW / 4), by positivity, (le_max_left _ _).trans (le_max_left _ _), by positivity,
    fun ρ hρ m hm h hh hhρ => ?_⟩
  have h1 : 1 ≤ h := ((le_max_left _ _).trans (le_max_left _ _)).trans hh
  have hhL : L₀ ≤ h := ((le_max_right _ _).trans (le_max_left _ _)).trans hh
  have hhE : E₀ ≤ h :=
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hh
  have hht : tW ≤ h :=
    ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hh
  have hhm : Real.exp (ℓm / H) ≤ h := ((le_max_right _ _).trans (le_max_right _ _)).trans hh
  have h0 : 0 < h := by linarith
  have hρ0 : 0 < ρ := by linarith
  have hlog : ℓm / H ≤ Real.log h := (Real.le_log_iff_exp_le h0).2 hhm
  have hT : ℓm ≤ H * Real.log h := by rwa [div_le_iff₀' hH0] at hlog
  have hℓm1 : 1 ≤ ℓm := hℓg.trans (le_max_left _ _)
  have hlogc : Real.log h ≤ min (1 / H) (cW / 4) * ρ := (Real.log_le_iff_le_exp h0).2 hhρ
  have hTρ : H * Real.log h ≤ ρ := by
    have : Real.log h ≤ 1 / H * ρ := hlogc.trans (by gcongr; exact min_le_left _ _)
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hH0] at this
    linarith
  have hlog0 : 0 < Real.log h := by
    by_contra hn
    have : H * Real.log h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hH0.le (not_lt.1 hn)
    linarith
  obtain ⟨K, hK, hK1, hK2⟩ := scale_choice (by positivity : 0 < H * Real.log h) hTρ
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set ℓ := ρ / K with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  have hm' : (m : ℝ) ≤ pc Ω ρ / γ := by linarith
  have hscale : ∀ x, x ≤ ℓm → x * K ≤ ρ := fun x hx => by
    rw [← le_div_iff₀ hK0]; exact (hx.trans hT).trans hK1
  have hexp : ∀ (a : ℕ) (b : ℝ), a * Real.log h ≤ b * (H * Real.log h) → 0 ≤ b →
      Real.exp (-(b * ℓ)) ≤ (h ^ a)⁻¹ := fun a b hab hb => by
    have := exp_le_rpow (a := a) h0 (hab.trans (mul_le_mul_of_nonneg_left hK1 hb))
    rwa [Real.rpow_neg h0.le, Real.rpow_natCast] at this
  have hξH : ξ * H = 108 := by rw [hH]; field_simp
  obtain ⟨G, hG1, hG2, hG3⟩ := hgood K ρ hK (hscale _ (le_max_left _ _)) m hm'
  -- the three rare events
  have p1 := hdiff ρ hρ m G hG1 _ hG3 (h ^ 5)⁻¹ (by positivity)
  have p2 := hWt ρ hρ m hm (h ^ 4) (hht.trans (le_self_pow₀ h1 (by norm_num))) (by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
    have : Real.log h ≤ cW / 4 * ρ := hlogc.trans (by gcongr; exact min_le_right _ _)
    push_cast; linarith)
  set lam := h ^ (17 / 16 : ℝ) / L₀ with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, le_div_iff₀ (by linarith), one_mul]
    calc L₀ ≤ h ^ (1 : ℝ) := by rwa [Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have p3 := hev K ρ hK (hscale _ ((le_max_right _ _).trans (le_max_right _ _))) m hm' lam hlam1
  rw [← hℓ] at p1 p3
  have h17 : (h ^ 2)⁻¹ ≤ h ^ (-(17 / 16) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg h0.le]
    exact Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
  have q1 : CD * Real.exp (-ξ * ℓ / 9) / (h ^ 5)⁻¹ ^ 2 ≤ CD * (h ^ 2)⁻¹ := by
    have := hexp 12 (ξ / 9) (by
      calc ((12 : ℕ) : ℝ) * Real.log h = ξ * H / 9 * Real.log h := by rw [hξH]; norm_num
        _ = _ := by ring
        _ ≤ _ := le_rfl) (by positivity)
    rw [show -ξ * ℓ / 9 = -(ξ / 9 * ℓ) by ring]
    calc _ ≤ CD * (h ^ 12)⁻¹ / (h ^ 5)⁻¹ ^ 2 := by gcongr
      _ = _ := by field_simp
  have q2 : CW * (h ^ 4) ^ (-(1 / 2) : ℝ) = CW * (h ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_natCast h 2, ← Real.rpow_neg h0.le]
    norm_num
  have q3 : 2 * Real.exp (-(2 / H) * ℓ) ≤ 2 * (h ^ 2)⁻¹ := by
    have := hexp 2 (2 / H) (by push_cast; exact le_of_eq (by field_simp)) (by positivity)
    rw [neg_mul]; gcongr
  have q4 : 2 / lam = 2 * L₀ * h ^ (-(17 / 16) : ℝ) := by
    rw [hlam, Real.rpow_neg h0.le]; field_simp
  refine (measureReal_mono (s₂ := {z : Smp 2 m | ¬ SmallDiff (Qf Ω ρ) ρ (h ^ 5)⁻¹
      (z.1 '' (G z.1 : Set (Fin m))) (range z.1) z.2} ∪
      ({z : Smp 2 m | wT (Qf Ω ρ) (range z.1) z.2 < 1 / h ^ 4} ∪
       {z : Smp 2 m | ¬ LocGood Ω ε (1 / 18 / (2 * H)) lam ℓ
          (nearS K (1 / 2) (range z.1) z.2) (K • z.2) fun a => ∀ i, a ≤ ρ * ‖z.1 i - z.2‖}))
      ?_ (measure_ne_top _ _)).trans ?_
  · intro z hz
    by_contra hn
    simp only [mem_union, mem_setOf_eq, not_or, not_not, not_lt] at hn
    obtain ⟨hn1, hn2, hn3⟩ := hn
    rw [mem_setOf_eq] at hz
    refine absurd hz (not_lt.2 ?_)
    obtain ⟨s1, s2⟩ := small_errors hC₂ hB h1 hhE
    set D := Real.exp (-(1 / 18 / (2 * H)) * ℓ) * lam ^ (-(8 / 9) : ℝ) with hD
    have hDL : L * h⁻¹ ≤ D := by
      refine (det_exponent h1 hL1).trans ?_
      rw [hD]
      gcongr
      rw [neg_mul (1 / 18 / (2 * H)) ℓ]
      refine rpow_le_exp h0 ?_
      calc 1 / 18 / (2 * H) * ℓ ≤ 1 / 18 / (2 * H) * (2 * (H * Real.log h)) := by gcongr
        _ = _ := by field_simp
    have hhD : h⁻¹ ≤ D := (le_mul_of_one_le_left (by positivity) hL1).trans hDL
    have hD0 : 0 < D := (by positivity : (0 : ℝ) < h⁻¹).trans_le hhD
    have h4 : Real.exp (-4 * ξ * ℓ) ≤ (h ^ 5)⁻¹ := by
      have := hexp 5 (4 * ξ) (by
        rw [← mul_assoc, mul_assoc 4 ξ H, hξH]; gcongr; norm_num) (by positivity)
      rwa [show -4 * ξ * ℓ = -(4 * ξ * ℓ) by ring]
    have hstep := det_step (Ω := Ω) (ρ := ρ) (ℓ := ℓ) (ε := ε) (K := K) (w := (h ^ 2)⁻¹) hC₂ hB
      (fun y u hu => norm_dv_le ⟨0, zero_mem_Qf hΩ _⟩ (by linarith) (fun k hk =>
        (hfB ρ ρ hρ0.le le_rfl hρ0 u k hk).trans (mul_le_of_le_one_right (by linarith) hu)) y)
      (fun y u hu => norm_dv_le ⟨0, zero_mem_Qf hΩ _⟩ (by linarith) (fun k hk =>
        (hfB _ ℓ (mul_nonneg (by linarith) hℓ0.le)
          (mul_le_of_le_one_left hℓ0.le (by linarith)) hℓ0 u k hk).trans
          (mul_le_of_le_one_right (by linarith) hu)) y)
      (image_subset_range z.1 (G z.1 : Set (Fin m))) (y := z.2) (fun f hf hfv => by
        obtain ⟨hg1, hg2⟩ := hG2 z.1
        obtain ⟨F, t1, t2, t3, t4, -⟩ := htr K ρ hK
          (hscale _ ((le_max_left _ _).trans (le_max_right _ _))) ((G z.1).image z.1) hg1 hg2 z.2 f
          hf (fun s hs => hfv s (by simpa using hs))
        exact ⟨F, fun s hs => t1 s (by simpa using hs), t2.trans h4,
          fun u hu => (t3 u hu).trans h4, t4⟩)
      (by positivity) hn1 (by positivity) (by
        refine le_trans (le_of_eq ?_) hn2
        rw [one_div, inv_pow, ← pow_mul]) hD0 s1 (s2.trans hhD) hn3.1
    refine le_trans ?_ hstep
    rw [← inv_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hDL
  · refine (measureReal_union_le _ _).trans ((add_le_add (p1.trans q1)
      ((measureReal_union_le _ _).trans (add_le_add (p2.trans q2.le) p3))).trans ?_)
    rw [q4]
    calc _ ≤ CD * (h ^ 2)⁻¹ + (CW * (h ^ 2)⁻¹ +
          (2 * (h ^ 2)⁻¹ + 2 * L₀ * h ^ (-(17 / 16) : ℝ))) := by gcongr
      _ ≤ CD * h ^ (-(17 / 16) : ℝ) + (CW * h ^ (-(17 / 16) : ℝ) +
          (2 * h ^ (-(17 / 16) : ℝ) + 2 * L₀ * h ^ (-(17 / 16) : ℝ))) := by gcongr
      _ = _ := by ring

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
