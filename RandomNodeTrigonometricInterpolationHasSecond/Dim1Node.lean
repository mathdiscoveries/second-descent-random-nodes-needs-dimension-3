/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Dual
public import RandomNodeTrigonometricInterpolationHasSecond.Cells

/-!
# One node in dimension one (Section 16.6, Step 2)

The polynomial of Lemma 26 as an element of `HQ (Qf Ω b)`, the resulting lower bound for `wT`, and
the exponential moments of the linear statistics of the magnified neighbours of a node.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Node

open MeasureTheory Filter Topology Set Dim1Strip
open scoped Classical Real ENNReal ComplexConjugate Polynomial

noncomputable section

variable {Ω : Set (Fin 1 → ℝ)}

/-! ## The band as an interval of integers -/

lemma mem_Qf_of_abs_le (hΩ : IsBody Ω) {b : ℝ} {k l : Fin 1 → ℤ} (hk : k ∈ Qf Ω b)
    (hl : |l 0| ≤ |k 0|) : l ∈ Qf Ω b := by
  rcases eq_or_ne (k 0) 0 with h0 | h0
  · rw [h0, abs_zero] at hl
    have : l = 0 := by
      ext i; rw [Subsingleton.elim i 0]; simpa using abs_nonpos_iff.1 hl
    rw [this]; exact zero_mem_Qf hΩ b
  · rw [mem_Qf hΩ] at hk ⊢
    obtain ⟨w, hw, h⟩ := hk
    have hk0 : (k 0 : ℝ) ≠ 0 := by exact_mod_cast h0
    set t : ℝ := (l 0 : ℝ) / k 0 with ht
    have ht1 : |t| ≤ 1 := by
      rw [ht, abs_div, div_le_one (abs_pos.2 hk0)]; exact_mod_cast hl
    have hcv : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ v ∈ Ω, s • v ∈ Ω := fun s hs0 hs1 v hv =>
      hΩ.convex.smul_mem_of_zero_mem (body_zero_mem hΩ) hv ⟨hs0, hs1⟩
    have htw : t • w ∈ Ω := by
      rcases le_total 0 t with h1 | h1
      · exact hcv t h1 ((le_abs_self t).trans ht1) w hw
      · have := hcv (-t) (by linarith) ((neg_le_abs t).trans ht1) (-w) (hΩ.symm w hw)
        simpa using this
    refine ⟨t • w, htw, ?_⟩
    ext i
    have h2 := congrFun h i
    simp only [Pi.smul_apply, smul_eq_mul] at h2 ⊢
    rw [Subsingleton.elim i 0] at h2 ⊢
    rw [mul_left_comm, h2, ht, div_mul_cancel₀ _ hk0]

/-- In dimension one `Q_b` is a symmetric interval of integers. -/
lemma exists_Qf_interval (hΩ : IsBody Ω) (b : ℝ) :
    ∃ D : ℕ, pc Ω b = 2 * D + 1 ∧ ∀ k : Fin 1 → ℤ, k ∈ Qf Ω b ↔ |k 0| ≤ D := by
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Qf Ω b) (fun k => |k 0|)
    ⟨0, zero_mem_Qf hΩ b⟩
  have hiff : ∀ k : Fin 1 → ℤ, k ∈ Qf Ω b ↔ |k 0| ≤ ((k₀ 0).natAbs : ℤ) := fun k => by
    rw [Int.natCast_natAbs]
    exact ⟨fun h => hmax k h, fun h => mem_Qf_of_abs_le hΩ hk₀ h⟩
  refine ⟨(k₀ 0).natAbs, ?_, hiff⟩
  have h1 : (Qf Ω b).image (fun k => k 0) =
      Finset.Icc (-((k₀ 0).natAbs : ℤ)) ((k₀ 0).natAbs : ℤ) := by
    ext j
    simp only [Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨k, hk, rfl⟩; exact abs_le.1 ((hiff k).1 hk)
    · intro h; exact ⟨fun _ => j, (hiff _).2 (abs_le.2 h), rfl⟩
  have h2 : ((Qf Ω b).image fun k => k 0).card = (Qf Ω b).card :=
    Finset.card_image_of_injective _ fun k l h => by
      ext i; rw [Subsingleton.elim i 0]; exact h
  rw [pc, ← h2, h1, Int.card_Icc]
  omega

lemma chr_eq_ce (k : Fin 1 → ℤ) (x : Tor 1) : chr k x = ce (x 0) ^ (k 0) := by
  simp [chr, ce, fourier_apply, AddCircle.toCircle_zsmul]

lemma ce_ne_zero (x : UnitAddCircle) : ce x ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_ce]; simp)

/-- The polynomial `P`, shifted to symmetric frequencies. -/
lemma exists_ev_eq (hΩ : IsBody Ω) {b : ℝ} {P : ℂ[X]} (hP : P.natDegree ≤ pc Ω b - 1) :
    ∃ (g : HQ (Qf Ω b)) (D : ℕ), ∀ x : Tor 1, ev g x = ce (x 0) ^ (-(D : ℤ)) * P.eval (ce (x 0)) := by
  obtain ⟨D, hD, hmem⟩ := exists_Qf_interval hΩ b
  have hc : (√((Qf Ω b).card : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < (Qf Ω b).card := Nat.cast_pos.2 (pc_pos hΩ b)
    exact_mod_cast (Real.sqrt_pos.2 this).ne'
  refine ⟨WithLp.toLp 2 fun k => (√((Qf Ω b).card : ℝ) : ℂ) * P.coeff (k.1 0 + D).toNat, D,
    fun x => ?_⟩
  have h1 : ev (WithLp.toLp 2 fun k : Qf Ω b =>
      (√((Qf Ω b).card : ℝ) : ℂ) * P.coeff (k.1 0 + D).toNat) x =
      ∑ k ∈ Qf Ω b, P.coeff (k 0 + D).toNat * chr k x := by
    rw [ev, Finset.mul_sum, ← Finset.sum_coe_sort (Qf Ω b)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [← mul_assoc]
    rw [inv_mul_cancel₀ hc, one_mul]
  rw [h1, Polynomial.eval_eq_sum_range' (n := 2 * D + 1) (by omega), Finset.mul_sum]
  refine Finset.sum_nbij' (fun k => (k 0 + D).toNat) (fun i _ => (i : ℤ) - D) ?_ ?_ ?_ ?_ ?_
  · intro k hk
    have := abs_le.1 ((hmem k).1 hk)
    rw [Finset.mem_range]; omega
  · intro i hi
    rw [Finset.mem_range] at hi
    exact (hmem _).2 (abs_le.2 ⟨by omega, by omega⟩)
  · intro k hk
    have := abs_le.1 ((hmem k).1 hk)
    ext i; rw [Subsingleton.elim i 0]; omega
  · intro i _; simp
  · intro k hk
    have := abs_le.1 ((hmem k).1 hk)
    have e : k 0 = -(D : ℤ) + ((k 0 + D).toNat : ℤ) := by omega
    rw [chr_eq_ce]
    conv_lhs => rw [e, zpow_add₀ (ce_ne_zero _), zpow_natCast]
    rw [← e]; ring

/-- Lower bound for `wT` from a polynomial that is `1` at the centre. -/
lemma le_wT_of_poly (hΩ : IsBody Ω) {b : ℝ} {P : ℂ[X]} (hP : P.natDegree ≤ pc Ω b - 1)
    (h1 : P.eval 1 = 1) {T : Set (Tor 1)} {y : Tor 1} (hT : ∀ t ∈ T, P.eval (ce ((t - y) 0)) = 0)
    {E : ℝ} (hE : ∀ u, ‖P.eval (ce u)‖ ≤ Real.exp E) :
    ((pc Ω b : ℝ) * Real.exp (2 * E))⁻¹ ≤ wT (Qf Ω b) T y := by
  obtain ⟨g, D, hg⟩ := exists_ev_eq hΩ hP
  have hp : (0 : ℝ) < pc Ω b := Nat.cast_pos.2 (pc_pos hΩ b)
  have hle : ∀ x, ‖ev g x‖ ^ 2 ≤ Real.exp (2 * E) := fun x => by
    rw [hg, norm_mul, norm_zpow, norm_ce, one_zpow, one_mul,
      show (2 : ℝ) * E = (2 : ℕ) * E by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (hE _) 2
  have hn : ‖g‖ ^ 2 ≤ pc Ω b * Real.exp (2 * E) := by
    have h2 := integral_norm_ev_sq g
    have h3 : ∫ x : Tor 1, ‖ev g x‖ ^ 2 ≤ ∫ _x : Tor 1, Real.exp (2 * E) :=
      integral_mono (((continuous_ev g).norm.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (integrable_const _) hle
    rw [h2] at h3
    simp only [integral_const, Measure.real, volume_torus_univ_eq_one, ENNReal.toReal_one, one_smul] at h3
    change (pc Ω b : ℝ)⁻¹ * _ ≤ _ at h3
    rwa [inv_mul_le_iff₀ hp] at h3
  rw [← wT_sub_right (Qf Ω b) T y y, sub_self]
  have h4 := norm_ev_sq_le (g := g) (S := (fun x => x - y) '' T) (by
    rintro _ ⟨t, ht, rfl⟩
    rw [hg, hT t ht, mul_zero]) 0
  rw [hg, Pi.zero_apply, ce_zero, one_zpow, one_mul, h1, norm_one, one_pow] at h4
  rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
  exact h4.trans (mul_le_mul_of_nonneg_right hn (wT_nonneg _ _ _))

/-! ## Lifts -/

lemma exists_lift (u : UnitAddCircle) : ∃ a : ℝ, (a : UnitAddCircle) = u ∧ |a| = ‖u‖ := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
  refine ⟨a - round a, ?_, (UnitAddCircle.norm_eq).symm⟩
  rw [AddCircle.coe_sub]
  have : ((round a : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨round a, by simp⟩
  rw [this, sub_zero]

lemma norm_coe_le (a : ℝ) : ‖(a : UnitAddCircle)‖ ≤ |a| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le a 0

lemma eq_zero_of_nsmul {K : ℕ} (hK : 1 ≤ K) {u : UnitAddCircle} (hu : ‖u‖ < 1 / 2 / K)
    (h : K • u = 0) : u = 0 := by
  obtain ⟨a, rfl, ha⟩ := exists_lift u
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [← ha, lt_div_iff₀ hK'] at hu
  have h1 : ((K * a : ℝ) : UnitAddCircle) = 0 := by
    rw [← h, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have h2 : ‖((K * a : ℝ) : UnitAddCircle)‖ = |K * a| :=
    (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).2 (by
      rw [abs_mul, abs_of_pos hK', abs_one, mul_comm]; exact hu.le)
  rw [h1, norm_zero, eq_comm, abs_eq_zero, mul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact absurd h2 hK'.ne'
  · rw [h2]; rfl

lemma norm_tor_one (x : Tor 1) : ‖x‖ = ‖x 0‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_)
    (norm_le_pi_norm x 0)
  rw [Subsingleton.elim i 0]

/-- Two points of one of six arcs of a ball of radius `1 / K` are near each other. -/
lemma countBd_of_near {K : ℕ} (hK : 1 ≤ K) {S : Finset (Tor 1)} {m : ℕ}
    (h : ∀ s ∈ S, (S.filter fun x => ‖x - s‖ < 1 / 2 / K).card ≤ m) {A : ℝ} (hA : (m : ℝ) * 6 ≤ A) :
    CountBd S K A := by
  intro b
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  choose a ha hn using fun x : Tor 1 => exists_lift ((x - b) 0)
  set F := S.filter fun x => ‖x - b‖ ≤ 1 / K with hF
  refine le_trans ?_ hA
  let cl : Tor 1 → ℤ := fun x => ⌊(a x * K + 1) * (5 / 2)⌋
  have hle : ∀ x ∈ F, |a x * K| ≤ 1 := fun x hx => by
    have h1 := (Finset.mem_filter.1 hx).2
    rw [norm_tor_one, ← hn, le_div_iff₀ hK'] at h1
    rwa [abs_mul, abs_of_pos hK']
  have hcard := Finset.card_le_mul_card_image_of_maps_to (s := F) (t := Finset.Icc (0 : ℤ) 5)
    (f := cl) (fun x hx => by
      have := abs_le.1 (hle x hx)
      rw [Finset.mem_Icc]
      exact ⟨Int.floor_nonneg.2 (by nlinarith), Int.le_of_lt_add_one
        (Int.floor_lt.2 (by push_cast; nlinarith))⟩) m (fun c _ => by
      rcases (F.filter fun x => cl x = c).eq_empty_or_nonempty with he | ⟨s, hs⟩
      · rw [he]; simp
      · obtain ⟨hsF, hsc⟩ := Finset.mem_filter.1 hs
        refine le_trans (Finset.card_le_card fun x hx => ?_) (h s (Finset.mem_filter.1 hsF).1)
        obtain ⟨hxF, hxc⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hxF).1, ?_⟩
        have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (hxc.trans hsc.symm)
        have h2 : (x - s) 0 = ((a x - a s : ℝ) : UnitAddCircle) := by
          rw [AddCircle.coe_sub, ha, ha]; simp
        rw [norm_tor_one, h2]
        refine (norm_coe_le _).trans_lt ?_
        rw [lt_div_iff₀ hK']
        rw [show (a x * K + 1) * (5 / 2) - (a s * K + 1) * (5 / 2) =
          (a x - a s) * K * (5 / 2) by ring, abs_mul, abs_mul, abs_of_pos hK',
          abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)] at h1
        linarith)
  have h6 : (Finset.Icc (0 : ℤ) 5).card = 6 := by simp
  rw [h6] at hcard
  exact_mod_cast hcard

/-! ## Exponential moments -/

lemma lintegral_prod_eval {m : ℕ} (f : Fin m → Tor 1 → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ w : Fin m → Tor 1, ∏ i, f i (w i) = ∏ i, ∫⁻ u, f i u := by
  induction m with
  | zero => simp [volume_nodes_univ_eq_one]
  | succ m ih =>
    have h := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Tor 1) 0
    rw [Fin.prod_univ_succ, ← ih (fun i => f i.succ) fun i => hf _]
    let F : Tor 1 × (Fin m → Tor 1) → ℝ≥0∞ := fun q => f 0 q.1 * ∏ i : Fin m, f i.succ (q.2 i)
    have hm : Measurable fun w : Fin m → Tor 1 => ∏ i : Fin m, f i.succ (w i) :=
      Finset.measurable_prod _ fun i _ => (hf i.succ).comp (measurable_pi_apply i)
    have hF : Measurable F := ((hf 0).comp measurable_fst).mul (hm.comp measurable_snd)
    have h1 : ∀ w : Fin (m + 1) → Tor 1, ∏ i, f i (w i) =
        F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Tor 1) 0 w) := fun w => by
      rw [Fin.prod_univ_succ]; rfl
    calc _ = ∫⁻ w, F (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Tor 1) 0 w) :=
          lintegral_congr h1
      _ = ∫⁻ q, F q := h.lintegral_comp hF
      _ = _ := by
        rw [Measure.volume_eq_prod]
        exact lintegral_prod_mul (hf 0).aemeasurable hm.aemeasurable

/-- The linear statistic of the magnified neighbours of `y`. -/
def st (K : ℕ) (G : UnitAddCircle → ℝ) {m : ℕ} (z : Fin m → Tor 1) (y : Tor 1) : ℝ :=
  ∑ i ∈ nearI K z y, G ((K • (z i - y)) 0)

lemma st_eq (K : ℕ) (G : UnitAddCircle → ℝ) {m : ℕ} (z : Fin m → Tor 1) (y : Tor 1) :
    st K G z y = ∑ i, if ‖z i - y‖ < 1 / 2 / K then G ((K • (z i - y)) 0) else 0 := by
  rw [st, nearI, Finset.sum_filter]

lemma measurable_st (K : ℕ) {G : UnitAddCircle → ℝ} (hG : Measurable G) {m : ℕ} :
    Measurable fun p : (Fin m → Tor 1) × Tor 1 => st K G p.1 p.2 := by
  simp_rw [st_eq]
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Continuous fun p : (Fin m → Tor 1) × Tor 1 => p.1 i - p.2 := by fun_prop
  refine Measurable.ite (measurableSet_lt h1.norm.measurable measurable_const) ?_ measurable_const
  exact hG.comp (((continuous_apply 0).comp (h1.nsmul K)).measurable)

lemma d1Integral_nonneg (θ : ℝ) : 0 ≤ d1Integral θ :=
  setIntegral_nonneg measurableSet_Ioi fun u _ =>
    div_nonneg (Real.exp_nonneg _) (Real.cosh_pos u).le

/-- The exponential moment of the statistic, from Lemma 25 and the law of the near nodes. -/
lemma lintegral_exp_st_le {K : ℕ} (hK : 1 ≤ K) {G : UnitAddCircle → ℝ} (hG : Measurable G)
    {θ μ : ℝ} (hθ0 : 0 ≤ θ) (hμ : 0 ≤ μ)
    (hGe : ∫⁻ x, ENNReal.ofReal (Real.exp (θ * G x)) ≤
      ENNReal.ofReal (1 + 2 / π * d1Integral θ * (Real.exp (θ * μ) - 1))) {m : ℕ} (y : Tor 1) :
    ∫⁻ z : Fin m → Tor 1, ENNReal.ofReal (Real.exp (θ * st K G z y)) ≤
      ENNReal.ofReal (Real.exp (m / K * (2 / π * d1Integral θ * (Real.exp (θ * μ) - 1)))) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  set q : ℝ := ((K : ℝ) ^ 1)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, pow_one]; exact inv_le_one_of_one_le₀ (by exact_mod_cast hK)
  set e := 2 / π * d1Integral θ * (Real.exp (θ * μ) - 1) with he
  have he0 : 0 ≤ e := mul_nonneg (mul_nonneg (by positivity) (d1Integral_nonneg θ))
    (sub_nonneg.2 (Real.one_le_exp (by positivity)))
  let φ : Tor 1 → ℝ≥0∞ := fun w => ENNReal.ofReal (Real.exp (θ * G (w 0)))
  have hφ : Measurable φ := by
    have := hG.comp (measurable_pi_apply (X := fun _ : Fin 1 => UnitAddCircle) 0)
    exact (Real.measurable_exp.comp (this.const_mul θ)).ennreal_ofReal
  have hφi : ∫⁻ w, φ w ≤ ENNReal.ofReal (1 + e) := by
    refine le_trans (le_of_eq ?_) hGe
    haveI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
    exact (measurePreserving_eval (fun _ : Fin 1 => (volume : Measure UnitAddCircle)) 0).lintegral_comp
      (f := fun u => ENNReal.ofReal (Real.exp (θ * G u)))
      (Real.measurable_exp.comp (hG.const_mul θ)).ennreal_ofReal
  let f : Finset (Fin m) → (Fin m → Tor 1) → ℝ≥0∞ := fun I w => ∏ i, if i ∈ I then φ (w i) else 1
  have hf : ∀ I, Measurable (f I) := fun I => Finset.measurable_prod _ fun i _ => by
    split_ifs
    · exact hφ.comp (measurable_pi_apply i)
    · exact measurable_const
  have h1 : ∀ z : Fin m → Tor 1, ENNReal.ofReal (Real.exp (θ * st K G z y)) =
      f (nearI K z y) fun i => K • (z i - y) := fun z => by
    simp only [f, φ]
    rw [Finset.prod_ite_mem, Finset.univ_inter, st, Finset.mul_sum, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun i _ => Real.exp_nonneg _]
  simp_rw [h1]
  rw [near_law hK y f hf]
  have h2 : ∀ I : Finset (Fin m), ∫⁻ w, f I w ≤ ENNReal.ofReal ((1 + e) ^ I.card) := fun I => by
    have := lintegral_prod_eval (fun i u => if i ∈ I then φ u else 1) fun i => by
      split_ifs
      · exact hφ
      · exact measurable_const
    simp only [f]
    rw [this]
    have h3 : ∀ i, ∫⁻ u : Tor 1, (if i ∈ I then φ u else 1) = if i ∈ I then ∫⁻ u, φ u else 1 :=
      fun i => by split_ifs <;> simp [volume_torus_univ_eq_one]
    simp_rw [h3]
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const,
      ENNReal.ofReal_pow (by linarith)]
    gcongr
  calc _ ≤ ∑ I : Finset (Fin m), ENNReal.ofReal (q ^ I.card * (1 - q) ^ (m - I.card)) *
        ENNReal.ofReal ((1 + e) ^ I.card) := Finset.sum_le_sum fun I _ => by gcongr; exact h2 I
    _ = ENNReal.ofReal (∑ I : Finset (Fin m),
        (q * (1 + e)) ^ I.card * (1 - q) ^ (m - I.card)) := by
      rw [ENNReal.ofReal_sum_of_nonneg fun I _ =>
        mul_nonneg (by positivity) (pow_nonneg (by linarith) _)]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)), mul_pow]
      congr 1; ring
    _ ≤ _ := by
      rw [Fin.sum_pow_mul_eq_add_pow]
      refine ENNReal.ofReal_le_ofReal ?_
      have h4 : q * (1 + e) + (1 - q) ≤ Real.exp (q * e) := by
        have := Real.add_one_le_exp (q * e); linarith
      have h5 : 0 ≤ q * (1 + e) + (1 - q) := add_nonneg (by positivity) (by linarith)
      refine (pow_le_pow_left₀ h5 h4 m).trans_eq ?_
      rw [← Real.exp_nat_mul, hq, pow_one]
      congr 1; field_simp

/-- Integration over all nodes, conditionally on the node `j`. -/
lemma lintegral_cond_le {m : ℕ} (j : Fin (m + 1)) {h : (Fin m → Tor 1) × Tor 1 → ℝ≥0∞}
    (hh : Measurable h) {C : ℝ≥0∞} (hC : ∀ y, ∫⁻ z, h (z, y) ≤ C) :
    ∫⁻ x : Fin (m + 1) → Tor 1, h (fun i => x (j.succAbove i), x j) ≤ C := by
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Tor 1) j
  have h1 : ∀ x : Fin (m + 1) → Tor 1, h (fun i => x (j.succAbove i), x j) =
      (fun q : Tor 1 × (Fin m → Tor 1) => h (q.2, q.1))
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Tor 1) j x) := fun x => rfl
  have hm : Measurable fun q : Tor 1 × (Fin m → Tor 1) => h (q.2, q.1) := hh.comp measurable_swap
  simp_rw [h1]
  rw [hp.lintegral_comp hm, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  refine (lintegral_mono hC).trans ?_
  simp [volume_torus_univ_eq_one]

lemma image_compl_eq_range {m : ℕ} (x : Fin (m + 1) → Tor 1) (j : Fin (m + 1)) :
    x '' {j}ᶜ = range fun i => x (j.succAbove i) := by
  rw [← Fin.range_succAbove, ← range_comp]; rfl

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Node
