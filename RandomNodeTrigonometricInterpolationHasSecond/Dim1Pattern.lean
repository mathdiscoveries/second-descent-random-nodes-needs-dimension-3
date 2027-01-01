/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Count
public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Dimension one: a prescribed pattern of cell counts occurs

The circle is cut into `M ~ n / (J ℓ log n)` intervals of `J` equal cells. When the counts are of
order `log n` and the cost exponent is below one, some interval shows them with probability tending
to one.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Lower

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal

noncomputable section

/-! ## Cells of the circle -/

/-- Representative of a point of the circle in `(0, 1]`. -/
def cyc (x : UnitAddCircle) : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 x : ℝ)

lemma cyc_mem (x : UnitAddCircle) : cyc x ∈ Ioc (0 : ℝ) 1 := by
  have h : cyc x ∈ Ioc (0 : ℝ) (0 + 1) := (AddCircle.equivIoc (1 : ℝ) 0 x).2
  rwa [zero_add] at h

lemma coe_cyc (x : UnitAddCircle) : ((cyc x : ℝ) : UnitAddCircle) = x :=
  AddCircle.coe_equivIoc

lemma cyc_coe {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : cyc (t : UnitAddCircle) = t :=
  AddCircle.equivIoc_coe_of_mem (p := (1 : ℝ)) (a := 0) (by rwa [zero_add])

lemma measurable_cyc : Measurable cyc :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc 1 0).measurable

/-- The cell `(c / L, (c + 1) / L]` of the circle. -/
def arc (L c : ℕ) : Set (Tor 1) := {x | cyc (x 0) ∈ Ioc ((c : ℝ) / L) (((c : ℝ) + 1) / L)}

lemma measurableSet_arc (L c : ℕ) : MeasurableSet (arc L c) :=
  (measurable_cyc.comp (measurable_pi_apply 0)) measurableSet_Ioc

lemma disjoint_arc {L c c' : ℕ} (h : c ≠ c') : Disjoint (arc L c) (arc L c') := by
  rcases L.eq_zero_or_pos with rfl | hL
  · have : arc 0 c = ∅ := by ext x; simp [arc]
    rw [this]; exact empty_disjoint _
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  rw [disjoint_left]
  rintro x ⟨h1, h2⟩ ⟨h3, h4⟩
  have h5 := (div_lt_div_iff_of_pos_right hL').1 (h1.trans_le h4)
  have h6 := (div_lt_div_iff_of_pos_right hL').1 (h3.trans_le h2)
  exact h (le_antisymm (Nat.lt_succ_iff.1 (by exact_mod_cast h5))
    (Nat.lt_succ_iff.1 (by exact_mod_cast h6)))

lemma volume_arc {L c : ℕ} (h : c < L) : (volume : Measure (Tor 1)).real (arc L c) = 1 / L := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  set I := Ioc ((c : ℝ) / L) (((c : ℝ) + 1) / L)
  have hI : I ⊆ Ioc 0 1 := by
    refine Ioc_subset_Ioc (by positivity) ((div_le_one hL').2 ?_)
    exact_mod_cast h
  have hm : MeasurableSet (cyc ⁻¹' I) := measurable_cyc measurableSet_Ioc
  have h1 : (volume : Measure (Tor 1)) (arc L c) = volume (cyc ⁻¹' I) :=
    (volume_preserving_funUnique (Fin 1) UnitAddCircle).measure_preimage hm.nullMeasurableSet
  have h2 : volume (cyc ⁻¹' I) = volume I := by
    rw [← (UnitAddCircle.measurePreserving_mk 0).measure_preimage hm.nullMeasurableSet,
      Measure.restrict_apply (AddCircle.measurable_mk' hm), zero_add]
    congr 1
    ext t
    constructor
    · rintro ⟨h3, h4⟩
      have h5 : cyc (t : UnitAddCircle) ∈ I := h3
      rwa [cyc_coe h4] at h5
    · intro h3
      refine ⟨?_, hI h3⟩
      change cyc (t : UnitAddCircle) ∈ I
      rwa [cyc_coe (hI h3)]
  rw [measureReal_def, h1, h2, Real.volume_Ioc, ← sub_div, add_sub_cancel_left,
    ENNReal.toReal_ofReal (by positivity)]

/-! ## Size of the multinomial term -/

lemma neg_div_le_log {u : ℝ} (hu : u < 1) : -(u / (1 - u)) ≤ Real.log (1 - u) := by
  have h0 : 0 < 1 - u := sub_pos.2 hu
  refine le_trans (Eq.le ?_) (Real.one_sub_inv_le_log_of_pos h0)
  field_simp; ring

/-- Lower bound for the logarithm of the multinomial term by its Poisson counterpart. -/
lemma le_log_pat {n k : ℕ} {w : ℝ} (hw : 0 < w) (hk : k * w < 1) (c : Fin k → ℕ) (hn : 0 < n)
    (hc : ∑ i, c i < n) :
    ∑ i, ((c i : ℝ) * Real.log (n * w) - Real.log ((c i).factorial : ℝ)) -
      (∑ i, c i : ℕ) * (((∑ i, c i : ℕ) : ℝ) / (n - (∑ i, c i : ℕ))) -
      n * (k * w / (1 - k * w)) ≤ Real.log (pat n k w c) := by
  set m := ∑ i, c i with hm
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmn : (m : ℝ) < n := Nat.cast_lt.2 hc
  have hQ : 0 < 1 - k * w := sub_pos.2 hk
  have hP : ∀ i, (0 : ℝ) < ((c i).factorial : ℝ) := fun i => Nat.cast_pos.2 (Nat.factorial_pos _)
  have hP' : (0 : ℝ) < ∏ i, ((c i).factorial : ℝ) := Finset.prod_pos fun i _ => hP i
  have hd : ((n : ℝ) - m) ^ m ≤ n.descFactorial m := by
    have h1 := Nat.pow_sub_le_descFactorial n m
    have h2 : ((n + 1 - m : ℕ) : ℝ) ^ m ≤ n.descFactorial m := by exact_mod_cast h1
    refine le_trans (pow_le_pow_left₀ (by linarith) ?_ m) h2
    rw [Nat.cast_sub (by omega)]; push_cast; linarith
  have hfd : (n.factorial : ℝ) = (n - m).factorial * n.descFactorial m := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hc.le).symm
  have hdpos : (0 : ℝ) < n.descFactorial m := (pow_pos (sub_pos.2 hmn) m).trans_le hd
  have hpat : pat n k w c = n.descFactorial m / (∏ i, ((c i).factorial : ℝ)) *
      (w ^ m * (1 - k * w) ^ (n - m)) := by
    rw [pat, ← hm, hfd]
    have : ((n - m).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hlog : Real.log (pat n k w c) = Real.log (n.descFactorial m) -
      ∑ i, Real.log ((c i).factorial : ℝ) +
      (m * Real.log w + ((n - m : ℕ) : ℝ) * Real.log (1 - k * w)) := by
    rw [hpat, Real.log_mul (by positivity) (by positivity), Real.log_div hdpos.ne' hP'.ne',
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_prod fun i _ => (hP i).ne']
  rw [hlog, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have h1 : (m : ℝ) * (Real.log n + Real.log (1 - m / n)) ≤ Real.log (n.descFactorial m) := by
    have h2 : 0 < 1 - (m : ℝ) / n := by rw [sub_pos, div_lt_one hn']; exact hmn
    rw [← Real.log_mul hn'.ne' h2.ne', ← Real.log_pow, mul_sub, mul_one, mul_div_cancel₀ _ hn'.ne']
    exact Real.log_le_log (pow_pos (sub_pos.2 hmn) m) hd
  have h2 := neg_div_le_log (u := (m : ℝ) / n) ((div_lt_one hn').2 hmn)
  have h3 : (m : ℝ) / n / (1 - m / n) = m / (n - m) := by
    have : (n : ℝ) - m ≠ 0 := (sub_pos.2 hmn).ne'
    field_simp
  rw [h3] at h2
  have h4 := neg_div_le_log hk
  have h5 : Real.log (1 - k * w) ≤ 0 := Real.log_nonpos hQ.le (by
    have : (0 : ℝ) ≤ k * w := by positivity
    linarith)
  have h6 : (((n - m : ℕ) : ℝ)) ≤ n := by exact_mod_cast Nat.sub_le n m
  have h7 := mul_le_mul_of_nonpos_right h6 h5
  have h8 := mul_le_mul_of_nonneg_left h4 hn'.le
  have h9 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) m)
  have hcast : ∑ i, (c i : ℝ) = (m : ℝ) := by rw [hm]; push_cast; rfl
  rw [hcast, Real.log_mul hn'.ne' hw.ne']
  linarith

/-- Leading term of Stirling's formula. -/
lemma tendsto_log_factorial :
    Tendsto (fun k : ℕ => Real.log k - Real.log (k.factorial : ℝ) / k) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => Real.log (Stirling.stirlingSeq k) / k) atTop (𝓝 0) :=
    ((Real.continuousAt_log (by positivity)).tendsto.comp
      Stirling.tendsto_stirlingSeq_sqrt_pi).div_atTop tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun k : ℕ => Real.log (2 * k) / (2 * k)) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
  have h3 := (h1.add h2).const_sub 1
  rw [add_zero, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  rw [Stirling.log_stirlingSeq_formula, Real.log_div hk'.ne' (Real.exp_pos 1).ne', Real.log_exp]
  field_simp
  ring

/-- Limit of one factor of the pattern probability, count of order `t`. -/
lemma tendsto_count_term {t lam : ℕ → ℝ} {c : ℕ → ℕ} {κ ℓ : ℝ} (hκ : 0 < κ) (hℓ : 0 < ℓ)
    (ht : Tendsto t atTop atTop) (hl : Tendsto (fun n => lam n / t n) atTop (𝓝 ℓ))
    (hc : Tendsto (fun n => (c n : ℝ) / t n) atTop (𝓝 κ)) :
    Tendsto (fun n => ((c n : ℝ) * Real.log (lam n) - Real.log ((c n).factorial : ℝ)) / t n) atTop
      (𝓝 (κ * (Real.log (ℓ / κ) + 1))) := by
  have hcR : Tendsto (fun n => (c n : ℝ)) atTop atTop := by
    have h1 := hc.pos_mul_atTop hκ ht
    refine h1.congr' ?_
    filter_upwards [ht.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  have hcN : Tendsto c atTop atTop := tendsto_natCast_atTop_iff.1 hcR
  have h1 : Tendsto (fun n => Real.log (lam n / t n / (c n / t n))) atTop (𝓝 (Real.log (ℓ / κ))) :=
    (Real.continuousAt_log (div_pos hℓ hκ).ne').tendsto.comp (hl.div hc hκ.ne')
  refine (hc.mul (h1.add (tendsto_log_factorial.comp hcN))).congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, hcR.eventually_gt_atTop 0,
    hl.eventually (lt_mem_nhds hℓ)] with n h2 h3 h4
  have h5 : 0 < lam n := by
    have := mul_pos h4 h2
    rwa [div_mul_cancel₀ _ h2.ne'] at this
  rw [div_div_div_cancel_right₀ h2.ne', Real.log_div h5.ne' h3.ne', Function.comp_apply]
  field_simp
  ring

/-- The same limit for the single node in the central cell. -/
lemma tendsto_count_term_one {t lam : ℕ → ℝ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (ht : Tendsto t atTop atTop) (hl : Tendsto (fun n => lam n / t n) atTop (𝓝 ℓ)) :
    Tendsto (fun n => (((1 : ℕ) : ℝ) * Real.log (lam n) - Real.log (((1 : ℕ).factorial : ℕ) : ℝ)) /
      t n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => Real.log (t n) / t n) atTop (𝓝 0) :=
    (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp ht
  have h2 : Tendsto (fun n => Real.log (lam n / t n) / t n) atTop (𝓝 0) :=
    ((Real.continuousAt_log hℓ.ne').tendsto.comp hl).div_atTop ht
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0, hl.eventually (lt_mem_nhds hℓ)] with n h4 h5
  have h6 : 0 < lam n := by
    have := mul_pos h5 h4
    rwa [div_mul_cancel₀ _ h4.ne'] at this
  rw [Real.log_div h6.ne' h4.ne']
  simp
  ring

/-! ## The number of intervals -/

/-- Number of intervals: `⌊n / (J ℓ log n)⌋`. -/
def numI (J : ℕ) (ℓ : ℝ) (n : ℕ) : ℕ := ⌊(n : ℝ) / (J * ℓ * Real.log n)⌋₊

/-- Mean number of nodes in one cell. -/
def lam (J : ℕ) (ℓ : ℝ) (n : ℕ) : ℝ := (n : ℝ) * (1 / ((numI J ℓ n * J : ℕ) : ℝ))

lemma tendsto_log_nat : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

lemma tendsto_rpow_div_log {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ s / Real.log n) atTop atTop := by
  have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ s) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hs).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => (Real.log x / x ^ s)⁻¹) atTop atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_iff.2 ⟨h1, ?_⟩)
    filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_pos (Real.log_pos hx) (Real.rpow_pos_of_pos (by linarith) _)
  refine (h2.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, inv_div]

lemma tendsto_div_log : Tendsto (fun n : ℕ => (n : ℝ) / Real.log n) atTop atTop := by
  simpa using tendsto_rpow_div_log one_pos

lemma tendsto_numI {J : ℕ} (hJ : 0 < J) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun n : ℕ => (numI J ℓ n : ℝ) / (n / Real.log n)) atTop (𝓝 (1 / (J * ℓ))) := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  have hc : 0 < 1 / (J * ℓ) := by positivity
  have h1 : Tendsto (fun n : ℕ => 1 / (J * ℓ) * ((n : ℝ) / Real.log n)) atTop atTop :=
    tendsto_div_log.const_mul_atTop hc
  have h2 := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp h1).const_mul (1 / (J * ℓ))
  rw [mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [tendsto_div_log.eventually_gt_atTop 0] with n hn
  have h3 : (n : ℝ) / (J * ℓ * Real.log n) = 1 / (J * ℓ) * (n / Real.log n) := by
    rw [div_mul_div_comm, one_mul]
  simp only [Function.comp_apply, numI, h3]
  field_simp

lemma tendsto_lam {J : ℕ} (hJ : 0 < J) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (fun n : ℕ => lam J ℓ n / Real.log n) atTop (𝓝 ℓ) := by
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  have h1 := ((tendsto_numI hJ hℓ).inv₀ (by positivity)).mul_const (1 / (J : ℝ))
  rw [show (1 / ((J : ℝ) * ℓ))⁻¹ * (1 / J) = ℓ by field_simp] at h1
  refine h1.congr' ?_
  filter_upwards [tendsto_log_nat.eventually_gt_atTop 0] with n hn
  rw [lam, inv_div]
  push_cast
  field_simp

lemma tendsto_log_div : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
  (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop

lemma tendsto_log_sq_div : Tendsto (fun n : ℕ => Real.log n * Real.log n / n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => Real.log n / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    ((isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero).comp
      tendsto_natCast_atTop_atTop
  have h2 := h1.mul h1
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  rw [div_mul_div_comm, ← Real.sqrt_eq_rpow, Real.mul_self_sqrt (Nat.cast_nonneg n)]

lemma isProbabilityMeasure_tor (d : ℕ) : IsProbabilityMeasure (volume : Measure (Tor d)) :=
  ⟨by rw [volume_pi, ← Set.pi_univ Set.univ, Measure.pi_pi]; simp⟩

/-- **The pattern occurs.** The counts `c n i` are asymptotic to `κ i log n`, `φ i` is the limit
exponent of the factor of the cell `i`, and `J ℓ - ∑ φ i < 1` says that the cost exponent is below
one. Then the probability that no interval shows the counts `c n` tends to zero. -/
theorem tendsto_no_pattern {J : ℕ} (hJ : 0 < J) {ℓ : ℝ} (hℓ : 0 < ℓ) {κ φ : Fin J → ℝ}
    {c : ℕ → Fin J → ℕ}
    (hc : ∀ i, Tendsto (fun n => (c n i : ℝ) / Real.log n) atTop (𝓝 (κ i)))
    (hφ : ∀ i, Tendsto (fun n => ((c n i : ℝ) * Real.log (lam J ℓ n) -
      Real.log ((c n i).factorial : ℝ)) / Real.log n) atTop (𝓝 (φ i)))
    (hcost : J * ℓ - ∑ i, φ i < 1) :
    Tendsto (fun n => (volume : Measure (Fin n → Tor 1)).real
      {x | ∀ a : Fin (numI J ℓ n), ¬ ∀ i : Fin J,
        countIn (arc (numI J ℓ n * J) (a * J + i)) x = c n i}) atTop (𝓝 0) := by
  haveI := isProbabilityMeasure_tor 1
  have hJ' : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  set m : ℕ → ℕ := fun n => ∑ i, c n i with hmdef
  set w : ℕ → ℝ := fun n => 1 / ((numI J ℓ n * J : ℕ) : ℝ) with hwdef
  have hlamw : ∀ n, lam J ℓ n = n * w n := fun n => rfl
  have hn : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < n := tendsto_natCast_atTop_atTop.eventually_gt_atTop 0
  have ht := tendsto_log_nat.eventually_gt_atTop 0
  have hl := tendsto_lam hJ hℓ
  have hm : Tendsto (fun n => (m n : ℝ) / Real.log n) atTop (𝓝 (∑ i, κ i)) := by
    refine (tendsto_finsetSum Finset.univ fun i _ => hc i).congr fun n => ?_
    rw [← Finset.sum_div, hmdef]; push_cast; rfl
  have hmn : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 0) := by
    have h1 := hm.mul tendsto_log_div
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [ht] with n h2
    field_simp
  have hQ : Tendsto (fun n => J * w n) atTop (𝓝 0) := by
    have h1 := (hl.mul tendsto_log_div).const_mul (J : ℝ)
    rw [mul_zero, mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [ht, hn] with n h2 h3
    rw [hlamw]; field_simp
  have hmQ : Tendsto (fun n => (m n : ℝ) * (J * w n)) atTop (𝓝 0) := by
    have h1 := (hm.mul (hl.const_mul (J : ℝ))).mul tendsto_log_sq_div
    rw [mul_zero] at h1
    refine h1.congr' ?_
    filter_upwards [ht, hn] with n h2 h3
    rw [hlamw]; field_simp
  have hM : Tendsto (fun n => (numI J ℓ n : ℝ)) atTop atTop := by
    refine ((tendsto_numI hJ hℓ).pos_mul_atTop (by positivity) tendsto_div_log).congr' ?_
    filter_upwards [tendsto_div_log.eventually_gt_atTop 0] with n h1
    exact div_mul_cancel₀ _ h1.ne'
  have hL : Tendsto (fun n => (∑ i, ((c n i : ℝ) * Real.log (n * w n) -
      Real.log ((c n i).factorial : ℝ)) - (m n : ℝ) * ((m n : ℝ) / (n - m n)) -
      n * (J * w n / (1 - J * w n))) / Real.log n) atTop (𝓝 (∑ i, φ i - J * ℓ)) := by
    have h1 := tendsto_finsetSum Finset.univ fun i _ => hφ i
    have h2 := hm.mul (hmn.div (hmn.const_sub 1) (by norm_num))
    have h3 := (hl.const_mul (J : ℝ)).div (hQ.const_sub 1) (by norm_num)
    have h4 := (h1.sub h2).sub h3
    rw [show ∑ i, φ i - (∑ i, κ i) * (0 / (1 - 0)) - J * ℓ / (1 - 0) = ∑ i, φ i - J * ℓ by ring]
      at h4
    refine h4.congr' ?_
    filter_upwards [ht, hn, hmn.eventually (gt_mem_nhds one_pos)] with n h5 h6 h7
    have h8 : (n : ℝ) - m n ≠ 0 := by rw [div_lt_one h6] at h7; exact (sub_pos.2 h7).ne'
    have h9 : (m n : ℝ) / n / (1 - m n / n) = m n / (n - m n) := by field_simp
    simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply]
    rw [h9, hlamw, sub_div, sub_div, Finset.sum_div]
    congr 1
    · congr 1; ring
    · ring
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between hcost
  have hMp : Tendsto (fun n => (numI J ℓ n : ℝ) * Real.exp (-ρ * Real.log n)) atTop atTop := by
    refine ((tendsto_numI hJ hℓ).pos_mul_atTop (by positivity)
      (tendsto_rpow_div_log (sub_pos.2 hρ1))).congr' ?_
    filter_upwards [ht, hn] with n h2 h3
    rw [Real.rpow_sub h3, Real.rpow_one, Real.rpow_def_of_pos h3,
      show -ρ * Real.log n = -(Real.log n * ρ) by ring, Real.exp_neg]
    have := Real.exp_pos (Real.log n * ρ)
    field_simp
  refine tendsto_order.2 ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le measureReal_nonneg,
    fun b hb => ?_⟩
  set ε := b / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hinv : 1 / (1 + ε) < 1 := (div_lt_one (by positivity)).2 (by linarith)
  have hmQ2 : ∀ᶠ n in atTop, 1 / (1 + ε) < 1 - 2 * ((m n : ℝ) * (J * w n)) :=
    ((hmQ.const_mul 2).const_sub 1).eventually (lt_mem_nhds (by simpa using hinv))
  filter_upwards [ht, hn, hM.eventually_gt_atTop 0, hmQ2,
    hmn.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hQ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hL.eventually (lt_mem_nhds (by linarith : -ρ < ∑ i, φ i - J * ℓ)),
    hMp.eventually_gt_atTop (1 / ε)] with n h1 h2 h3 h4 h5 h6 h7 h8
  have hM0 : 0 < numI J ℓ n := Nat.cast_pos.1 h3
  have hL0 : 0 < numI J ℓ n * J := Nat.mul_pos hM0 hJ
  have hw0 : 0 < w n := one_div_pos.2 (Nat.cast_pos.2 hL0)
  have h9 : 2 * m n < n := by
    rw [div_lt_iff₀ h2] at h5
    have : (2 : ℝ) * m n < n := by linarith
    exact_mod_cast this
  have hlt : ∀ (a : Fin (numI J ℓ n)) (i : Fin J), (a : ℕ) * J + i < numI J ℓ n * J := fun a i => by
    have := Nat.mul_le_mul_right J (Nat.succ_le_of_lt a.2)
    rw [Nat.succ_mul] at this
    omega
  have hpat := prob_no_pattern (volume : Measure (Tor 1)) (n := n) hM0
    (fun a i => arc (numI J ℓ n * J) (a * J + i)) (fun a i => measurableSet_arc _ _)
    (fun a i b j hne => disjoint_arc fun h => hne (by
      have h10 : (a : ℕ) = b := by
        have := congrArg (· / J) h
        simpa [Nat.mul_add_div, Nat.add_div_of_dvd_right, mul_comm _ J, Nat.mul_add_div hJ,
          Nat.div_eq_of_lt i.2, Nat.div_eq_of_lt j.2] using this
      have h11 : (i : ℕ) = j := by rw [h10] at h; omega
      exact Prod.ext (Fin.ext h10) (Fin.ext h11)))
    hw0 (fun a i => volume_arc (hlt a i)) (c n) (by linarith) h9.le hε.le (by
      have h10 := one_add_mul_le_pow (a := -(J * w n)) (by linarith) (2 * m n)
      rw [← sub_eq_add_neg] at h10
      push_cast at h10
      have h11 : 1 / (1 + ε) ≤ (1 - J * w n) ^ (2 * m n) := by linarith
      rwa [div_le_iff₀ (by positivity), mul_comm] at h11)
  have h10 := le_log_pat hw0 (by linarith : (J : ℝ) * w n < 1) (c n) (Nat.cast_pos.1 h2)
    (show m n < n by omega)
  rw [lt_div_iff₀ h1] at h7
  have h11 : Real.exp (-ρ * Real.log n) ≤ pat n J (w n) (c n) := by
    rw [← Real.le_log_iff_exp_le (pat_pos hw0 (by linarith) _)]
    exact h7.le.trans h10
  have h12 : 1 / ε < numI J ℓ n * pat n J (w n) (c n) :=
    h8.trans_le (mul_le_mul_of_nonneg_left h11 h3.le)
  have h13 : 1 / (numI J ℓ n * pat n J (w n) (c n)) < ε :=
    (one_div_lt hε ((one_div_pos.2 hε).trans h12)).1 h12
  refine lt_of_le_of_lt hpat ?_
  linarith

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Lower
