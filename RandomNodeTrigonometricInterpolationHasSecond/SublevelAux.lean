/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Sublevel sets of an entire function on a segment (Lemma 4)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal NNReal ComplexConjugate

noncomputable section

namespace Sublevel

/-! ## Integrable powers of the distance -/

/-- Local integrability of `|t|^{-α}`, `α < 1`. -/
lemma lintegral_abs_inv_rpow_lt_top {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ∫⁻ t in Icc (-1 : ℝ) 1, (ENNReal.ofReal |t|)⁻¹ ^ α < ⊤ := by
  set g : ℝ → ℝ≥0∞ := fun t => (ENNReal.ofReal |t|)⁻¹ ^ α with hg
  have hpos : ∫⁻ t in Icc (0 : ℝ) 1, g t < ⊤ := by
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
    have h2 : IntegrableOn (fun t : ℝ => t ^ (-α)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have h3 : ∫⁻ t in Ioc (0 : ℝ) 1, g t = ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (-α)) := by
      refine setLIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
      simp only [hg]
      rw [abs_of_pos ht.1, ← ENNReal.ofReal_inv_of_pos ht.1,
        ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 ht.1.le) h0, Real.rpow_neg ht.1.le,
        Real.inv_rpow ht.1.le]
    rw [h3]
    exact h2.lintegral_lt_top
  have hneg : ∫⁻ t in Icc (-1 : ℝ) 0, g t = ∫⁻ t in Icc (0 : ℝ) 1, g t := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Icc (0 : ℝ) 1)
    rw [← h]
    have h4 : (Neg.neg ⁻¹' Icc (0 : ℝ) 1) = Icc (-1) 0 := by ext t; simp [and_comm, neg_le]
    rw [h4]
    refine lintegral_congr fun t => ?_
    simp [hg]
  calc ∫⁻ t in Icc (-1 : ℝ) 1, g t ≤ ∫⁻ t in Icc (-1 : ℝ) 0 ∪ Icc 0 1, g t :=
        lintegral_mono_set fun t ht => (le_total t 0).imp (fun h => ⟨ht.1, h⟩) fun h => ⟨h, ht.2⟩
    _ ≤ _ := lintegral_union_le _ _ _
    _ < ⊤ := by rw [hneg]; exact ENNReal.add_lt_top.2 ⟨hpos, hpos⟩

/-- One factor in Hölder's inequality of Lemma 4, with a constant uniform in the zero. -/
lemma exists_factor_bound : ∃ A : ℝ, 1 ≤ A ∧ ∀ c : ℂ,
    ∫⁻ x in Icc (0 : ℝ) 1, (ENNReal.ofReal (‖(x : ℂ) - c‖ / 5))⁻¹ ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal A := by
  set g : ℝ → ℝ≥0∞ := fun t => (ENNReal.ofReal |t|)⁻¹ ^ (1 / 2 : ℝ) with hg
  have hgm : Measurable g := by fun_prop
  set I := ∫⁻ t in Icc (-1 : ℝ) 1, g t with hI
  have hItop : I < ⊤ := lintegral_abs_inv_rpow_lt_top (by norm_num) (by norm_num)
  have h5 : (5 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 5 := by
    calc (5 : ℝ≥0∞) ^ (1 / 2 : ℝ) ≤ 5 ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 5 := ENNReal.rpow_one 5
  refine ⟨(5 * (I + 1)).toReal + 1, by linarith [ENNReal.toReal_nonneg (a := 5 * (I + 1))],
    fun c => ?_⟩
  have hfin : 5 * (I + 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.2 ⟨hItop.ne, ENNReal.one_ne_top⟩)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))
  rw [ENNReal.ofReal_toReal hfin]
  have hpt : ∀ x : ℝ, (ENNReal.ofReal (‖(x : ℂ) - c‖ / 5))⁻¹ ^ (1 / 2 : ℝ) ≤
      5 * ((Icc (-1 : ℝ) 1).indicator g (x - c.re) + 1) := fun x => by
    have h1 : |x - c.re| ≤ ‖(x : ℂ) - c‖ := by simpa using Complex.abs_re_le_norm ((x : ℂ) - c)
    have h2 : (ENNReal.ofReal (‖(x : ℂ) - c‖ / 5))⁻¹ ^ (1 / 2 : ℝ) ≤ 5 * g (x - c.re) := by
      have h3 : (ENNReal.ofReal (‖(x : ℂ) - c‖ / 5))⁻¹ ≤ 5 * (ENNReal.ofReal |x - c.re|)⁻¹ := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.inv_div (Or.inl (by norm_num))
          (Or.inl (by norm_num)), div_eq_mul_inv]
        rw [ENNReal.ofReal_ofNat]
        gcongr
      calc _ ≤ (5 * (ENNReal.ofReal |x - c.re|)⁻¹) ^ (1 / 2 : ℝ) :=
            ENNReal.rpow_le_rpow h3 (by norm_num)
        _ = 5 ^ (1 / 2 : ℝ) * g (x - c.re) := ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
        _ ≤ _ := by gcongr
    refine h2.trans ?_
    gcongr
    by_cases hx : x - c.re ∈ Icc (-1 : ℝ) 1
    · rw [indicator_of_mem hx]; exact le_self_add
    · refine le_add_left ?_
      have h4 : 1 ≤ |x - c.re| := by
        by_contra h; push Not at h; exact hx (abs_le.1 h.le)
      have h6 : (ENNReal.ofReal |x - c.re|)⁻¹ ≤ 1 :=
        ENNReal.inv_le_one.2 (by simpa using ENNReal.ofReal_le_ofReal h4)
      exact ENNReal.rpow_le_one h6 (by norm_num)
  calc _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, 5 * ((Icc (-1 : ℝ) 1).indicator g (x - c.re) + 1) :=
        lintegral_mono hpt
    _ = 5 * ((∫⁻ x in Icc (0 : ℝ) 1, (Icc (-1 : ℝ) 1).indicator g (x - c.re)) + 1) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_right _ measurable_const]
        simp
    _ ≤ 5 * ((∫⁻ x, (Icc (-1 : ℝ) 1).indicator g (x - c.re)) + 1) := by
        gcongr; exact Measure.restrict_le_self
    _ = 5 * (I + 1) := by
        rw [lintegral_sub_right_eq_self (fun t => (Icc (-1 : ℝ) 1).indicator g t),
          lintegral_indicator measurableSet_Icc]

/-- Hölder and Markov: the set where a product of `n ≤ K` distances is small. -/
lemma exists_prod_sublevel : ∃ A : ℝ, 1 ≤ A ∧ ∀ (n : ℕ) (a : Fin n → ℂ) (K lam : ℝ),
    (n : ℝ) ≤ K → 1 ≤ K → 0 < lam →
    volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ∏ i, (‖(x : ℂ) - a i‖ / 5) < lam} ≤
      ENNReal.ofReal (A * lam ^ (1 / (2 * K))) := by
  obtain ⟨A, hA, hfac⟩ := exists_factor_bound
  refine ⟨A, hA, fun n a K lam hn hK hlam => ?_⟩
  have hK0 : 0 < K := by linarith
  let f : Fin n → ℝ → ℝ≥0∞ := fun i x => (ENNReal.ofReal (‖(x : ℂ) - a i‖ / 5))⁻¹ ^ (1 / 2 : ℝ)
  have hfm : ∀ i, Measurable (f i) := fun i => by simp only [f]; fun_prop
  let G : ℝ → ℝ≥0∞ := fun x => ∏ i, f i x ^ (1 / K)
  have hGm : Measurable G := by simp only [G]; fun_prop
  have hint : ∫⁻ x in Icc (0 : ℝ) 1, G x ≤ ENNReal.ofReal A := by
    have h := ENNReal.lintegral_mul_prod_norm_pow_le (μ := volume.restrict (Icc (0 : ℝ) 1))
      Finset.univ (g := fun _ => 1) (f := f) aemeasurable_const
      (fun i _ => (hfm i).aemeasurable) (1 - n / K) (p := fun _ => 1 / K)
      (by simp; field_simp; ring) (sub_nonneg.2 ((div_le_one hK0).2 hn)) (fun _ _ => by positivity)
    simp only [ENNReal.one_rpow, one_mul, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, Real.volume_Icc, sub_zero, ENNReal.ofReal_one] at h
    refine h.trans ?_
    calc ∏ i : Fin n, (∫⁻ x in Icc (0 : ℝ) 1, f i x) ^ (1 / K)
        ≤ ∏ _i : Fin n, ENNReal.ofReal A ^ (1 / K) := by
          refine Finset.prod_le_prod fun i _ => ENNReal.rpow_le_rpow (hfac (a i)) (by positivity)
      _ = ENNReal.ofReal A ^ (n / K) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
            ← ENNReal.rpow_mul]
          congr 1; ring
      _ ≤ ENNReal.ofReal A ^ (1 : ℝ) :=
          ENNReal.rpow_le_rpow_of_exponent_le (by simpa using ENNReal.ofReal_le_ofReal hA)
            ((div_le_one hK0).2 hn)
      _ = _ := ENNReal.rpow_one _
  set S := {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ∏ i, (‖(x : ℂ) - a i‖ / 5) < lam} with hS
  set L : ℝ≥0∞ := (ENNReal.ofReal lam)⁻¹ ^ (1 / (2 * K)) with hL
  have hSG : ∀ x ∈ S, L ≤ G x := fun x hx => by
    have h1 : G x = (∏ i, (ENNReal.ofReal (‖(x : ℂ) - a i‖ / 5))⁻¹) ^ (1 / (2 * K)) := by
      simp only [G, f, ← ENNReal.rpow_mul]
      rw [← ENNReal.prod_rpow_of_nonneg (by positivity)]
      refine Finset.prod_congr rfl fun i _ => ?_
      congr 1; field_simp
    rw [h1, hL]
    refine ENNReal.rpow_le_rpow ?_ (by positivity)
    rw [← ENNReal.prod_inv_distrib, ← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity]
    · exact ENNReal.inv_le_inv.2 (ENNReal.ofReal_le_ofReal hx.2.le)
    · intro i _ j _ _
      exact Or.inr ENNReal.ofReal_ne_top
  have hSm : MeasurableSet S := by
    have h1 : Measurable fun x : ℝ => ∏ i, (‖(x : ℂ) - a i‖ / 5) := by fun_prop
    exact measurableSet_Icc.inter (measurableSet_lt h1 measurable_const)
  have hL0 : L ≠ 0 := by
    rw [hL]; exact (ENNReal.rpow_pos (by simp) (by simpa using hlam)).ne'
  have hLt : L ≠ ⊤ := by
    rw [hL]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) (by simpa using hlam)
  have h2 : volume S * L ≤ ENNReal.ofReal A := by
    calc volume S * L = ∫⁻ _x in S, L := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in S, G x := setLIntegral_mono hGm hSG
      _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, G x := lintegral_mono_set fun x hx => hx.1
      _ ≤ _ := hint
  have h3 : volume S ≤ ENNReal.ofReal A / L := (ENNReal.le_div_iff_mul_le (Or.inl hL0)
    (Or.inl hLt)).2 h2
  refine h3.trans_eq ?_
  rw [hL, div_eq_mul_inv, ENNReal.inv_rpow, inv_inv, ENNReal.ofReal_rpow_of_nonneg hlam.le
    (by positivity), ← ENNReal.ofReal_mul (by linarith)]

/-! ## Zeros and the zero-free part -/

/-- A nowhere vanishing holomorphic function on a disc is an exponential. -/
lemma exists_log {H : ℂ → ℂ} (hH : Differentiable ℂ H) {r : ℝ} (h0 : ∀ z ∈ ball (0 : ℂ) r, H z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 r) ∧ L 0 = 0 ∧
      ∀ z ∈ ball (0 : ℂ) r, H z = H 0 * Complex.exp (L z) := by
  have h1 : DifferentiableOn ℂ (fun z => deriv H z / H z) (ball 0 r) :=
    (hH.deriv.differentiableOn).div hH.differentiableOn h0
  obtain ⟨L, hL0, hL⟩ := h1.isExactOn_ball.with_val_at 0 0
  refine ⟨L, fun z hz => (hL z hz).differentiableAt.differentiableWithinAt, hL0, fun z hz => ?_⟩
  have h2 : ∀ w ∈ ball (0 : ℂ) r, HasDerivAt (fun w => H w * Complex.exp (-L w)) 0 w :=
    fun w hw => by
      have h3 := (hH w).hasDerivAt.mul ((hL w hw).neg.cexp)
      convert h3 using 1
      field_simp [h0 w hw]
      ring
  have hr : 0 < r := pos_of_mem_ball hz
  have h4 : (fun w => H w * Complex.exp (-L w)) z = (fun w => H w * Complex.exp (-L w)) 0 := by
    refine (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero (𝕜 := ℂ)
      (fun w hw => (h2 w hw).differentiableAt.differentiableWithinAt) (fun w hw => ?_) hz
      (mem_ball_self hr)
    rw [fderivWithin_of_isOpen isOpen_ball hw]
    ext; simp [(h2 w hw).deriv]
  simp only [hL0, neg_zero, Complex.exp_zero, mul_one] at h4
  rw [← h4, mul_assoc, ← Complex.exp_add]
  simp

/-- Zeros `a_i` in the disc of radius `2` are split off. -/
def Splits (g : ℂ → ℂ) (n : ℕ) : Prop :=
  ∃ (a : Fin n → ℂ) (h : ℂ → ℂ), Differentiable ℂ h ∧ (∀ i, ‖a i‖ ≤ 2) ∧
    ∀ z, g z = h z * ∏ i, (z - a i)

/-- The bounded function `h ∏ (16 - conj a_i z) / 4` has modulus `|g|` on `|z| = 4`. -/
lemma norm_blaschke_le {g h : ℂ → ℂ} {n : ℕ} {a : Fin n → ℂ} (hh : Differentiable ℂ h)
    (hg : ∀ z, g z = h z * ∏ i, (z - a i)) {M₀ : ℝ} (hM : ∀ z, ‖z‖ ≤ 4 → ‖g z‖ ≤ M₀)
    {z : ℂ} (hz : ‖z‖ ≤ 4) : ‖h z * ∏ i, ((16 - conj (a i) * z) / 4)‖ ≤ M₀ := by
  have hd : Differentiable ℂ fun z => h z * ∏ i, ((16 - conj (a i) * z) / 4) := by fun_prop
  refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) 4) isBounded_ball
    hd.diffContOnCl (fun w hw => ?_) (by
      rw [closure_ball _ (by norm_num)]; simpa using hz)
  rw [frontier_ball _ (by norm_num), mem_sphere_zero_iff_norm] at hw
  refine le_of_eq_of_le ?_ (hM w hw.le)
  rw [hg, norm_mul, norm_mul, norm_prod, norm_prod]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : (16 : ℂ) = conj w * w := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw]; norm_num
  rw [h1, ← sub_mul, ← map_sub, norm_div, norm_mul, RCLike.norm_conj, hw]
  norm_num

lemma splits_le {g : ℂ → ℂ} {n : ℕ} (hs : Splits g n) (hg0 : ‖g 0‖ = 1) {M₀ : ℝ}
    (hM : ∀ z, ‖z‖ ≤ 4 → ‖g z‖ ≤ M₀) : (2 : ℝ) ^ n ≤ M₀ := by
  obtain ⟨a, h, hh, ha, hg⟩ := hs
  have h1 := norm_blaschke_le hh hg hM (z := 0) (by simp)
  simp only [mul_zero, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_mul,
    norm_pow] at h1
  have h2 := hg0
  rw [hg, norm_mul, norm_prod] at h2
  have h3 : ∏ i, ‖0 - a i‖ ≤ 2 ^ n := by
    calc ∏ i, ‖0 - a i‖ ≤ ∏ _i : Fin n, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by simpa using ha i
      _ = _ := by simp
  have h4 : ‖(16 / 4 : ℂ)‖ = 4 := by norm_num
  rw [h4] at h1
  have h5 : 1 ≤ ‖h 0‖ * 2 ^ n := by rw [← h2]; gcongr
  have h6 : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [h6] at h1
  have h7 : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

lemma splits_succ {g h : ℂ → ℂ} {n : ℕ} {a : Fin n → ℂ} (hh : Differentiable ℂ h)
    (ha : ∀ i, ‖a i‖ ≤ 2) (hg : ∀ z, g z = h z * ∏ i, (z - a i)) {b : ℂ} (hb : ‖b‖ ≤ 2)
    (h0 : h b = 0) : Splits g (n + 1) := by
  refine ⟨Fin.cons b a, dslope h b, ?_, ?_, fun z => ?_⟩
  · rw [← differentiableOn_univ] at hh ⊢
    exact (Complex.differentiableOn_dslope Filter.univ_mem).2 hh
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using hb
    · simpa using ha i
  · rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    have h1 := sub_smul_dslope h b z
    rw [h0, sub_zero, smul_eq_mul] at h1
    rw [hg, ← h1]; ring

/-- Lower bound of an entire function by the distances to its zeros. -/
lemma exists_zeros {g : ℂ → ℂ} (hg : Differentiable ℂ g) (hg0 : ‖g 0‖ = 1) {M₀ : ℝ} (hM2 : 2 ≤ M₀)
    (hM : ∀ z, ‖z‖ ≤ 4 → ‖g z‖ ≤ M₀) :
    ∃ (n : ℕ) (a : Fin n → ℂ), (2 : ℝ) ^ n ≤ M₀ ∧
      ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 → (M₀ ^ 2)⁻¹ * ∏ i, (‖(x : ℂ) - a i‖ / 5) ≤ ‖g x‖ := by
  have hS0 : Splits g 0 := ⟨Fin.elim0, g, hg, fun i => i.elim0, by simp⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt M₀ (one_lt_two (α := ℝ))
  have hbd : ∀ n, Splits g n → n ≤ N := fun n hn => by
    by_contra h
    push Not at h
    have h1 := splits_le hn hg0 hM
    have h2 : (2 : ℝ) ^ N ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) h.le
    linarith
  set n := Nat.findGreatest (Splits g) N with hn
  have hSn : Splits g n := Nat.findGreatest_spec (Nat.zero_le N) hS0
  have hmax : ¬ Splits g (n + 1) := fun h => by
    have := Nat.le_findGreatest (hbd _ h) h
    omega
  have h2n := splits_le hSn hg0 hM
  obtain ⟨a, h, hh, ha, hgh⟩ := hSn
  refine ⟨n, a, h2n, fun x hx => ?_⟩
  have hnz : ∀ z : ℂ, ‖z‖ ≤ 2 → h z ≠ 0 := fun z hz h0 => hmax (splits_succ hh ha hgh hz h0)
  set H : ℂ → ℂ := fun z => h z * ∏ i, ((16 - conj (a i) * z) / 4) with hH
  have hHd : Differentiable ℂ H := by simp only [hH]; fun_prop
  have hden : ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ i, (16 - conj (a i) * z) / 4 ≠ 0 := fun z hz i h0 => by
    have h1 : (16 : ℂ) = conj (a i) * z := by
      have : 16 - conj (a i) * z = 0 := by simpa using h0
      exact sub_eq_zero.1 this
    have h2 : ‖(16 : ℂ)‖ ≤ 2 * 2 := by
      rw [h1, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (ha i) hz (norm_nonneg _) (by norm_num)
    norm_num at h2
  have hHnz : ∀ z ∈ ball (0 : ℂ) 2, H z ≠ 0 := fun z hz => by
    have hz2 : ‖z‖ ≤ 2 := (mem_ball_zero_iff.1 hz).le
    exact mul_ne_zero (hnz z hz2) (Finset.prod_ne_zero_iff.2 fun i _ => hden z hz2 i)
  have hHle : ∀ z : ℂ, ‖z‖ ≤ 4 → ‖H z‖ ≤ M₀ := fun z hz => norm_blaschke_le hh hgh hM hz
  have hH0 : 1 ≤ ‖H 0‖ := by
    have h2 := hg0
    rw [hgh, norm_mul, norm_prod] at h2
    have h3 : ‖H 0‖ = ‖h 0‖ * 4 ^ n := by
      simp only [hH, mul_zero, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        norm_mul, norm_pow]
      norm_num
    rw [h3, ← h2]
    gcongr
    calc ∏ i, ‖0 - a i‖ ≤ ∏ _i : Fin n, (4 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => by
            simpa using (ha i).trans (by norm_num)
      _ = _ := by simp
  obtain ⟨L, hLd, hL0, hL⟩ := exists_log hHd hHnz
  have hM0 : 0 < M₀ := by linarith
  have hlogM : 0 < Real.log M₀ := Real.log_pos (by linarith)
  have hre : MapsTo L (ball 0 2) {z | z.re ≤ Real.log M₀} := fun z hz => by
    have h1 := hHle z ((mem_ball_zero_iff.1 hz).le.trans (by norm_num))
    rw [hL z hz, norm_mul, Complex.norm_exp] at h1
    have h2 : Real.exp (L z).re ≤ M₀ :=
      (le_mul_of_one_le_left (Real.exp_pos _).le hH0).trans h1
    exact (Real.le_log_iff_exp_le hM0).2 h2
  have hx1 : ‖(x : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2
  have hxb : (x : ℂ) ∈ ball (0 : ℂ) 2 := mem_ball_zero_iff.2 (by linarith)
  have hbc := Complex.borelCaratheodory_zero hlogM hLd hre (by norm_num) hxb hL0
  have hbc2 : ‖L x‖ ≤ 2 * Real.log M₀ := by
    refine hbc.trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hHx : (M₀ ^ 2)⁻¹ ≤ ‖H x‖ := by
    rw [hL x hxb, norm_mul, Complex.norm_exp]
    have h1 : -(2 * Real.log M₀) ≤ (L x).re :=
      (abs_le.1 ((Complex.abs_re_le_norm _).trans hbc2)).1
    have h2 : (M₀ ^ 2)⁻¹ = Real.exp (-(2 * Real.log M₀)) := by
      rw [Real.exp_neg, show 2 * Real.log M₀ = Real.log (M₀ ^ 2) by rw [Real.log_pow]; norm_num,
        Real.exp_log (by positivity)]
    rw [h2]
    exact (Real.exp_le_exp.2 h1).trans (le_mul_of_one_le_left (Real.exp_pos _).le hH0)
  have hprod : ‖∏ i, ((16 - conj (a i) * (x : ℂ)) / 4)‖ * ∏ i, (‖(x : ℂ) - a i‖ / 5) ≤
      ‖∏ i, ((x : ℂ) - a i)‖ := by
    rw [norm_prod, norm_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
    have h1 : ‖(16 - conj (a i) * (x : ℂ)) / 4‖ ≤ 5 := by
      rw [norm_div]
      have h2 : ‖16 - conj (a i) * (x : ℂ)‖ ≤ 16 + 2 * 1 := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, RCLike.norm_conj]
        gcongr
        · norm_num
        · exact ha i
      norm_num
      linarith
    calc _ ≤ 5 * (‖(x : ℂ) - a i‖ / 5) := by gcongr
      _ = _ := by ring
  calc (M₀ ^ 2)⁻¹ * ∏ i, (‖(x : ℂ) - a i‖ / 5) ≤ ‖H x‖ * ∏ i, (‖(x : ℂ) - a i‖ / 5) := by gcongr
    _ = ‖h x‖ * (‖∏ i, ((16 - conj (a i) * (x : ℂ)) / 4)‖ * ∏ i, (‖(x : ℂ) - a i‖ / 5)) := by
        simp only [hH, norm_mul]; ring
    _ ≤ ‖h x‖ * ‖∏ i, ((x : ℂ) - a i)‖ := by gcongr
    _ = ‖g x‖ := by rw [hgh, norm_mul]

/-- **Lemma 4** on the unit segment, with an unspecified numerical constant `A`. -/
theorem holomorphic_sublevel : ∃ A : ℝ, 1 ≤ A ∧ ∀ (g : ℂ → ℂ) (M₀ lam : ℝ), Differentiable ℂ g →
    ‖g 0‖ = 1 → 2 ≤ M₀ → (∀ z, ‖z‖ ≤ 4 → ‖g z‖ ≤ M₀) → 0 < lam →
    volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ‖g x‖ < lam * (M₀ ^ 2)⁻¹} ≤
      ENNReal.ofReal (A * lam ^ (Real.log 2 / (2 * Real.log M₀))) := by
  obtain ⟨A, hA, hprod⟩ := exists_prod_sublevel
  refine ⟨A, hA, fun g M₀ lam hg hg0 hM2 hM hlam => ?_⟩
  obtain ⟨n, a, hn, hlow⟩ := exists_zeros hg hg0 hM2 hM
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK1 : 1 ≤ Real.log M₀ / Real.log 2 :=
    (one_le_div hl2).2 (Real.log_le_log (by norm_num) hM2)
  have hnK : (n : ℝ) ≤ Real.log M₀ / Real.log 2 := by
    rw [le_div_iff₀ hl2, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hn
  have h := hprod n a _ lam hnK hK1 hlam
  have hexp : 1 / (2 * (Real.log M₀ / Real.log 2)) = Real.log 2 / (2 * Real.log M₀) := by
    field_simp
  rw [hexp] at h
  refine le_trans (measure_mono ?_) h
  intro x hx
  refine ⟨hx.1, ?_⟩
  have h1 := (hlow x hx.1).trans_lt hx.2
  have h2 : 0 < (M₀ ^ 2)⁻¹ := by positivity
  rw [mul_comm] at h1
  exact lt_of_mul_lt_mul_right h1 h2.le

end Sublevel

end

end RandomNodeTrigonometricInterpolationHasSecond
