/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Potential
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Duality (Lemma 26)

For `0 < δ ≤ 1 / 2`, there exist finitely many measurable functions `G_i` on the circle, constants
`m_i ≥ 0`, and `C ≥ 0` (with the exponential moment bounds of Lemma 25) such that for every `M` and
every finite family `t` of at most `M` nonzero points on the circle (`∀ a ∈ I, t a ≠ 0`), there
exist `i` and a polynomial `P : ℂ[X]` of degree at most `M` with `P(1) = 1` vanishing at
`exp(2πi t_a)` for all `a ∈ I`, satisfying
`‖P(exp(2πi u))‖ ≤ exp(∑_{a ∈ I} G_i(t_a) - M m_i + 17 δ M + C)` for all `u`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Dual

open MeasureTheory Filter Topology Set Dim1Strip
open scoped Classical Real ENNReal ComplexConjugate Polynomial

noncomputable section

/-- The potential `J_σ` of a probability vector `σ` on the grid. -/
def Jp (δ : ℝ) (k : ℕ) (σ : Fin (2 * k) → ℝ) (x : UnitAddCircle) : ℝ :=
  ∑ v, σ v * lr (1 - δ) (x - gv k v) - Real.log ‖1 - ce x‖

lemma abs_lr_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (x : UnitAddCircle) :
    |lr (1 - δ) x| ≤ Real.log 2 - Real.log δ := by
  have h1 := norm_lr_arg_ge (r := 1 - δ) (by linarith) x
  rw [sub_sub_cancel] at h1
  have h2 : ‖1 - ((1 - δ : ℝ) : ℂ) * ce x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_ce, Complex.norm_real, Real.norm_of_nonneg (by linarith), norm_one]
    linarith
  have h3 := Real.log_le_log hδ h1
  have h4 := Real.log_le_log (hδ.trans_le h1) h2
  have h5 : Real.log δ ≤ 0 := Real.log_nonpos hδ.le (by linarith)
  have h6 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [lr]
  exact abs_le.2 ⟨by linarith, by linarith⟩

lemma log_norm_le (x : UnitAddCircle) : Real.log ‖1 - ce x‖ ≤ Real.log 2 := by
  have h2 : ‖1 - ce x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_ce, norm_one]; norm_num
  rcases (norm_nonneg (1 - ce x)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]; exact Real.log_nonneg (by norm_num)
  · exact Real.log_le_log h h2

lemma Jp_sub_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {k : ℕ} (σ τ : Fin (2 * k) → ℝ)
    (x : UnitAddCircle) :
    Jp δ k σ x ≤ Jp δ k τ x + (∑ v, |σ v - τ v|) * (Real.log 2 - Real.log δ) := by
  have h : ∑ v, σ v * lr (1 - δ) (x - gv k v) - ∑ v, τ v * lr (1 - δ) (x - gv k v) ≤
      (∑ v, |σ v - τ v|) * (Real.log 2 - Real.log δ) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_lr_le hδ hδ1 _) (abs_nonneg _)
  rw [Jp, Jp]; linarith

/-- The minimum over the grid is close to the minimum over the circle. -/
lemma exists_level {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k)
    (hkδ : 1 / (2 * (k : ℝ)) ≤ δ ^ 2) {σ : Fin (2 * k) → ℝ} (hσ : σ ∈ stdSimplex ℝ (Fin (2 * k))) :
    ∃ m : ℝ, (∀ x : UnitAddCircle, x ≠ 0 → 0 ≤ m + Jp δ k σ x) ∧
      ∃ j, Jp δ k σ (gx k j) ≤ -m + 8 * δ := by
  let s : Set ℝ := {y | ∃ x : UnitAddCircle, x ≠ 0 ∧ y = -Jp δ k σ x}
  have hb : BddAbove s := by
    refine ⟨Real.log 2 - (∑ v, σ v * -(Real.log 2 - Real.log δ)), ?_⟩
    rintro _ ⟨x, -, rfl⟩
    have h1 : ∑ v, σ v * -(Real.log 2 - Real.log δ) ≤ ∑ v, σ v * lr (1 - δ) (x - gv k v) :=
      Finset.sum_le_sum fun v _ =>
        mul_le_mul_of_nonneg_left (abs_le.1 (abs_lr_le hδ hδ1 _)).1 (hσ.1 v)
    have h2 := log_norm_le x
    rw [Jp]; linarith
  have hj0 : 0 < 2 * k - 1 := by omega
  have hne : s.Nonempty := ⟨_, gx k ⟨0, hj0⟩, gx_ne_zero hk _, rfl⟩
  refine ⟨sSup s, fun x hx => ?_, ?_⟩
  · have := le_csSup hb ⟨x, hx, rfl⟩; linarith
  · obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self (sSup s) hδ)
    obtain ⟨j, hj1, hj2⟩ := exists_gx_near hk hx
    refine ⟨j, ?_⟩
    have hx0 : 0 < ‖1 - ce x‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h =>
      hx (ce_eq_one_iff.1 h.symm))
    have h1 := Real.log_le_log hx0 hj2
    have h2 : ∑ v, σ v * lr (1 - δ) (gx k j - gv k v) ≤
        ∑ v, σ v * (lr (1 - δ) (x - gv k v) + 2 * π * δ) := by
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (hσ.1 v)
      refine (lr_sub_le hδ (by linarith) _ (x - gv k v)).trans (add_le_add_right ?_ _)
      rw [div_le_iff₀ hδ, ce_sub, ce_sub, ← sub_mul, norm_mul, RCLike.norm_conj, norm_ce, mul_one,
        norm_sub_rev]
      refine hj1.trans ?_
      rw [← mul_one_div (2 * π)]
      have := mul_le_mul_of_nonneg_left hkδ Real.two_pi_pos.le
      nlinarith
    simp_rw [mul_add] at h2
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hσ.2, one_mul] at h2
    have h3 : 2 * π * δ ≤ 7 * δ := by have := Real.pi_lt_d2; nlinarith
    rw [Jp] at hlt ⊢
    linarith

/-- For `x ≠ 0`, the linear polynomial that is `1` at `1` and vanishes at `exp(2πi x)`. -/
def fac (x : UnitAddCircle) : ℂ[X] :=
  Polynomial.C (1 - conj (ce x))⁻¹ * (1 - Polynomial.C (conj (ce x)) * Polynomial.X)

lemma one_sub_conj_ne {x : UnitAddCircle} (hx : x ≠ 0) : 1 - conj (ce x) ≠ 0 := by
  rw [← ce_neg]
  exact sub_ne_zero.2 fun h => hx (neg_eq_zero.1 (ce_eq_one_iff.1 h.symm))

lemma fac_natDegree (x : UnitAddCircle) : (fac x).natDegree ≤ 1 := by
  unfold fac
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  simp only [Polynomial.natDegree_one, zero_le, sup_of_le_right]
  exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le

lemma fac_eval (x : UnitAddCircle) (z : ℂ) :
    (fac x).eval z = (1 - conj (ce x))⁻¹ * (1 - conj (ce x) * z) := by simp [fac]

lemma fac_eval_one {x : UnitAddCircle} (hx : x ≠ 0) : (fac x).eval 1 = 1 := by
  rw [fac_eval, mul_one, inv_mul_cancel₀ (one_sub_conj_ne hx)]

lemma fac_eval_self (x : UnitAddCircle) : (fac x).eval (ce x) = 0 := by
  rw [fac_eval, Complex.conj_mul', norm_ce]; simp

/-- The matrix of the game. -/
def ga (δ : ℝ) (v x : UnitAddCircle) : ℝ := lr (1 - δ) (v - x) - Real.log ‖1 - ce x‖

lemma norm_fac_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) {k : ℕ}
    (hkδ : 1 / (2 * (k : ℝ)) ≤ δ ^ 2) {x u v : UnitAddCircle} (hx : x ≠ 0)
    (huv : ‖ce u - ce v‖ ≤ 2 * π / (2 * k)) :
    ‖(fac x).eval (ce u)‖ ≤ Real.exp (8 * δ + ga δ v x) := by
  have h1 : ‖1 - conj (ce x)‖ = ‖1 - ce x‖ := by
    rw [← Complex.norm_conj]; simp
  have hx0 : 0 < ‖1 - ce x‖ := h1 ▸ norm_pos_iff.2 (one_sub_conj_ne hx)
  rw [fac_eval, norm_mul, norm_inv, h1, mul_comm (conj _), ← ce_sub]
  have h2 : lr (1 - δ) (u - x) ≤ lr (1 - δ) (v - x) + 7 * δ := by
    refine (lr_sub_le hδ (by linarith) _ (v - x)).trans (add_le_add_right ?_ _)
    rw [div_le_iff₀ hδ, ce_sub, ce_sub, ← sub_mul, norm_mul, RCLike.norm_conj, norm_ce, mul_one]
    refine huv.trans ?_
    rw [← mul_one_div (2 * π)]
    have := mul_le_mul_of_nonneg_left hkδ Real.two_pi_pos.le
    have := Real.pi_lt_d2
    nlinarith [sq_nonneg δ]
  rw [ga, show 8 * δ + (lr (1 - δ) (v - x) - Real.log ‖1 - ce x‖) =
    -Real.log ‖1 - ce x‖ + (δ + (lr (1 - δ) (v - x) + 7 * δ)) by ring, Real.exp_add, Real.exp_neg,
    Real.exp_log hx0]
  refine mul_le_mul_of_nonneg_left ((norm_one_sub_ce_le hδ hδ1 _).trans ?_) (inv_nonneg.2 hx0.le)
  exact Real.exp_le_exp.2 (by linarith)

lemma sum_ga_eq (δ : ℝ) {k : ℕ} {σ : Fin (2 * k) → ℝ} (hσ : ∑ v, σ v = 1) (x : UnitAddCircle) :
    ∑ v, σ v * ga δ (gv k v) x = Jp δ k σ x := by
  simp only [ga, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hσ, one_mul, Jp]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← lr_neg, neg_sub]

/-- **Lemma 26**, polynomial form. The statistics `G_i` have the exponential moments of
Lemma 25. -/
theorem exists_dual {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ (N : ℕ) (G : Fin N → UnitAddCircle → ℝ) (m : Fin N → ℝ) (C : ℝ), 0 ≤ C ∧
      (∀ i, Measurable (G i) ∧ 0 ≤ m i ∧ ∀ θ : ℝ, 0 ≤ θ → θ < 1 →
        ∫⁻ x, ENNReal.ofReal (Real.exp (θ * G i x)) ≤
          ENNReal.ofReal (1 + 2 / π * d1Integral θ * (Real.exp (θ * m i) - 1))) ∧
      ∀ (M : ℕ) {ι : Type} (I : Finset ι) (t : ι → UnitAddCircle), I.card ≤ M →
        (∀ a ∈ I, t a ≠ 0) →
        ∃ i, ∃ P : ℂ[X], P.natDegree ≤ M ∧ P.eval 1 = 1 ∧ (∀ a ∈ I, P.eval (ce (t a)) = 0) ∧
          ∀ u, ‖P.eval (ce u)‖ ≤
            Real.exp (∑ a ∈ I, G i (t a) - M * m i + 17 * δ * M + C) := by
  obtain ⟨k, hk, hkδ⟩ : ∃ k : ℕ, 1 ≤ k ∧ 1 / (2 * (k : ℝ)) ≤ δ ^ 2 := by
    obtain ⟨k, hk⟩ := exists_nat_ge (max 1 (δ ^ 2)⁻¹)
    have h1 : (1 : ℝ) ≤ k := (le_max_left _ _).trans hk
    refine ⟨k, by exact_mod_cast h1, ?_⟩
    rw [one_div]
    exact inv_le_of_inv_le₀ (by positivity) (((le_max_right _ _).trans hk).trans (by linarith))
  haveI : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  set B := Real.log 2 - Real.log δ with hB
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (abs_lr_le hδ hδ1 0)
  obtain ⟨e, he, heB⟩ : ∃ e > 0, (2 * k : ℕ) * e * B ≤ δ := by
    refine ⟨δ / ((2 * k : ℕ) * (B + 1)), by positivity, ?_⟩
    have hk0 : (0 : ℝ) < (2 * k : ℕ) := by positivity
    rw [show ((2 * k : ℕ) : ℝ) * (δ / ((2 * k : ℕ) * (B + 1))) * B = δ * (B / (B + 1)) by
      field_simp]
    refine mul_le_of_le_one_right hδ.le ((div_le_one (by linarith)).2 (by linarith))
  obtain ⟨t, hts, htf, htc⟩ :=
    (isCompact_stdSimplex ℝ (Fin (2 * k))).finite_cover_balls he
  obtain ⟨N, τ, hτ⟩ : ∃ (N : ℕ) (τ : Fin N → Fin (2 * k) → ℝ), range τ = t := by
    haveI := htf.fintype
    exact ⟨Fintype.card t, fun i => ((Fintype.equivFin t).symm i).1, by
      rw [show (fun i => ((Fintype.equivFin t).symm i).1) =
        Subtype.val ∘ (Fintype.equivFin t).symm from rfl, range_comp,
        (Fintype.equivFin t).symm.surjective.range_eq, image_univ, Subtype.range_val]⟩
  have hτs : ∀ i, τ i ∈ stdSimplex ℝ (Fin (2 * k)) := fun i => hts (hτ ▸ mem_range_self i)
  choose m hm0 hm1 using fun i => exists_level hδ hδ1 hk hkδ (hτs i)
  let G : Fin N → UnitAddCircle → ℝ := fun i x => m i + Jp δ k (τ i) x
  let C : ℝ := ∑ v : Fin (2 * k), ∑ j : Fin (2 * k - 1), |ga δ (gv k v) (gx k j)|
  refine ⟨N, G, m, C, by positivity, fun i => ?_, fun M ι I t hIM ht0 => ?_⟩
  · -- the exponential moments
    let w : Fin (2 * k) → ℂ := fun v => ((1 - δ : ℝ) : ℂ) * conj (ce (gv k v))
    have hw : ∀ v, ‖w v‖ < 1 := fun v => by
      simp only [w, norm_mul, Complex.norm_real, RCLike.norm_conj, norm_ce, mul_one]
      rw [Real.norm_of_nonneg (by linarith)]; linarith
    have hGz : ∀ x, Gz (m i) (τ i) w (ce x) = G i x := fun x => by
      simp only [Gz, G, Jp, lr, w, ce_sub]
      rw [add_sub_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [show ce x * (((1 - δ : ℝ) : ℂ) * conj (ce (gv k v))) =
        ((1 - δ : ℝ) : ℂ) * (ce x * conj (ce (gv k v))) by ring]
    have h := lintegral_exp_Gz_le (hτs i).1 (hτs i).2 hw fun x hx => by
      rw [hGz]; exact hm0 i x hx
    simp only [hGz] at h
    refine ⟨?_, h⟩
    have h1 := continuous_ce.measurable
    simp only [G, Jp, lr, ce_sub]
    fun_prop
  · -- the game
    have hNe : (Finset.univ : Finset (Fin N)).Nonempty := by
      obtain ⟨σ, hσ, -⟩ := mem_iUnion₂.1
        (htc (single_mem_stdSimplex ℝ (Classical.arbitrary (Fin (2 * k)))))
      obtain ⟨i, -⟩ := hτ.symm ▸ hσ
      exact ⟨i, Finset.mem_univ i⟩
    let D : Fin N → ℝ := fun i => ∑ a ∈ I, G i (t a) - M * m i
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ D hNe
    have hMI : (0 : ℝ) ≤ M - I.card := sub_nonneg.2 (by exact_mod_cast hIM)
    let Bm : Fin (2 * k) → Fin (2 * k - 1) → ℝ := fun v j =>
      ∑ a ∈ I, ga δ (gv k v) (t a) + (M - I.card) * ga δ (gv k v) (gx k j)
    obtain ⟨μ, hμ, hμle⟩ := exists_mixed Bm (D i + 9 * δ * M) fun σ hσ => by
      obtain ⟨σ', hσ', hσe⟩ := mem_iUnion₂.1 (htc hσ)
      obtain ⟨l, rfl⟩ := hτ.symm ▸ hσ'
      have hJ : ∀ x, Jp δ k σ x ≤ Jp δ k (τ l) x + δ := fun x => by
        refine (Jp_sub_le hδ hδ1 σ (τ l) x).trans (add_le_add_right (le_trans ?_ heB) _)
        refine mul_le_mul_of_nonneg_right ?_ hB0
        have : ∑ v, |σ v - τ l v| ≤ ∑ _v : Fin (2 * k), e := Finset.sum_le_sum fun v _ => by
          have := (dist_pi_lt_iff he).1 (Metric.mem_ball.1 hσe) v
          rw [Real.dist_eq] at this; exact this.le
        simpa using this
      obtain ⟨j, hj⟩ := hm1 l
      refine ⟨j, ?_⟩
      have e1 : ∑ v, σ v * Bm v j =
          ∑ a ∈ I, Jp δ k σ (t a) + (M - I.card) * Jp δ k σ (gx k j) := by
        simp only [Bm, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        rw [Finset.sum_comm]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => sum_ga_eq δ hσ.2 _
        · rw [← sum_ga_eq δ hσ.2, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      have e2 : ∑ a ∈ I, Jp δ k σ (t a) ≤ ∑ a ∈ I, (G l (t a) + (δ - m l)) :=
        Finset.sum_le_sum fun a _ => by simp only [G]; linarith [hJ (t a)]
      have e3 : (M - I.card : ℝ) * Jp δ k σ (gx k j) ≤ (M - I.card) * (-m l + 9 * δ) :=
        mul_le_mul_of_nonneg_left (by linarith [hJ (gx k j)]) hMI
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at e2
      have e4 := hi l (Finset.mem_univ l)
      have e5 : (0 : ℝ) ≤ I.card * δ := by positivity
      simp only [D] at e4 ⊢
      rw [e1]
      linarith
    -- the polynomial
    let n : Fin (2 * k - 1) → ℕ := fun j => ⌊((M : ℝ) - I.card) * μ j⌋₊
    have hn : ∀ j, (n j : ℝ) ≤ ((M : ℝ) - I.card) * μ j := fun j =>
      Nat.floor_le (mul_nonneg hMI (hμ.1 j))
    have hn' : ∀ j, ((M : ℝ) - I.card) * μ j < n j + 1 := fun j => Nat.lt_floor_add_one _
    have hsum : (I.card : ℝ) + ∑ j, (n j : ℝ) ≤ M := by
      have := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hn j
      rw [← Finset.mul_sum, hμ.2, mul_one] at this
      linarith
    refine ⟨i, (∏ a ∈ I, fac (t a)) * ∏ j, fac (gx k j) ^ n j, ?_, ?_, fun a ha => ?_,
      fun u => ?_⟩
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h1 : (∏ a ∈ I, fac (t a)).natDegree ≤ I.card := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        simpa using Finset.sum_le_sum fun a (_ : a ∈ I) => fac_natDegree (t a)
      have h2 : (∏ j, fac (gx k j) ^ n j).natDegree ≤ ∑ j, n j := by
        refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine Polynomial.natDegree_pow_le.trans ?_
        exact (Nat.mul_le_mul_left _ (fac_natDegree _)).trans_eq (mul_one _)
      have h3 : I.card + ∑ j, n j ≤ M := by exact_mod_cast hsum
      omega
    · rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod,
        Finset.prod_eq_one fun a ha => fac_eval_one (ht0 a ha), one_mul]
      exact Finset.prod_eq_one fun j _ => by
        rw [Polynomial.eval_pow, fac_eval_one (gx_ne_zero hk j), one_pow]
    · rw [Polynomial.eval_mul, Polynomial.eval_prod,
        Finset.prod_eq_zero ha (fac_eval_self _), zero_mul]
    · obtain ⟨v, hv⟩ := exists_gv_near hk u
      have h1 : ‖∏ a ∈ I, (fac (t a)).eval (ce u)‖ ≤
          Real.exp (∑ a ∈ I, (8 * δ + ga δ (gv k v) (t a))) := by
        rw [norm_prod, Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun a ha =>
          norm_fac_le hδ hδ1 hkδ (ht0 a ha) hv
      have h2 : ‖∏ j, (fac (gx k j) ^ n j).eval (ce u)‖ ≤
          Real.exp (∑ j, n j * (8 * δ + ga δ (gv k v) (gx k j))) := by
        rw [norm_prod, Real.exp_sum]
        refine Finset.prod_le_prod₀ (fun a _ => norm_nonneg _) fun j _ => ?_
        rw [Polynomial.eval_pow, norm_pow, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (norm_nonneg _)
          (norm_fac_le hδ hδ1 hkδ (gx_ne_zero hk j) hv) _
      rw [Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_prod, norm_mul]
      refine (mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_nonneg _)).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h3 : ∑ j, (n j : ℝ) * ga δ (gv k v) (gx k j) ≤
          ∑ j, ((M : ℝ) - I.card) * μ j * ga δ (gv k v) (gx k j) + C := by
        have h4 : ∑ j, |ga δ (gv k v) (gx k j)| ≤ C :=
          Finset.single_le_sum (f := fun v => ∑ j, |ga δ (gv k v) (gx k j)|)
            (fun v _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ v)
        refine le_trans ?_ (add_le_add_right h4 _)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ => ?_
        have h5 : |((n j : ℝ) - ((M : ℝ) - I.card) * μ j) * ga δ (gv k v) (gx k j)| ≤
            1 * |ga δ (gv k v) (gx k j)| := by
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact abs_le.2 ⟨by linarith [hn' j], by linarith [hn j]⟩
        have := (abs_le.1 h5).2
        linarith
      have h6 := hμle v
      have h7 : ∑ j, μ j * Bm v j = ∑ a ∈ I, ga δ (gv k v) (t a) +
          ∑ j, ((M : ℝ) - I.card) * μ j * ga δ (gv k v) (gx k j) := by
        simp only [Bm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hμ.2, one_mul]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h7] at h6
      have h8 : 8 * δ * (I.card + ∑ j, (n j : ℝ)) ≤ 8 * δ * M :=
        mul_le_mul_of_nonneg_left hsum (by linarith)
      have h9 : ∑ j, (n j : ℝ) * (8 * δ + ga δ (gv k v) (gx k j)) =
          8 * δ * ∑ j, (n j : ℝ) + ∑ j, (n j : ℝ) * ga δ (gv k v) (gx k j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [h9, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      simp only [D] at h6
      linarith

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Dual
