/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Strip
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Topology.Sion

/-!
# Preparations for the duality lemma (Section 16.5)

The smoothed kernel `lr (1 - δ)` replaces the written proof's `k_δ`; both measures of the game live
on the grid of the multiples of `1 / (2k)`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Dual

open MeasureTheory Filter Topology Set Dim1Strip
open scoped Classical Real ENNReal ComplexConjugate

noncomputable section

/-- `log |1 - r exp(2πi x)|`. -/
def lr (r : ℝ) (x : UnitAddCircle) : ℝ := Real.log ‖1 - (r : ℂ) * ce x‖

lemma norm_lr_arg_ge {r : ℝ} (hr0 : 0 ≤ r) (x : UnitAddCircle) :
    1 - r ≤ ‖1 - (r : ℂ) * ce x‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (r * ce x)
  rwa [norm_mul, norm_ce, mul_one, Complex.norm_real, Real.norm_of_nonneg hr0, norm_one] at h

lemma lr_neg (r : ℝ) (x : UnitAddCircle) : lr r (-x) = lr r x := by
  rw [lr, lr, ce_neg, ← Complex.norm_conj]
  simp

lemma lr_sub_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x y : UnitAddCircle) :
    lr (1 - δ) x ≤ lr (1 - δ) y + ‖ce x - ce y‖ / δ := by
  have hx := norm_lr_arg_ge (sub_nonneg.2 hδ1) x
  have hy := norm_lr_arg_ge (sub_nonneg.2 hδ1) y
  rw [sub_sub_cancel] at hx hy
  set a := ‖1 - ((1 - δ : ℝ) : ℂ) * ce x‖ with ha
  set b := ‖1 - ((1 - δ : ℝ) : ℂ) * ce y‖ with hb
  have hb0 : 0 < b := hδ.trans_le hy
  have hab : a ≤ b + ‖ce x - ce y‖ := by
    have h1 : a - b ≤ ‖(1 - ((1 - δ : ℝ) : ℂ) * ce x) - (1 - ((1 - δ : ℝ) : ℂ) * ce y)‖ :=
      norm_sub_norm_le _ _
    have h2 : (1 - ((1 - δ : ℝ) : ℂ) * ce x) - (1 - ((1 - δ : ℝ) : ℂ) * ce y) =
        ((-(1 - δ) : ℝ) : ℂ) * (ce x - ce y) := by push_cast; ring
    rw [h2, norm_mul, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by linarith)] at h1
    nlinarith [norm_nonneg (ce x - ce y)]
  have h3 : Real.log a - Real.log b ≤ a / b - 1 := by
    rw [← Real.log_div (hδ.trans_le hx).ne' hb0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hδ.trans_le hx) hb0)
  have h4 : a / b - 1 ≤ ‖ce x - ce y‖ / δ := by
    calc a / b - 1 ≤ (b + ‖ce x - ce y‖) / b - 1 := by gcongr
      _ = ‖ce x - ce y‖ / b := by field_simp; ring
      _ ≤ _ := by gcongr
  change Real.log a ≤ Real.log b + _
  linarith

/-- (16.4): `k ≤ k_δ`. -/
lemma norm_one_sub_ce_le {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (x : UnitAddCircle) :
    ‖1 - ce x‖ ≤ Real.exp (δ + lr (1 - δ) x) := by
  have hx := norm_lr_arg_ge (r := 1 - δ) (by linarith) x
  rw [sub_sub_cancel] at hx
  rw [Real.exp_add, lr, Real.exp_log (hδ.trans_le hx)]
  have hn : (ce x).re ^ 2 + (ce x).im ^ 2 = 1 := by
    have := Complex.sq_norm (ce x)
    rw [norm_ce, Complex.normSq_apply] at this
    linarith
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
    ← Real.exp_nat_mul]
  have he : 1 + 2 * δ ≤ Real.exp ((2 : ℕ) * δ) := by
    have := Real.add_one_le_exp ((2 : ℕ) * δ); push_cast at this ⊢; linarith
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub,
    Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  set c := (ce x).re
  set s := (ce x).im
  have hc : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hP : 0 ≤ (1 - (1 - δ) * c) * (1 - (1 - δ) * c) + -((1 - δ) * s) * -((1 - δ) * s) := by
    nlinarith [mul_self_nonneg (1 - (1 - δ) * c), mul_self_nonneg ((1 - δ) * s)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he hP)
  have e : (1 - (1 - δ) * c) * (1 - (1 - δ) * c) + -((1 - δ) * s) * -((1 - δ) * s) =
      δ ^ 2 + 2 * (1 - δ) * (1 - c) := by linear_combination (1 - δ) ^ 2 * hn
  rw [e]
  have e2 : (1 - c) * (1 - c) + -s * -s = 2 * (1 - c) := by linear_combination hn
  rw [e2]
  have h5 : 0 ≤ (1 - c) * (δ * (1 - 2 * δ)) :=
    mul_nonneg (by linarith) (mul_nonneg hδ.le (by linarith))
  nlinarith [sq_nonneg δ, mul_pos hδ (sq_pos_of_pos hδ)]

lemma norm_ce_coe_sub_le (a b : ℝ) :
    ‖ce (a : UnitAddCircle) - ce (b : UnitAddCircle)‖ ≤ 2 * π * |a - b| := by
  have h : ce (a : UnitAddCircle) - ce (b : UnitAddCircle) =
      ce (b : UnitAddCircle) * (Complex.exp (((2 * π * (a - b) : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [ce_coe, ce_coe, mul_sub, ← Complex.exp_add, mul_one]
    congr 2; push_cast; ring
  rw [h, norm_mul, norm_ce, one_mul]
  refine (norm_exp_ofReal_mul_I_sub_one_le _).trans_eq ?_
  rw [abs_mul, abs_of_pos Real.two_pi_pos]

lemma norm_one_sub_ce_coe {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ‖1 - ce (a : UnitAddCircle)‖ = 2 * Real.sin (π * a) := by
  have h := Complex.norm_exp_I_mul_ofReal_sub_one (2 * π * a)
  rw [norm_sub_rev, ce_coe]
  rw [show 2 * (π : ℂ) * a * Complex.I = Complex.I * ((2 * π * a : ℝ) : ℂ) by push_cast; ring, h,
    show 2 * π * a / 2 = π * a by ring, Real.norm_of_nonneg]
  have : 0 ≤ Real.sin (π * a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  positivity

lemma exists_coe_mem_Ico (x : UnitAddCircle) : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ (a : UnitAddCircle) = x := by
  obtain ⟨a, ha⟩ := (AddCircle.equivIco (1 : ℝ) 0).symm.surjective x
  refine ⟨a.1, a.2.1, by simpa using a.2.2, ?_⟩
  rw [← ha]; rfl

/-- The points `j / (2k)` with `0 ≤ j < 2k`. -/
def gv (k : ℕ) (j : Fin (2 * k)) : UnitAddCircle := (((j : ℕ) / (2 * k) : ℝ) : UnitAddCircle)

/-- The points `j / (2k)` with `1 ≤ j < 2k`. -/
def gx (k : ℕ) (j : Fin (2 * k - 1)) : UnitAddCircle :=
  ((((j : ℕ) + 1) / (2 * k) : ℝ) : UnitAddCircle)

lemma coe_ne_zero {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : (a : UnitAddCircle) ≠ 0 := by
  intro h
  have := norm_one_sub_ce_coe h0.le h1.le
  rw [h, ce_zero, sub_self, norm_zero] at this
  have : 0 < Real.sin (π * a) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  linarith

lemma gx_ne_zero {k : ℕ} (hk : 1 ≤ k) (j : Fin (2 * k - 1)) : gx k j ≠ 0 := by
  have hk' : (0 : ℝ) < 2 * k := by positivity
  refine coe_ne_zero (by positivity) ((div_lt_one hk').2 ?_)
  have := j.2
  have : (j : ℕ) + 1 < 2 * k := by omega
  exact_mod_cast this

lemma exists_gv_near {k : ℕ} (hk : 1 ≤ k) (u : UnitAddCircle) :
    ∃ j, ‖ce u - ce (gv k j)‖ ≤ 2 * π / (2 * k) := by
  obtain ⟨a, h0, h1, rfl⟩ := exists_coe_mem_Ico u
  have hk' : (0 : ℝ) < 2 * k := by positivity
  have hfl := Nat.floor_le (a := a * (2 * k)) (by positivity)
  have hfl2 := Nat.lt_floor_add_one (a * (2 * k))
  have hlt : ⌊a * (2 * k)⌋₊ < 2 * k := by
    rw [Nat.floor_lt (by positivity)]; push_cast; nlinarith
  refine ⟨⟨_, hlt⟩, (norm_ce_coe_sub_le _ _).trans ?_⟩
  rw [← mul_one_div (2 * π)]
  refine mul_le_mul_of_nonneg_left ?_ Real.two_pi_pos.le
  have e : a - (⌊a * (2 * k)⌋₊ : ℝ) / (2 * k) = (a * (2 * k) - ⌊a * (2 * k)⌋₊) / (2 * k) := by
    field_simp
  rw [e, abs_of_nonneg (div_nonneg (by linarith) hk'.le)]
  gcongr; linarith

/-- From a point move away from `0` to the next point of the grid. -/
lemma exists_gx_near {k : ℕ} (hk : 1 ≤ k) {x : UnitAddCircle} (hx : x ≠ 0) :
    ∃ j, ‖ce x - ce (gx k j)‖ ≤ 2 * π / (2 * k) ∧ ‖1 - ce x‖ ≤ ‖1 - ce (gx k j)‖ := by
  obtain ⟨a, h0, h1, rfl⟩ := exists_coe_mem_Ico x
  have ha : 0 < a := h0.lt_of_ne fun h => hx (by rw [← h]; rfl)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk' : (0 : ℝ) < 2 * k := by positivity
  have hπ := Real.pi_pos
  -- it is enough to find an index
  suffices h : ∃ i : ℕ, 1 ≤ i ∧ i < 2 * k ∧ |a - (i : ℝ) / (2 * k)| ≤ 1 / (2 * k) ∧
      Real.sin (π * a) ≤ Real.sin (π * ((i : ℝ) / (2 * k))) by
    obtain ⟨i, hi1, hi2, hi3, hi4⟩ := h
    have e : gx k ⟨i - 1, by omega⟩ = (((i : ℝ) / (2 * k) : ℝ) : UnitAddCircle) := by
      simp only [gx]
      rw [Nat.cast_sub hi1]; simp
    refine ⟨⟨i - 1, by omega⟩, ?_, ?_⟩
    · rw [e]
      refine (norm_ce_coe_sub_le _ _).trans ?_
      rw [← mul_one_div (2 * π)]
      exact mul_le_mul_of_nonneg_left hi3 Real.two_pi_pos.le
    · have hle : (i : ℝ) / (2 * k) ≤ 1 := (div_le_one hk').2 (by exact_mod_cast hi2.le)
      rw [e, norm_one_sub_ce_coe h0 h1.le, norm_one_sub_ce_coe (by positivity) hle]
      linarith
  rcases le_or_gt a (1 / 2) with h | h
  · have hc1 := Nat.le_ceil (a * (2 * k))
    have hc2 := Nat.ceil_lt_add_one (a := a * (2 * k)) (by positivity)
    have hck : ⌈a * (2 * k)⌉₊ ≤ k := Nat.ceil_le.2 (by nlinarith)
    have hck' : (⌈a * (2 * k)⌉₊ : ℝ) ≤ k := by exact_mod_cast hck
    refine ⟨⌈a * (2 * k)⌉₊, Nat.ceil_pos.2 (by positivity), by omega, ?_, ?_⟩
    · have e : a - (⌈a * (2 * k)⌉₊ : ℝ) / (2 * k) = -((⌈a * (2 * k)⌉₊ - a * (2 * k)) / (2 * k)) := by
        field_simp; ring
      rw [e, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hk'.le)]
      gcongr; linarith
    · have h2 : a ≤ (⌈a * (2 * k)⌉₊ : ℝ) / (2 * k) := (le_div_iff₀ hk').2 hc1
      have h3 : (⌈a * (2 * k)⌉₊ : ℝ) / (2 * k) ≤ 1 / 2 := by rw [div_le_iff₀ hk']; linarith
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)
  · have hfl := Nat.floor_le (a := a * (2 * k)) (by positivity)
    have hfl2 := Nat.lt_floor_add_one (a * (2 * k))
    have hlt : ⌊a * (2 * k)⌋₊ < 2 * k := by
      rw [Nat.floor_lt (by positivity)]; push_cast; nlinarith
    have hge : k ≤ ⌊a * (2 * k)⌋₊ := Nat.le_floor (by nlinarith)
    have hge' : (k : ℝ) ≤ ⌊a * (2 * k)⌋₊ := by exact_mod_cast hge
    refine ⟨⌊a * (2 * k)⌋₊, hk.trans hge, hlt, ?_, ?_⟩
    · have e : a - (⌊a * (2 * k)⌋₊ : ℝ) / (2 * k) = (a * (2 * k) - ⌊a * (2 * k)⌋₊) / (2 * k) := by
        field_simp
      rw [e, abs_of_nonneg (div_nonneg (by linarith) hk'.le)]
      gcongr; linarith
    · have h2 : (⌊a * (2 * k)⌋₊ : ℝ) / (2 * k) ≤ a := (div_le_iff₀ hk').2 hfl
      have h3 : 1 / 2 ≤ (⌊a * (2 * k)⌋₊ : ℝ) / (2 * k) := by rw [le_div_iff₀ hk']; linarith
      rw [← Real.sin_pi_sub (π * a), ← Real.sin_pi_sub (π * ((⌊a * (2 * k)⌋₊ : ℝ) / (2 * k)))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by nlinarith) (by nlinarith) (by nlinarith)

/-- The minimax theorem for a finite matrix. -/
lemma exists_mixed {V X : Type} [Fintype V] [Fintype X] [Nonempty V] (B : V → X → ℝ) (c : ℝ)
    (h : ∀ σ ∈ stdSimplex ℝ V, ∃ x, ∑ v, σ v * B v x ≤ c) :
    ∃ μ ∈ stdSimplex ℝ X, ∀ v, ∑ x, μ x * B v x ≤ c := by
  have hV : (stdSimplex ℝ V).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary V)⟩
  haveI : Nonempty X := ⟨(h _ hV.some_mem).choose⟩
  have hX : (stdSimplex ℝ X).Nonempty := ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary X)⟩
  let f : (X → ℝ) → (V → ℝ) → ℝ := fun μ σ => ∑ v, σ v * ∑ x, μ x * B v x
  let l1 : (V → ℝ) → (X → ℝ) →ₗ[ℝ] ℝ := fun σ =>
    { toFun := fun μ => f μ σ
      map_add' := fun μ μ' => by
        simp only [f, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
      map_smul' := fun r μ => by
        simp only [f, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by ring }
  let l2 : (X → ℝ) → (V → ℝ) →ₗ[ℝ] ℝ := fun μ =>
    { toFun := fun σ => f μ σ
      map_add' := fun σ σ' => by
        simp only [f, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r σ => by
        simp only [f, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun x _ => by ring }
  obtain ⟨μ, hμ, σ, hσ, hs⟩ := Sion.exists_isSaddlePointOn (f := f) hX (convex_stdSimplex ℝ X)
    (isCompact_stdSimplex ℝ X)
    (fun σ _ => (Continuous.lowerSemicontinuous (by simp only [f]; fun_prop)).lowerSemicontinuousOn _)
    (fun σ _ => ((l1 σ).convexOn (convex_stdSimplex ℝ X)).quasiconvexOn)
    (convex_stdSimplex ℝ V) hV (isCompact_stdSimplex ℝ V)
    (fun μ _ => (Continuous.upperSemicontinuous (by simp only [f]; fun_prop)).upperSemicontinuousOn _)
    (fun μ _ => ((l2 μ).concaveOn (convex_stdSimplex ℝ V)).quasiconcaveOn)
  refine ⟨μ, hμ, fun v => ?_⟩
  obtain ⟨x, hx⟩ := h σ hσ
  have h1 := hs _ (single_mem_stdSimplex ℝ x) _ (single_mem_stdSimplex ℝ v)
  simp only [f, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h1
  exact h1.trans hx

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Dual
