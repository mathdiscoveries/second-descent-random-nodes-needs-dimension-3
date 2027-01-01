/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.LocaliserTrig
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The localiser

A power of the product Dirichlet kernel takes the place of the function `g` of the written proof
(Section 7). It is a trigonometric polynomial on the torus itself, so no periodisation is needed.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Localiser

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- The normalised Dirichlet kernel `(2h+1)⁻¹ ∑_{|j| ≤ h} exp(2πi j t)`. -/
def dir (h : ℕ) (t : UnitAddCircle) : ℂ :=
  ((2 * h + 1 : ℝ) : ℂ)⁻¹ * ∑ j ∈ Finset.range (2 * h + 1), (fourier ((j : ℤ) - h) t : ℂ)

lemma dir_zero (h : ℕ) : dir h 0 = 1 := by
  have h1 : ((2 * h + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * h + 1 : ℝ) ≠ 0)
  simp only [dir, fourier_eval_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast at h1 ⊢
  exact inv_mul_cancel₀ h1

lemma dir_neg (h : ℕ) (t : UnitAddCircle) : dir h (-t) = dir h t := by
  rw [dir, dir, ← Finset.sum_range_reflect]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ 2 * h := by have := Finset.mem_range.1 hj; omega
  have h1 : ((2 * h + 1 - 1 - j : ℕ) : ℤ) - h = -((j : ℤ) - h) := by omega
  rw [h1]
  simp only [fourier_apply, smul_neg, neg_smul, neg_neg]

lemma norm_dir_le_one (h : ℕ) (t : UnitAddCircle) : ‖dir h t‖ ≤ 1 := by
  have hp : (0 : ℝ) < 2 * h + 1 := by positivity
  rw [dir, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le,
    inv_mul_le_iff₀ hp, mul_one]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ j : ℕ, ‖(fourier ((j : ℤ) - h) t : ℂ)‖ = 1 := fun j => Circle.norm_coe _
  simp [this]

/-- `|e(t) - 1| ≥ 4 ‖t‖`. -/
lemma four_mul_norm_le (t : UnitAddCircle) : 4 * ‖t‖ ≤ ‖(fourier 1 t : ℂ) - 1‖ := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    have hr : ((x : ℝ) : UnitAddCircle) = ((x - round x : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff (x := (round x : ℝ)) 1).2 ⟨round x, by simp⟩, sub_zero]
    change 4 * ‖((x : ℝ) : UnitAddCircle)‖ ≤ ‖(fourier 1 ((x : ℝ) : UnitAddCircle) : ℂ) - 1‖
    rw [UnitAddCircle.norm_eq, hr, fourier_coe_apply]
    set y := x - round x with hy
    have hy1 : |y| ≤ 1 / 2 := abs_sub_round x
    have h1 : (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * (y : ℂ) / ((1 : ℝ) : ℂ)) =
        Complex.I * ((2 * Real.pi * y : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, show 2 * Real.pi * y / 2 = Real.pi * y by ring,
      Real.norm_eq_abs, abs_mul, abs_two]
    have h2 : |Real.pi * y| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have h3 := Real.mul_abs_le_abs_sin h2
    rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at h3
    linarith

lemma norm_dir_mul_le (h : ℕ) (t : UnitAddCircle) : ‖dir h t‖ * (2 * (2 * h + 1) * ‖t‖) ≤ 1 := by
  have hp : (0 : ℝ) < 2 * h + 1 := by positivity
  have h1 : ((fourier 1 t : ℂ) - 1) * ∑ j ∈ Finset.range (2 * h + 1), (fourier ((j : ℤ) - h) t : ℂ) =
      fourier (((2 * h + 1 : ℕ) : ℤ) - h) t - fourier (((0 : ℕ) : ℤ) - h) t := by
    rw [← Finset.sum_range_sub fun j : ℕ => (fourier ((j : ℤ) - h) t : ℂ), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show ((j + 1 : ℕ) : ℤ) - h = 1 + ((j : ℤ) - h) by push_cast; ring, fourier_add]
    ring
  have h2 : ‖(fourier 1 t : ℂ) - 1‖ *
      ‖∑ j ∈ Finset.range (2 * h + 1), (fourier ((j : ℤ) - h) t : ℂ)‖ ≤ 2 := by
    rw [← norm_mul, h1]
    refine (norm_sub_le _ _).trans ?_
    have : ∀ n : ℤ, ‖(fourier n t : ℂ)‖ = 1 := fun n => Circle.norm_coe _
    rw [this, this]; norm_num
  have h3 := four_mul_norm_le t
  rw [dir, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hp.le]
  set Z := ‖∑ j ∈ Finset.range (2 * h + 1), (fourier ((j : ℤ) - h) t : ℂ)‖
  have h4 : (2 * (h : ℝ) + 1)⁻¹ * Z * (2 * (2 * h + 1) * ‖t‖) = Z * (2 * ‖t‖) := by field_simp
  rw [h4]
  nlinarith [norm_nonneg (∑ j ∈ Finset.range (2 * h + 1), (fourier ((j : ℤ) - h) t : ℂ))]

/-- The product kernel to the power `N`. -/
def loc (h N : ℕ) (x : Tor d) : ℂ := (∏ a, dir h (x a)) ^ N

/-- The frequency box `|k_a| ≤ m`. -/
def box (d m : ℕ) : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(m : ℤ)) m

lemma mem_box {m : ℕ} {k : Fin d → ℤ} : k ∈ box d m ↔ ∀ a, |k a| ≤ m := by
  simp [box, Fintype.mem_piFinset, abs_le]

lemma prod_dir_mem_TP (h : ℕ) : (fun x : Tor d => ∏ a, dir h (x a)) ∈ TP (box d h) := by
  have h1 : (fun x : Tor d => ∏ a, dir h (x a)) =
      ∑ φ ∈ Fintype.piFinset fun _ : Fin d => Finset.range (2 * h + 1),
        (((2 * h + 1 : ℝ) : ℂ)⁻¹ ^ d) • (chr (fun a => (φ a : ℤ) - h) : Tor d → ℂ) := by
    ext x
    simp only [dir, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_univ_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, chr]
  rw [h1]
  refine Submodule.sum_mem _ fun φ hφ => Submodule.smul_mem _ _ (chr_mem_TP (mem_box.2 fun a => ?_))
  have := Finset.mem_range.1 (Fintype.mem_piFinset.1 hφ a)
  rw [abs_le]; constructor <;> omega

lemma loc_mem_TP (h N : ℕ) : (loc h N : Tor d → ℂ) ∈ TP (box d (N * h)) := by
  induction N with
  | zero =>
    have : (loc h 0 : Tor d → ℂ) = chr 0 := by ext x; simp [loc, chr_zero_freq]
    rw [this]
    exact chr_mem_TP (mem_box.2 fun a => by simp)
  | succ N ih =>
    have : (loc h (N + 1) : Tor d → ℂ) = fun x => loc h N x * ∏ a, dir h (x a) := by
      ext x; simp [loc, pow_succ]
    rw [this]
    refine TP_mul_mem (fun k hk l hl => mem_box.2 fun a => ?_) ih (prod_dir_mem_TP h)
    have h1 := mem_box.1 hk a
    have h2 := mem_box.1 hl a
    calc |(k + l) a| ≤ |k a| + |l a| := abs_add_le _ _
      _ ≤ ((N * h : ℕ) : ℤ) + h := add_le_add h1 h2
      _ = (((N + 1) * h : ℕ) : ℤ) := by push_cast; ring

lemma exists_coord {x : Tor d} (hx : 0 < ‖x‖) : ∃ a, ‖x a‖ = ‖x‖ := by
  by_contra! hne
  have : ‖x‖ < ‖x‖ := (pi_norm_lt_iff hx).2 fun a => (norm_le_pi_norm x a).lt_of_ne (hne a)
  exact this.false

lemma norm_prod_dir_le_one (h : ℕ) (x : Tor d) : ‖∏ a, dir h (x a)‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => norm_dir_le_one h _

lemma norm_prod_dir_mul_le (h : ℕ) (x : Tor d) :
    ‖∏ a, dir h (x a)‖ * (4 * h * ‖x‖) ≤ 1 := by
  rcases (norm_nonneg x).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  · obtain ⟨a, ha⟩ := exists_coord h0
    have h1 : ‖∏ b, dir h (x b)‖ ≤ ‖dir h (x a)‖ := by
      rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b _ => norm_dir_le_one h _)
    have h2 := norm_dir_mul_le h (x a)
    rw [ha] at h2
    refine le_trans (mul_le_mul h1 ?_ (by positivity) (norm_nonneg _)) h2
    nlinarith

/-- The localiser of Section 7 with band `δ ρ` and radius `a`. -/
theorem exists_localiser (hΩ : IsBody Ω) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ δ a ρ : ℝ, 0 < δ → 0 < a → a ≤ 1 / 2 → 0 < ρ →
      ∃ (N : ℕ) (g : Tor d → ℂ), c * δ * a * ρ - 1 ≤ N ∧ g ∈ TP (Qf Ω (δ * ρ)) ∧ g 0 = 1 ∧
        (∀ x, g (-x) = g x) ∧ (∀ x, ‖g x‖ ≤ 1) ∧
        ∀ x, a ≤ ‖x‖ → ‖g x‖ ≤ Real.exp (-N) * (a / ‖x‖) ^ N := by
  obtain ⟨r₀, r₁, hr₀, hr, hsub, -⟩ := exists_balls_of_body hΩ.compact hΩ.convex hΩ.int hΩ.symm
  refine ⟨min (r₀ / 2) 1, by positivity, min_le_right _ _, fun δ a ρ hδ ha ha2 hρ => ?_⟩
  set h : ℕ := ⌈Real.exp 1 / (4 * a)⌉₊ with hh
  have he : 0 < Real.exp 1 / (4 * a) := by positivity
  have hh1 : 1 ≤ h := Nat.ceil_pos.2 he
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh1
  have hh2 : Real.exp 1 ≤ 4 * h * a := by
    have := Nat.le_ceil (Real.exp 1 / (4 * a))
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hh3 : h * a ≤ 2 := by
    have h1 := (Nat.ceil_lt_add_one he.le).le
    have h2 : Real.exp 1 / (4 * a) * a = Real.exp 1 / 4 := by field_simp
    have h3 := Real.exp_one_lt_three
    calc h * a ≤ (Real.exp 1 / (4 * a) + 1) * a := by gcongr
      _ = Real.exp 1 / 4 + a := by rw [add_mul, h2, one_mul]
      _ ≤ 2 := by linarith
  set N : ℕ := ⌊r₀ * (δ * ρ) / h⌋₊ with hN
  have hq : 0 ≤ r₀ * (δ * ρ) / h := by positivity
  have hNh : (N * h : ℕ) ≤ r₀ * (δ * ρ) := by
    have := Nat.floor_le hq
    rw [le_div_iff₀ hh0] at this
    push_cast; exact this
  refine ⟨N, loc h N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 := (Nat.lt_floor_add_one (r₀ * (δ * ρ) / h)).le
    have h2 : min (r₀ / 2) 1 * δ * a * ρ ≤ r₀ * (δ * ρ) / h := by
      rw [le_div_iff₀ hh0]
      calc min (r₀ / 2) 1 * δ * a * ρ * h = min (r₀ / 2) 1 * (δ * ρ) * (h * a) := by ring
        _ ≤ r₀ / 2 * (δ * ρ) * 2 := by gcongr; exact min_le_left _ _
        _ = _ := by ring
    linarith
  · refine TP_mono (fun k hk => (mem_Qf hΩ).2 ?_) (loc_mem_TP h N)
    have hδρ : 0 < δ * ρ := by positivity
    refine ⟨fun a => (k a : ℝ) / (δ * ρ), hsub ?_, by ext a; simp; field_simp⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr₀.le]
    intro b
    have h1 : |(k b : ℝ)| ≤ (N * h : ℕ) := by exact_mod_cast mem_box.1 hk b
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hδρ, div_le_iff₀ hδρ]
    exact h1.trans hNh
  · simp [loc, dir_zero]
  · intro x; simp [loc, dir_neg]
  · intro x
    rw [loc, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_prod_dir_le_one h x)
  · intro x hx
    have hx0 : 0 < ‖x‖ := ha.trans_le hx
    rw [loc, norm_pow, ← Real.exp_one_rpow, Real.rpow_neg (Real.exp_pos 1).le, Real.rpow_natCast,
      ← inv_pow, ← mul_pow]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    have h1 := norm_prod_dir_mul_le h x
    rw [← div_eq_inv_mul, div_div, le_div_iff₀ (by positivity)]
    calc ‖∏ b, dir h (x b)‖ * (‖x‖ * Real.exp 1)
        ≤ ‖∏ b, dir h (x b)‖ * (‖x‖ * (4 * h * a)) := by gcongr
      _ = ‖∏ b, dir h (x b)‖ * (4 * h * ‖x‖) * a := by ring
      _ ≤ 1 * a := by gcongr
      _ = a := one_mul a

end

end RandomNodeTrigonometricInterpolationHasSecond.Localiser
