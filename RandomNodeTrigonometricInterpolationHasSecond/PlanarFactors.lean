/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Multipliers that vanish at given points of the plane (Lemma 19)

A multiplier is a trigonometric polynomial with few frequencies and modulus at most one. All factors
are built from real sines, so that no normalisation by a complex vector is needed.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-! ## Trigonometric polynomials as functions -/

/-- Functions on the torus with frequencies in `Q`. -/
def Bnd (Q : Finset (Fin d → ℤ)) : Submodule ℂ (Tor d → ℂ) :=
  Submodule.span ℂ ((fun k => (chr k : Tor d → ℂ)) '' (Q : Set (Fin d → ℤ)))

lemma chr_mem_Bnd {Q : Finset (Fin d → ℤ)} {k : Fin d → ℤ} (hk : k ∈ Q) :
    (chr k : Tor d → ℂ) ∈ Bnd Q := Submodule.subset_span ⟨k, hk, rfl⟩

lemma ev_mem_Bnd {Q : Finset (Fin d → ℤ)} (g : HQ Q) : (ev g : Tor d → ℂ) ∈ Bnd Q := by
  have h : (ev g : Tor d → ℂ) =
      ((√(Q.card : ℝ))⁻¹ : ℂ) • ∑ k : Q, g k • (chr (k : Fin d → ℤ) : Tor d → ℂ) := by
    ext x; simp [ev, Finset.sum_apply]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun k _ =>
    Submodule.smul_mem _ _ (chr_mem_Bnd k.2))

lemma exists_ev_eq {Q : Finset (Fin d → ℤ)} {g : Tor d → ℂ} (hg : g ∈ Bnd Q) :
    ∃ F : HQ Q, ∀ x, ev F x = g x := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have hc : ((√(Q.card : ℝ)) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Q.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨k, hk⟩)
      exact_mod_cast (Real.sqrt_pos.2 this).ne'
    refine ⟨((√(Q.card : ℝ)) : ℂ) • EuclideanSpace.single (⟨k, hk⟩ : Q) (1 : ℂ), fun x => ?_⟩
    rw [ev_smul, ev, Finset.sum_eq_single (⟨k, hk⟩ : Q)]
    · simp [hc]
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ _) h
  | zero => exact ⟨0, fun x => by simp [ev]⟩
  | add a b _ _ ha hb =>
    obtain ⟨A, hA⟩ := ha; obtain ⟨B, hB⟩ := hb
    exact ⟨A + B, fun x => by rw [ev_add, hA, hB]; rfl⟩
  | smul c a _ ha =>
    obtain ⟨A, hA⟩ := ha
    exact ⟨c • A, fun x => by rw [ev_smul, hA]; rfl⟩

lemma mul_mem_Bnd (hΩ : IsBody Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g h : Tor d → ℂ}
    (hg : g ∈ Bnd (Qf Ω a)) (hh : h ∈ Bnd (Qf Ω b)) : g * h ∈ Bnd (Qf Ω (a + b)) := by
  have h1 := Submodule.mul_mem_mul hg hh
  rw [Bnd, Bnd, Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  exact ⟨k + l, add_mem_Qf hΩ ha hb hk hl, by ext x; simp [chr_add_freq]⟩

lemma Bnd_mono {Q Q' : Finset (Fin d → ℤ)} (h : Q ⊆ Q') : Bnd Q ≤ Bnd Q' :=
  Submodule.span_mono (image_mono (by exact_mod_cast h))

/-- A multiplier: frequencies in `Qf Ω b` and modulus at most one. -/
def IsMul (Ω : Set (Fin d → ℝ)) (b : ℝ) (h : Tor d → ℂ) : Prop :=
  h ∈ Bnd (Qf Ω b) ∧ ∀ x, ‖h x‖ ≤ 1

lemma IsMul.one (hΩ : IsBody Ω) (b : ℝ) : IsMul Ω b (fun _ => 1) := by
  refine ⟨?_, by simp⟩
  have := chr_mem_Bnd (zero_mem_Qf hΩ b)
  convert this using 1
  ext x; rw [chr_zero_freq]

lemma IsMul.mul (hΩ : IsBody Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {g h : Tor d → ℂ}
    (hg : IsMul Ω a g) (hh : IsMul Ω b h) : IsMul Ω (a + b) (fun x => g x * h x) := by
  refine ⟨mul_mem_Bnd hΩ ha hb hg.1 hh.1, fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_one₀ (hg.2 x) (norm_nonneg _) (hh.2 x)

lemma IsMul.mono (hΩ : IsBody Ω) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {g : Tor d → ℂ}
    (hg : IsMul Ω a g) : IsMul Ω b g := ⟨Bnd_mono (Qf_mono hΩ ha hab) hg.1, hg.2⟩

/-- Multiplication by a multiplier: the norm grows only through the normalisation of the band. -/
lemma exists_mul (hΩ : IsBody Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : HQ (Qf Ω a))
    {h : Tor d → ℂ} (hh : IsMul Ω b h) :
    ∃ F : HQ (Qf Ω (a + b)), (∀ x, ev F x = ev f x * h x) ∧
      ‖F‖ ^ 2 ≤ (pc Ω (a + b) : ℝ) / pc Ω a * ‖f‖ ^ 2 := by
  obtain ⟨F, hF⟩ := exists_ev_eq (mul_mem_Bnd hΩ ha hb (ev_mem_Bnd f) hh.1)
  refine ⟨F, hF, ?_⟩
  have h1 := integral_norm_ev_sq F
  have h2 := integral_norm_ev_sq f
  have hp : (0 : ℝ) < pc Ω (a + b) := Nat.cast_pos.2 (pc_pos hΩ _)
  have hq : (0 : ℝ) < pc Ω a := Nat.cast_pos.2 (pc_pos hΩ _)
  have h3 : ∫ x : Tor d, ‖ev F x‖ ^ 2 ≤ ∫ x : Tor d, ‖ev f x‖ ^ 2 := by
    have hint : ∀ {Q : Finset (Fin d → ℤ)} (g : HQ Q), Integrable fun x : Tor d => ‖ev g x‖ ^ 2 := by
      intro Q g
      refine Continuous.integrable_of_hasCompactSupport ((continuous_ev g).norm.pow 2) ?_
      exact HasCompactSupport.of_compactSpace _
    refine integral_mono (hint F) (hint f) fun x => ?_
    change ‖ev F x‖ ^ 2 ≤ ‖ev f x‖ ^ 2
    rw [hF, Pi.mul_apply, norm_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    exact mul_le_of_le_one_right (norm_nonneg _) (hh.2 x)
  rw [h1, h2] at h3
  change ((pc Ω (a + b) : ℝ))⁻¹ * _ ≤ ((pc Ω a : ℝ))⁻¹ * _ at h3
  rw [inv_mul_le_iff₀ hp] at h3
  exact h3.trans_eq (by ring)

/-! ## Lifts of points and real sines -/

/-- The representative of a point of the circle in `(-1/2, 1/2]`. -/
def lf (c : UnitAddCircle) : ℝ := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) c : ℝ)

lemma coe_lf (c : UnitAddCircle) : ((lf c : ℝ) : UnitAddCircle) = c := AddCircle.coe_equivIoc

lemma abs_lf (c : UnitAddCircle) : |lf c| = ‖c‖ := by
  have h := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) c).2
  have h1 : |lf c| ≤ 1 / 2 := abs_le.2 ⟨h.1.le, by have := h.2; unfold lf; linarith⟩
  conv_rhs => rw [← coe_lf c]
  exact ((AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h1)).symm

lemma measurable_lf : Measurable lf :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) (-(1 / 2))).measurable

/-- `sin (2 π n c)` on the circle. -/
def sr (n : ℕ) (c : UnitAddCircle) : ℝ := (fourier (n : ℤ) c : ℂ).im

lemma sr_coe (n : ℕ) (r : ℝ) : sr n (r : UnitAddCircle) = Real.sin (2 * Real.pi * n * r) := by
  rw [sr, fourier_coe_apply]
  have : (2 * Real.pi * Complex.I * ((n : ℤ) : ℂ) * r / ((1 : ℝ) : ℂ) : ℂ) =
      ((2 * Real.pi * n * r : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im]

lemma sr_eq (n : ℕ) (c : UnitAddCircle) : sr n c = Real.sin (2 * Real.pi * n * lf c) := by
  rw [← sr_coe, coe_lf]

lemma abs_sr_le (n : ℕ) (c : UnitAddCircle) : |sr n c| ≤ 1 := by
  rw [sr_eq]; exact Real.abs_sin_le_one _

lemma sr_zero (n : ℕ) : sr n 0 = 0 := by simp [sr]

/-- The real sine in the `a`-th coordinate, centred at `x`. -/
def sF (n : ℕ) (a : Fin d) (x : Tor d) : Tor d → ℂ := fun u => (sr n (u a - x a) : ℂ)

/-- The frequency `n e_a`. -/
def fq (n : ℕ) (a : Fin d) : Fin d → ℤ := Pi.single a (n : ℤ)

lemma chr_fq (n : ℕ) (a : Fin d) (x : Tor d) : chr (fq n a) x = fourier (n : ℤ) (x a) := by
  rw [chr, Finset.prod_eq_single a]
  · simp [fq]
  · intro b _ hb; simp [fq, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma sF_mem (hΩ : IsBody Ω) {b : ℝ} {n : ℕ} {a : Fin d} (hn : fq n a ∈ Qf Ω b) (x : Tor d) :
    sF n a x ∈ Bnd (Qf Ω b) := by
  have h : sF n a x = (chr (-(fq n a)) x / (2 * Complex.I)) • (chr (fq n a) : Tor d → ℂ) +
      (-(chr (fq n a) x) / (2 * Complex.I)) • (chr (-(fq n a)) : Tor d → ℂ) := by
    ext u
    have h1 : (fourier (n : ℤ) (u a - x a) : ℂ) = chr (fq n a) (u - x) := by rw [chr_fq]; rfl
    simp only [sF, sr, h1, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [chr_sub, Complex.im_eq_sub_conj, map_mul, Complex.conj_conj, conj_chr, conj_chr]
    ring
  rw [h]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (chr_mem_Bnd hn))
    (Submodule.smul_mem _ _ (chr_mem_Bnd (neg_mem_Qf hΩ hn)))

lemma sF_isMul (hΩ : IsBody Ω) {b : ℝ} {n : ℕ} {a : Fin d} (hn : fq n a ∈ Qf Ω b) (x : Tor d) :
    IsMul Ω b (sF n a x) :=
  ⟨sF_mem hΩ hn x, fun u => by
    rw [sF, Complex.norm_real, Real.norm_eq_abs]; exact abs_sr_le _ _⟩

lemma sF_self (n : ℕ) (a : Fin d) (x : Tor d) : sF n a x x = 0 := by simp [sF, sr_zero]

/-! ## Elementary estimates for the sine -/

lemma abs_sin_ge {x : ℝ} (h : |x| ≤ 1) : |x| / 2 ≤ |Real.sin x| := by
  have h0 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y / 2 ≤ Real.sin y := fun y h0 h1 => by
    have h2 := Real.mul_le_sin h0 (by linarith [Real.pi_gt_three])
    refine le_trans ?_ h2
    have : 1 / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    exact (h0 x hx h).trans (le_abs_self _)
  · rw [abs_of_nonpos hx] at h ⊢
    have := h0 (-x) (by linarith) h
    rw [Real.sin_neg] at this
    exact this.trans (neg_le_abs _)

lemma abs_sin_sub_le (x : ℝ) : |Real.sin x - x| ≤ |x| ^ 3 / 6 := by
  have h0 : ∀ y : ℝ, 0 ≤ y → |Real.sin y - y| ≤ y ^ 3 / 6 := fun y hy => by
    rcases hy.eq_or_lt with rfl | hy
    · simp
    · rw [abs_le]
      exact ⟨by linarith [Real.sin_gt_sub_cube hy], by
        have := Real.sin_lt hy; have : 0 < y ^ 3 / 6 := by positivity
        linarith⟩
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact h0 x hx
  · rw [abs_of_nonpos hx]
    have := h0 (-x) (by linarith)
    rw [Real.sin_neg, ← abs_neg] at this
    convert this using 2; ring

lemma abs_sin_mul_sin_sub_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) :
    |Real.sin a * Real.sin b - a * b| ≤ A * B * (A ^ 2 + B ^ 2) / 6 := by
  have hA := (abs_nonneg a).trans ha
  have hB := (abs_nonneg b).trans hb
  have h1 : Real.sin a * Real.sin b - a * b =
      (Real.sin a - a) * Real.sin b + a * (Real.sin b - b) := by ring
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h2 : |Real.sin a - a| ≤ A ^ 3 / 6 := (abs_sin_sub_le a).trans (by gcongr)
  have h3 : |Real.sin b - b| ≤ B ^ 3 / 6 := (abs_sin_sub_le b).trans (by gcongr)
  have h4 : |Real.sin b| ≤ B := (Real.abs_sin_le_abs).trans hb
  calc _ ≤ A ^ 3 / 6 * B + A * (B ^ 3 / 6) := by gcongr
    _ = _ := by ring

/-- Error of the discrete cross product. -/
lemma cross_sin_ge {a₀ a₁ b₀ b₁ A B : ℝ} (h0 : |a₀| ≤ A) (h1 : |a₁| ≤ A) (k0 : |b₀| ≤ B)
    (k1 : |b₁| ≤ B) :
    |a₀ * b₁ - a₁ * b₀| - A * B * (A ^ 2 + B ^ 2) / 3 ≤
      |Real.sin a₀ * Real.sin b₁ - Real.sin a₁ * Real.sin b₀| := by
  have e1 := abs_sin_mul_sin_sub_le h0 k1
  have e2 := abs_sin_mul_sin_sub_le h1 k0
  have : a₀ * b₁ - a₁ * b₀ = (Real.sin a₀ * Real.sin b₁ - Real.sin a₁ * Real.sin b₀) -
      (Real.sin a₀ * Real.sin b₁ - a₀ * b₁) + (Real.sin a₁ * Real.sin b₀ - a₁ * b₀) := by ring
  have h2 : |a₀ * b₁ - a₁ * b₀| ≤ |Real.sin a₀ * Real.sin b₁ - Real.sin a₁ * Real.sin b₀| +
      |Real.sin a₀ * Real.sin b₁ - a₀ * b₁| + |Real.sin a₁ * Real.sin b₀ - a₁ * b₀| := by
    rw [this]
    exact (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  linarith

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
