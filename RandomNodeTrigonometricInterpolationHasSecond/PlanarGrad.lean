/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarChain
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The planar factors for the values and for the gradient form (Lemma 19)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

/-! ## Derivatives along a line -/

section deriv
variable {d : ℕ}

/-- The point `s u / ρ` of the torus. -/
def ln (ρ : ℝ) (u : Fin d → ℝ) (s : ℝ) : Tor d := fun a => ((s * u a / ρ : ℝ) : UnitAddCircle)

lemma ln_zero (ρ : ℝ) (u : Fin d → ℝ) : ln ρ u 0 = 0 := by ext a; simp [ln]

lemma continuous_ln (ρ : ℝ) (u : Fin d → ℝ) : Continuous (ln ρ u) :=
  continuous_pi fun a => (AddCircle.continuous_mk' (1 : ℝ)).comp (by fun_prop)

lemma chr_ln (k : Fin d → ℤ) (ρ : ℝ) (u : Fin d → ℝ) (s : ℝ) :
    chr k (ln ρ u s) = Complex.exp ((s : ℂ) *
      (2 * Real.pi * Complex.I * ((∑ a, (k a : ℝ) * u a / ρ : ℝ) : ℂ))) := by
  simp only [chr, ln, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- `dv` represents the derivative along `u` in the rescaled coordinate. -/
lemma hasDerivAt_ev {Q : Finset (Fin d → ℤ)} (g : HQ Q) (ρ : ℝ) (y : Tor d) (u : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => ev g (y + ln ρ u s)) (⟪dv Q ρ y u, g⟫_ℂ) 0 := by
  have h1 : ∀ k : Q, HasDerivAt (fun s : ℝ => g k * chr (k : Fin d → ℤ) (y + ln ρ u s))
      (g k * (chr k y * (2 * Real.pi * Complex.I * ((∑ a, (k.1 a : ℝ) * u a / ρ : ℝ) : ℂ)))) 0 := by
    intro k
    simp_rw [chr_add, chr_ln]
    refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
    set A : ℂ := 2 * Real.pi * Complex.I * ((∑ a, (k.1 a : ℝ) * u a / ρ : ℝ) : ℂ)
    have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * A) (1 * A) 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const A
    have h3 := h2.cexp
    simpa using h3
  have h2 := (HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun (k : Q) (s : ℝ) => g k * chr (k : Fin d → ℤ) (y + ln ρ u s))
    fun k _ => h1 k).const_mul ((√(Q.card : ℝ))⁻¹ : ℂ)
  refine HasDerivAt.congr_deriv h2 ?_
  simp only [PiLp.inner_apply, dv, RCLike.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [map_mul, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
  ring

lemma hasDerivAt_mul_of_zero {g k : ℝ → ℂ} {κ : ℂ} (hg : ContinuousAt g 0) (hk0 : k 0 = 0)
    (hk : HasDerivAt k κ 0) : HasDerivAt (fun s => g s * k s) (g 0 * κ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope] at hk ⊢
  have h1 := (hg.tendsto.mono_left nhdsWithin_le_nhds).mul hk
  refine h1.congr fun s => ?_
  simp only [slope, hk0, vsub_eq_sub, sub_zero, mul_zero, smul_eq_mul, Complex.real_smul]
  ring

/-- Derivative of a product with a factor that vanishes at the base point. -/
lemma inner_dv_mul {Q : Finset (Fin d → ℤ)} {F : HQ Q} {g k : Tor d → ℂ} (hF : ∀ x, ev F x = g x * k x)
    (hg : Continuous g) {y : Tor d} (hk0 : k y = 0) {ρ : ℝ} {u : Fin d → ℝ} {κ : ℂ}
    (hk : HasDerivAt (fun s : ℝ => k (y + ln ρ u s)) κ 0) : ⟪dv Q ρ y u, F⟫_ℂ = g y * κ := by
  have h1 := hasDerivAt_ev F ρ y u
  simp_rw [hF] at h1
  have h2 := hasDerivAt_mul_of_zero (g := fun s : ℝ => g (y + ln ρ u s))
    (hg.comp (continuous_const.add (continuous_ln ρ u))).continuousAt
    (by rw [ln_zero, add_zero, hk0]) hk
  rw [ln_zero, add_zero] at h2
  exact h1.unique h2

lemma hasDerivAt_sF (n : ℕ) (a : Fin d) (y : Tor d) (ρ : ℝ) (u : Fin d → ℝ) :
    HasDerivAt (fun s : ℝ => sF n a y (y + ln ρ u s)) ((2 * Real.pi * n / ρ * u a : ℝ) : ℂ) 0 := by
  have h1 : ∀ s : ℝ, sF n a y (y + ln ρ u s) =
      ((Real.sin (2 * Real.pi * n * (s * u a / ρ)) : ℝ) : ℂ) := fun s => by
    rw [sF, Pi.add_apply, add_sub_cancel_left, ln, sr_coe]
  simp_rw [h1]
  refine HasDerivAt.ofReal_comp ?_
  have h2 : HasDerivAt (fun s : ℝ => 2 * Real.pi * n * (s * u a / ρ))
      (2 * Real.pi * n * (1 * u a / ρ)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (u a)).div_const ρ).const_mul _
  have h3 := h2.sin
  convert h3 using 1
  simp; ring

lemma dv_add (Q : Finset (Fin d → ℤ)) (ρ : ℝ) (y : Tor d) (u v : Fin d → ℝ) :
    dv Q ρ y (u + v) = dv Q ρ y u + dv Q ρ y v := by
  refine ext_inner_right ℂ fun g => ?_
  have h : ∀ w, ⟪dv Q ρ y w, g⟫_ℂ = ((√(Q.card : ℝ))⁻¹ : ℂ) * ∑ k : Q, g k * (chr k y *
      (2 * Real.pi * Complex.I * ((∑ a, (k.1 a : ℝ) * w a / ρ : ℝ) : ℂ))) := fun w => by
    simp only [PiLp.inner_apply, dv, RCLike.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
    ring
  rw [inner_add_left, h, h, h, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have : (∑ a, (k.1 a : ℝ) * (u + v) a / ρ) = (∑ a, (k.1 a : ℝ) * u a / ρ) +
      ∑ a, (k.1 a : ℝ) * v a / ρ := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.add_apply]; ring
  rw [this]; push_cast; ring

lemma dv_smul (Q : Finset (Fin d → ℤ)) (ρ : ℝ) (y : Tor d) (c : ℝ) (u : Fin d → ℝ) :
    dv Q ρ y (c • u) = (c : ℂ) • dv Q ρ y u := by
  ext k
  have : (∑ a, (k.1 a : ℝ) * (c • u) a / ρ) = c * ∑ a, (k.1 a : ℝ) * u a / ρ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [dv, PiLp.smul_apply, smul_eq_mul, this]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

end deriv

/-! ## Two by two forms -/

/-- Quadratic form of the gradient matrix. -/
lemma gT_quad (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (S : Set (Tor 2)) (y : Tor 2) (u : Fin 2 → ℝ) :
    u 0 ^ 2 * gT stdE Q ρ S y 0 0 + 2 * (u 0 * u 1) * gT stdE Q ρ S y 0 1 +
      u 1 ^ 2 * gT stdE Q ρ S y 1 1 = resid (kv Q '' insert y S) (dv Q ρ y u) := by
  have h1 := gradForm_apply_quad (kv Q '' insert y S) (fun i => dv Q ρ y (stdE i)) u
  have h2 : ∑ i, (u i : ℂ) • dv Q ρ y (stdE i) = dv Q ρ y u := by
    rw [Fin.sum_univ_two, ← dv_smul, ← dv_smul, ← dv_add]
    congr 1
    ext i; fin_cases i <;> simp [stdE]
  have h3 : gT stdE Q ρ S y 1 0 = gT stdE Q ρ S y 0 1 := by
    simp only [gT, gradForm, Matrix.of_apply]
    rw [← inner_conj_symm, Complex.conj_re]
  rw [h2] at h1
  rw [← h1]
  simp only [Fin.sum_univ_two]
  change _ = u 0 * gT stdE Q ρ S y 0 0 * u 0 + u 0 * gT stdE Q ρ S y 0 1 * u 1 +
    (u 1 * gT stdE Q ρ S y 1 0 * u 0 + u 1 * gT stdE Q ρ S y 1 1 * u 1)
  rw [h3]; ring

lemma gT_det (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (S : Set (Tor 2)) (y : Tor 2) :
    (gT stdE Q ρ S y).det =
      gT stdE Q ρ S y 0 0 * gT stdE Q ρ S y 1 1 - gT stdE Q ρ S y 0 1 ^ 2 := by
  have h3 : gT stdE Q ρ S y 1 0 = gT stdE Q ρ S y 0 1 := by
    simp only [gT, gradForm, Matrix.of_apply]
    rw [← inner_conj_symm, Complex.conj_re]
  rw [Matrix.det_fin_two, h3]; ring

lemma disc_nonneg {a b c : ℝ} (h : ∀ u v : ℝ, 0 ≤ u ^ 2 * a + 2 * (u * v) * b + v ^ 2 * c) :
    0 ≤ a ∧ 0 ≤ c ∧ b ^ 2 ≤ a * c := by
  have ha : 0 ≤ a := by simpa using h 1 0
  have hc : 0 ≤ c := by simpa using h 0 1
  refine ⟨ha, hc, ?_⟩
  rcases ha.eq_or_lt with h0 | h0
  · subst h0
    by_contra hlt
    have hb0 : b ≠ 0 := by rintro rfl; simp at hlt
    have h3 := h (-(c + 1) / (2 * b)) 1
    have h4 : 2 * (-(c + 1) / (2 * b) * 1) * b = -(c + 1) := by field_simp
    rw [h4] at h3
    linarith
  · have h1 := h (-b) a
    have h2 : 0 ≤ a * (a * c - b ^ 2) := by nlinarith
    have := nonneg_of_mul_nonneg_right h2 h0
    linarith

/-- The determinant is monotone in the form. -/
lemma det_mono {a b c a' b' c' : ℝ}
    (h' : ∀ u v : ℝ, 0 ≤ u ^ 2 * a' + 2 * (u * v) * b' + v ^ 2 * c')
    (h : ∀ u v : ℝ, u ^ 2 * a' + 2 * (u * v) * b' + v ^ 2 * c' ≤
      u ^ 2 * a + 2 * (u * v) * b + v ^ 2 * c) : a' * c' - b' ^ 2 ≤ a * c - b ^ 2 := by
  obtain ⟨p1, p2, p3⟩ := disc_nonneg h'
  obtain ⟨q1, q2, q3⟩ := disc_nonneg (a := a - a') (b := b - b') (c := c - c') fun u v => by
    have := h u v; linarith
  have h1 : (2 * (b' * (b - b'))) ^ 2 ≤ (a' * (c - c') + c' * (a - a')) ^ 2 := by
    have : b' ^ 2 * (b - b') ^ 2 ≤ a' * c' * ((a - a') * (c - c')) := by gcongr
    nlinarith [sq_nonneg (a' * (c - c') - c' * (a - a'))]
  have h2 := sq_le_sq.1 h1
  rw [abs_of_nonneg (by positivity : 0 ≤ a' * (c - c') + c' * (a - a'))] at h2
  nlinarith [le_abs_self (2 * (b' * (b - b')))]

lemma gT_det_nonneg (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (S : Set (Tor 2)) (y : Tor 2) :
    0 ≤ (gT stdE Q ρ S y).det := by
  rw [gT_det]
  have := (disc_nonneg (a := gT stdE Q ρ S y 0 0) (b := gT stdE Q ρ S y 0 1)
    (c := gT stdE Q ρ S y 1 1) fun u v => by
      have := gT_quad Q ρ S y ![u, v]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
      rw [this]; exact resid_nonneg _ _).2.2
  linarith

/-- Two competitors with real linear derivatives bound the determinant. -/
lemma gT_det_ge {Q : Finset (Fin 2 → ℤ)} {ρ : ℝ} {S : Set (Tor 2)} {y : Tor 2} {FA FB : HQ Q}
    {r g : ℝ} {A B : Fin 2 → ℝ} (hr : 0 < r) (hA : ∀ s ∈ insert y S, ev FA s = 0)
    (hB : ∀ s ∈ insert y S, ev FB s = 0) (hAn : ‖FA‖ ^ 2 ≤ r) (hBn : ‖FB‖ ^ 2 ≤ r)
    (hAd : ∀ u, ‖⟪dv Q ρ y u, FA⟫_ℂ‖ ^ 2 = g * (A 0 * u 0 + A 1 * u 1) ^ 2)
    (hBd : ∀ u, ‖⟪dv Q ρ y u, FB⟫_ℂ‖ ^ 2 = g * (B 0 * u 0 + B 1 * u 1) ^ 2) (hg : 0 ≤ g) :
    (g / (2 * r) * (A 0 * B 1 - A 1 * B 0)) ^ 2 ≤ (gT stdE Q ρ S y).det := by
  rw [gT_det]
  set κ := g / (2 * r) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  have h1 := det_mono (a' := κ * (A 0 ^ 2 + B 0 ^ 2)) (b' := κ * (A 0 * A 1 + B 0 * B 1))
    (c' := κ * (A 1 ^ 2 + B 1 ^ 2)) (a := gT stdE Q ρ S y 0 0) (b := gT stdE Q ρ S y 0 1)
    (c := gT stdE Q ρ S y 1 1) (fun u v => by
      have : u ^ 2 * (κ * (A 0 ^ 2 + B 0 ^ 2)) + 2 * (u * v) * (κ * (A 0 * A 1 + B 0 * B 1)) +
        v ^ 2 * (κ * (A 1 ^ 2 + B 1 ^ 2)) =
          κ * ((A 0 * u + A 1 * v) ^ 2 + (B 0 * u + B 1 * v) ^ 2) := by ring
      rw [this]; positivity) (fun u v => by
      have h2 := gT_quad Q ρ S y ![u, v]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      rw [h2]
      have h3 := norm_inner_sq_le_resid (mem_van_kv.2 hA) (dv Q ρ y ![u, v])
      have h4 := norm_inner_sq_le_resid (mem_van_kv.2 hB) (dv Q ρ y ![u, v])
      rw [hAd] at h3
      rw [hBd] at h4
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h3 h4
      set R := resid (kv Q '' insert y S) (dv Q ρ y ![u, v])
      have hR : 0 ≤ R := resid_nonneg _ _
      have h5 : ‖FA‖ ^ 2 * R ≤ r * R := by gcongr
      have h6 : ‖FB‖ ^ 2 * R ≤ r * R := by gcongr
      have : u ^ 2 * (κ * (A 0 ^ 2 + B 0 ^ 2)) + 2 * (u * v) * (κ * (A 0 * A 1 + B 0 * B 1)) +
        v ^ 2 * (κ * (A 1 ^ 2 + B 1 ^ 2)) =
          (g * (A 0 * u + A 1 * v) ^ 2 + g * (B 0 * u + B 1 * v) ^ 2) / (2 * r) := by
        rw [hκ]; ring
      rw [this, div_le_iff₀ (by positivity)]
      linarith)
  refine le_trans (le_of_eq ?_) h1
  ring

/-! ## Lemma 19 -/

variable {Ω : Set (Fin 2 → ℝ)}

lemma exists_mul_le (hΩ : IsBody Ω) {a b a' r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ a')
    (hr : (pc Ω a' : ℝ) / pc Ω a ≤ r) {f : HQ (Qf Ω a)} (hf : ‖f‖ ≤ 1) {h : Tor 2 → ℂ}
    (hh : IsMul Ω b h) :
    ∃ F : HQ (Qf Ω a'), (∀ x, ev F x = ev f x * h x) ∧ ‖F‖ ^ 2 ≤ r := by
  obtain ⟨c, rfl⟩ : ∃ c, a' = a + c := ⟨a' - a, by ring⟩
  obtain ⟨F, hF, hFn⟩ := exists_mul hΩ ha (by linarith : 0 ≤ c) f (hh.mono hΩ hb (by linarith))
  refine ⟨F, hF, hFn.trans ((mul_le_of_le_one_right (by positivity) ?_).trans hr)⟩
  exact pow_le_one₀ (norm_nonneg _) hf

/-- Lemma 19, first claim, for near points only. -/
lemma factor_value (hΩ : IsBody Ω) {a b ℓ r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ}
    (hn : ∀ i, fq n i ∈ Qf Ω b) (hℓ : 0 < ℓ) (hϖ : 2 * Real.pi * n / ℓ ≤ 1 / 7) (y : Tor 2)
    (L : List (Tor 2)) (hL : L.Pairwise fun c c' => ‖c‖ ≤ ‖c'‖) (hL1 : ∀ c ∈ L, ℓ * ‖c‖ ≤ 1)
    {a' : ℝ} (ha' : a + L.length * b ≤ a') (hr : (pc Ω a' : ℝ) / pc Ω a ≤ r)
    (S S₀ : Set (Tor 2)) (hS : ∀ s ∈ S, s ∈ S₀ ∨ ∃ c ∈ L, s = y + c) :
    wT (Qf Ω a) S₀ y * (((2 * Real.pi * n / ℓ) ^ 2 / 4) ^ L.length * PA ℓ L) ^ 2 ≤
      r * wT (Qf Ω a') S y := by
  obtain ⟨f, hf0, hf1, hfy⟩ := exists_extremal_ev (Qf Ω a) S₀ y
  obtain ⟨h, h1, h2, h3⟩ := chain hΩ hb hn hℓ hϖ y L hL hL1
  have hLb : 0 ≤ L.length * b := by positivity
  obtain ⟨F, hF, hFr⟩ := exists_mul_le hΩ ha hLb ha' hr hf1 h1
  have hv : ∀ s ∈ S, ev F s = 0 := fun s hs => by
    rw [hF]
    rcases hS s hs with h4 | ⟨c, hc, rfl⟩
    · rw [hf0 s h4, zero_mul]
    · rw [h2 c hc, mul_zero]
  have h4 := norm_ev_sq_le hv y
  rw [hF, hfy, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (wT_nonneg _ _ _)] at h4
  have hP := PA_nonneg hℓ.le L
  have hW := wT_nonneg (Qf Ω a) S₀ y
  have hW' := wT_nonneg (Qf Ω a') S y
  calc _ ≤ wT (Qf Ω a) S₀ y * ‖h y‖ ^ 2 := by gcongr
    _ ≤ _ := h4
    _ ≤ _ := by gcongr

/-- Product of the factors for the gradient form: the nearest point is left out of the pairs. -/
def PB (ℓ : ℝ) : List (Tor 2) → ℝ
  | [] => 1
  | c :: L => ℓ * ‖c‖ * PA ℓ L ^ 2

lemma continuous_of_mem_Bnd {Q : Finset (Fin 2 → ℤ)} {g : Tor 2 → ℂ} (hg : g ∈ Bnd Q) :
    Continuous g := by
  obtain ⟨F, hF⟩ := exists_ev_eq hg
  rw [← funext hF]; exact continuous_ev F

/-- Lemma 19, second claim, for near points only. -/
lemma factor_det (hΩ : IsBody Ω) {a b ℓ r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ}
    (hn : ∀ i, fq n i ∈ Qf Ω b) (hℓ : 0 < ℓ) (hϖ : 2 * Real.pi * n / ℓ ≤ 1 / 7) (y : Tor 2)
    (L : List (Tor 2)) (hL : L.Pairwise fun c c' => ‖c‖ ≤ ‖c'‖) (hL1 : ∀ c ∈ L, ℓ * ‖c‖ ≤ 1)
    {a' : ℝ} (ha' : a + (L.length + 2) * b ≤ a') (hr0 : 0 < r)
    (hr : (pc Ω a' : ℝ) / pc Ω a ≤ r)
    (S S₀ : Set (Tor 2)) (hS : ∀ s ∈ S, s ∈ S₀ ∨ ∃ c ∈ L, s = y + c) :
    (wT (Qf Ω a) S₀ y * ((2 * Real.pi * n / ℓ) ^ 3 / 4 *
      (((2 * Real.pi * n / ℓ) ^ 2 / 4) ^ L.length) ^ 2 * PB ℓ L) / (2 * r)) ^ 2 ≤
      (gT stdE (Qf Ω a') ℓ S y).det := by
  obtain ⟨f, hf0, hf1, hfy⟩ := exists_extremal_ev (Qf Ω a) S₀ y
  have hW := wT_nonneg (Qf Ω a) S₀ y
  have hfn : ‖ev f y‖ ^ 2 = wT (Qf Ω a) S₀ y := by
    rw [hfy, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hW]
  set W := wT (Qf Ω a) S₀ y with hWd
  set ϖ := 2 * Real.pi * n / ℓ with hϖd
  have hϖ0 : 0 ≤ ϖ := by positivity
  match L, hL, hL1, ha', hS with
  | [], _, _, ha', hS =>
    have hM : ∀ i, ∃ F : HQ (Qf Ω a'), (∀ x, ev F x = ev f x * sF n i y x) ∧ ‖F‖ ^ 2 ≤ r :=
      fun i => exists_mul_le hΩ ha hb (by simp at ha'; linarith) hr hf1 (sF_isMul hΩ (hn i) y)
    choose F hF hFn using hM
    have hv : ∀ i, ∀ s ∈ insert y S, ev (F i) s = 0 := fun i s hs => by
      rw [hF]
      rcases mem_insert_iff.1 hs with rfl | hs
      · rw [sF_self, mul_zero]
      · rcases hS s hs with h4 | ⟨c, hc, _⟩
        · rw [hf0 s h4, zero_mul]
        · simp at hc
    have hd : ∀ i u, ⟪dv (Qf Ω a') ℓ y u, F i⟫_ℂ = ev f y * ((ϖ * u i : ℝ) : ℂ) := fun i u =>
      inner_dv_mul (hF i) (continuous_ev f) (sF_self _ _ _) (hasDerivAt_sF n i y ℓ u)
    have h1 := gT_det_ge (A := ![ϖ, 0]) (B := ![0, ϖ]) (g := W) hr0 (hv 0) (hv 1) (hFn 0) (hFn 1)
      (fun u => by
        rw [hd, norm_mul, mul_pow, hfn, Complex.norm_real, Real.norm_eq_abs, sq_abs]; simp)
      (fun u => by
        rw [hd, norm_mul, mul_pow, hfn, Complex.norm_real, Real.norm_eq_abs, sq_abs]; simp) hW
    refine le_trans (pow_le_pow_left₀ (by simp only [PB]; positivity) ?_ 2) h1
    simp only [List.length_nil, pow_zero, PB, Matrix.cons_val_zero, Matrix.cons_val_one]
    have : ϖ ^ 3 / 4 ≤ ϖ ^ 2 := by nlinarith [sq_nonneg ϖ]
    calc _ ≤ W * (ϖ ^ 2 * 1 ^ 2 * 1) / (2 * r) := by gcongr
      _ = _ := by ring
  | c :: L, hL, hL1, ha', hS =>
    rcases (norm_nonneg c).eq_or_lt with hc0 | hc0
    · simp only [PB, ← hc0]; simpa using gT_det_nonneg _ _ _ _
    rcases hϖ0.eq_or_lt with hϖ00 | hϖ00
    · rw [← hϖ00]; simpa using gT_det_nonneg _ _ _ _
    rw [List.pairwise_cons] at hL
    obtain ⟨h, h1, h2, h3⟩ := chain hΩ hb hn hℓ hϖ y L hL.2 fun x hx => hL1 x (by simp [hx])
    obtain ⟨g, g1, g2, g3⟩ := one_point hΩ hn hℓ hϖ y c (hL1 c (by simp))
    rw [← hϖd] at h3 g3
    let σ : Fin 2 → ℝ := fun i => sr n (c i)
    obtain ⟨e, -, he⟩ := Finset.exists_max_image Finset.univ (fun i => |σ i|)
      ⟨0, Finset.mem_univ _⟩
    have hσe : 0 < |σ e| := by
      obtain ⟨i, hi⟩ := exists_abs_lf_eq c
      refine lt_of_lt_of_le ?_ (he i (Finset.mem_univ _))
      have h4 : |2 * Real.pi * n * lf (c i)| = ϖ * (ℓ * ‖c‖) := by
        rw [abs_mul, hi, abs_of_nonneg (by positivity), hϖd]; field_simp
      have h5 : ϖ * (ℓ * ‖c‖) ≤ 1 := by
        have := hL1 c (by simp)
        have : 0 ≤ ℓ * ‖c‖ := by positivity
        nlinarith
      have h6 := abs_sin_ge (h4.trans_le h5)
      rw [h4] at h6
      simp only [σ]; rw [sr_eq]
      exact lt_of_lt_of_le (by positivity) h6
    have hσ0 : σ e ≠ 0 := abs_pos.1 hσe
    let ν : Fin 2 → ℝ := fun i => σ i / σ e
    have hν : ∀ i, |ν i| ≤ 1 := fun i => by
      simp only [ν]; rw [abs_div]
      exact div_le_one_of_le₀ (he i (Finset.mem_univ _)) hσe.le
    have hνe : ν e = 1 := div_self hσ0
    let kA : Tor 2 → ℂ := fun x => ((ν 1 / 2 : ℝ) : ℂ) * sF n 0 y x - ((ν 0 / 2 : ℝ) : ℂ) * sF n 1 y x
    have hkA : IsMul Ω b kA := by
      refine ⟨Submodule.sub_mem _ (Submodule.smul_mem _ _ (sF_mem hΩ (hn 0) y))
        (Submodule.smul_mem _ _ (sF_mem hΩ (hn 1) y)), fun x => ?_⟩
      refine (norm_sub_le _ _).trans ?_
      have h2' : ∀ i, |ν i / 2| = |ν i| / 2 := fun i => by rw [abs_div (ν i) 2, abs_two]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, h2', h2']
      have e1 := mul_le_mul (hν 1) ((sF_isMul hΩ (hn 0) y).2 x) (norm_nonneg _) zero_le_one
      have e2 := mul_le_mul (hν 0) ((sF_isMul hΩ (hn 1) y).2 x) (norm_nonneg _) zero_le_one
      linarith
    have hkAy : kA y = 0 := by simp [kA, sF_self]
    have hkAc : kA (y + c) = 0 := by
      have : ∀ i, sF n i y (y + c) = ((σ i : ℝ) : ℂ) := fun i => by simp [sF, σ]
      simp only [kA, this, ν]
      push_cast; ring
    let kB : Tor 2 → ℂ := fun x => g x * sF n e y x
    have hkB : IsMul Ω (b + b) kB := g1.mul hΩ hb hb (sF_isMul hΩ (hn e) y)
    have hLb : 0 ≤ L.length * b := by positivity
    have hbnd : a + (L.length * b + (b + b)) ≤ a' := by
      push_cast [List.length_cons] at ha'; linarith
    obtain ⟨FA, hFA, hFAn⟩ := exists_mul_le hΩ ha (by positivity) hbnd hr hf1
      (h1.mul hΩ hLb (by positivity) (hkA.mono hΩ hb (by linarith)))
    obtain ⟨FB, hFB, hFBn⟩ := exists_mul_le hΩ ha (by positivity) hbnd hr hf1
      (h1.mul hΩ hLb (by positivity) hkB)
    have hv : ∀ (F : HQ (Qf Ω a')) (k : Tor 2 → ℂ), (∀ x, ev F x = ev f x * (h x * k x)) →
        k y = 0 → k (y + c) = 0 → ∀ s ∈ insert y S, ev F s = 0 := fun F k hF k1 k2 s hs => by
      rw [hF]
      rcases mem_insert_iff.1 hs with rfl | hs
      · rw [k1, mul_zero, mul_zero]
      · rcases hS s hs with h4 | ⟨x, hx, rfl⟩
        · rw [hf0 s h4, zero_mul]
        · rcases List.mem_cons.1 hx with rfl | hx
          · rw [k2, mul_zero, mul_zero]
          · rw [h2 x hx, zero_mul, mul_zero]
    have hch := continuous_of_mem_Bnd h1.1
    have hcg := continuous_of_mem_Bnd g1.1
    have hdA : ∀ u, ⟪dv (Qf Ω a') ℓ y u, FA⟫_ℂ =
        (ev f y * h y) * ((ν 1 / 2 * (ϖ * u 0) - ν 0 / 2 * (ϖ * u 1) : ℝ) : ℂ) := fun u => by
      refine inner_dv_mul (g := fun x => ev f x * h x) (k := kA)
        (fun x => by rw [hFA]; ring) ((continuous_ev f).mul hch) hkAy ?_
      have := ((hasDerivAt_sF n 0 y ℓ u).const_mul ((ν 1 / 2 : ℝ) : ℂ)).sub
        ((hasDerivAt_sF n 1 y ℓ u).const_mul ((ν 0 / 2 : ℝ) : ℂ))
      refine HasDerivAt.congr_deriv this ?_
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
    have hdB : ∀ u, ⟪dv (Qf Ω a') ℓ y u, FB⟫_ℂ =
        (ev f y * h y * g y) * ((ϖ * u e : ℝ) : ℂ) := fun u =>
      inner_dv_mul (g := fun x => ev f x * h x * g x) (k := sF n e y)
        (fun x => by rw [hFB]; ring) (((continuous_ev f).mul hch).mul hcg) (sF_self _ _ _)
        (hasDerivAt_sF n e y ℓ u)
    have hG : ‖ev f y * h y‖ ^ 2 = W * ‖h y‖ ^ 2 := by rw [norm_mul, mul_pow, hfn]
    have h7 := gT_det_ge (A := ![ν 1 / 2 * ϖ, -(ν 0 / 2 * ϖ)])
      (B := fun i => if i = e then ‖g y‖ * ϖ else 0) (g := W * ‖h y‖ ^ 2) hr0
      (hv FA kA hFA hkAy hkAc) (hv FB kB hFB (by simp [kB, sF_self]) (by simp [kB, g2])) hFAn hFBn
      (fun u => by
        rw [hdA, norm_mul, mul_pow, hG, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring)
      (fun u => by
        rw [hdB, norm_mul, norm_mul, mul_pow, mul_pow, hG, Complex.norm_real, Real.norm_eq_abs,
          sq_abs]
        have : ∀ e : Fin 2, (if (0 : Fin 2) = e then ‖g y‖ * ϖ else 0) * u 0 +
          (if (1 : Fin 2) = e then ‖g y‖ * ϖ else 0) * u 1 = ‖g y‖ * ϖ * u e := by
          intro e; fin_cases e <;> simp
        rw [this]; ring) (by positivity)
    have h8 : (![ν 1 / 2 * ϖ, -(ν 0 / 2 * ϖ)] 0 * (if (1 : Fin 2) = e then ‖g y‖ * ϖ else 0) -
        ![ν 1 / 2 * ϖ, -(ν 0 / 2 * ϖ)] 1 * (if (0 : Fin 2) = e then ‖g y‖ * ϖ else 0)) =
          ϖ ^ 2 / 2 * ‖g y‖ := by
      have : ∀ e : Fin 2, ν e = 1 → (![ν 1 / 2 * ϖ, -(ν 0 / 2 * ϖ)] 0 *
          (if (1 : Fin 2) = e then ‖g y‖ * ϖ else 0) -
          ![ν 1 / 2 * ϖ, -(ν 0 / 2 * ϖ)] 1 * (if (0 : Fin 2) = e then ‖g y‖ * ϖ else 0)) =
          ϖ ^ 2 / 2 * ‖g y‖ := by
        rw [Fin.forall_fin_two]
        refine ⟨fun h0 => ?_, fun h0 => ?_⟩
        · simp [h0]; ring
        · simp [h0]; ring
      exact this e hνe
    rw [h8] at h7
    have hP := PA_nonneg hℓ.le L
    refine le_trans (pow_le_pow_left₀ (by simp only [PB]; positivity) ?_ 2) h7
    set q := ϖ ^ 2 / 4 with hq
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q ≤ 1 := by nlinarith
    have e1 : (q ^ L.length * PA ℓ L) ^ 2 ≤ ‖h y‖ ^ 2 := by gcongr
    have e2 : ϖ ^ 3 / 4 * (ℓ * ‖c‖) ≤ ϖ ^ 2 / 2 * ‖g y‖ := by
      calc _ = ϖ ^ 2 / 2 * (ϖ / 2 * (ℓ * ‖c‖)) := by ring
        _ ≤ _ := by gcongr
    have e3 : (q ^ (c :: L).length) ^ 2 ≤ (q ^ L.length) ^ 2 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [List.length_cons, pow_succ]
      exact mul_le_of_le_one_right (by positivity) hq1
    calc W * (ϖ ^ 3 / 4 * (q ^ (c :: L).length) ^ 2 * PB ℓ (c :: L)) / (2 * r)
        ≤ W * (ϖ ^ 3 / 4 * (q ^ L.length) ^ 2 * (ℓ * ‖c‖ * PA ℓ L ^ 2)) / (2 * r) := by
          simp only [PB]; gcongr
      _ = W * (q ^ L.length * PA ℓ L) ^ 2 / (2 * r) * (ϖ ^ 3 / 4 * (ℓ * ‖c‖)) := by ring
      _ ≤ W * ‖h y‖ ^ 2 / (2 * r) * (ϖ ^ 2 / 2 * ‖g y‖) := by gcongr

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
