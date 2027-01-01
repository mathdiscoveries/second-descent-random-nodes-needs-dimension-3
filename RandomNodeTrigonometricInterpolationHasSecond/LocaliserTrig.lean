/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Dynamics.Ergodic.AddCircle
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Products, dilations and derivatives of trigonometric polynomials

`TP Q` is the space of functions on the torus spanned by the characters with frequencies in `Q`; its
elements are exactly the functions `ev g` with `g` in `HQ Q`. Products add frequency sets, and the
map `x ↦ K • x` multiplies frequencies by `K`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Localiser

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- The span of the characters `chr k`, `k ∈ Q`, as functions on the torus. -/
def TP (Q : Finset (Fin d → ℤ)) : Submodule ℂ (Tor d → ℂ) :=
  Submodule.span ℂ (chr '' (Q : Set (Fin d → ℤ)))

variable {Q P P' : Finset (Fin d → ℤ)}

lemma chr_mem_TP {k : Fin d → ℤ} (hk : k ∈ Q) : (chr k : Tor d → ℂ) ∈ TP Q :=
  Submodule.subset_span ⟨k, hk, rfl⟩

lemma ev_mem_TP (g : HQ Q) : ev g ∈ TP Q := by
  have h : ev g = ∑ k : Q, (((√(Q.card : ℝ))⁻¹ : ℂ) * g k) • (chr k.1 : Tor d → ℂ) := by
    ext x
    simp only [ev, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (chr_mem_TP k.2)

/-- Every function in `TP Q` is `ev g` for some `g`. -/
lemma exists_ev_eq {F : Tor d → ℂ} (hF : F ∈ TP Q) : ∃ g : HQ Q, ev g = F := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have hc : ((√(Q.card : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Q.card := Nat.cast_pos.2 (Finset.card_pos.2 ⟨k, hk⟩)
      exact_mod_cast (Real.sqrt_pos.2 this).ne'
    refine ⟨WithLp.toLp 2 fun j => if j = ⟨k, hk⟩ then ((√(Q.card : ℝ) : ℝ) : ℂ) else 0, ?_⟩
    ext x
    simp only [ev, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  | zero => exact ⟨0, by ext x; simp [ev]⟩
  | add F G _ _ hF hG =>
    obtain ⟨f, rfl⟩ := hF
    obtain ⟨g, rfl⟩ := hG
    exact ⟨f + g, by ext x; simp [ev_add]⟩
  | smul c F _ hF =>
    obtain ⟨f, rfl⟩ := hF
    exact ⟨c • f, by ext x; simp [ev_smul]⟩

lemma continuous_of_mem_TP {F : Tor d → ℂ} (hF : F ∈ TP Q) : Continuous F := by
  obtain ⟨g, rfl⟩ := exists_ev_eq hF
  exact continuous_ev g

lemma TP_mono (h : P ⊆ Q) : TP P ≤ TP Q :=
  Submodule.span_mono (image_mono (Finset.coe_subset.2 h))

/-- Products: the frequency sets add. -/
lemma TP_mul_mem (h : ∀ k ∈ P, ∀ l ∈ P', k + l ∈ Q) {F G : Tor d → ℂ} (hF : F ∈ TP P)
    (hG : G ∈ TP P') : (fun x => F x * G x) ∈ TP Q := by
  have h1 : F * G ∈ TP P * TP P' := Submodule.mul_mem_mul hF hG
  rw [TP, TP, Submodule.span_mul_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨_, ⟨k, hk, rfl⟩, _, ⟨l, hl, rfl⟩, rfl⟩
  exact ⟨k + l, h k hk l hl, by ext x; simp [chr_add_freq]⟩

/-- Products of functions in two bands. -/
lemma TP_mul_mem_Qf (hΩ : IsBody Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {F G : Tor d → ℂ}
    (hF : F ∈ TP (Qf Ω a)) (hG : G ∈ TP (Qf Ω b)) : (fun x => F x * G x) ∈ TP (Qf Ω (a + b)) :=
  TP_mul_mem (fun _ hk _ hl => add_mem_Qf hΩ ha hb hk hl) hF hG

/-- Translations keep the frequency set. -/
lemma TP_comp_sub {F : Tor d → ℂ} (hF : F ∈ TP Q) (y : Tor d) :
    (fun x => F (x - y)) ∈ TP Q := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have h : (fun x : Tor d => chr k (x - y)) = conj (chr k y) • (chr k : Tor d → ℂ) := by
      ext x; simp [chr_sub, mul_comm]
    rw [h]
    exact Submodule.smul_mem _ _ (chr_mem_TP hk)
  | zero => exact Submodule.zero_mem _
  | add F G _ _ hF hG => exact Submodule.add_mem _ hF hG
  | smul c F _ hF => exact Submodule.smul_mem _ c hF

/-- The dilation `x ↦ K • x` multiplies frequencies by `K`. -/
lemma TP_comp_nsmul (K : ℕ) (h : ∀ k ∈ P, (K : ℤ) • k ∈ Q) {F : Tor d → ℂ} (hF : F ∈ TP P) :
    (fun x => F (K • x)) ∈ TP Q := by
  induction hF using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    have h1 : (fun x : Tor d => chr k (K • x)) = chr ((K : ℤ) • k) := by
      ext x; exact chr_nsmul K k x
    rw [h1]
    exact chr_mem_TP (h k hk)
  | zero => exact Submodule.zero_mem _
  | add F G _ _ hF hG => exact Submodule.add_mem _ hF hG
  | smul c F _ hF => exact Submodule.smul_mem _ c hF

/-- A function in the band `a` at the small scale lies in the band `K a` at the large scale. -/
lemma TP_comp_nsmul_Qf (hΩ : IsBody Ω) (K : ℕ) {a : ℝ} {F : Tor d → ℂ} (hF : F ∈ TP (Qf Ω a)) :
    (fun x => F (K • x)) ∈ TP (Qf Ω (K * a)) :=
  TP_comp_nsmul K (fun _ hk => smul_mem_Qf hΩ K hk) hF

/-- The product of a function in the band `(1 - δ) ρ` with a translated localiser. -/
lemma exists_product (hΩ : IsBody Ω) {δ ρ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hρ : 0 < ρ)
    {φ g : Tor d → ℂ} (hφ : φ ∈ TP (Qf Ω ((1 - δ) * ρ))) (hg : g ∈ TP (Qf Ω (δ * ρ)))
    (y : Tor d) : ∃ F : HQ (Qf Ω ρ), ∀ x, ev F x = φ x * g (x - y) := by
  have h1 : 0 ≤ (1 - δ) * ρ := mul_nonneg (by linarith) hρ.le
  have h := TP_mul_mem_Qf hΩ h1 (by positivity : 0 ≤ δ * ρ) hφ (TP_comp_sub hg y)
  rw [show (1 - δ) * ρ + δ * ρ = ρ by ring] at h
  obtain ⟨F, hF⟩ := exists_ev_eq h
  exact ⟨F, fun x => congrFun hF x⟩

/-! ## Norms -/

lemma Qf_nonempty (hΩ : IsBody Ω) (ρ : ℝ) : (Qf Ω ρ).Nonempty := ⟨0, zero_mem_Qf hΩ ρ⟩

/-- Parseval: `‖f‖² = |Q| ∫ |f|²`. -/
lemma norm_sq_eq_integral (hQ : Q.Nonempty) (g : HQ Q) :
    ‖g‖ ^ 2 = Q.card * ∫ x : Tor d, ‖ev g x‖ ^ 2 := by
  have hc : (Q.card : ℝ) ≠ 0 := (Nat.cast_pos.2 hQ.card_pos).ne'
  rw [integral_norm_ev_sq, mul_inv_cancel_left₀ hc]

/-- The dilation `x ↦ K • x` preserves the measure of the torus. -/
lemma measurePreserving_nsmul_tor {K : ℕ} (hK : 1 ≤ K) :
    MeasurePreserving (fun x : Tor d => K • x) volume volume := by
  have h : MeasurePreserving (fun x : UnitAddCircle => K • x) volume volume := by
    rcases hK.eq_or_lt with h1 | h1
    · subst h1; simp only [one_smul]; exact MeasurePreserving.id _
    · exact (AddCircle.ergodic_nsmul h1).toMeasurePreserving
  exact volume_preserving_pi (α' := fun _ : Fin d => UnitAddCircle)
    (β' := fun _ : Fin d => UnitAddCircle) (f := fun _ x => K • x) fun _ => h

lemma integral_comp_nsmul {K : ℕ} (hK : 1 ≤ K) {φ : Tor d → ℝ} (hφ : Continuous φ) :
    ∫ x : Tor d, φ (K • x) = ∫ x, φ x := by
  have h := measurePreserving_nsmul_tor (d := d) hK
  have h1 := integral_map (μ := volume) h.measurable.aemeasurable
    (f := φ) hφ.aestronglyMeasurable
  rw [h.map_eq] at h1
  exact h1.symm

/-! ## Derivatives -/

/-- The straight path through `0` with velocity `u` in the coordinate rescaled by `ρ`. -/
def path (ρ : ℝ) (u : Fin d → ℝ) (t : ℝ) : Tor d := fun a => ((t * (u a / ρ) : ℝ) : UnitAddCircle)

lemma path_zero (ρ : ℝ) (u : Fin d → ℝ) : path ρ u 0 = 0 := by ext a; simp [path]

lemma path_neg (ρ : ℝ) (u : Fin d → ℝ) (t : ℝ) : path ρ u (-t) = -path ρ u t := by
  ext a; simp [path]

lemma nsmul_path {K : ℕ} (hK : 1 ≤ K) (ρ : ℝ) (u : Fin d → ℝ) (t : ℝ) :
    K • path ρ u t = path (ρ / K) u t := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  ext a
  simp only [path, Pi.smul_apply]
  rw [← AddCircle.coe_nsmul]
  congr 1
  rw [nsmul_eq_mul]
  field_simp

lemma chr_path (k : Fin d → ℤ) (ρ : ℝ) (u : Fin d → ℝ) (t : ℝ) :
    chr k (path ρ u t) =
      Complex.exp (t * (2 * Real.pi * Complex.I * ((∑ a, (k a : ℝ) * u a / ρ : ℝ) : ℂ))) := by
  simp only [chr, path, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `dv` represents the derivative along `path`. -/
lemma hasDerivAt_ev (g : HQ Q) (ρ : ℝ) (y : Tor d) (u : Fin d → ℝ) :
    HasDerivAt (fun t => ev g (y + path ρ u t)) ⟪dv Q ρ y u, g⟫_ℂ 0 := by
  have h1 : ∀ k : Q, HasDerivAt (fun t : ℝ => g k * chr k.1 (y + path ρ u t))
      (g k * (chr k.1 y * (2 * Real.pi * Complex.I * ((∑ a, (k.1 a : ℝ) * u a / ρ : ℝ) : ℂ)))) 0 := by
    intro k
    simp_rw [chr_add, chr_path]
    set c : ℂ := 2 * Real.pi * Complex.I * ((∑ a, (k.1 a : ℝ) * u a / ρ : ℝ) : ℂ)
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const c
    have h3 := h2.cexp
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h3
    exact (h3.const_mul _).const_mul _
  have h4 := (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => h1 k).const_mul
    ((√(Q.card : ℝ))⁻¹ : ℂ)
  refine h4.congr_deriv ?_
  simp only [PiLp.inner_apply, dv, RCLike.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [Complex.conj_ofReal]
  ring

/-- The derivative functionals are uniformly bounded. -/
lemma exists_norm_dv_le (hΩ : IsBody Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ (y : Tor d) (u : Fin d → ℝ), ‖u‖ ≤ 1 →
      ‖dv (Qf Ω ρ) ρ y u‖ ≤ C := by
  obtain ⟨r₀, r₁, hr₀, hr, -, hsub⟩ := exists_balls_of_body hΩ.compact hΩ.convex hΩ.int hΩ.symm
  have hr₁ : 0 < r₁ := hr₀.trans_le hr
  refine ⟨2 * Real.pi * (d * r₁) + 1, by positivity, fun ρ hρ y u hu => ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  have hc : (0 : ℝ) < (Qf Ω ρ).card := Nat.cast_pos.2 (Qf_nonempty hΩ ρ).card_pos
  have hk : ∀ k ∈ Qf Ω ρ, |∑ a, (k a : ℝ) * u a / ρ| ≤ d * r₁ := by
    intro k hk
    obtain ⟨w, hw, h⟩ := (mem_Qf hΩ).1 hk
    have hwn : ‖w‖ ≤ r₁ := by simpa using hsub hw
    calc |∑ a, (k a : ℝ) * u a / ρ| ≤ ∑ a : Fin d, |(k a : ℝ) * u a / ρ| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a : Fin d, r₁ := by
          refine Finset.sum_le_sum fun a _ => ?_
          have h1 : (k a : ℝ) = ρ * w a := by have := congrFun h a; simpa using this.symm
          have h2 : |w a| ≤ r₁ := (norm_le_pi_norm w a).trans hwn
          have h3 : |u a| ≤ 1 := (norm_le_pi_norm u a).trans hu
          rw [h1, show ρ * w a * u a / ρ = w a * u a by field_simp, abs_mul]
          nlinarith [abs_nonneg (w a), abs_nonneg (u a)]
      _ = d * r₁ := by simp
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [EuclideanSpace.norm_sq_eq]
  calc ∑ k : Qf Ω ρ, ‖(dv (Qf Ω ρ) ρ y u) k‖ ^ 2
      ≤ ∑ _k : Qf Ω ρ, ((Qf Ω ρ).card : ℝ)⁻¹ * (2 * Real.pi * (d * r₁)) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        simp only [dv, norm_mul, mul_pow, RCLike.norm_conj, norm_chr, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt hc.le, Complex.norm_I,
          Complex.norm_ofNat, one_pow, mul_one, Real.norm_of_nonneg Real.pi_pos.le]
        have h1 := hk k.1 k.2
        rw [← Real.norm_eq_abs] at h1
        have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2)
          (by positivity : 0 ≤ ((Qf Ω ρ).card : ℝ)⁻¹ * (2 * Real.pi) ^ 2)
        refine le_trans (le_of_eq ?_) (h2.trans_eq ?_) <;> ring
    _ = (2 * Real.pi * (d * r₁)) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
          mul_inv_cancel_left₀ hc.ne']

end

end RandomNodeTrigonometricInterpolationHasSecond.Localiser
