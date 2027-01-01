/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import RandomNodeTrigonometricInterpolationHasSecond.PoissonLimit
public import RandomNodeTrigonometricInterpolationHasSecond.PaleyWiener
public import RandomNodeTrigonometricInterpolationHasSecond.KernelGram
public import RandomNodeTrigonometricInterpolationHasSecond.KernelRiemann
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The Paley-Wiener space as a limit of the spaces of trigonometric polynomials
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate Matrix

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- Hilbert space of the limit: `L²(Ω)`. -/
abbrev HP (Ω : Set (Fin d → ℝ)) : Type := Lp ℂ 2 (volume.restrict Ω)

/-- Class in `L²(Ω)` of a function (zero if it is not square integrable). -/
def clP (Ω : Set (Fin d → ℝ)) (f : (Fin d → ℝ) → ℂ) : HP Ω :=
  if h : MemLp f 2 (volume.restrict Ω) then h.toLp f else 0

/-- The unit vector that represents evaluation at `x` in the limit space. -/
def kP (Ω : Set (Fin d → ℝ)) (x : Fin d → ℝ) : HP Ω :=
  clP Ω fun w => ((√(volume Ω).toReal)⁻¹ : ℂ) *
    conj (Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * x i : ℝ) : ℂ)))

/-- The vector that represents the derivative along `u` at `x` in the limit space. -/
def dP (Ω : Set (Fin d → ℝ)) (x u : Fin d → ℝ) : HP Ω :=
  clP Ω fun w => ((√(volume Ω).toReal)⁻¹ : ℂ) *
    conj (2 * Real.pi * Complex.I * ((∑ i, w i * u i : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * x i : ℝ) : ℂ)))

/-- Residual in the limit space. -/
def wP (Ω : Set (Fin d → ℝ)) (Λ : Set (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  resid (kP Ω '' Λ) (kP Ω x)

/-- Gradient form at `0` in the limit space. -/
def gP (Ω : Set (Fin 2 → ℝ)) (Λ : Set (Fin 2 → ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  gradForm (kP Ω '' insert 0 Λ) fun i => dP Ω 0 (stdE i)

/-! ## The space `L²(Ω)` -/

namespace KernelLimit

/-- The function `w ↦ exp(-2πi w·x)`. -/
def eP (x w : Fin d → ℝ) : ℂ :=
  conj (Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * x i : ℝ) : ℂ)))

/-- The function `w ↦ conj (2πi w·u) exp(-2πi w·x)`. -/
def fP (x u w : Fin d → ℝ) : ℂ :=
  conj (2 * Real.pi * Complex.I * ((∑ i, w i * u i : ℝ) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * ((∑ i, w i * x i : ℝ) : ℂ)))

/-- The constant `|Ω|^{-1/2}`. -/
def cP (Ω : Set (Fin d → ℝ)) : ℂ := ((√(volume Ω).toReal)⁻¹ : ℂ)

lemma kP_eq (Ω : Set (Fin d → ℝ)) (x : Fin d → ℝ) : kP Ω x = clP Ω fun w => cP Ω * eP x w := rfl

lemma dP_eq (Ω : Set (Fin d → ℝ)) (x u : Fin d → ℝ) :
    dP Ω x u = clP Ω fun w => cP Ω * fP x u w := rfl

lemma continuous_eP_uncurry : Continuous fun p : (Fin d → ℝ) × (Fin d → ℝ) => eP p.1 p.2 := by
  unfold eP
  exact Complex.continuous_conj.comp (by fun_prop)

lemma continuous_eP (x : Fin d → ℝ) : Continuous (eP x) :=
  continuous_eP_uncurry.comp (continuous_const.prodMk continuous_id)

lemma continuous_fP (x u : Fin d → ℝ) : Continuous (fP x u) := by
  unfold fP
  exact Complex.continuous_conj.comp (by fun_prop)

lemma norm_eP (x w : Fin d → ℝ) : ‖eP x w‖ = 1 := by
  rw [eP, RCLike.norm_conj, show 2 * Real.pi * Complex.I * ((∑ i, w i * x i : ℝ) : ℂ) =
    ((2 * Real.pi * ∑ i, w i * x i : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

lemma memLp_of_continuous (hΩ : IsBody Ω) {f : (Fin d → ℝ) → ℂ} (hf : Continuous f) :
    MemLp f 2 (volume.restrict Ω) := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hΩ.compact.measure_lt_top⟩
  obtain ⟨B, hB⟩ := hΩ.compact.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable B
    ((ae_restrict_mem hΩ.compact.measurableSet).mono fun w hw => hB w hw)

lemma memLp_cP (hΩ : IsBody Ω) {f : (Fin d → ℝ) → ℂ} (hf : Continuous f) :
    MemLp (fun w => cP Ω * f w) 2 (volume.restrict Ω) :=
  memLp_of_continuous hΩ (continuous_const.mul hf)

lemma clP_eq {f : (Fin d → ℝ) → ℂ} (h : MemLp f 2 (volume.restrict Ω)) : clP Ω f = h.toLp f :=
  dif_pos h

lemma inner_clP_toLp {f G : (Fin d → ℝ) → ℂ} (h : MemLp f 2 (volume.restrict Ω))
    (hG : MemLp G 2 (volume.restrict Ω)) :
    ⟪clP Ω f, hG.toLp G⟫_ℂ = ∫ w in Ω, conj (f w) * G w := by
  rw [clP_eq h, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h.coeFn_toLp, hG.coeFn_toLp] with w h1 h2
  rw [h1, h2, RCLike.inner_apply, mul_comm]

lemma volR_pos (hΩ : IsBody Ω) : 0 < (volume Ω).toReal :=
  volume_body_toReal_pos hΩ.compact hΩ.int

lemma conj_cP : conj (cP Ω) = cP Ω := by simp [cP, Complex.conj_ofReal]

lemma cP_mul_cP (Ω : Set (Fin d → ℝ)) : cP Ω * cP Ω = ((volume Ω).toReal : ℂ)⁻¹ := by
  rw [cP, ← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt ENNReal.toReal_nonneg]

lemma cP_ne_zero (hΩ : IsBody Ω) : cP Ω ≠ 0 := by
  have := Real.sqrt_pos.2 (volR_pos hΩ)
  exact inv_ne_zero (by exact_mod_cast this.ne')

lemma inner_clP_clP (hΩ : IsBody Ω) {f g : (Fin d → ℝ) → ℂ} (hf : Continuous f)
    (hg : Continuous g) : ⟪clP Ω fun w => cP Ω * f w, clP Ω fun w => cP Ω * g w⟫_ℂ =
      ((volume Ω).toReal : ℂ)⁻¹ * ∫ w in Ω, conj (f w) * g w := by
  have hg' := memLp_cP hΩ hg
  rw [clP_eq hg', inner_clP_toLp (memLp_cP hΩ hf),
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce
  rw [map_mul, conj_cP, ← cP_mul_cP]
  ring

/-- The element of `L²(Ω)` with `g(x) = ⟪kP Ω x, ·⟫` for `g = pwFun Ω G`. -/
def nP {G : (Fin d → ℝ) → ℂ} (hG : MemLp G 2 (volume.restrict Ω)) : HP Ω :=
  (cP Ω)⁻¹ • hG.toLp G

lemma norm_nP_sq (hΩ : IsBody Ω) {G : (Fin d → ℝ) → ℂ} (hG : MemLp G 2 (volume.restrict Ω)) :
    ‖nP hG‖ ^ 2 = pwNormSq Ω G := by
  have h1 : ‖(cP Ω)⁻¹‖ ^ 2 = (volume Ω).toReal := by
    rw [cP, inv_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [nP, norm_smul, mul_pow, h1, pwNormSq_eq_mul_integral_sq hΩ.compact hG, norm_sq_Lp]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hG.coeFn_toLp] with w h
  rw [h]

lemma inner_kP_nP (hΩ : IsBody Ω) {G : (Fin d → ℝ) → ℂ} (hG : MemLp G 2 (volume.restrict Ω))
    (x : Fin d → ℝ) : ⟪kP Ω x, nP hG⟫_ℂ = pwFun Ω G x := by
  rw [nP, inner_smul_right, kP_eq,
    inner_clP_toLp (memLp_cP hΩ (continuous_eP x)),
    ← integral_const_mul, pwFun]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce
  rw [map_mul, conj_cP, eP, Complex.conj_conj, mul_assoc, inv_mul_cancel_left₀ (cP_ne_zero hΩ),
    mul_comm, Complex.ofReal_sum]

lemma inner_dP_nP (hΩ : IsBody Ω) {G : (Fin d → ℝ) → ℂ} (hG : MemLp G 2 (volume.restrict Ω))
    (u : Fin d → ℝ) :
    ⟪dP Ω 0 u, nP hG⟫_ℂ = deriv (fun t : ℝ => pwFun Ω G (t • u)) 0 := by
  rw [nP, inner_smul_right, dP_eq,
    inner_clP_toLp (memLp_cP hΩ (continuous_fP 0 u)),
    ← integral_const_mul, deriv_pwFun_line hΩ.compact hG]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  beta_reduce
  rw [map_mul, conj_cP, fP, Complex.conj_conj, mul_assoc, inv_mul_cancel_left₀ (cP_ne_zero hΩ),
    mul_comm, Complex.ofReal_sum]
  simp

lemma exists_nP (hΩ : IsBody Ω) (g : HP Ω) :
    ∃ (G : (Fin d → ℝ) → ℂ) (hG : MemLp G 2 (volume.restrict Ω)), nP hG = g := by
  refine ⟨_, Lp.memLp (cP Ω • g), ?_⟩
  rw [nP, Lp.toLp_coeFn, inv_smul_smul₀ (cP_ne_zero hΩ)]

lemma inner_kP_kP (hΩ : IsBody Ω) (x y : Fin d → ℝ) :
    ⟪kP Ω x, kP Ω y⟫_ℂ = ((volume Ω).toReal : ℂ)⁻¹ * ∫ w in Ω, conj (eP x w) * eP y w :=
  inner_clP_clP hΩ (continuous_eP x) (continuous_eP y)

lemma norm_kP (hΩ : IsBody Ω) (x : Fin d → ℝ) : ‖kP Ω x‖ = 1 := by
  have hv := volR_pos hΩ
  have h1 : ∀ w, conj (eP x w) * eP x w = 1 := fun w => by
    rw [Complex.conj_mul', norm_eP]; simp
  have h : ((‖kP Ω x‖ ^ 2 : ℝ) : ℂ) = 1 := by
    have h2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (kP Ω x)
    rw [inner_kP_kP hΩ] at h2
    simp only [h1] at h2
    rw [setIntegral_const, Measure.real, Complex.real_smul, mul_one,
      inv_mul_cancel₀ (by exact_mod_cast hv.ne')] at h2
    rw [Complex.ofReal_pow]; exact h2.symm
  have h3 : ‖kP Ω x‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (kP Ω x)]

lemma continuous_kP (hΩ : IsBody Ω) : Continuous (kP Ω) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hd : ∀ y, ‖kP Ω y - kP Ω x‖ ^ 2 = ∫ w in Ω, ‖cP Ω * eP y w - cP Ω * eP x w‖ ^ 2 := by
    intro y
    have h1 := memLp_cP hΩ (continuous_eP y)
    have h2 := memLp_cP hΩ (continuous_eP x)
    rw [kP_eq, kP_eq, clP_eq h1, clP_eq h2, ← MemLp.toLp_sub, norm_sq_Lp]
    refine integral_congr_ae ?_
    filter_upwards [(h1.sub h2).coeFn_toLp] with w h
    rw [h]; rfl
  have hc : Continuous fun y => ∫ w in Ω, ‖cP Ω * eP y w - cP Ω * eP x w‖ ^ 2 := by
    refine continuous_parametric_integral_of_continuous ?_ hΩ.compact
    have h1 := continuous_eP_uncurry (d := d)
    have h2 := (continuous_eP x).comp (continuous_snd (X := Fin d → ℝ))
    exact ((continuous_const.mul h1).sub (continuous_const.mul h2)).norm.pow 2
  have h0 := hc.tendsto x
  simp_rw [← hd] at h0
  rw [sub_self, norm_zero, zero_pow two_ne_zero] at h0
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h1 := (Real.continuous_sqrt.tendsto 0).comp h0
  rw [Real.sqrt_zero] at h1
  exact h1.congr fun y => Real.sqrt_sq (norm_nonneg _)

/-! ## Different exponentials are linearly independent on `Ω` -/

/-- The character `w ↦ exp(-2πi w·x)`. -/
def chi (x : Fin d → ℝ) : Multiplicative (Fin d → ℝ) →* ℂ where
  toFun w := eP x w.toAdd
  map_one' := by simp [eP]
  map_mul' v w := by
    simp only [eP, ← map_mul, ← Complex.exp_add, toAdd_mul, Pi.add_apply, add_mul,
      Finset.sum_add_distrib]
    push_cast
    rw [mul_add]

lemma chi_injective : Function.Injective (chi (d := d)) := by
  intro x y h
  by_contra hne
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hne
  have ha' : x a - y a ≠ 0 := sub_ne_zero.2 ha
  have h1 := DFunLike.congr_fun h (Multiplicative.ofAdd (Pi.single a (1 / (2 * (x a - y a)))))
  have hs : ∀ z : Fin d → ℝ, ∑ i, (Pi.single a (1 / (2 * (x a - y a))) : Fin d → ℝ) i * z i =
      1 / (2 * (x a - y a)) * z a := fun z => by
    rw [Finset.sum_eq_single a (fun i _ hi => by simp [hi]) (by simp)]; simp
  change eP x (Pi.single a _) = eP y (Pi.single a _) at h1
  simp only [eP, hs] at h1
  have h2 := (starRingEnd ℂ).injective h1
  rw [← div_eq_one_iff_eq (Complex.exp_ne_zero _), ← Complex.exp_sub] at h2
  have h3 : (2 * Real.pi * Complex.I * ((1 / (2 * (x a - y a)) * x a : ℝ) : ℂ) -
      2 * Real.pi * Complex.I * ((1 / (2 * (x a - y a)) * y a : ℝ) : ℂ)) =
      Real.pi * Complex.I := by
    have h4 : ((x a : ℂ) - y a) ≠ 0 := by exact_mod_cast ha'
    push_cast
    field_simp
  rw [h3, Complex.exp_pi_mul_I] at h2
  norm_num at h2

lemma analyticAt_eP (x w : Fin d → ℝ) : AnalyticAt ℝ (eP x) w := by
  have h : eP x = fun w : Fin d → ℝ =>
      Complex.exp ((∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).smulRight
        (-(2 * Real.pi * Complex.I * (x i : ℂ)))) w) := by
    ext w
    rw [eP, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat,
      ContinuousLinearMap.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Complex.real_smul]
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp (ContinuousLinearMap.analyticAt _ _)

lemma linearIndependent_kP (hΩ : IsBody Ω) {ι : Type*} [Fintype ι] {u : ι → Fin d → ℝ}
    (hu : Function.Injective u) : LinearIndependent ℂ fun i => kP Ω (u i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hli : LinearIndependent ℂ fun i => (chi (u i) : Multiplicative (Fin d → ℝ) → ℂ) :=
    LinearIndependent.comp (linearIndependent_monoidHom (Multiplicative (Fin d → ℝ)) ℂ)
      (fun i => chi (u i)) (chi_injective.comp hu)
  refine Fintype.linearIndependent_iff.1 hli c ?_
  let h : (Fin d → ℝ) → ℂ := fun w => ∑ i, c i * eP (u i) w
  have hcont : Continuous h :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_eP (u i))
  have hz : h = 0 := by
    have hae : h =ᵐ[volume.restrict (interior Ω)] 0 := by
      refine ae_mono (Measure.restrict_mono interior_subset le_rfl) ?_
      have h1 : ∑ i, c i • kP Ω (u i) = clP Ω fun w => cP Ω * h w := by
        have h2 := memLp_cP hΩ hcont
        refine Lp.ext ?_
        rw [clP_eq h2]
        have h3 : ∀ᵐ w ∂(volume.restrict Ω), ∀ i,
            (c i • kP Ω (u i) : HP Ω) w = c i * (cP Ω * eP (u i) w) := by
          refine ae_all_iff.2 fun i => ?_
          have h4 := memLp_cP hΩ (continuous_eP (u i))
          rw [kP_eq, clP_eq h4]
          filter_upwards [Lp.coeFn_smul (c i) (h4.toLp _), h4.coeFn_toLp] with w h5 h6
          rw [h5, Pi.smul_apply, h6, smul_eq_mul]
        filter_upwards [h2.coeFn_toLp, h3, Lp.coeFn_finsetSum Finset.univ
          fun i => c i • kP Ω (u i)] with w h5 h6 h7
        rw [h5, h7, Finset.sum_apply]
        simp only [h6, h, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      have h2 := memLp_cP hΩ hcont
      rw [h1, clP_eq h2] at hc
      have h3 := h2.coeFn_toLp
      rw [hc] at h3
      filter_upwards [h3, Lp.coeFn_zero ℂ 2 (volume.restrict Ω)] with w h4 h5
      rw [h5] at h4
      exact (mul_eq_zero.1 h4.symm).resolve_left (cP_ne_zero hΩ)
    have heq := Measure.eqOn_open_of_ae_eq hae isOpen_interior hcont.continuousOn
      continuousOn_const
    obtain ⟨z, hz⟩ := hΩ.int
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ) (z₀ := z) (fun w _ => ?_)
      (fun w _ => analyticAt_const) ?_
    · exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_eP (u i) w)
    · filter_upwards [isOpen_interior.mem_nhds hz] with w hw using heq hw
  ext w
  have := congrFun hz w.toAdd
  simpa [h, chi] using this

/-! ## The finite spaces in the coordinate `k / ρ` -/

/-- The vector of `HQ (Qf Ω ρ)` with the normalised samples `f (k / ρ)`. -/
def vQ (Ω : Set (Fin d → ℝ)) (ρ : ℝ) (f : (Fin d → ℝ) → ℂ) : HQ (Qf Ω ρ) :=
  WithLp.toLp 2 fun k => ((√((Qf Ω ρ).card : ℝ))⁻¹ : ℂ) * f fun a => (k.1 a : ℝ) / ρ

lemma chr_coe_div (k : Fin d → ℤ) (x : Fin d → ℝ) (ρ : ℝ) :
    chr k (fun a => ((x a / ρ : ℝ) : UnitAddCircle)) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, (k i : ℝ) / ρ * x i : ℝ) : ℂ)) := by
  simp only [chr, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma kv_eq_vQ (Ω : Set (Fin d → ℝ)) (ρ : ℝ) (x : Fin d → ℝ) :
    kv (Qf Ω ρ) (fun a => ((x a / ρ : ℝ) : UnitAddCircle)) = vQ Ω ρ (eP x) := by
  ext k
  simp only [kv, vQ, chr_coe_div, eP]

lemma dv_eq_vQ (Ω : Set (Fin d → ℝ)) (ρ : ℝ) (u : Fin d → ℝ) :
    dv (Qf Ω ρ) ρ 0 u = vQ Ω ρ (fP 0 u) := by
  ext k
  simp only [dv, vQ, chr_zero, fP, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    Complex.ofReal_zero, Complex.exp_zero, div_mul_eq_mul_div]

lemma inner_vQ (Ω : Set (Fin d → ℝ)) (ρ : ℝ) (f g : (Fin d → ℝ) → ℂ) :
    ⟪vQ Ω ρ f, vQ Ω ρ g⟫_ℂ = (pc Ω ρ : ℂ)⁻¹ * ∑ k ∈ Qf Ω ρ,
      conj (f fun a => (k a : ℝ) / ρ) * g fun a => (k a : ℝ) / ρ := by
  have h : ((√((Qf Ω ρ).card : ℝ))⁻¹ : ℂ) * ((√((Qf Ω ρ).card : ℝ))⁻¹ : ℂ) =
      (pc Ω ρ : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
      Complex.ofReal_natCast, pc]
  rw [PiLp.inner_apply, ← h, Finset.mul_sum, ← Finset.sum_coe_sort (Qf Ω ρ)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [vQ, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal]
  ring

lemma tendsto_inner_vQ (hΩ : IsBody Ω) {f g : (Fin d → ℝ) → ℂ} (hf : Continuous f)
    (hg : Continuous g) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun j => ⟪vQ Ω (ρ j) f, vQ Ω (ρ j) g⟫_ℂ) atTop
      (𝓝 ⟪clP Ω fun w => cP Ω * f w, clP Ω fun w => cP Ω * g w⟫_ℂ) := by
  rw [inner_clP_clP hΩ hf hg]
  simp_rw [inner_vQ]
  exact tendsto_mean_Qf hΩ ((Complex.continuous_conj.comp hf).mul hg) hρ

/-- Projections of sampled vectors converge, the core of (11.1). -/
lemma tendsto_proj_vQ (hΩ : IsBody Ω) {ι : Type*} [Fintype ι] {u : ι → Fin d → ℝ}
    (hu : Function.Injective u) {f g : (Fin d → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g)
    {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun j => ⟪(van (range fun i => vQ Ω (ρ j) (eP (u i)))).starProjection (vQ Ω (ρ j) f),
      (van (range fun i => vQ Ω (ρ j) (eP (u i)))).starProjection (vQ Ω (ρ j) g)⟫_ℂ) atTop
      (𝓝 ⟪(van (range fun i => kP Ω (u i))).starProjection (clP Ω fun w => cP Ω * f w),
        (van (range fun i => kP Ω (u i))).starProjection (clP Ω fun w => cP Ω * g w)⟫_ℂ) :=
  tendsto_inner_proj (v := fun j i => vQ Ω (ρ j) (eP (u i))) (v' := fun i => kP Ω (u i))
    (w := fun j => vQ Ω (ρ j) f) (z := fun j => vQ Ω (ρ j) g)
    (fun _ _ => tendsto_inner_vQ hΩ (continuous_eP _) (continuous_eP _) hρ)
    (fun _ => tendsto_inner_vQ hΩ hf (continuous_eP _) hρ)
    (fun _ => tendsto_inner_vQ hΩ (continuous_eP _) hg hρ)
    (tendsto_inner_vQ hΩ hf hg hρ) (linearIndependent_kP hΩ hu)

end KernelLimit

open KernelLimit

/-! ## The statement's suprema as residuals -/

/-- `pwValSup Ω Λ` is the residual of evaluation at `0`. -/
theorem pwValSup_eq (hΩ : IsBody Ω) (Λ : Set (Fin d → ℝ)) : pwValSup Ω Λ = wP Ω Λ 0 := by
  rw [wP, ← sSup_eq_resid, pwValSup]
  congr 1
  ext r
  constructor
  · rintro ⟨G, hG, h1, h2, rfl⟩
    refine ⟨nP hG, mem_van.2 ?_, by rwa [norm_nP_sq hΩ], by rw [inner_kP_nP hΩ]⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [inner_kP_nP hΩ, h2 x hx]
  · rintro ⟨g, hg, h1, rfl⟩
    obtain ⟨G, hG, rfl⟩ := exists_nP hΩ g
    refine ⟨G, hG, by rwa [← norm_nP_sq hΩ hG], fun x hx => ?_, by rw [inner_kP_nP hΩ]⟩
    rw [← inner_kP_nP hΩ hG]
    exact mem_van.1 hg _ ⟨x, hx, rfl⟩

/-- `pwGradSup Ω Λ u` is the residual of the derivative vector with respect to `Λ ∪ {0}`. -/
theorem pwGradSup_eq {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) (Λ : Set (Fin 2 → ℝ))
    (u : Fin 2 → ℝ) : pwGradSup Ω Λ u = resid (kP Ω '' insert 0 Λ) (dP Ω 0 u) := by
  rw [← sSup_eq_resid, pwGradSup]
  congr 1
  ext r
  constructor
  · rintro ⟨G, hG, h1, h0, h2, rfl⟩
    refine ⟨nP hG, mem_van.2 ?_, by rwa [norm_nP_sq hΩ], by rw [inner_dP_nP hΩ]⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [inner_kP_nP hΩ]
    rcases hx with rfl | hx
    exacts [h0, h2 x hx]
  · rintro ⟨g, hg, h1, rfl⟩
    obtain ⟨G, hG, rfl⟩ := exists_nP hΩ g
    have h : ∀ x ∈ insert 0 Λ, pwFun Ω G x = 0 := fun x hx => by
      rw [← inner_kP_nP hΩ hG]
      exact mem_van.1 hg _ ⟨x, hx, rfl⟩
    exact ⟨G, hG, by rwa [← norm_nP_sq hΩ hG], h 0 (mem_insert _ _),
      fun x hx => h x (mem_insert_of_mem _ hx), by rw [inner_dP_nP hΩ]⟩

lemma dP_eq_sum {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) (u : Fin 2 → ℝ) :
    dP Ω 0 u = ∑ i, (u i : ℂ) • dP Ω 0 (stdE i) := by
  have hm : ∀ v, MemLp (fun w => cP Ω * fP 0 v w) 2 (volume.restrict Ω) := fun v =>
    memLp_cP hΩ (continuous_fP 0 v)
  rw [Fin.sum_univ_two, dP_eq, dP_eq, dP_eq, clP_eq (hm _), clP_eq (hm _), clP_eq (hm _),
    ← MemLp.toLp_const_smul, ← MemLp.toLp_const_smul, ← MemLp.toLp_add]
  congr 1
  ext w
  simp [fP, stdE, Pi.single_apply]
  ring

lemma gP_quad {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) (Λ : Set (Fin 2 → ℝ)) (u : Fin 2 → ℝ) :
    ∑ i, ∑ j, u i * gP Ω Λ i j * u j = pwGradSup Ω Λ u := by
  rw [gP, gradForm_apply_quad, pwGradSup_eq hΩ, dP_eq_sum hΩ u]

lemma gP_symm (Ω : Set (Fin 2 → ℝ)) (Λ : Set (Fin 2 → ℝ)) (i j : Fin 2) :
    gP Ω Λ i j = gP Ω Λ j i := by
  simp only [gP, gradForm, Matrix.of_apply]
  rw [← inner_conj_symm, Complex.conj_re]

/-- `pwGradMatrix Ω Λ` is the gradient form of the limit space. -/
theorem pwGradMatrix_eq {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) (Λ : Set (Fin 2 → ℝ)) :
    pwGradMatrix Ω Λ = gP Ω Λ := by
  have h0 := gP_quad hΩ Λ ![1, 0]
  have h1 := gP_quad hΩ Λ ![0, 1]
  have h2 := gP_quad hΩ Λ ![1, 1]
  have he : (![1, 0] + ![0, 1] : Fin 2 → ℝ) = ![1, 1] := by ext i; fin_cases i <;> simp
  have hs := gP_symm Ω Λ 1 0
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
  ext i j
  simp only [pwGradMatrix, he]
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- `pwValSup` takes values in `[0, 1]`. -/
lemma pwValSup_mem_Icc (hΩ : IsBody Ω) (Λ : Set (Fin d → ℝ)) :
    pwValSup Ω Λ ∈ Set.Icc (0 : ℝ) 1 := by
  rw [pwValSup_eq hΩ]
  exact ⟨resid_nonneg _ _, (resid_le _ _).trans (by rw [norm_kP hΩ, one_pow])⟩

/-- `pwGradMatrix` is positive semidefinite and represents `pwGradSup`. -/
lemma pwGradMatrix_posSemidef_and_represents {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω)
    (Λ : Set (Fin 2 → ℝ)) :
    (pwGradMatrix Ω Λ).PosSemidef ∧
    ∀ u : Fin 2 → ℝ, (∑ i : Fin 2, ∑ j : Fin 2, u i * pwGradMatrix Ω Λ i j * u j) =
      pwGradSup Ω Λ u := by
  rw [pwGradMatrix_eq hΩ]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_, gP_quad hΩ Λ⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact gP_symm _ _ _ _
  · have h : star u ⬝ᵥ (gP Ω Λ).mulVec u = ∑ i, ∑ j, u i * gP Ω Λ i j * u j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, mul_assoc]
    rw [h, gP_quad hΩ, pwGradSup_eq hΩ]
    exact resid_nonneg _ _

/-- `pwGradSup Ω Λ u ≤ 4π² uᵀ M u` with the second moment matrix `M`. -/
lemma pwGradSup_le_four_pi_sq_secondMoment {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω)
    (Λ : Set (Fin 2 → ℝ)) (u : Fin 2 → ℝ) :
    pwGradSup Ω Λ u ≤ 4 * Real.pi ^ 2 * (star u ⬝ᵥ (secondMomentMatrix Ω).mulVec u) := by
  rw [pwGradSup_eq hΩ, secondMomentMatrix_quad hΩ.compact]
  refine (resid_le _ _).trans_eq ?_
  have h1 := inner_clP_clP hΩ (continuous_fP 0 u) (continuous_fP 0 u)
  rw [← dP_eq, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ∀ w : Fin 2 → ℝ, conj (fP 0 u w) * fP 0 u w =
      ((4 * Real.pi ^ 2 * (∑ i, u i * w i) ^ 2 : ℝ) : ℂ) := fun w => by
    have h3 : ‖fP 0 u w‖ = 2 * Real.pi * |∑ i, u i * w i| := by
      simp only [fP, RCLike.norm_conj, norm_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
        Complex.ofReal_zero, Complex.exp_zero, norm_one, mul_one, Complex.norm_real,
        Complex.norm_I, Complex.norm_ofNat, Real.norm_of_nonneg Real.pi_pos.le, Real.norm_eq_abs]
      simp_rw [mul_comm]
    rw [Complex.conj_mul', h3, ← Complex.ofReal_pow, mul_pow, sq_abs]
    norm_num [mul_pow]
  simp only [h2] at h1
  rw [integral_complex_ofReal, integral_const_mul] at h1
  have h4 : ‖dP Ω 0 u‖ ^ 2 =
      (volume Ω).toReal⁻¹ * (4 * Real.pi ^ 2 * ∫ w in Ω, (∑ i, u i * w i) ^ 2) := by
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_inv]
    exact h1
  rw [h4]; ring

/-! ## Convergence of the residuals -/

/-- For fixed distinct points the residuals converge. -/
theorem tendsto_wT (hΩ : IsBody Ω) {k : ℕ} {u : Fin k → Fin d → ℝ} (hu : Function.Injective u)
    (x : Fin d → ℝ) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun j => wT (Qf Ω (ρ j)) (range fun i a => ((u i a / ρ j : ℝ) : UnitAddCircle))
      (fun a => ((x a / ρ j : ℝ) : UnitAddCircle))) atTop (𝓝 (wP Ω (range u) x)) := by
  have h := (Complex.continuous_re.tendsto _).comp
    (tendsto_proj_vQ hΩ hu (continuous_eP x) (continuous_eP x) hρ)
  rw [← kP_eq, ← resid_eq_re_inner] at h
  rw [wP, ← range_comp]
  refine h.congr fun j => ?_
  rw [Function.comp_apply, ← resid_eq_re_inner, wT, ← range_comp, kv_eq_vQ]
  congr 2
  ext i : 1
  exact (kv_eq_vQ Ω (ρ j) (u i)).symm

/-- For fixed distinct nonzero points the gradient forms converge. -/
theorem tendsto_gT {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) {k : ℕ} {u : Fin k → Fin 2 → ℝ}
    (hu : Function.Injective u) (hu0 : ∀ i, u i ≠ 0) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun j => gT stdE (Qf Ω (ρ j)) (ρ j)
      (range fun i a => ((u i a / ρ j : ℝ) : UnitAddCircle)) 0) atTop (𝓝 (gP Ω (range u))) := by
  let u' : Option (Fin k) → Fin 2 → ℝ := fun o => o.elim 0 u
  have hu' : Function.Injective u' := by
    rintro (_ | i) (_ | l) h
    · rfl
    · exact absurd h.symm (hu0 l)
    · exact absurd h (hu0 i)
    · exact congrArg some (hu h)
  have hr : ∀ {β : Type} (φ : (Fin 2 → ℝ) → β), range (fun o => φ (u' o)) =
      insert (φ 0) (range fun i => φ (u i)) := fun φ => by
    ext y
    constructor
    · rintro ⟨_ | i, rfl⟩
      exacts [mem_insert _ _, mem_insert_of_mem _ ⟨i, rfl⟩]
    · rintro (rfl | ⟨i, rfl⟩)
      exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun l => ?_
  have h := (Complex.continuous_re.tendsto _).comp
    (tendsto_proj_vQ hΩ hu' (continuous_fP 0 (stdE i)) (continuous_fP 0 (stdE l)) hρ)
  have hP : (range fun o => kP Ω (u' o)) = kP Ω '' insert 0 (range u) := by
    rw [hr, image_insert_eq, ← range_comp]; rfl
  rw [hP] at h
  refine h.congr fun j => ?_
  have hQ : (range fun o => vQ Ω (ρ j) (eP (u' o))) = kv (Qf Ω (ρ j)) ''
      insert 0 (range fun i a => ((u i a / ρ j : ℝ) : UnitAddCircle)) := by
    simp_rw [← kv_eq_vQ]
    rw [hr fun x => kv (Qf Ω (ρ j)) fun a => ((x a / ρ j : ℝ) : UnitAddCircle), image_insert_eq,
      ← range_comp]
    congr 2
    ext a; simp
  rw [Function.comp_apply, hQ, ← dv_eq_vQ, ← dv_eq_vQ]
  rfl

end

end RandomNodeTrigonometricInterpolationHasSecond
