/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.LinearAlgebra
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The second moment matrix and Plancherel's identity on the frequency body

`secondMomentMatrix Ω` is positive definite, `pwNormSq Ω G = |Ω| ∫_Ω |G|²` for `G ∈ L²(Ω)`, and the
derivative of `pwFun Ω G` along a line through `0` is an integral over `Ω`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set FourierTransform
open scoped Classical ENNReal NNReal Pointwise Matrix

noncomputable section

/-! ## 1. Positive definiteness of `secondMomentMatrix Ω` -/

lemma secondMomentMatrix_quad {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (u : Fin d → ℝ) :
    star u ⬝ᵥ (secondMomentMatrix Ω).mulVec u =
      (volume Ω).toReal⁻¹ * ∫ w in Ω, (∑ i : Fin d, u i * w i) ^ 2 := by
  have hint_ij : ∀ i j : Fin d, IntegrableOn (fun w : Fin d → ℝ => w i * w j) Ω := fun i j =>
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact hc
  simp only [dotProduct, Matrix.mulVec, star_trivial, secondMomentMatrix]
  have hexpand : ∀ w : Fin d → ℝ,
      (∑ i : Fin d, u i * w i) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, (u i * u j) * (w i * w j) := by
    intro w
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hint_ij i j).const_mul (u i * u j)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint_ij i j).const_mul (u i * u j)]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

lemma secondMomentMatrix_posDef {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (secondMomentMatrix Ω).PosDef := by
  have hsym : (secondMomentMatrix Ω).IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, secondMomentMatrix]
    congr 1
    simp_rw [mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsym fun u hu => ?_
  have hvol_pos : 0 < (volume Ω).toReal := volume_body_toReal_pos hc hi
  rw [secondMomentMatrix_quad hc u]
  refine mul_pos (inv_pos.2 hvol_pos) ?_
  obtain ⟨r₀, _, hr₀, _, hball, _⟩ := exists_balls_of_body hc hv hi hs
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hu (funext h)
  let w₀ : Fin d → ℝ := fun i => if i = i₀ then r₀ / 2 else 0
  have hw₀_ball : w₀ ∈ Metric.ball (0 : Fin d → ℝ) r₀ := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr₀]
    intro i
    simp only [w₀]
    split_ifs
    · rw [Real.norm_of_nonneg (by positivity)]; linarith
    · simpa using hr₀
  have hw₀_ne : (∑ i : Fin d, u i * w₀ i) ^ 2 ≠ 0 := by
    have hsum : ∑ i : Fin d, u i * w₀ i = u i₀ * (r₀ / 2) := by
      rw [Finset.sum_eq_single i₀]
      · simp [w₀]
      · intro i _ hi; simp [w₀, hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum]
    exact pow_ne_zero 2 (mul_ne_zero hi₀ (by positivity))
  have hint_sq : IntegrableOn (fun w : Fin d → ℝ => (∑ i : Fin d, u i * w i) ^ 2) Ω :=
    (Continuous.continuousOn (by fun_prop)).integrableOn_compact hc
  have hball_sub : Metric.ball (0 : Fin d → ℝ) r₀ ⊆ Ω := Metric.ball_subset_closedBall.trans hball
  have hpos_ball : 0 < ∫ w in Metric.ball (0 : Fin d → ℝ) r₀, (∑ i : Fin d, u i * w i) ^ 2 := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
      (hint_sq.mono_set hball_sub)).2 ?_
    have hopen : IsOpen ({w : Fin d → ℝ | (∑ i : Fin d, u i * w i) ^ 2 ≠ 0} ∩
        Metric.ball (0 : Fin d → ℝ) r₀) :=
      (isOpen_ne_fun (by fun_prop) continuous_const).inter Metric.isOpen_ball
    exact hopen.measure_pos volume ⟨w₀, hw₀_ne, hw₀_ball⟩
  exact lt_of_lt_of_le hpos_ball
    (setIntegral_mono_set hint_sq (ae_of_all _ fun _ => sq_nonneg _) hball_sub.eventuallyLE)

lemma secondMomentMatrix_det_pos {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    0 < (secondMomentMatrix Ω).det :=
  (secondMomentMatrix_posDef hc hv hi hs).det_pos

/-! ## 2. Plancherel's identity -/

/-- On `L¹ ∩ L²` the inverse Fourier integral represents the inverse Fourier transform of `L²`. -/
lemma fourierInv_toLp_ae {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {f : E → ℂ}
    (hf_memLp2 : MemLp f 2 volume) (hf_int : Integrable f volume) :
    ((𝓕⁻ (hf_memLp2.toLp f) : Lp (α := E) ℂ 2 volume) : E → ℂ) =ᵐ[volume] 𝓕⁻ f := by
  let f₂ : Lp (α := E) ℂ 2 := hf_memLp2.toLp f
  let g₂ : Lp (α := E) ℂ 2 := 𝓕⁻ f₂
  change (g₂ : E → ℂ) =ᵐ[volume] 𝓕⁻ f
  have hdiff_loc : LocallyIntegrable ((g₂ : E → ℂ) - 𝓕⁻ f) volume := by
    have h1 : LocallyIntegrable (g₂ : E → ℂ) volume :=
      (Lp.memLp g₂).locallyIntegrable one_le_two
    have h2 : Continuous (𝓕⁻ f) := by
      have hmem1 : MemLp f 1 volume := memLp_one_iff_integrable.2 hf_int
      have heq : 𝓕⁻ f = (Real.Lp.fourierTransformInv hmem1.toLp : E → ℂ) := by
        rw [Real.Lp.fourierTransformInv_toLp hmem1]
      rw [heq]
      exact (Real.Lp.fourierTransformInv hmem1.toLp).continuous
    exact h1.sub h2.locallyIntegrable
  suffices h0 : ((g₂ : E → ℂ) - 𝓕⁻ f) =ᵐ[volume] 0 by
    filter_upwards [h0] with x hx
    exact sub_eq_zero.1 hx
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hdiff_loc fun φ hφ_smth hφ_cpt => ?_
  let ψ : SchwartzMap E ℂ :=
    (hφ_cpt.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hφ_smth)
  have hψ_eq : ∀ x : E, (φ x : ℝ) • ((g₂ : E → ℂ) x - 𝓕⁻ f x) =
      ψ x * (g₂ : E → ℂ) x - ψ x * 𝓕⁻ f x := by
    intro x
    rw [Complex.real_smul, mul_sub]
    rfl
  refine (integral_congr_ae (ae_of_all _ hψ_eq)).trans ?_
  have hint1 : Integrable (fun x : E => ψ x * (g₂ : E → ℂ) x) volume := by
    have hψ2 : MemLp (ψ : E → ℂ) 2 volume := ψ.memLp 2 volume
    exact hψ2.integrable_mul (Lp.memLp g₂)
  have hint2 : Integrable (fun x : E => ψ x * 𝓕⁻ f x) volume := by
    have hbound : ∀ x : E, ‖𝓕⁻ f x‖ ≤ ∫ v : E, ‖f v‖ := fun x => by
      rw [Real.fourierInv_eq]
      exact (norm_integral_le_integral_norm _).trans_eq (by simp)
    have hcont : Continuous (𝓕⁻ f) := by
      have hmem1 : MemLp f 1 volume := memLp_one_iff_integrable.2 hf_int
      have heq : 𝓕⁻ f = (Real.Lp.fourierTransformInv hmem1.toLp : E → ℂ) := by
        rw [Real.Lp.fourierTransformInv_toLp hmem1]
      rw [heq]
      exact (Real.Lp.fourierTransformInv hmem1.toLp).continuous
    refine (ψ.integrable.norm.const_mul (∫ v : E, ‖f v‖)).mono'
      (ψ.continuous.mul hcont).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
  rw [integral_sub hint1 hint2, sub_eq_zero]
  have hlhs : ∫ x : E, ψ x * (g₂ : E → ℂ) x = ∫ w : E, (𝓕⁻ ψ w) * f w := by
    have h1 : (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2 g₂) ψ =
        ∫ x : E, ψ x * (g₂ : E → ℂ) x := by
      simp [MeasureTheory.Lp.toTemperedDistributionCLM_apply, smul_eq_mul]
    have h2 : (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2 g₂) ψ =
        (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2 f₂) (𝓕⁻ ψ) := by
      have htd := Lp.fourierInv_toTemperedDistribution_eq f₂
      have happ := congrArg (fun T : TemperedDistribution E ℂ => T ψ) htd
      simpa [MeasureTheory.Lp.toTemperedDistributionCLM_apply] using happ.symm
    have h3 : (MeasureTheory.Lp.toTemperedDistributionCLM ℂ volume 2 f₂) (𝓕⁻ ψ) =
        ∫ w : E, (𝓕⁻ ψ w) * f w := by
      simp only [MeasureTheory.Lp.toTemperedDistributionCLM_apply,
        MeasureTheory.Lp.toTemperedDistribution_apply, smul_eq_mul]
      refine integral_congr_ae ?_
      filter_upwards [hf_memLp2.coeFn_toLp] with w hw
      rw [hw]
    rw [← h1, h2, h3]
  have hrhs : ∫ x : E, ψ x * 𝓕⁻ f x = ∫ w : E, (𝓕⁻ ψ w) * f w := by
    have hprod_int : Integrable (fun p : E × E =>
        ψ p.1 * (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 p.1) * Complex.I) * f p.2))
        (volume.prod volume) := by
      have hmeas : AEStronglyMeasurable (fun p : E × E =>
          ψ p.1 * (Complex.exp (↑(2 * Real.pi * inner ℝ p.2 p.1) * Complex.I) * f p.2))
          (volume.prod volume) := by
        have h1 : AEStronglyMeasurable (fun p : E × E =>
            ψ p.1 * Complex.exp (↑(2 * Real.pi * inner ℝ p.2 p.1) * Complex.I))
            (volume.prod volume) :=
          (Continuous.aestronglyMeasurable (by fun_prop))
        have h2 : AEStronglyMeasurable (fun p : E × E => f p.2) (volume.prod volume) :=
          hf_int.aestronglyMeasurable.comp_snd
        have hmul := h1.mul h2
        convert hmul using 1
        ext p; exact (mul_assoc _ _ _).symm
      refine (ψ.integrable.norm.mul_prod hf_int.norm).mono' hmeas (ae_of_all _ fun p => ?_)
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    calc ∫ x : E, ψ x * 𝓕⁻ f x
        = ∫ x : E, ∫ w : E,
            ψ x * (Complex.exp (↑(2 * Real.pi * inner ℝ w x) * Complex.I) * f w) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          beta_reduce
          rw [Real.fourierInv_eq', ← integral_const_mul]
          simp [smul_eq_mul]
      _ = ∫ w : E, ∫ x : E,
            ψ x * (Complex.exp (↑(2 * Real.pi * inner ℝ w x) * Complex.I) * f w) :=
          integral_integral_swap hprod_int
      _ = ∫ w : E, (𝓕⁻ ψ w) * f w := by
          refine integral_congr_ae (ae_of_all _ fun w => ?_)
          beta_reduce
          rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', ← integral_mul_const]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          beta_reduce
          rw [real_inner_comm x w]
          simp only [smul_eq_mul]
          ring
  rw [hlhs, hrhs]

lemma pwFun_eq_fourierInv {d : ℕ} {Ω : Set (Fin d → ℝ)} (hΩ : MeasurableSet Ω)
    (G : (Fin d → ℝ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    pwFun Ω G (WithLp.ofLp x) = 𝓕⁻ (((WithLp.ofLp : EuclideanSpace ℝ (Fin d) → _) ⁻¹' Ω).indicator
      fun v => G (WithLp.ofLp v)) x := by
  have hmp : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  rw [Real.fourierInv_eq', ← hmp.integral_comp (MeasurableEquiv.measurableEmbedding _), pwFun,
    ← integral_indicator hΩ]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  by_cases hw : w ∈ Ω
  · have h1 : (MeasurableEquiv.toLp 2 (Fin d → ℝ)) w ∈
        (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → _) ⁻¹' Ω := hw
    simp only [indicator_of_mem hw, indicator_of_mem h1, smul_eq_mul]
    rw [mul_comm]
    congr 2
    rw [PiLp.inner_apply]
    simp only [MeasurableEquiv.toLp_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have h1 : (MeasurableEquiv.toLp 2 (Fin d → ℝ)) w ∉
        (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → _) ⁻¹' Ω := hw
    exact (indicator_of_notMem hw _).trans
      (by beta_reduce; rw [indicator_of_notMem h1, smul_zero])

lemma norm_sq_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α} (g : Lp ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖(g : α → ℂ) x‖ ^ 2 ∂μ := by
  have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g)
  rw [L2.inner_def] at h
  simp only [inner_self_eq_norm_sq_to_K] at h
  norm_cast at h
  exact h.symm

/-- Plancherel's identity: `∫ |pwFun Ω G|² = ∫_Ω |G|²` for `G ∈ L²(Ω)`. -/
lemma integral_norm_sq_pwFun {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    {G : (Fin d → ℝ) → ℂ} (hG : MemLp G 2 (volume.restrict Ω)) :
    ∫ x : Fin d → ℝ, ‖pwFun Ω G x‖ ^ 2 = ∫ w in Ω, ‖G w‖ ^ 2 := by
  let e : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) := WithLp.ofLp
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin d)
  have hemb : MeasurableEmbedding e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  have hΩ := hc.measurableSet
  have hS : MeasurableSet (e ⁻¹' Ω) := hmp.measurable hΩ
  have hr : MeasurePreserving e (volume.restrict (e ⁻¹' Ω)) (volume.restrict Ω) :=
    hmp.restrict_preimage hΩ
  let f : EuclideanSpace ℝ (Fin d) → ℂ := (e ⁻¹' Ω).indicator fun v => G (e v)
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hc.measure_lt_top⟩
  have hf2 : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict hS.nullMeasurableSet).2 (hG.comp_measurePreserving hr)
  have hf1 : Integrable f volume := memLp_one_iff_integrable.1
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).2
      ((hG.mono_exponent one_le_two).comp_measurePreserving hr))
  have hnorm : ‖𝓕⁻ (hf2.toLp f)‖ = ‖hf2.toLp f‖ :=
    (Lp.fourierTransformₗᵢ (EuclideanSpace ℝ (Fin d)) ℂ).symm.norm_map _
  have h1 : ∫ x : Fin d → ℝ, ‖pwFun Ω G x‖ ^ 2 = ‖𝓕⁻ (hf2.toLp f)‖ ^ 2 := by
    rw [norm_sq_Lp, ← hmp.integral_comp hemb]
    refine integral_congr_ae ?_
    filter_upwards [fourierInv_toLp_ae hf2 hf1] with x hx
    rw [hx, pwFun_eq_fourierInv hΩ G x]
  have h2 : ∫ w in Ω, ‖G w‖ ^ 2 = ‖hf2.toLp f‖ ^ 2 := by
    rw [norm_sq_Lp, ← hmp.setIntegral_preimage_emb hemb, ← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [hf2.coeFn_toLp] with w hw
    rw [hw]
    by_cases h : w ∈ e ⁻¹' Ω <;> simp [f, h]
  rw [h1, h2, hnorm]

lemma pwNormSq_eq_mul_integral_sq {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    {G : (Fin d → ℝ) → ℂ} (hG : MemLp G 2 (volume.restrict Ω)) :
    pwNormSq Ω G = (volume Ω).toReal * ∫ w in Ω, ‖G w‖ ^ 2 := by
  unfold pwNormSq
  rw [integral_norm_sq_pwFun hc hG]

/-! ## 3. Derivative along a line -/

/-- Derivative of `t ↦ pwFun Ω G (t • u)` at `0` equals `∫_Ω G(w) * (2πi (w · u)) dw`. -/
lemma hasDerivAt_pwFun_line {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    {G : (Fin d → ℝ) → ℂ} (hG : MemLp G 2 (volume.restrict Ω)) (u : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => pwFun Ω G (t • u))
      (∫ w in Ω, G w * (2 * Real.pi * Complex.I * ∑ i : Fin d, ((w i * u i : ℝ) : ℂ))) 0 := by
  haveI : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hc.measure_lt_top⟩
  have hG1 : IntegrableOn G Ω := memLp_one_iff_integrable.1 (hG.mono_exponent one_le_two)
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let M : ℝ := 2 * Real.pi * (d : ℝ) * max R 0 * ‖u‖
  have hbound : IntegrableOn (fun w : Fin d → ℝ => M * ‖G w‖) Ω := hG1.norm.const_mul M
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict Ω)
    (F := fun (t : ℝ) (w : Fin d → ℝ) =>
      G w * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((w i * (t * u i) : ℝ) : ℂ)))
    (F' := fun (t : ℝ) (w : Fin d → ℝ) =>
      G w * (Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((w i * (t * u i) : ℝ) : ℂ)) *
        (2 * Real.pi * Complex.I * ∑ i : Fin d, ((w i * u i : ℝ) : ℂ))))
    (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun w => M * ‖G w‖)
    Filter.univ_mem
    (Eventually.of_forall fun t =>
      hG1.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (by
      refine hG1.norm.mono' (hG1.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun w => ?_)
      simp)
    (hG1.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (by
      filter_upwards [ae_restrict_mem hc.measurableSet] with w hw t _
      rw [norm_mul, norm_mul]
      have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I *
          ∑ i : Fin d, ((w i * (t * u i) : ℝ) : ℂ))‖ = 1 := by
        rw [show 2 * ↑Real.pi * Complex.I * ∑ i : Fin d, ((w i * (t * u i) : ℝ) : ℂ) =
          ((2 * Real.pi * ∑ i : Fin d, w i * (t * u i) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hexp1, one_mul, mul_comm ‖G w‖]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have hwnorm : ‖w‖ ≤ max R 0 := by
        have := hR hw; rw [Metric.mem_closedBall, dist_zero_right] at this
        exact this.trans (le_max_left _ _)
      have hsum : ‖∑ i : Fin d, ((w i * u i : ℝ) : ℂ)‖ ≤ (d : ℝ) * max R 0 * ‖u‖ := by
        refine (norm_sum_le _ _).trans ?_
        have hterm : ∀ i : Fin d, ‖((w i * u i : ℝ) : ℂ)‖ ≤ max R 0 * ‖u‖ := fun i => by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((norm_le_pi_norm w i).trans hwnorm) (norm_le_pi_norm u i)
            (abs_nonneg _) (le_max_right R 0)
        calc ∑ i : Fin d, ‖((w i * u i : ℝ) : ℂ)‖
            ≤ ∑ _i : Fin d, max R 0 * ‖u‖ := Finset.sum_le_sum fun i _ => hterm i
          _ = (d : ℝ) * max R 0 * ‖u‖ := by simp [mul_assoc]
      calc ‖(2 : ℂ) * ↑Real.pi * Complex.I * ∑ i : Fin d, ((w i * u i : ℝ) : ℂ)‖
          = 2 * Real.pi * ‖∑ i : Fin d, ((w i * u i : ℝ) : ℂ)‖ := by
            simp [norm_mul, abs_of_pos Real.pi_pos]
        _ ≤ 2 * Real.pi * ((d : ℝ) * max R 0 * ‖u‖) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = M := by simp only [M]; ring)
    hbound
    (by
      filter_upwards [ae_restrict_mem hc.measurableSet] with w _ t _
      have harg : HasDerivAt
          (fun s : ℝ => 2 * Real.pi * Complex.I * ∑ i : Fin d, ((w i * (s * u i) : ℝ) : ℂ))
          (2 * Real.pi * Complex.I * ∑ i : Fin d, ((w i * u i : ℝ) : ℂ)) t := by
        have hsum : HasDerivAt (fun s : ℝ => ∑ i : Fin d, ((w i * (s * u i) : ℝ) : ℂ))
            (∑ i : Fin d, ((w i * u i : ℝ) : ℂ)) t := by
          refine HasDerivAt.fun_sum fun i _ => ?_
          have h1 : HasDerivAt (fun s : ℝ => w i * (s * u i)) (w i * u i) t := by
            have := ((hasDerivAt_id t).mul_const (u i)).const_mul (w i)
            simpa using this
          exact h1.ofReal_comp
        simpa using hsum.const_mul (2 * Real.pi * Complex.I)
      exact harg.cexp.const_mul (G w))
  convert h.2 using 1
  · ext t; unfold pwFun; simp [Pi.smul_apply, smul_eq_mul]
  · refine setIntegral_congr_fun hc.measurableSet fun w _ => by simp

lemma deriv_pwFun_line {d : ℕ} {Ω : Set (Fin d → ℝ)} (hc : IsCompact Ω)
    {G : (Fin d → ℝ) → ℂ} (hG : MemLp G 2 (volume.restrict Ω)) (u : Fin d → ℝ) :
    deriv (fun t : ℝ => pwFun Ω G (t • u)) 0 =
      ∫ w in Ω, G w * (2 * Real.pi * Complex.I * ∑ i : Fin d, ((w i * u i : ℝ) : ℂ)) :=
  (hasDerivAt_pwFun_line hc hG u).deriv


end

end RandomNodeTrigonometricInterpolationHasSecond
