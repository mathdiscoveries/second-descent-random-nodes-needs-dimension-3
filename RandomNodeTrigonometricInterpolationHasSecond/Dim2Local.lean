/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Quad
public import RandomNodeTrigonometricInterpolationHasSecond.PoissonLimit
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Taylor expansion of evaluation vectors and lifts from the torus (Sections 13 and 14)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- The point of the torus with rescaled coordinate `u`. -/
def toT (ρ : ℝ) (u : Fin d → ℝ) : Tor d := fun a => ((u a / ρ : ℝ) : UnitAddCircle)

lemma continuous_toT (ρ : ℝ) : Continuous (toT ρ : (Fin d → ℝ) → Tor d) :=
  continuous_pi fun a => (AddCircle.continuous_mk' 1).comp
    (show Continuous fun u : Fin d → ℝ => u a / ρ by fun_prop)

lemma chr_toT (k : Fin d → ℤ) (ρ : ℝ) (u : Fin d → ℝ) :
    chr k (toT ρ u) =
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ a, (k a : ℝ) * u a / ρ : ℝ) : ℂ)) := by
  simp only [chr, toT, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma norm_exp_taylor (θ : ℝ) :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1 - Complex.I * (θ : ℂ)‖ ≤ 2 * θ ^ 2 := by
  have hn : ‖Complex.I * (θ : ℂ)‖ = |θ| := by simp
  rcases le_total |θ| 1 with h | h
  · refine (Complex.norm_exp_sub_one_sub_id_le (by rwa [hn])).trans ?_
    rw [hn, sq_abs]; nlinarith [sq_nonneg θ]
  · refine (norm_sub_le _ _).trans ?_
    have h1 := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
    rw [Real.norm_eq_abs] at h1
    rw [hn]
    nlinarith [sq_abs θ]

lemma norm_le_of_coord {Q : Finset (Fin d → ℤ)} {g : HQ Q} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ k, ‖g k‖ ≤ (√(Q.card : ℝ))⁻¹ * B) : ‖g‖ ≤ B := by
  rw [← abs_of_nonneg hB, ← abs_of_nonneg (norm_nonneg g), ← sq_le_sq, EuclideanSpace.norm_sq_eq]
  calc ∑ k, ‖g k‖ ^ 2 ≤ ∑ _k : Q, ((√(Q.card : ℝ))⁻¹ * B) ^ 2 :=
        Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (h k) 2
    _ ≤ B ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, mul_pow, inv_pow,
          Real.sq_sqrt (Nat.cast_nonneg _), ← mul_assoc]
        rcases Nat.eq_zero_or_pos Q.card with h0 | h0
        · rw [h0]; simpa using sq_nonneg B
        · rw [mul_inv_cancel₀ (Nat.cast_pos.2 h0).ne', one_mul]

/-- Bound for the phases of the frequencies in the band `ρ`. -/
lemma phase_bound (hΩ : IsBody Ω) : ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ k ∈ Qf Ω ρ,
    ∀ u : Fin d → ℝ, |2 * Real.pi * ∑ a, (k a : ℝ) * u a / ρ| ≤ C * ‖u‖ := by
  obtain ⟨r, hr⟩ := hΩ.compact.isBounded.subset_closedBall (0 : Fin d → ℝ)
  refine ⟨2 * Real.pi * (d * max r 0) + 1, by positivity, fun ρ hρ k hk u => ?_⟩
  obtain ⟨w, hw, hkw⟩ := (mem_Qf hΩ).1 hk
  have hk' : ∀ a, (k a : ℝ) = ρ * w a := fun a => (congrFun hkw a).symm
  have hwr : ∀ a, |w a| ≤ max r 0 := fun a =>
    ((norm_le_pi_norm w a).trans (mem_closedBall_zero_iff.1 (hr hw))).trans (le_max_left _ _)
  have h1 : |∑ a, (k a : ℝ) * u a / ρ| ≤ d * max r 0 * ‖u‖ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _a : Fin d, max r 0 * ‖u‖ := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hk', show ρ * w a * u a / ρ = w a * u a by field_simp, abs_mul]
          exact mul_le_mul (hwr a) (norm_le_pi_norm u a) (abs_nonneg _) (le_max_right _ _)
      _ = _ := by simp; ring
  rw [abs_mul, abs_of_pos Real.two_pi_pos]
  have := mul_le_mul_of_nonneg_left h1 Real.two_pi_pos.le
  nlinarith [norm_nonneg u]

/-- Taylor expansion of the evaluation vectors, and the size of the derivative vectors. -/
lemma taylor_kv (hΩ : IsBody Ω) : ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ∀ (x : Tor d) (u : Fin d → ℝ),
    ‖dv (Qf Ω ρ) ρ x u‖ ≤ C * ‖u‖ ∧
    ‖kv (Qf Ω ρ) (x + toT ρ u) - (kv (Qf Ω ρ) x + dv (Qf Ω ρ) ρ x u)‖ ≤ C * ‖u‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := phase_bound hΩ
  refine ⟨C + 2 * C ^ 2, by positivity, fun ρ hρ x u => ⟨?_, ?_⟩⟩
  · refine (norm_le_of_coord (B := C * ‖u‖) (by positivity) fun k => ?_).trans (by
      have := norm_nonneg u; nlinarith [sq_nonneg C])
    simp only [dv, norm_mul, RCLike.norm_conj, norm_chr, mul_one, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_I, Complex.norm_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := h ρ hρ k.1 k.2 u
    rwa [abs_mul, abs_mul, abs_two] at this
  · refine (norm_le_of_coord (B := 2 * (C * ‖u‖) ^ 2) (by positivity) fun k => ?_).trans (by
      have := norm_nonneg u; nlinarith [sq_nonneg ‖u‖])
    have h1 : (kv (Qf Ω ρ) (x + toT ρ u) - (kv (Qf Ω ρ) x + dv (Qf Ω ρ) ρ x u)) k =
        ((√((Qf Ω ρ).card : ℝ))⁻¹ : ℂ) * conj (chr k x *
          (Complex.exp (Complex.I * ((2 * Real.pi * ∑ a, (k.1 a : ℝ) * u a / ρ : ℝ) : ℂ)) - 1 -
            Complex.I * ((2 * Real.pi * ∑ a, (k.1 a : ℝ) * u a / ρ : ℝ) : ℂ))) := by
      rw [← chr_toT]
      simp only [PiLp.sub_apply, PiLp.add_apply, kv, dv, chr_add]
      simp only [map_mul, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast
      ring
    rw [h1, norm_mul, RCLike.norm_conj, norm_mul, norm_chr, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((norm_exp_taylor _).trans ?_) (by positivity)
    have := pow_le_pow_left₀ (abs_nonneg _) (h ρ hρ k.1 k.2 u) 2
    rw [sq_abs] at this
    linarith

lemma dv_eq_sum (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (x : Tor 2) (u : Fin 2 → ℝ) :
    dv Q ρ x u = (u 0 : ℂ) • dv Q ρ x (stdE 0) + (u 1 : ℂ) • dv Q ρ x (stdE 1) := by
  ext k
  simp only [dv, stdE, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_two,
    Pi.single_apply]
  simp
  ring

/-! ## Translation -/

section iso

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma resid_image_le (U : H →ₗᵢ[ℂ] H) (A : Set H) (v : H) : resid (U '' A) (U v) ≤ resid A v := by
  refine le_of_forall_gt fun t ht => ?_
  obtain ⟨u, hu, hlt⟩ := exists_span_of_resid_lt ht
  refine (resid_le_norm_sub_sq (u := U u) _ ?_).trans_lt ?_
  · have := Submodule.mem_map_of_mem (f := U.toLinearMap) hu
    rwa [Submodule.map_span] at this
  · rw [← map_sub, LinearIsometry.norm_map]; exact hlt

/-- A vector of the span does not change the residual. -/
lemma resid_add_of_mem {A : Set H} {v : H} (hv : v ∈ A) (w : H) :
    resid A (v + w) = resid A w := by
  have h : (van A).starProjection v = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2
      (Submodule.le_orthogonal_orthogonal _ (Submodule.subset_span hv))
  rw [resid, map_add, h, zero_add, resid]

end iso

lemma shiftIso_neg (Q : Finset (Fin d → ℤ)) (z : Tor d) (g : HQ Q) :
    shiftIso Q (-z) (shiftIso Q z g) = g := by
  ext k
  simp only [shiftIso, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← mul_assoc, ← chr_add, neg_add_cancel, chr_zero, one_mul]

lemma resid_shift (Q : Finset (Fin d → ℤ)) (z : Tor d) (A : Set (HQ Q)) (v : HQ Q) :
    resid (shiftIso Q z '' A) (shiftIso Q z v) = resid A v := by
  refine le_antisymm (resid_image_le _ _ _) ?_
  have h := resid_image_le (shiftIso Q (-z)) (shiftIso Q z '' A) (shiftIso Q z v)
  rw [image_image, shiftIso_neg] at h
  simpa only [shiftIso_neg, image_id'] using h

lemma shiftIso_dv (Q : Finset (Fin d → ℤ)) (ρ : ℝ) (z x : Tor d) (u : Fin d → ℝ) :
    shiftIso Q z (dv Q ρ x u) = dv Q ρ (x - z) u := by
  ext k
  simp only [shiftIso, dv, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  rw [chr_sub]
  simp only [map_mul, Complex.conj_conj]
  ring

lemma gradForm_congr {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {A : Set H} {B : Set H'} {D : Fin 2 → H} {E : Fin 2 → H'}
    (h0 : resid A (D 0) = resid B (E 0)) (h1 : resid A (D 1) = resid B (E 1))
    (h2 : resid A (D 0 + D 1) = resid B (E 0 + E 1)) : gradForm A D = gradForm B E := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, gradForm_symm, gradForm_diag_zero,
      gradForm_diag_one, gradForm_offdiag, h0, h1, h2]

/-- Translation invariance of the gradient form. -/
lemma gT_sub_right (Q : Finset (Fin 2 → ℤ)) (ρ : ℝ) (S : Set (Tor 2)) (y z : Tor 2) :
    gT stdE Q ρ ((fun x => x - z) '' S) (y - z) = gT stdE Q ρ S y := by
  have hset : kv Q '' insert (y - z) ((fun x => x - z) '' S) =
      shiftIso Q z '' (kv Q '' insert y S) := by
    rw [← image_insert_eq (f := fun x => x - z), image_image, image_image]
    exact image_congr fun a _ => (shiftIso_kv Q z a).symm
  unfold gT
  rw [hset]
  apply gradForm_congr
  · rw [← shiftIso_dv, resid_shift]
  · rw [← shiftIso_dv, resid_shift]
  · rw [← shiftIso_dv, ← shiftIso_dv, ← map_add, resid_shift]

/-! ## Lifts -/

lemma coe_repC (t : UnitAddCircle) : ((repC t : ℝ) : UnitAddCircle) = t := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact (AddCircle.equivIco (1 : ℝ) (-(1 / 2))).symm_apply_apply t

lemma repC_mem (t : UnitAddCircle) : repC t ∈ Ico (-(1 / 2) : ℝ) (1 / 2) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h := (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) t).2
  have e : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by norm_num
  exact ⟨h.1, h.2.trans_eq e⟩

lemma repC_coe {r : ℝ} (hr : r ∈ Ico (-(1 / 2) : ℝ) (1 / 2)) : repC (r : UnitAddCircle) = r := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have e : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by norm_num
  exact congrArg Subtype.val
    ((AddCircle.equivIco (1 : ℝ) (-(1 / 2))).apply_symm_apply ⟨r, hr.1, hr.2.trans_eq e.symm⟩)

lemma norm_eq_abs_repC (t : UnitAddCircle) : ‖t‖ = |repC t| := by
  have h := repC_mem t
  conv_lhs => rw [← coe_repC t]
  rw [AddCircle.norm_coe_eq_abs_iff (p := 1) one_ne_zero, abs_one]
  exact abs_le.2 ⟨h.1, h.2.le⟩

lemma measurePreserving_repC :
    MeasurePreserving repC volume (volume.restrict (Ico (-(1 / 2) : ℝ) (1 / 2))) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have hm : Measurable repC :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) (-(1 / 2))).measurable
  have h1 := (UnitAddCircle.measurePreserving_mk (-(1 / 2))).map_eq
  have e : (-(1 / 2) + 1 : ℝ) = 1 / 2 := by norm_num
  rw [e, ← Measure.restrict_congr_set Ico_ae_eq_Ioc] at h1
  refine ⟨hm, ?_⟩
  rw [← h1, Measure.map_map hm (show Measurable ((↑) : ℝ → UnitAddCircle) from AddCircle.measurable_mk')]
  conv_rhs => rw [← Measure.map_id (μ := volume.restrict (Ico (-(1 / 2) : ℝ) (1 / 2)))]
  refine Measure.map_congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with r hr
  exact repC_coe hr

lemma measurable_repC : Measurable repC := measurePreserving_repC.measurable

lemma measurable_liftR (ρ : ℝ) : Measurable (liftR ρ : Tor d → Fin d → ℝ) :=
  measurable_pi_iff.2 fun a =>
    (measurable_repC.comp (measurable_pi_apply a : Measurable fun t : Tor d => t a)).const_mul ρ

/-- The fundamental box `[-ρ/2, ρ/2)^d`. -/
def fbox (d : ℕ) (ρ : ℝ) : Set (Fin d → ℝ) := Set.pi univ fun _ => Ico (-(ρ / 2)) (ρ / 2)

lemma mem_fbox {ρ : ℝ} {u : Fin d → ℝ} : u ∈ fbox d ρ ↔ ∀ a, u a ∈ Ico (-(ρ / 2)) (ρ / 2) := by
  simp [fbox, Set.mem_pi]

lemma mem_fbox_of_norm {ρ : ℝ} {u : Fin d → ℝ} (h : ‖u‖ < ρ / 2) : u ∈ fbox d ρ :=
  mem_fbox.2 fun a => by
    have := abs_lt.1 (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm u a)).trans_lt h)
    exact ⟨this.1.le, this.2⟩

/-- Law of the rescaled lift of a uniform point. -/
lemma map_liftR {ρ : ℝ} (hρ : 0 < ρ) :
    Measure.map (liftR ρ : Tor d → Fin d → ℝ) volume =
      ENNReal.ofReal ((ρ ^ d)⁻¹) • volume.restrict (fbox d ρ) := by
  have h1 : MeasurePreserving (fun (t : Tor d) a => repC (t a)) volume
      (volume.restrict (fbox d 1)) := by
    have := measurePreserving_pi (fun _ : Fin d => (volume : Measure UnitAddCircle))
      (fun _ => volume.restrict (Ico (-(1 / 2) : ℝ) (1 / 2))) fun _ => measurePreserving_repC
    rw [← Measure.restrict_pi_pi] at this
    exact this
  refine Measure.ext fun B hB => ?_
  have h2 : (liftR ρ : Tor d → Fin d → ℝ) ⁻¹' B =
      (fun (t : Tor d) a => repC (t a)) ⁻¹' ((fun x => ρ • x) ⁻¹' B) := rfl
  have h3 : (fun x : Fin d → ℝ => ρ • x) ⁻¹' B ∩ fbox d 1 =
      (fun x : Fin d → ℝ => ρ • x) ⁻¹' (B ∩ fbox d ρ) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_fbox, mem_Ico, Pi.smul_apply, smul_eq_mul]
    refine and_congr_right fun _ => forall_congr' fun a => ?_
    constructor
    · rintro ⟨h, h'⟩; constructor <;> nlinarith
    · rintro ⟨h, h'⟩
      constructor
      · have : ρ * (-(1 / 2)) ≤ ρ * x a := by linarith
        exact le_of_mul_le_mul_left this hρ
      · have : ρ * x a < ρ * (1 / 2) := by linarith
        exact lt_of_mul_lt_mul_left this hρ.le
  have hsm : Measurable fun x : Fin d → ℝ => ρ • x := measurable_const_smul ρ
  rw [Measure.map_apply (measurable_liftR ρ) hB, h2,
    h1.measure_preimage (hsm hB).nullMeasurableSet, Measure.restrict_apply (hsm hB), h3,
    Measure.addHaar_preimage_smul _ hρ.ne', Module.finrank_fin_fun, Measure.smul_apply,
    Measure.restrict_apply hB, smul_eq_mul, abs_of_pos (by positivity)]

lemma toT_liftR {ρ : ℝ} (hρ : ρ ≠ 0) (t : Tor d) : toT ρ (liftR ρ t) = t := by
  ext a
  simp only [toT, liftR]
  rw [mul_div_cancel_left₀ _ hρ, coe_repC]

lemma liftR_toT {ρ : ℝ} (hρ : 0 < ρ) {u : Fin d → ℝ}
    (hu : ∀ a, u a ∈ Ico (-(ρ / 2)) (ρ / 2)) : liftR ρ (toT ρ u) = u := by
  ext a
  have h := hu a
  simp only [toT, liftR]
  rw [repC_coe, mul_div_cancel₀ _ hρ.ne']
  constructor
  · rw [le_div_iff₀ hρ]; linarith [h.1]
  · rw [div_lt_iff₀ hρ]; linarith [h.2]

lemma norm_liftR {ρ : ℝ} (hρ : 0 ≤ ρ) (t : Tor d) : ‖liftR ρ t‖ = ρ * ‖t‖ := by
  have h : liftR ρ t = ρ • fun a => repC (t a) := rfl
  rw [h, norm_smul, Real.norm_of_nonneg hρ]
  congr 1
  simp only [Pi.norm_def, nnnorm, norm_eq_abs_repC, Real.norm_eq_abs]

/-- Area on the torus of a small set given in the rescaled lift. -/
lemma volume_liftR {ρ : ℝ} (hρ : 0 < ρ) {B : Set (Fin d → ℝ)} (hB : MeasurableSet B) :
    volume {t : Tor d | liftR ρ t ∈ B} ≤ ENNReal.ofReal ((ρ ^ d)⁻¹) * volume B ∧
    (B ⊆ fbox d ρ →
      volume {t : Tor d | liftR ρ t ∈ B} = ENNReal.ofReal ((ρ ^ d)⁻¹) * volume B) := by
  have h : volume {t : Tor d | liftR ρ t ∈ B} =
      ENNReal.ofReal ((ρ ^ d)⁻¹) * volume (B ∩ fbox d ρ) := by
    have := Measure.map_apply (μ := (volume : Measure (Tor d))) (measurable_liftR ρ) hB
    rw [map_liftR hρ, Measure.smul_apply, Measure.restrict_apply hB, smul_eq_mul] at this
    exact this.symm
  exact ⟨h.trans_le (by gcongr; exact inter_subset_left), fun hs => by
    rw [h, inter_eq_left.2 hs]⟩

/-- A small shift moves a point with lift in the box of half side `L` to a point with lift in the box
of half side `L + 1`. -/
lemma liftR_sub {ρ : ℝ} {L : ℕ} (hρ : 2 * (L + 1 : ℝ) ≤ ρ) {t v : Tor d}
    (ht : liftR ρ t ∈ boxS d L) (hv : ρ * ‖v‖ ≤ 1 / 2) :
    liftR ρ (t - v) ∈ boxS d (L + 1) := by
  have hρ0 : 0 < ρ := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have h1 : t - v = toT ρ (liftR ρ t - liftR ρ v) := by
    ext a
    simp only [toT, Pi.sub_apply, liftR]
    rw [← mul_sub, mul_div_cancel_left₀ _ hρ0.ne', AddCircle.coe_sub, coe_repC, coe_repC]
  have h2 : ∀ a, |liftR ρ v a| ≤ 1 / 2 := fun a => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ a).trans ((norm_liftR hρ0.le v).trans_le hv)
  have h3 : ∀ a, -(L : ℝ) - 1 / 2 ≤ liftR ρ t a - liftR ρ v a ∧
      liftR ρ t a - liftR ρ v a < L + 1 / 2 := fun a => by
    have := abs_le.1 (h2 a); have := ht a; constructor <;> linarith
  rw [h1, liftR_toT hρ0]
  · intro a; have := h3 a; push_cast; simp only [Pi.sub_apply]; constructor <;> linarith
  · intro a; have := h3 a; simp only [Pi.sub_apply, mem_Ico]; constructor <;> linarith

/-! ## Local configurations -/

/-- The points of `S` in the box of half side `L` around `x`. -/
def locS (ρ : ℝ) (L : ℕ) (S : Set (Tor d)) (x : Tor d) : Set (Tor d) :=
  {s | s ∈ S ∧ liftR ρ (s - x) ∈ boxS d L}

lemma locS_subset (ρ : ℝ) (L : ℕ) (S : Set (Tor d)) (x : Tor d) : locS ρ L S x ⊆ S :=
  fun _ h => h.1

lemma toT_cfg {ρ : ℝ} (hρ : ρ ≠ 0) (L : ℕ) (S : Set (Tor d)) (x : Tor d) :
    toT ρ '' cfg ρ L S x = (fun s => s - x) '' locS ρ L S x := by
  ext t
  constructor
  · rintro ⟨_, ⟨⟨s, hs, rfl⟩, hb⟩, rfl⟩
    exact ⟨s, ⟨hs, hb⟩, (toT_liftR hρ _).symm⟩
  · rintro ⟨s, ⟨hs, hb⟩, rfl⟩
    exact ⟨_, ⟨⟨s, hs, rfl⟩, hb⟩, toT_liftR hρ _⟩

lemma wT_cfg {ρ : ℝ} (hρ : ρ ≠ 0) (Q : Finset (Fin d → ℤ)) (L : ℕ) (S : Set (Tor d)) (x : Tor d) :
    wT Q (toT ρ '' cfg ρ L S x) 0 = wT Q (locS ρ L S x) x := by
  rw [toT_cfg hρ, ← sub_self x, wT_sub_right]

lemma gT_cfg {ρ : ℝ} (hρ : ρ ≠ 0) (Q : Finset (Fin 2 → ℤ)) (L : ℕ) (S : Set (Tor 2)) (x : Tor 2) :
    gT stdE Q ρ (toT ρ '' cfg ρ L S x) 0 = gT stdE Q ρ (locS ρ L S x) x := by
  rw [toT_cfg hρ, ← sub_self x, gT_sub_right]

/-- The quadratic form `u ↦ sup |u·∇f(x)|²` over functions that vanish on `S` and at `x`. -/
def qT (Ω : Set (Fin 2 → ℝ)) (ρ : ℝ) (S : Set (Tor 2)) (x : Tor 2) (u : Fin 2 → ℝ) : ℝ :=
  resid (kv (Qf Ω ρ) '' insert x S) (dv (Qf Ω ρ) ρ x u)

lemma qT_eq (Ω : Set (Fin 2 → ℝ)) (ρ : ℝ) (S : Set (Tor 2)) (x : Tor 2) (u : Fin 2 → ℝ) :
    qT Ω ρ S x u = resid (kv (Qf Ω ρ) '' insert x S)
      ((u 0 : ℂ) • dv (Qf Ω ρ) ρ x (stdE 0) + (u 1 : ℂ) • dv (Qf Ω ρ) ρ x (stdE 1)) := by
  rw [qT, dv_eq_sum]

/-- Taylor's formula for the residual near a point of the set. -/
lemma taylor_wT {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) : ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ →
    (∀ (x : Tor 2) (i : Fin 2), ‖dv (Qf Ω ρ) ρ x (stdE i)‖ ^ 2 ≤ C) ∧
    ∀ (S : Set (Tor 2)) (x v : Tor 2),
      |√(wT (Qf Ω ρ) (insert x S) (x + v)) - √(qT Ω ρ S x (liftR ρ v))| ≤ C * (ρ * ‖v‖) ^ 2 := by
  obtain ⟨C, hC, h⟩ := taylor_kv hΩ
  refine ⟨C + C ^ 2, by positivity, fun ρ hρ => ⟨fun x i => ?_, fun S x v => ?_⟩⟩
  · have h1 := (h ρ hρ x (stdE i)).1
    have h2 : ‖(stdE i : Fin 2 → ℝ)‖ = 1 := by simp [stdE, Pi.norm_single]
    rw [h2, mul_one] at h1
    nlinarith [norm_nonneg (dv (Qf Ω ρ) ρ x (stdE i))]
  · have h1 := (h ρ hρ x (liftR ρ v)).2
    rw [toT_liftR hρ.ne', norm_liftR hρ.le] at h1
    have h2 := abs_sqrt_resid_sub_le (kv (Qf Ω ρ) '' insert x S) (kv (Qf Ω ρ) (x + v))
      (kv (Qf Ω ρ) x + dv (Qf Ω ρ) ρ x (liftR ρ v))
    rw [resid_add_of_mem (mem_image_of_mem _ (mem_insert _ _))] at h2
    exact (h2.trans h1).trans (by nlinarith [sq_nonneg (ρ * ‖v‖), sq_nonneg C])

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
