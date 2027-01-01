/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Dimension one: nodes near a node force a small residual (Lemma 24)

The written proof uses the maximum principle for a subharmonic function. Here the zeros are divided
out one at a time by the Schwarz lemma, after the same conformal map of the disc.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Lower

open MeasureTheory Filter Topology Set Metric
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

/-! ## Dividing out zeros in the unit disc -/

lemma one_sub_mul_ne_zero {a : ℝ} (ha : |a| < 1) {w : ℂ} (hw : ‖w‖ < 1) : 1 - (a : ℂ) * w ≠ 0 := by
  intro h
  have h1 : (a : ℂ) * w = 1 := (sub_eq_zero.1 h).symm
  have h2 : ‖(a : ℂ) * w‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [norm_nonneg w, abs_nonneg a]
  rw [h1, norm_one] at h2
  exact lt_irrefl _ h2

/-- For `|a| < 1`, the disc automorphism that exchanges `0` and `a`. -/
def mob (a : ℝ) (w : ℂ) : ℂ := ((a : ℂ) - w) / (1 - (a : ℂ) * w)

lemma norm_mob_lt {a : ℝ} (ha : |a| < 1) {w : ℂ} (hw : ‖w‖ < 1) : ‖mob a w‖ < 1 := by
  have h0 := one_sub_mul_ne_zero ha hw
  rw [mob, norm_div, div_lt_one (norm_pos_iff.2 h0)]
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  have h1 : w.re * w.re + w.im * w.im < 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg w]
  have h2 : a ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg a]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im]
  nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 h2)]

lemma mob_mob {a : ℝ} (ha : |a| < 1) {w : ℂ} (hw : ‖w‖ < 1) : mob a (mob a w) = w := by
  have h0 := one_sub_mul_ne_zero ha hw
  have h1 := one_sub_mul_ne_zero ha (norm_mob_lt ha hw)
  rw [mob, div_eq_iff h1, mob]
  field_simp
  ring

/-- One step of the division by a Blaschke factor. -/
lemma norm_le_mob {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (ball 0 1))
    (h1 : ∀ w ∈ ball (0 : ℂ) 1, ‖F w‖ ≤ 1) {a : ℝ} (ha : |a| < 1) (h0 : F a = 0) {w : ℂ}
    (hw : ‖w‖ < 1) : ‖F w‖ ≤ ‖mob a w‖ := by
  have hd : DifferentiableOn ℂ (mob a) (ball 0 1) := by
    unfold mob
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun v hv => ?_
    exact one_sub_mul_ne_zero ha (mem_ball_zero_iff.1 hv)
  have hm : MapsTo (mob a) (ball 0 1) (ball 0 1) := fun v hv =>
    mem_ball_zero_iff.2 (norm_mob_lt ha (mem_ball_zero_iff.1 hv))
  have h2 := Complex.norm_le_norm_of_mapsTo_ball (f := F ∘ mob a) (R := 1) (hF.comp hd hm)
    (fun v hv => mem_closedBall_zero_iff.2 (h1 _ (hm hv))) (by simp [mob, h0])
    (norm_mob_lt ha hw)
  simpa only [Function.comp_apply, mob_mob ha hw] using h2

lemma norm_zero_le_prod (T : Finset ℝ) : ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) →
    (∀ w ∈ ball (0 : ℂ) 1, ‖F w‖ ≤ 1) → (∀ a ∈ T, |a| < 1 ∧ F a = 0) →
    ‖F 0‖ ≤ ∏ a ∈ T, |a| := by
  induction T using Finset.induction_on with
  | empty => intro F _ h1 _; simpa using h1 0 (by simp)
  | insert a T haT ih =>
    intro F hF h1 h0
    obtain ⟨ha, hFa⟩ := h0 a (Finset.mem_insert_self _ _)
    have hmem : (a : ℂ) ∈ ball (0 : ℂ) 1 := by simpa using ha
    have hnhds : ball (0 : ℂ) 1 ∈ 𝓝 (a : ℂ) := isOpen_ball.mem_nhds hmem
    let G : ℂ → ℂ := fun w => dslope F a w * (1 - (a : ℂ) * w)
    have hG : DifferentiableOn ℂ G (ball 0 1) :=
      ((Complex.differentiableOn_dslope hnhds).2 hF).mul (by fun_prop)
    have hds : ∀ w, (w - a) * dslope F a w = F w := fun w => by
      have := sub_smul_dslope F (a : ℂ) w
      rwa [hFa, sub_zero, smul_eq_mul] at this
    have hG1 : ∀ w ∈ ball (0 : ℂ) 1, w ≠ a → ‖G w‖ ≤ 1 := fun w hw hne => by
      have hw' := mem_ball_zero_iff.1 hw
      have h2 := norm_le_mob hF h1 ha hFa hw'
      have h3 : 0 < ‖w - a‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have h4 : 0 < ‖1 - (a : ℂ) * w‖ := norm_pos_iff.2 (one_sub_mul_ne_zero ha hw')
      rw [← hds w, norm_mul, mob, norm_div, norm_sub_rev (a : ℂ) w, le_div_iff₀ h4, mul_assoc] at h2
      have h5 := le_of_mul_le_mul_left (h2.trans_eq (mul_one _).symm) h3
      simpa only [G, norm_mul] using h5
    have hG2 : ∀ w ∈ ball (0 : ℂ) 1, ‖G w‖ ≤ 1 := fun w hw => by
      rcases eq_or_ne w (a : ℂ) with rfl | hne
      · have hc : Tendsto (fun w => ‖G w‖) (𝓝[≠] (a : ℂ)) (𝓝 ‖G a‖) :=
          ((hG.continuousOn.continuousAt hnhds).norm.tendsto).mono_left nhdsWithin_le_nhds
        refine le_of_tendsto hc ?_
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hnhds] with v hv hv'
        exact hG1 v hv' hv
      · exact hG1 w hw hne
    have h6 := ih G hG hG2 fun b hb => by
      obtain ⟨hb1, hb0⟩ := h0 b (Finset.mem_insert_of_mem hb)
      refine ⟨hb1, ?_⟩
      have hba : (b : ℂ) - a ≠ 0 := by
        rw [sub_ne_zero]; intro h
        exact haT (by rw [← Complex.ofReal_injective h]; exact hb)
      have h7 := hds b
      rw [hb0] at h7
      simp only [G, (mul_eq_zero.1 h7).resolve_left hba, zero_mul]
    have h7 : F 0 = -(a : ℂ) * G 0 := by rw [← hds 0]; simp [G]
    rw [Finset.prod_insert haT, h7, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left h6 (abs_nonneg _)

/-! ## The conformal map onto the slit plane -/

lemma one_add_sq_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 + w ^ 2 ≠ 0 := by
  intro h
  have h1 : w ^ 2 = -1 := by linear_combination h
  have h2 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, h1, norm_neg, norm_one]
  nlinarith [norm_nonneg w]

/-- The inequality `|Im z| ≤ U` of the written proof, with `H = 1`. -/
lemma abs_im_le_re {w : ℂ} (hw : ‖w‖ < 1) :
    |(2 * w / (1 + w ^ 2)).im| ≤ ((1 - w ^ 2) / (1 + w ^ 2)).re := by
  have hD : 0 < Complex.normSq (1 + w ^ 2) := Complex.normSq_pos.2 (one_add_sq_ne_zero hw)
  have h1 : w.re * w.re + w.im * w.im < 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    nlinarith [norm_nonneg w]
  set x := w.re
  set y := w.im
  set D := Complex.normSq (1 + w ^ 2)
  have hre : (w ^ 2).re = x * x - y * y := by rw [sq, Complex.mul_re]
  have him : (w ^ 2).im = 2 * (x * y) := by rw [sq, Complex.mul_im]; ring
  have e1 : (2 * w / (1 + w ^ 2)).im = 2 * y * (1 - (x * x + y * y)) / D := by
    rw [Complex.div_im]
    simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.re_ofNat, Complex.im_ofNat, hre, him]
    change (2 * y + 0 * x) * (1 + (x * x - y * y)) / D - (2 * x - 0 * y) * (0 + 2 * (x * y)) / D = _
    rw [← sub_div]; congr 1; ring
  have e2 : ((1 - w ^ 2) / (1 + w ^ 2)).re =
      (1 + (x * x + y * y)) * (1 - (x * x + y * y)) / D := by
    rw [Complex.div_re]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, hre, him]
    rw [← add_div]; congr 1; ring
  rw [e1, e2, abs_div, abs_of_pos hD]
  refine div_le_div_of_nonneg_right ?_ hD.le
  rw [abs_mul, abs_of_pos (sub_pos.2 h1)]
  refine mul_le_mul_of_nonneg_right ?_ (sub_pos.2 h1).le
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (y - 1), sq_nonneg (y + 1), mul_self_nonneg x]

/-- Preimage in the disc of a point of `(-H, H)`. -/
def pre (H s : ℝ) : ℝ := SignType.sign s * Real.exp (-Real.arcosh (H / |s|))

lemma abs_pre (H : ℝ) {s : ℝ} (hs : 0 < |s|) :
    |pre H s| = Real.exp (-Real.arcosh (H / |s|)) := by
  rw [pre, abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases lt_or_gt_of_ne (abs_pos.1 hs) with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

lemma map_pre {H s : ℝ} (hs : 0 < |s|) (hH : |s| < H) :
    H * (2 * pre H s / (1 + pre H s ^ 2)) = s := by
  set u := Real.arcosh (H / |s|) with hu
  have h1 : 1 ≤ H / |s| := (one_le_div hs).2 hH.le
  have h2 : (Real.exp u + Real.exp (-u)) / 2 = H / |s| := by
    rw [← Real.cosh_eq, hu, Real.cosh_arcosh h1]
  have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have hE := Real.exp_pos (-u)
  have h4 : H * (2 * Real.exp (-u)) = |s| * (1 + Real.exp (-u) ^ 2) := by
    rw [div_eq_div_iff two_ne_zero hs.ne'] at h2
    linear_combination (-Real.exp (-u)) * h2 + |s| * h3
  rcases lt_or_gt_of_ne (abs_pos.1 hs) with h | h
  · have hp : pre H s = -Real.exp (-u) := by simp [pre, sign_neg h, hu]
    rw [abs_of_neg h] at h4
    rw [hp, ← mul_div_assoc, div_eq_iff (by positivity)]
    linear_combination -h4
  · have hp : pre H s = Real.exp (-u) := by simp [pre, sign_pos h, hu]
    rw [abs_of_pos h] at h4
    rw [hp, ← mul_div_assoc, div_eq_iff (by positivity)]
    linear_combination h4

/-- Lemma 24 for an entire function of exponential type. -/
lemma norm_zero_le_of_zeros {f : ℂ → ℂ} (hf : Differentiable ℂ f) {B H : ℝ} (hB : 0 ≤ B)
    (hH : 0 < H) (hb : ∀ z, ‖f z‖ ≤ Real.exp (B * |z.im|)) (T : Finset ℝ)
    (hT : ∀ s ∈ T, 0 < |s| ∧ |s| < H ∧ f s = 0) :
    ‖f 0‖ ≤ Real.exp (B * H - ∑ s ∈ T, Real.arcosh (H / |s|)) := by
  let F : ℂ → ℂ := fun w => Complex.exp (-(B * H : ℝ) * ((1 - w ^ 2) / (1 + w ^ 2))) *
    f (H * (2 * w / (1 + w ^ 2)))
  have hne : ∀ w ∈ ball (0 : ℂ) 1, 1 + w ^ 2 ≠ 0 := fun w hw =>
    one_add_sq_ne_zero (mem_ball_zero_iff.1 hw)
  have hF : DifferentiableOn ℂ F (ball 0 1) := by
    refine DifferentiableOn.mul ?_ ?_
    · refine DifferentiableOn.cexp ((differentiableOn_const _).mul ?_)
      exact DifferentiableOn.div (by fun_prop) (by fun_prop) hne
    · refine hf.comp_differentiableOn ((differentiableOn_const _).mul ?_)
      exact DifferentiableOn.div (by fun_prop) (by fun_prop) hne
  have hF1 : ∀ w ∈ ball (0 : ℂ) 1, ‖F w‖ ≤ 1 := fun w hw => by
    have h1 := abs_im_le_re (mem_ball_zero_iff.1 hw)
    have h2 := hb (H * (2 * w / (1 + w ^ 2)))
    rw [Complex.im_ofReal_mul, abs_mul, abs_of_pos hH] at h2
    have h3 : ‖Complex.exp (-(B * H : ℝ) * ((1 - w ^ 2) / (1 + w ^ 2)))‖ =
        Real.exp (-(B * H) * ((1 - w ^ 2) / (1 + w ^ 2)).re) := by
      rw [Complex.norm_exp, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
    change ‖_ * _‖ ≤ 1
    rw [norm_mul, h3]
    refine (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hB hH.le)]
  have hinj : InjOn (pre H) (T : Set ℝ) := fun s hs t ht h => by
    rw [← map_pre (hT s hs).1 (hT s hs).2.1, ← map_pre (hT t ht).1 (hT t ht).2.1, h]
  have h1 := norm_zero_le_prod (T.image (pre H)) F hF hF1 fun a ha => by
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨h1, h2, h3⟩ := hT s hs
    refine ⟨?_, ?_⟩
    · rw [abs_pre H h1, Real.exp_lt_one_iff, neg_lt_zero]
      exact Real.arcosh_pos ((one_lt_div h1).2 h2)
    · have h4 : (H : ℂ) * (2 * (pre H s : ℂ) / (1 + (pre H s : ℂ) ^ 2)) = s := by
        exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) (map_pre h1 h2)
      simp only [F, h4, h3, mul_zero]
  rw [Finset.prod_image hinj, Finset.prod_congr rfl fun s hs => abs_pre H (hT s hs).1,
    ← Real.exp_sum] at h1
  have h2 : F 0 = (Real.exp (-(B * H)) : ℂ) * f 0 := by simp [F]
  rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at h1
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib, Real.exp_add]
  have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (B * H)).le
  rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at h3

/-! ## Lemma 24 on the torus -/

lemma two_abs_le_volume {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) {w : Fin 1 → ℝ} (hw : w ∈ Ω) :
    2 * |w 0| ≤ (volume Ω).toReal := by
  have hsub : Icc (fun _ : Fin 1 => -|w 0|) (fun _ => |w 0|) ⊆ Ω := by
    intro v hv
    have h1 : |v 0| ≤ |w 0| := abs_le.2 ⟨hv.1 0, hv.2 0⟩
    obtain ⟨t, ht, hvt⟩ : ∃ t : ℝ, |t| ≤ 1 ∧ v 0 = t * w 0 := by
      rcases eq_or_ne (w 0) 0 with h0 | h0
      · refine ⟨0, by simp, ?_⟩
        rw [h0, abs_zero] at h1
        rw [zero_mul]; exact abs_nonpos_iff.1 h1
      · exact ⟨v 0 / w 0, by rw [abs_div]; exact div_le_one_of_le₀ h1 (abs_nonneg _),
          (div_mul_cancel₀ _ h0).symm⟩
    have h2 := hΩ.convex hw (hΩ.symm w hw) (a := (1 + t) / 2) (b := (1 - t) / 2)
      (by linarith [(abs_le.1 ht).1]) (by linarith [(abs_le.1 ht).2]) (by ring)
    convert h2 using 1
    ext i
    fin_cases i
    simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hvt]
    ring
  have h1 := ENNReal.toReal_mono hΩ.compact.measure_lt_top.ne (measure_mono (μ := volume) hsub)
  rw [Real.volume_Icc_pi_toReal (fun _ => by simp only; linarith [abs_nonneg (w 0)])] at h1
  simp only [Finset.univ_unique, Finset.prod_singleton] at h1
  linarith

lemma two_abs_freq_le {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) {R : ℝ} (hR : 0 ≤ R)
    {k : Fin 1 → ℤ} (hk : k ∈ Qf Ω R) : 2 * |(k 0 : ℝ)| ≤ (volume Ω).toReal * R := by
  obtain ⟨w, hw, h⟩ := (mem_Qf hΩ).1 hk
  have h1 : (k 0 : ℝ) = R * w 0 := by simpa using (congrFun h 0).symm
  rw [h1, abs_mul, abs_of_nonneg hR]
  nlinarith [two_abs_le_volume hΩ hw]

/-- The entire function whose values on the real line are those of `g` about `y`. -/
def ext {Q : Finset (Fin 1 → ℤ)} (g : HQ Q) (y : Tor 1) (z : ℂ) : ℂ :=
  ((√(Q.card : ℝ))⁻¹ : ℂ) *
    ∑ k : Q, g k * chr k y * Complex.exp (2 * Real.pi * Complex.I * (k.1 0 : ℝ) * z)

lemma ext_real {Q : Finset (Fin 1 → ℤ)} (g : HQ Q) (y : Tor 1) (s : ℝ) :
    ext g y s = ev g (y + fun _ => (s : UnitAddCircle)) := by
  rw [ext, ev]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chr_add, mul_assoc]
  congr 2
  simp only [chr, Finset.univ_unique, Finset.prod_singleton, Fin.default_eq_zero]
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

lemma norm_ext_le {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) {R : ℝ} (hR : 0 ≤ R) (g : HQ (Qf Ω R))
    (y : Tor 1) (z : ℂ) :
    ‖ext g y z‖ ≤ ‖g‖ * Real.exp (Real.pi * (volume Ω).toReal * R * |z.im|) := by
  set E := Real.exp (Real.pi * (volume Ω).toReal * R * |z.im|)
  have hc : (0 : ℝ) < (Qf Ω R).card := Nat.cast_pos.2 (pc_pos hΩ R)
  have hs : 0 < √((Qf Ω R).card : ℝ) := Real.sqrt_pos.2 hc
  have h1 : ∀ k : Qf Ω R, ‖g k * chr k y *
      Complex.exp (2 * Real.pi * Complex.I * (k.1 0 : ℝ) * z)‖ ≤ ‖g k‖ * E := fun k => by
    rw [norm_mul, norm_mul, norm_chr, mul_one, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    have h2 : (2 * Real.pi * Complex.I * (k.1 0 : ℝ) * z).re = -(2 * Real.pi * (k.1 0 * z.im)) := by
      have : (2 * Real.pi * Complex.I * (k.1 0 : ℝ) * z) =
          ((2 * Real.pi * (k.1 0 : ℝ) : ℝ) : ℂ) * (Complex.I * z) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul, Complex.I_mul_re]; ring
    rw [h2]
    have h3 := two_abs_freq_le hΩ hR k.2
    have h4 : -((k.1 0 : ℝ) * z.im) ≤ |(k.1 0 : ℝ)| * |z.im| := by
      rw [← abs_mul]; exact neg_le_abs _
    have h5 := mul_le_mul_of_nonneg_right h3 (abs_nonneg z.im)
    nlinarith [Real.pi_pos, mul_le_mul_of_nonneg_left (h5.trans' (by linarith :
      -(2 * ((k.1 0 : ℝ) * z.im)) ≤ 2 * |(k.1 0 : ℝ)| * |z.im|)) Real.pi_pos.le]
  have h2 : (∑ k : Qf Ω R, ‖g k‖) ≤ √((Qf Ω R).card : ℝ) * ‖g‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt hc.le, EuclideanSpace.norm_sq_eq]
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Qf Ω R)) (fun _ => (1 : ℝ))
      fun k => ‖g k‖
    simpa using h3
  rw [ext, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le,
    inv_mul_le_iff₀ hs]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => h1 k).trans ?_)
  rw [← Finset.sum_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

/-- **Lemma 24.** With `T` a finite set of real offsets `s`, `0 < |s| < H`, such that `y + s ∈ S`,
`W_S(y) ≤ exp (2π |Ω| R H - 2 ∑ arccosh (H / |s|))`; here `|Ω| = 2h` and `H` is a length of the unit
torus. -/
theorem wT_le_exp_arcosh {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) {R H : ℝ} (hR : 0 ≤ R)
    (hH : 0 < H) (S : Set (Tor 1)) (y : Tor 1) (T : Finset ℝ)
    (hT : ∀ s ∈ T, 0 < |s| ∧ |s| < H ∧ (y + fun _ => (s : UnitAddCircle)) ∈ S) :
    wT (Qf Ω R) S y ≤ Real.exp (2 * Real.pi * (volume Ω).toReal * R * H -
      2 * ∑ s ∈ T, Real.arcosh (H / |s|)) := by
  obtain ⟨g, hg0, hg1, hgy⟩ := exists_extremal_ev (Qf Ω R) S y
  have hd : Differentiable ℂ (ext g y) := by unfold ext; fun_prop
  have h1 := norm_zero_le_of_zeros hd (B := Real.pi * (volume Ω).toReal * R)
    (by positivity) hH (fun z => (norm_ext_le hΩ hR g y z).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le hg1)) T
    fun s hs => ⟨(hT s hs).1, (hT s hs).2.1, by rw [ext_real]; exact hg0 _ (hT s hs).2.2⟩
  have h2 : ext g y 0 = (√(wT (Qf Ω R) S y) : ℂ) := by
    have := ext_real g y 0
    rw [Complex.ofReal_zero] at this
    rw [this, ← hgy]; congr 1; ext i; simp
  rw [h2, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h1
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (wT_nonneg _ _ _), ← Real.exp_nat_mul] at h3
  refine h3.trans_eq (congrArg _ ?_)
  push_cast; ring

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Lower
