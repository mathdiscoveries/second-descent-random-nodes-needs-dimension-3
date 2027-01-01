/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarChain
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# The kernel that dominates the pair factors (Lemma 20)

For `ℓ ‖v‖ < s₀`, with the maximum norm, `tk ℓ s₀ u v` is the product of `(ℓ ‖v‖)^(-255/128)` and
`(sn u v)^(-9/10)` in the extended nonnegative reals. Its integral over
`v` is small uniformly in `u`; polar coordinates are avoided by a shear.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

/-- The dominating kernel. -/
def tk (ℓ s₀ : ℝ) (u v : Tor 2) : ℝ≥0∞ :=
  if ℓ * ‖v‖ < s₀ then
    ENNReal.ofReal (ℓ * ‖v‖) ^ (-(255 / 128) : ℝ) * ENNReal.ofReal (sn u v) ^ (-(9 / 10) : ℝ)
  else 0

/-- Product of the kernel along a list that starts at `u`. -/
def PhiF (ℓ s₀ : ℝ) : Tor 2 → List (Tor 2) → ℝ≥0∞
  | _, [] => 1
  | u, c :: L => tk ℓ s₀ u c * PhiF ℓ s₀ c L

lemma measurable_sn : Measurable fun p : Tor 2 × Tor 2 => sn p.1 p.2 := by
  have hl : ∀ a : Fin 2, Measurable fun p : Tor 2 × Tor 2 => lf (p.1 a) := fun a =>
    measurable_lf.comp ((measurable_pi_apply a).comp measurable_fst)
  have hr : ∀ a : Fin 2, Measurable fun p : Tor 2 × Tor 2 => lf (p.2 a) := fun a =>
    measurable_lf.comp ((measurable_pi_apply a).comp measurable_snd)
  unfold sn crs
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurable_fst (measurableSet_singleton (0 : Tor 2))
  · refine Measurable.div ?_ ?_
    · exact (((hl 0).mul (hr 1)).sub ((hl 1).mul (hr 0))).norm
    · exact (continuous_const.mul continuous_fst.norm).measurable.mul continuous_snd.norm.measurable

lemma measurable_tk (ℓ s₀ : ℝ) : Measurable fun p : Tor 2 × Tor 2 => tk ℓ s₀ p.1 p.2 := by
  have h1 : Measurable fun p : Tor 2 × Tor 2 => ℓ * ‖p.2‖ :=
    (continuous_const.mul continuous_snd.norm).measurable
  unfold tk
  refine Measurable.ite (measurableSet_lt h1 measurable_const) ?_ measurable_const
  exact (h1.ennreal_ofReal.pow_const _).mul (measurable_sn.ennreal_ofReal.pow_const _)

/-! ## One-dimensional integral -/

/-- The one-dimensional factor. -/
def j1 (r x : ℝ) : ℝ≥0∞ := if |x| < r then ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ) else 0

lemma measurable_j1 (r : ℝ) : Measurable (j1 r) := by
  unfold j1
  exact Measurable.ite (measurableSet_lt measurable_norm measurable_const)
    (measurable_norm.ennreal_ofReal.pow_const _) measurable_const

lemma lintegral_rpow_Ioo {r : ℝ} (hr : 0 < r) :
    ∫⁻ x in Ioo 0 r, ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ) =
      ENNReal.ofReal (256 * r ^ (1 / 256 : ℝ)) := by
  have h1 : ∫⁻ x in Ioo 0 r, ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ) =
      ∫⁻ x in Ioo 0 r, ENNReal.ofReal (x ^ (-(255 / 256) : ℝ)) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [abs_of_pos hx.1, ENNReal.ofReal_rpow_of_pos hx.1]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).2 (by norm_num))
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => Real.rpow_nonneg hx.1.le _)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.le,
    integral_rpow (Or.inl (by norm_num))]
  congr 1
  norm_num
  ring

lemma lintegral_j1_le {r : ℝ} (hr : 0 < r) :
    ∫⁻ x, j1 r x ≤ ENNReal.ofReal (512 * r ^ (1 / 256 : ℝ)) := by
  have h0 : ∀ x, j1 r x = (Ioo (-r) r).indicator
      (fun x => ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ)) x := fun x => by
    simp only [j1, indicator, mem_Ioo, abs_lt]
  simp_rw [h0]
  rw [lintegral_indicator measurableSet_Ioo]
  have hsub : Ioo (-r) r ⊆ (Ioo 0 r ∪ Ioo (-r) 0) ∪ {0} := fun x hx => by
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inl (Or.inr ⟨hx.1, h⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨h, hx.2⟩)
  have hneg : ∫⁻ x in Ioo (-r) 0, ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ) =
      ∫⁻ x in Ioo 0 r, ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ) := by
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x => ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ)) (Ioo 0 r)
    simpa using this
  calc _ ≤ ∫⁻ x in (Ioo 0 r ∪ Ioo (-r) 0) ∪ {0}, ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ) :=
        lintegral_mono_set hsub
    _ ≤ (∫⁻ x in Ioo 0 r, ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ)) +
        (∫⁻ x in Ioo (-r) 0, ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ)) +
        ∫⁻ x in {0}, ENNReal.ofReal |x| ^ (-(255 / 256) : ℝ) :=
        (lintegral_union_le _ _ _).trans (by gcongr; exact lintegral_union_le _ _ _)
    _ = _ := by
        rw [hneg, lintegral_rpow_Ioo hr, Measure.restrict_singleton, Real.volume_singleton,
          zero_smul, lintegral_zero_measure, add_zero, ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
        congr 1; ring

lemma j1_comp_mul {ℓ : ℝ} (hℓ : 1 ≤ ℓ) (r x : ℝ) :
    j1 r (ℓ * x) ≤ ENNReal.ofReal (ℓ ^ (-(255 / 256) : ℝ)) * j1 (r / ℓ) x := by
  have hℓ0 : 0 < ℓ := by linarith
  simp only [j1, abs_mul, abs_of_pos hℓ0]
  by_cases h : ℓ * |x| < r
  · rw [if_pos h, if_pos (by rw [lt_div_iff₀ hℓ0]; linarith), ENNReal.ofReal_mul hℓ0.le,
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.ofReal_rpow_of_pos hℓ0]
  · rw [if_neg h]; exact zero_le

lemma lintegral_j1_mul {ℓ r : ℝ} (hℓ : 1 ≤ ℓ) (hr : 0 < r) :
    ∫⁻ x, j1 r (ℓ * x) ≤ ENNReal.ofReal (512 * r ^ (1 / 256 : ℝ) / ℓ) := by
  have hℓ0 : 0 < ℓ := by linarith
  calc _ ≤ ∫⁻ x, ENNReal.ofReal (ℓ ^ (-(255 / 256) : ℝ)) * j1 (r / ℓ) x :=
        lintegral_mono fun x => j1_comp_mul hℓ r x
    _ = ENNReal.ofReal (ℓ ^ (-(255 / 256) : ℝ)) * ∫⁻ x, j1 (r / ℓ) x :=
        lintegral_const_mul _ (measurable_j1 _)
    _ ≤ ENNReal.ofReal (ℓ ^ (-(255 / 256) : ℝ)) *
        ENNReal.ofReal (512 * (r / ℓ) ^ (1 / 256 : ℝ)) := by
          gcongr; exact lintegral_j1_le (by positivity)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.div_rpow hr.le hℓ0.le]
      have h1 : ℓ ^ (-(255 / 256) : ℝ) * (ℓ ^ (1 / 256 : ℝ))⁻¹ = ℓ⁻¹ := by
        rw [← Real.rpow_neg hℓ0.le, ← Real.rpow_add hℓ0, ← Real.rpow_neg_one]; norm_num
      calc _ = 512 * r ^ (1 / 256 : ℝ) *
            (ℓ ^ (-(255 / 256) : ℝ) * (ℓ ^ (1 / 256 : ℝ))⁻¹) := by ring
        _ = _ := by rw [h1]; ring

/-! ## From the torus to the plane -/

lemma lintegral_lf_le (g : ℝ → ℝ≥0∞) : ∫⁻ c : UnitAddCircle, g (lf c) ≤ ∫⁻ x, g x := by
  rw [← UnitAddCircle.lintegral_preimage (-(1 / 2))]
  calc _ = ∫⁻ x in Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1), g x := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
        simp only [lf]
        rw [AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) hx]
    _ ≤ _ := setLIntegral_le_lintegral _ _

lemma lintegral_tor_le {G : ℝ → ℝ → ℝ≥0∞} (hG : Measurable fun p : ℝ × ℝ => G p.1 p.2) :
    ∫⁻ v : Tor 2, G (lf (v 0)) (lf (v 1)) ≤ ∫⁻ a, ∫⁻ b, G a b := by
  have hm : Measurable fun p : UnitAddCircle × UnitAddCircle => G (lf p.1) (lf p.2) :=
    hG.comp ((measurable_lf.comp measurable_fst).prodMk (measurable_lf.comp measurable_snd))
  have h2 : ∫⁻ v : Tor 2, G (lf (v 0)) (lf (v 1)) =
      ∫⁻ p : UnitAddCircle × UnitAddCircle, G (lf p.1) (lf p.2) :=
    (volume_preserving_finTwoArrow UnitAddCircle).lintegral_comp hm
  rw [h2, Measure.volume_eq_prod, lintegral_prod _ hm.aemeasurable]
  calc _ ≤ ∫⁻ a : UnitAddCircle, ∫⁻ b, G (lf a) b :=
        lintegral_mono fun a => lintegral_lf_le (G (lf a))
    _ ≤ _ := lintegral_lf_le fun a => ∫⁻ b, G a b

/-! ## Pointwise bound of the kernel -/

lemma kernel_real {V p q σ : ℝ} (hp : 0 < p) (hq : 0 < q) (hpV : p ≤ V) (hσ1 : σ ≤ 1)
    (hqσ : q ≤ 2 * V * σ) :
    V ^ (-(255 / 128) : ℝ) * σ ^ (-(9 / 10) : ℝ) ≤
      2 * (p ^ (-(255 / 256) : ℝ) * q ^ (-(255 / 256) : ℝ)) := by
  have hV : 0 < V := hp.trans_le hpV
  have hσ : 0 < σ := by
    by_contra h
    have : 2 * V * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  have hσq : q / 2 / V ≤ σ := by rw [div_div, div_le_iff₀ (by positivity)]; linarith
  have hqV : q / 2 ≤ V := by nlinarith
  have hq2 : 0 < q / 2 := by positivity
  have e1 : σ ^ (-(9 / 10) : ℝ) ≤ (q / 2 / V) ^ (-(9 / 10) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) hσq (by norm_num)
  have e2 : (q / 2 / V) ^ (-(9 / 10) : ℝ) = (q / 2) ^ (-(9 / 10) : ℝ) * V ^ (9 / 10 : ℝ) := by
    rw [Real.div_rpow hq2.le hV.le, Real.rpow_neg hV.le, div_inv_eq_mul]
  have e3 : V ^ (-(255 / 128) : ℝ) = V ^ (-(255 / 256) : ℝ) * V ^ (-(123 / 1280) : ℝ) *
      V ^ (-(9 / 10) : ℝ) := by
    rw [← Real.rpow_add hV, ← Real.rpow_add hV]; norm_num
  have e4 : V ^ (-(9 / 10) : ℝ) * V ^ (9 / 10 : ℝ) = 1 := by
    rw [← Real.rpow_add hV]; norm_num
  have e5 : V ^ (-(255 / 256) : ℝ) ≤ p ^ (-(255 / 256) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hp hpV (by norm_num)
  have e6 : V ^ (-(123 / 1280) : ℝ) ≤ (q / 2) ^ (-(123 / 1280) : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hq2 hqV (by norm_num)
  have e7 : (q / 2) ^ (-(123 / 1280) : ℝ) * (q / 2) ^ (-(9 / 10) : ℝ) =
      (q / 2) ^ (-(255 / 256) : ℝ) := by
    rw [← Real.rpow_add hq2]; norm_num
  have e8 : (q / 2) ^ (-(255 / 256) : ℝ) ≤ 2 * q ^ (-(255 / 256) : ℝ) := by
    rw [Real.div_rpow hq.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul, mul_comm]
    gcongr
    calc (2 : ℝ) ^ (255 / 256 : ℝ) ≤ 2 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  calc _ ≤ V ^ (-(255 / 128) : ℝ) * ((q / 2) ^ (-(9 / 10) : ℝ) * V ^ (9 / 10 : ℝ)) := by
        rw [← e2]; gcongr
    _ = V ^ (-(255 / 256) : ℝ) * V ^ (-(123 / 1280) : ℝ) * (q / 2) ^ (-(9 / 10) : ℝ) *
        (V ^ (-(9 / 10) : ℝ) * V ^ (9 / 10 : ℝ)) := by rw [e3]; ring
    _ = V ^ (-(255 / 256) : ℝ) * (V ^ (-(123 / 1280) : ℝ) * (q / 2) ^ (-(9 / 10) : ℝ)) := by
        rw [e4]; ring
    _ ≤ p ^ (-(255 / 256) : ℝ) *
        ((q / 2) ^ (-(123 / 1280) : ℝ) * (q / 2) ^ (-(9 / 10) : ℝ)) := by gcongr
    _ ≤ p ^ (-(255 / 256) : ℝ) * (2 * q ^ (-(255 / 256) : ℝ)) := by rw [e7]; gcongr
    _ = _ := by ring

lemma one_le_rpow_neg {x : ℝ≥0∞} (hx : x ≤ 1) {a : ℝ} (ha : 0 ≤ a) : 1 ≤ x ^ (-a) := by
  rw [ENNReal.rpow_neg, ENNReal.one_le_inv]
  exact ENNReal.rpow_le_one hx ha

lemma kernel_ennreal {V p q σ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpV : p ≤ V) (hσ1 : σ ≤ 1)
    (hp1 : p ≤ 1) (hq1 : q ≤ 2) (hqσ : q ≤ 2 * V * σ) :
    ENNReal.ofReal V ^ (-(255 / 128) : ℝ) * ENNReal.ofReal σ ^ (-(9 / 10) : ℝ) ≤
      2 * (ENNReal.ofReal p ^ (-(255 / 256) : ℝ) * ENNReal.ofReal q ^ (-(255 / 256) : ℝ)) := by
  have hne : ∀ x : ℝ, ENNReal.ofReal x ^ (-(255 / 256) : ℝ) ≠ 0 := fun x h => by
    rw [ENNReal.rpow_eq_zero_iff] at h
    rcases h with ⟨_, h⟩ | ⟨h, _⟩
    · norm_num at h
    · exact ENNReal.ofReal_ne_top h
  have htop : ENNReal.ofReal 0 ^ (-(255 / 256) : ℝ) = ⊤ := by
    rw [ENNReal.ofReal_zero]; exact ENNReal.zero_rpow_of_neg (by norm_num)
  rcases hp.eq_or_lt with rfl | hp
  · rw [htop, ENNReal.top_mul (hne q), ENNReal.mul_top two_ne_zero]; exact le_top
  rcases hq.eq_or_lt with rfl | hq
  · rw [htop, ENNReal.mul_top (hne p), ENNReal.mul_top two_ne_zero]; exact le_top
  have hV : 0 < V := hp.trans_le hpV
  have hσ : 0 < σ := by
    by_contra h
    have : 2 * V * σ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  rw [ENNReal.ofReal_rpow_of_pos hV, ENNReal.ofReal_rpow_of_pos hσ, ENNReal.ofReal_rpow_of_pos hp,
    ENNReal.ofReal_rpow_of_pos hq, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (kernel_real hp hq hpV hσ1 hqσ)

/-- The kernel is dominated by a sheared product of one-dimensional factors. -/
lemma tk_le {s₀ : ℝ} (hs₀ : s₀ ≤ 1) {ℓ : ℝ} (hℓ : 0 < ℓ) (u : Tor 2) :
    ∃ κ : ℝ, (∀ v : Tor 2, tk ℓ s₀ u v ≤
        2 * (j1 (2 * s₀) (ℓ * lf (v 0)) * j1 (2 * s₀) (ℓ * (lf (v 1) - κ * lf (v 0))))) ∨
      ∀ v : Tor 2, tk ℓ s₀ u v ≤
        2 * (j1 (2 * s₀) (ℓ * lf (v 1)) * j1 (2 * s₀) (ℓ * (lf (v 0) - κ * lf (v 1)))) := by
  have main : ∀ (κ : ℝ) (i k : Fin 2), |κ| ≤ 1 →
      (∀ v : Tor 2, |lf (v k) - κ * lf (v i)| ≤ 2 * ‖v‖ * sn u v) → ∀ v : Tor 2, tk ℓ s₀ u v ≤
        2 * (j1 (2 * s₀) (ℓ * lf (v i)) * j1 (2 * s₀) (ℓ * (lf (v k) - κ * lf (v i)))) := by
    intro κ i k hκ hσ v
    by_cases hv : ℓ * ‖v‖ < s₀
    · have h1 : |ℓ * lf (v i)| ≤ ℓ * ‖v‖ := by
        rw [abs_mul, abs_of_pos hℓ]; exact mul_le_mul_of_nonneg_left (abs_lf_le v i) hℓ.le
      have h2 : |ℓ * (lf (v k) - κ * lf (v i))| ≤ 2 * (ℓ * ‖v‖) * sn u v := by
        rw [abs_mul, abs_of_pos hℓ]
        calc _ ≤ ℓ * (2 * ‖v‖ * sn u v) := mul_le_mul_of_nonneg_left (hσ v) hℓ.le
          _ = _ := by ring
      have hn : 0 ≤ ℓ * ‖v‖ := by positivity
      have h3 : 2 * (ℓ * ‖v‖) * sn u v ≤ 2 * (ℓ * ‖v‖) :=
        mul_le_of_le_one_right (by positivity) (sn_le_one u v)
      rw [tk, if_pos hv, j1, j1, if_pos (by linarith), if_pos (by linarith)]
      exact kernel_ennreal (abs_nonneg _) (abs_nonneg _) h1 (sn_le_one u v) (by linarith)
        (by linarith) h2
    · rw [tk, if_neg hv]; exact zero_le
  by_cases hu : u = 0
  · refine ⟨0, Or.inl (main 0 0 1 (by simp) fun v => ?_)⟩
    rw [sn, if_pos hu, zero_mul, sub_zero]
    linarith [abs_lf_le v 1, norm_nonneg v]
  · have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
    have hsn : ∀ v : Tor 2, 2 * ‖v‖ * sn u v * ‖u‖ = |crs u v| := fun v => by
      rw [sn, if_neg hu]
      rcases (norm_nonneg v).eq_or_lt with h | h
      · have : v = 0 := norm_eq_zero.1 h.symm
        have h0 : lf 0 = 0 := by rw [← abs_eq_zero, abs_lf, norm_zero]
        simp [this, crs, h0]
      · field_simp
    obtain ⟨i, hi⟩ := exists_abs_lf_eq u
    have hi0 : lf (u i) ≠ 0 := by rw [← abs_pos, hi]; exact hu0
    have key : ∀ k, |lf (u k) / lf (u i)| ≤ 1 := fun k => by
      rw [abs_div, hi]; exact div_le_one_of_le₀ (abs_lf_le u k) hu0.le
    have hform : ∀ k, (∀ v, |crs u v| = |lf (u i) * lf (v k) - lf (u k) * lf (v i)|) →
        ∀ v : Tor 2, |lf (v k) - lf (u k) / lf (u i) * lf (v i)| ≤ 2 * ‖v‖ * sn u v := by
      intro k hk v
      refine le_of_eq (mul_right_cancel₀ hu0.ne' ?_)
      rw [hsn, hk, ← hi, ← abs_mul]
      congr 1; field_simp
    fin_cases i
    · exact ⟨_, Or.inl (main _ 0 1 (key 1) (hform 1 fun v => rfl))⟩
    · refine ⟨_, Or.inr (main _ 1 0 (key 0) (hform 0 fun v => ?_))⟩
      rw [crs, abs_sub_comm]; rfl

/-- The integral of the kernel is small uniformly in the first point. -/
lemma exists_kernel_small {η : ℝ} (hη : 0 < η) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ s₀ ≤ 1 ∧ ∀ ℓ : ℝ, 1 ≤ ℓ → ∀ u : Tor 2,
      ∫⁻ v, tk ℓ s₀ u v ≤ ENNReal.ofReal (η / ℓ ^ 2) := by
  have hlim : Tendsto (fun s : ℝ => 2 * (512 * (2 * s) ^ (1 / 256 : ℝ)) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun s : ℝ => 2 * (512 * (2 * s) ^ (1 / 256 : ℝ)) ^ 2) 0 := by
      have : ContinuousAt (fun s : ℝ => (2 * s) ^ (1 / 256 : ℝ)) 0 :=
        ContinuousAt.rpow_const (by fun_prop) (Or.inr (by norm_num))
      exact ((this.const_mul 512).pow 2).const_mul 2
    have h2 := h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h2
  obtain ⟨s₀, h1, h2, h3⟩ := ((hlim.eventually (gt_mem_nhds hη)).and
    (Ioc_mem_nhdsGT (zero_lt_one (α := ℝ)))).exists
  refine ⟨s₀, h2, h3, fun ℓ hℓ u => ?_⟩
  have hℓ0 : 0 < ℓ := by linarith
  set B : ℝ := 512 * (2 * s₀) ^ (1 / 256 : ℝ) with hB
  have hB0 : 0 ≤ B := by positivity
  have hI : ∫⁻ x, j1 (2 * s₀) (ℓ * x) ≤ ENNReal.ofReal (B / ℓ) :=
    lintegral_j1_mul hℓ (by positivity)
  have hj := measurable_j1 (2 * s₀)
  have hint : ∀ κ : ℝ, ∫⁻ a : ℝ, ∫⁻ b : ℝ,
      2 * (j1 (2 * s₀) (ℓ * a) * j1 (2 * s₀) (ℓ * (b - κ * a))) ≤ ENNReal.ofReal (η / ℓ ^ 2) := by
    intro κ
    have e1 : ∀ a : ℝ, ∫⁻ b : ℝ, 2 * (j1 (2 * s₀) (ℓ * a) * j1 (2 * s₀) (ℓ * (b - κ * a))) =
        2 * (j1 (2 * s₀) (ℓ * a) * ∫⁻ x, j1 (2 * s₀) (ℓ * x)) := fun a => by
      rw [lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
        lintegral_sub_right_eq_self (fun b => j1 (2 * s₀) (ℓ * b))]
    simp_rw [e1]
    rw [lintegral_const_mul _ (by fun_prop), lintegral_mul_const _ (by fun_prop)]
    calc _ ≤ 2 * (ENNReal.ofReal (B / ℓ) * ENNReal.ofReal (B / ℓ)) := by gcongr
      _ = ENNReal.ofReal (2 * (B / ℓ * (B / ℓ))) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_ofNat]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc 2 * (B / ℓ * (B / ℓ)) = 2 * B ^ 2 / ℓ ^ 2 := by ring
            _ ≤ _ := by gcongr
  obtain ⟨κ, h | h⟩ := tk_le h3 hℓ0 u
  · refine (lintegral_mono h).trans ((lintegral_tor_le (G := fun a b =>
      2 * (j1 (2 * s₀) (ℓ * a) * j1 (2 * s₀) (ℓ * (b - κ * a)))) (by fun_prop)).trans (hint κ))
  · refine (lintegral_mono h).trans ((lintegral_tor_le (G := fun b a =>
      2 * (j1 (2 * s₀) (ℓ * a) * j1 (2 * s₀) (ℓ * (b - κ * a)))) (by fun_prop)).trans ?_)
    rw [lintegral_lintegral_swap (by fun_prop)]
    exact hint κ

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
