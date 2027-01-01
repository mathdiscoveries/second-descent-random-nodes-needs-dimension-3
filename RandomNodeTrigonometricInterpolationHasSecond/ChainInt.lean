/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.MeanLogAux
public import RandomNodeTrigonometricInterpolationHasSecond.SublevelAux
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Products of truncated distances (the expectation in Corollary 8)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal

noncomputable section

namespace Chain

open MeanLog

variable {d : ℕ}

/-- Tonelli's theorem for a product over independent coordinates. -/
lemma lintegral_prod_fin {α : Type*} [MeasureSpace α] [SigmaFinite (volume : Measure α)] :
    ∀ (n : ℕ) (f : Fin n → α → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin n → α, ∏ i, f i (x i) = ∏ i, ∫⁻ a, f i a
  | 0, f, _ => by simp [volume_pi, Measure.pi_of_empty]
  | n + 1, f, hf => by
    have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm
    have hm : Measurable fun x : Fin (n + 1) → α => ∏ i, f i (x i) :=
      Finset.measurable_prod _ fun i _ => (hf i).comp (measurable_pi_apply i)
    have hm2 : Measurable fun x : Fin n → α => ∏ i : Fin n, f i.succ (x i) :=
      Finset.measurable_prod _ fun i _ => (hf _).comp (measurable_pi_apply i)
    rw [← hmp.lintegral_comp hm]
    have h1 : ∀ q : α × (Fin n → α), ∏ i, f i
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0).symm q i) =
        f 0 q.1 * ∏ i : Fin n, f i.succ (q.2 i) := fun q => by
      rw [Fin.prod_univ_succ]
      simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    simp_rw [h1]
    change ∫⁻ q : α × (Fin n → α), f 0 q.1 * ∏ i : Fin n, f i.succ (q.2 i)
      ∂(volume.prod volume) = _
    rw [lintegral_prod_mul (hf 0).aemeasurable hm2.aemeasurable,
      lintegral_prod_fin n _ fun i => hf i.succ, Fin.prod_univ_succ]

/-- The singular part of the truncated power on the circle. -/
def circF (ρ α : ℝ) (t : UnitAddCircle) : ℝ≥0∞ :=
  if ρ * ‖t‖ < 1 then (ENNReal.ofReal (ρ * ‖t‖))⁻¹ ^ α else 0

lemma measurable_circF (ρ α : ℝ) : Measurable (circF ρ α) := by
  refine Measurable.ite (measurableSet_lt ?_ measurable_const) ?_ measurable_const
  · fun_prop
  · fun_prop

lemma exists_circF_bound {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) :
    ∃ K : ℝ≥0, ∀ ρ : ℝ, 0 < ρ → ∫⁻ t, circF ρ α t ≤ K * ENNReal.ofReal ρ⁻¹ := by
  have hfin := Sublevel.lintegral_abs_inv_rpow_lt_top h0 h1
  set g : ℝ → ℝ≥0∞ := (Icc (-1 : ℝ) 1).indicator fun t => (ENNReal.ofReal |t|)⁻¹ ^ α with hg
  have hgm : Measurable g := Measurable.indicator (by fun_prop) measurableSet_Icc
  have hgI : ∫⁻ x, g x = ∫⁻ t in Icc (-1 : ℝ) 1, (ENNReal.ofReal |t|)⁻¹ ^ α :=
    lintegral_indicator measurableSet_Icc _
  refine ⟨(∫⁻ x, g x).toNNReal, fun ρ hρ => ?_⟩
  rw [ENNReal.coe_toNNReal (by rw [hgI]; exact hfin.ne)]
  rw [← UnitAddCircle.lintegral_preimage (-(1 / 2)) (circF ρ α)]
  calc ∫⁻ a : ℝ in Ioc (-(1 / 2)) (-(1 / 2) + 1), circF ρ α (a : UnitAddCircle)
      ≤ ∫⁻ a : ℝ in Ioc (-(1 / 2)) (-(1 / 2) + 1), g (ρ * a) := by
        refine setLIntegral_mono (hgm.comp (measurable_const_mul ρ)) fun a ha => ?_
        have h4 : |a| ≤ 1 / 2 := abs_le.2 ⟨ha.1.le, by linarith [ha.2]⟩
        have h5 : ‖((a : ℝ) : UnitAddCircle)‖ = |a| :=
          (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using h4)
        have h6 : |ρ * a| = ρ * |a| := by rw [abs_mul, abs_of_pos hρ]
        rw [circF, h5]
        split_ifs with h7
        · have h8 : ρ * a ∈ Icc (-1 : ℝ) 1 := abs_le.1 (by rw [h6]; exact h7.le)
          rw [hg, indicator_of_mem h8, h6]
        · exact zero_le
    _ ≤ ∫⁻ a : ℝ, g (ρ * a) := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, g x ∂(Measure.map (ρ * ·) volume) :=
        (lintegral_map hgm (measurable_const_mul ρ)).symm
    _ = (∫⁻ x, g x) * ENNReal.ofReal ρ⁻¹ := by
        rw [Real.map_volume_mul_left hρ.ne', lintegral_smul_measure, abs_of_pos (inv_pos.2 hρ),
          smul_eq_mul, mul_comm]

/-- `min(1, ρ |u|)^{-2q}`. -/
def truncF (ρ q : ℝ) (u : Tor d) : ℝ≥0∞ := (ENNReal.ofReal (min 1 (ρ * ‖u‖)))⁻¹ ^ (2 * q)

lemma measurable_truncF (ρ q : ℝ) : Measurable (truncF (d := d) ρ q) := by
  unfold truncF; fun_prop

lemma exists_truncF_bound (hd : 1 ≤ d) {q : ℝ} (hq : 0 < q) (hq' : q < d / 2) :
    ∃ K : ℝ≥0, ∀ ρ : ℝ, 0 < ρ →
      ∫⁻ u : Tor d, truncF ρ q u ≤ 1 + K * ENNReal.ofReal ρ⁻¹ ^ d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set α : ℝ := 2 * q / d with hα
  have hα0 : 0 < α := by positivity
  obtain ⟨K, hK⟩ := exists_circF_bound hα0.le ((div_lt_one hd0).2 (by linarith))
  refine ⟨K ^ d, fun ρ hρ => ?_⟩
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hpt : ∀ u : Tor d, truncF ρ q u ≤ 1 + ∏ a, circF ρ α (u a) := fun u => by
    by_cases h : ρ * ‖u‖ < 1
    · refine le_add_left ?_
      rw [truncF, min_eq_right h.le]
      have h1 : ∀ a, ρ * ‖u a‖ ≤ ρ * ‖u‖ := fun a =>
        mul_le_mul_of_nonneg_left (norm_le_pi_norm u a) hρ.le
      calc (ENNReal.ofReal (ρ * ‖u‖))⁻¹ ^ (2 * q)
          = ∏ _a : Fin d, (ENNReal.ofReal (ρ * ‖u‖))⁻¹ ^ α := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.rpow_natCast,
              ← ENNReal.rpow_mul]
            congr 1; rw [hα]; field_simp
        _ ≤ _ := by
            refine Finset.prod_le_prod fun a _ => ?_
            rw [circF, if_pos ((h1 a).trans_lt h)]
            refine ENNReal.rpow_le_rpow (ENNReal.inv_le_inv.2 ?_) hα0.le
            exact ENNReal.ofReal_le_ofReal (h1 a)
    · refine le_add_right ?_
      rw [truncF, min_eq_left (not_lt.1 h)]; simp
  calc ∫⁻ u : Tor d, truncF ρ q u ≤ ∫⁻ u : Tor d, (1 + ∏ a, circF ρ α (u a)) :=
        lintegral_mono hpt
    _ = 1 + ∏ _a : Fin d, ∫⁻ t, circF ρ α t := by
        rw [lintegral_add_left measurable_const,
          lintegral_prod_fin d (fun _ => circF ρ α) fun _ => measurable_circF _ _]
        simp
    _ ≤ 1 + ∏ _a : Fin d, (K * ENNReal.ofReal ρ⁻¹) := by
        gcongr; exact hK ρ hρ
    _ = _ := by simp [mul_pow]

/-- Markov's inequality for the product of truncated squared distances. -/
lemma exists_prod_tail (hd : 1 ≤ d) {q A : ℝ} (hq : 0 < q) (hq' : q < d / 2) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ m : ℕ, (m : ℝ) ≤ A * ρ ^ d → ∀ a : ℝ, 0 < a →
      volume {z : Smp d m | (∏ i, min 1 (ρ * ‖z.2 - z.1 i‖)) ^ 2 ≤ a} ≤
        ENNReal.ofReal (C * a ^ q) := by
  obtain ⟨K, hK⟩ := exists_truncF_bound hd hq hq'
  refine ⟨Real.exp (K * A), Real.exp_pos _, fun ρ hρ1 m hm a ha => ?_⟩
  have hρ : 0 < ρ := by linarith
  let G : Smp d m → ℝ≥0∞ := fun z => ∏ i, truncF ρ q (z.2 - z.1 i)
  have hGm : Measurable G := by
    refine Finset.measurable_prod _ fun i _ => (measurable_truncF ρ q).comp ?_
    exact measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst)
  have hint : ∫⁻ z, G z ≤ ENNReal.ofReal (Real.exp (K * A)) := by
    change ∫⁻ z, G z ∂((volume : Measure (Fin m → Tor d)).prod volume) ≤ _
    rw [lintegral_prod_symm _ hGm.aemeasurable]
    have h1 : ∀ y : Tor d, ∫⁻ x : Fin m → Tor d, G (x, y) =
        (∫⁻ u : Tor d, truncF ρ q u) ^ m := fun y => by
      have h2 := lintegral_prod_fin m (fun _ : Fin m => fun v : Tor d => truncF ρ q (y - v))
        fun _ => (measurable_truncF ρ q).comp (measurable_const.sub measurable_id)
      change ∫⁻ x : Fin m → Tor d, ∏ i, truncF ρ q (y - x i) = _
      rw [h2, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← lintegral_sub_right_eq_self (fun v : Tor d => truncF ρ q v) y]
      congr 2
      funext v
      rw [truncF, truncF, norm_sub_rev]
    simp_rw [h1]
    rw [lintegral_const, measure_univ, mul_one]
    have h3 : 1 + (K : ℝ≥0∞) * ENNReal.ofReal ρ⁻¹ ^ d = ENNReal.ofReal (1 + K * ρ⁻¹ ^ d) := by
      rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
        ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_pow (by positivity)]
    refine (pow_le_pow_left' (hK ρ hρ) m).trans ?_
    rw [h3, ← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (1 + K * ρ⁻¹ ^ d) ^ m ≤ Real.exp (K * ρ⁻¹ ^ d) ^ m := by
          gcongr; rw [add_comm]; exact Real.add_one_le_exp _
      _ = Real.exp (K * (m * ρ⁻¹ ^ d)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
          gcongr
          calc (m : ℝ) * ρ⁻¹ ^ d ≤ A * ρ ^ d * ρ⁻¹ ^ d := by gcongr
            _ = A := by rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, mul_one]
  set S := {z : Smp d m | (∏ i, min 1 (ρ * ‖z.2 - z.1 i‖)) ^ 2 ≤ a} with hS
  set L : ℝ≥0∞ := (ENNReal.ofReal a)⁻¹ ^ q with hL
  have hSG : ∀ z ∈ S, L ≤ G z := fun z hz => by
    have h0 : ∀ i, 0 ≤ min 1 (ρ * ‖z.2 - z.1 i‖) := fun i => le_min zero_le_one (by positivity)
    have h1 : G z = (∏ i, (ENNReal.ofReal (min 1 (ρ * ‖z.2 - z.1 i‖)))⁻¹) ^ (2 * q) := by
      simp only [G, truncF]
      exact ENNReal.prod_rpow_of_nonneg (by positivity)
    rw [h1, ← ENNReal.prod_inv_distrib, ← ENNReal.ofReal_prod_of_nonneg fun i _ => h0 i,
      ENNReal.rpow_mul, hL]
    · refine ENNReal.rpow_le_rpow ?_ hq.le
      rw [ENNReal.inv_rpow]
      refine ENNReal.inv_le_inv.2 ?_
      rw [ENNReal.rpow_ofNat, ← ENNReal.ofReal_pow (Finset.prod_nonneg fun i _ => h0 i)]
      exact ENNReal.ofReal_le_ofReal hz
    · intro i _ j _ _
      exact Or.inr ENNReal.ofReal_ne_top
  have hSm : MeasurableSet S := by
    have h1 : Measurable fun z : Smp d m => (∏ i, min 1 (ρ * ‖z.2 - z.1 i‖)) ^ 2 := by
      refine (Finset.measurable_prod _ fun i _ => ?_).pow_const 2
      exact measurable_const.min (measurable_const.mul
        (measurable_snd.sub ((measurable_pi_apply i).comp measurable_fst)).norm)
    exact measurableSet_le h1 measurable_const
  have hL0 : L ≠ 0 := by
    rw [hL]; exact (ENNReal.rpow_pos (by simp) (by simpa using ha)).ne'
  have hLt : L ≠ ⊤ := by
    rw [hL]; exact ENNReal.rpow_ne_top_of_nonneg hq.le (by simpa using ha)
  have h2 : volume S * L ≤ ENNReal.ofReal (Real.exp (K * A)) := by
    calc volume S * L = ∫⁻ _x in S, L := by rw [setLIntegral_const, mul_comm]
      _ ≤ ∫⁻ x in S, G x := setLIntegral_mono hGm hSG
      _ ≤ ∫⁻ x, G x := setLIntegral_le_lintegral _ _
      _ ≤ _ := hint
  refine ((ENNReal.le_div_iff_mul_le (Or.inl hL0) (Or.inl hLt)).2 h2).trans_eq ?_
  rw [hL, div_eq_mul_inv, ENNReal.inv_rpow, inv_inv, ENNReal.ofReal_rpow_of_nonneg ha.le hq.le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]

end Chain

end

end RandomNodeTrigonometricInterpolationHasSecond
