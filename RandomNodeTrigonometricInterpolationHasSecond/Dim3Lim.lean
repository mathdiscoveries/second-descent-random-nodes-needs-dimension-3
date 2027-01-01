/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim3Conv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Limits of the truncated averages (Section 12)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim3

open MeasureTheory Filter Topology Set PoissonLimit FarPairs
open scoped Classical ENNReal NNReal InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-! ## The regime -/

lemma tendsto_pc_div (hd : 1 ≤ d) (hΩ : IsBody Ω) {ρ : ℕ → ℝ} (hρ : Tendsto ρ atTop atTop) :
    Tendsto (fun j => (pc Ω (ρ j) : ℝ) / ρ j ^ d) atTop (𝓝 (volume Ω).toReal) := by
  obtain ⟨C, hC, h⟩ := pc_asymptotic hΩ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun j => C * (ρ j)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp hρ).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [hρ.eventually_ge_atTop 1] with j hj
  have hj0 : 0 < ρ j := by linarith
  have h2 : (pc Ω (ρ j) : ℝ) / ρ j ^ d - (volume Ω).toReal =
      ((pc Ω (ρ j) : ℝ) - (volume Ω).toReal * ρ j ^ d) / ρ j ^ d := by field_simp
  rw [h2, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
  refine (h _ hj).trans (le_of_eq ?_)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ]; field_simp

/-- Number of nodes against the scale. -/
lemma tendsto_node_div (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {ρ : ℕ → ℝ} {n : ℕ → ℕ}
    (hρ : Tendsto ρ atTop atTop) (hn : Tendsto (fun j => (pc Ω (ρ j) : ℝ) / n j) atTop (𝓝 γ))
    (k : ℕ) : Tendsto (fun j => ((n j - k : ℕ) : ℝ) / ρ j ^ d) atTop
      (𝓝 ((volume Ω).toReal / γ)) := by
  have h1 := (tendsto_pc_div hd hΩ hρ).div hn (by linarith)
  have h2 : Tendsto (fun j => (n j : ℝ) * (ρ j ^ d)⁻¹) atTop (𝓝 ((volume Ω).toReal / γ)) := by
    refine h1.congr fun j => ?_
    have : (pc Ω (ρ j) : ℝ) ≠ 0 := by exact_mod_cast (pc_pos hΩ (ρ j)).ne'
    simp only [Pi.div_apply]
    rcases eq_or_ne (n j : ℝ) 0 with h0 | h0
    · simp [h0]
    · rw [div_div_eq_mul_div, div_eq_mul_inv, div_eq_mul_inv]; field_simp
  have hr : Tendsto (fun j => (ρ j ^ d)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega)).comp hρ)
  have hr0 : ∀ᶠ j in atTop, 0 ≤ (ρ j ^ d)⁻¹ := by
    filter_upwards [hρ.eventually_ge_atTop 0] with j hj; positivity
  simpa [div_eq_mul_inv] using tendsto_sub_mul hr hr0 h2 k

lemma tendsto_node_top (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {ρ : ℕ → ℝ} {n : ℕ → ℕ}
    (hρ : Tendsto ρ atTop atTop) (hn : Tendsto (fun j => (pc Ω (ρ j) : ℝ) / n j) atTop (𝓝 γ)) :
    Tendsto n atTop atTop := by
  have h1 := tendsto_node_div hd hΩ hγ hρ hn 0
  have h2 := h1.pos_mul_atTop (div_pos (volume_pos hΩ) (by linarith))
    ((tendsto_pow_atTop (by omega : d ≠ 0)).comp hρ)
  refine tendsto_natCast_atTop_iff.1 (h2.congr' ?_)
  filter_upwards [hρ.eventually_gt_atTop 0] with j hj
  simp only [Function.comp, Nat.sub_zero]
  field_simp

lemma nodeRegime_sub (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {ρ : ℕ → ℝ} {n : ℕ → ℕ}
    (hρ : Tendsto ρ atTop atTop) (hn : Tendsto (fun j => (pc Ω (ρ j) : ℝ) / n j) atTop (𝓝 γ))
    (k : ℕ) : NodeRegime Ω γ ρ (fun j => n j - k) := by
  have hV := volume_pos hΩ
  have hγ0 : 0 < γ := by linarith
  refine ⟨hρ, ?_⟩
  have h := (tendsto_pc_div hd hΩ hρ).div (tendsto_node_div hd hΩ hγ hρ hn k) (by positivity)
  have h2 : (volume Ω).toReal / ((volume Ω).toReal / γ) = γ := by field_simp
  rw [h2] at h
  refine h.congr' ?_
  filter_upwards [hρ.eventually_gt_atTop 0] with j hj
  simp only [Pi.div_apply]
  exact div_div_div_cancel_right₀ (by positivity) _ _

lemma eventually_card_le {γ γ' : ℝ} (h0 : 0 < γ') (h : γ' < γ) {ρ : ℕ → ℝ} {n : ℕ → ℕ}
    (hn : Tendsto (fun j => (pc Ω (ρ j) : ℝ) / n j) atTop (𝓝 γ)) :
    ∀ᶠ j in atTop, (n j : ℝ) ≤ pc Ω (ρ j) / γ' := by
  filter_upwards [hn.eventually (lt_mem_nhds h)] with j hj
  have h1 : (0 : ℝ) < n j := by
    rcases (Nat.cast_nonneg (α := ℝ) (n j)).eq_or_lt with h2 | h2
    · rw [← h2, div_zero] at hj; linarith
    · exact h2
  rw [le_div_iff₀ h0]
  rw [lt_div_iff₀ h1] at hj
  linarith

/-! ## Uniform tail -/

/-- Truncation bounds at a fixed ratio, uniform in the scale. -/
lemma tail_bounds (hd : 3 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C t₀ c : ℝ, 0 < C ∧ 1 ≤ t₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ m : ℕ,
      (m + 1 : ℝ) ≤ pc Ω ρ / γ → ∀ T N : ℝ, t₀ ≤ T → T ≤ N → N ≤ Real.exp (c * ρ) →
        volume.real {z : Smp d m | wT (Qf Ω ρ) (range z.1) z.2 < 1 / N} ≤
          C * N ^ (-(5 / 4) : ℝ) ∧
        ∫ z : Smp d m, (cut N (wT (Qf Ω ρ) (range z.1) z.2) -
          cut T (wT (Qf Ω ρ) (range z.1) z.2)) ≤ 4 * C * T ^ (-(1 / 4) : ℝ) := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, t₀, c, hC, ht, hc, h⟩ := W_tail (by omega : 2 ≤ d) hΩ hγ (q := 5 / 4) (by norm_num)
    (lt_min (by linarith) (by norm_num))
  refine ⟨C, t₀, c, hC, ht, hc, fun ρ hρ m hm T N hT hTN hN => ⟨?_, ?_⟩⟩
  · exact h ρ hρ m hm N (hT.trans hTN) hN
  · have h1 := integral_cut_sub_le (measurable_smp (d := d) (Qf Ω ρ) m) hC.le
      (by norm_num : (1 : ℝ) < 5 / 4) (by linarith) hTN fun t ht1 ht2 =>
        h ρ hρ m hm t (hT.trans ht1) (ht2.trans hN)
    refine h1.trans (le_of_eq ?_)
    have e1 : (1 : ℝ) - 5 / 4 = -(1 / 4) := by norm_num
    rw [e1]; ring

/-- The truncated reciprocals of the limit have bounded means. -/
lemma cut_limit_bound (hd : 3 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ K : ℝ, ∀ n : ℕ, ∫ ω, cut (n + 1) (wP Ω (pppPoints ω) 0)
      ∂(pppMeasure d (pppIntensity Ω γ)) ≤ K := by
  have hd1 : 1 ≤ d := by omega
  set γ₁ := (1 + γ) / 2 with hγ₁
  have h1 : 1 < γ₁ := by rw [hγ₁]; linarith
  have h2 : γ₁ < γ := by rw [hγ₁]; linarith
  obtain ⟨C, t₀, c, hC, ht, hc, h⟩ := tail_bounds hd hΩ h1
  have ht0 : 0 < t₀ := by linarith
  refine ⟨t₀ + 4 * C * t₀ ^ (-(1 / 4) : ℝ), fun n => ?_⟩
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hC' : 0 ≤ 4 * C * t₀ ^ (-(1 / 4) : ℝ) := by positivity
  rcases le_total ((n : ℝ) + 1) t₀ with hn | hn
  · calc _ ≤ ∫ _, ((n : ℝ) + 1) ∂(pppMeasure d (pppIntensity Ω γ)) :=
          integral_mono (integrable_cut hd1 hΩ _ hn0) (integrable_const _) fun ω => cut_le hn0 _
      _ = (n : ℝ) + 1 := by simp
      _ ≤ _ := by linarith
  · set ρ : ℕ → ℝ := fun j => j with hρ
    have hρt : Tendsto ρ atTop atTop := tendsto_natCast_atTop_atTop
    set m : ℕ → ℕ := fun j => ⌊(pc Ω (ρ j) : ℝ) / γ⌋₊ with hm
    have hpt : Tendsto (fun j => (pc Ω (ρ j) : ℝ)) atTop atTop := by
      have := (tendsto_pc_div hd1 hΩ hρt).pos_mul_atTop (volume_pos hΩ)
        ((tendsto_pow_atTop (by omega : d ≠ 0)).comp hρt)
      refine this.congr' ?_
      filter_upwards [hρt.eventually_gt_atTop 0] with j hj
      simp only [Function.comp]
      field_simp
    have hratio : Tendsto (fun j => (pc Ω (ρ j) : ℝ) / m j) atTop (𝓝 γ) := by
      have h3 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := γ⁻¹) (by positivity)).comp hpt
      have h4 := h3.inv₀ (by positivity)
      rw [inv_inv] at h4
      refine h4.congr fun j => ?_
      simp only [Function.comp, hm, inv_div]
      rw [inv_mul_eq_div]
    have hreg := nodeRegime_sub hd1 hΩ hγ hρt hratio 1
    have hlaw := tendsto_law_wT (by omega : 2 ≤ d) hΩ hγ hreg (continuous_cut hn0)
    refine le_of_tendsto hlaw ?_
    have hexp : Tendsto (fun j => Real.exp (c * ρ j)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (hρt.const_mul_atTop hc)
    have hmt := tendsto_node_top hd1 hΩ hγ hρt hratio
    filter_upwards [eventually_card_le (by linarith) h2 hratio, hρt.eventually_ge_atTop 1,
      hexp.eventually_ge_atTop ((n : ℝ) + 1), hmt.eventually_ge_atTop 1] with j hj1 hj2 hj3 hj4
    have hcard : (((m j - 1 : ℕ) : ℝ) + 1) ≤ pc Ω (ρ j) / γ₁ := by
      have : ((m j - 1 : ℕ) : ℝ) + 1 = m j := by
        rw [Nat.cast_sub hj4]; simp
      rw [this]; exact hj1
    have h5 := (h (ρ j) hj2 (m j - 1) hcard t₀ (n + 1) le_rfl hn hj3).2
    have hmW := measurable_smp (d := d) (Qf Ω (ρ j)) (m j - 1)
    have i1 : Integrable fun z : Smp d (m j - 1) =>
        cut (n + 1) (wT (Qf Ω (ρ j)) (range z.1) z.2) := integrable_of_abs_le
      ((continuous_cut hn0).measurable.comp hmW) fun z => abs_cut_le hn0 _
    have i2 : Integrable fun z : Smp d (m j - 1) =>
        cut t₀ (wT (Qf Ω (ρ j)) (range z.1) z.2) := integrable_of_abs_le
      ((continuous_cut ht0).measurable.comp hmW) fun z => abs_cut_le ht0 _
    rw [integral_sub i1 i2] at h5
    have h6 : ∫ z : Smp d (m j - 1), cut t₀ (wT (Qf Ω (ρ j)) (range z.1) z.2) ≤ t₀ := by
      calc _ ≤ ∫ _ : Smp d (m j - 1), t₀ :=
            integral_mono i2 (integrable_const _) fun z => cut_le ht0 _
        _ = t₀ := by simp
    linarith

/-! ## The mean square of the truncated average -/

/-- Mean over a sample of `m` nodes of the truncated reciprocal. -/
def mcut (Ω : Set (Fin d → ℝ)) (ρ T : ℝ) (m : ℕ) : ℝ :=
  ∫ z : Smp d m, cut T (wT (Qf Ω ρ) (range z.1) z.2)

/-- Average over the nodes of the truncated reciprocals. -/
def avg (Ω : Set (Fin d → ℝ)) (ρ T : ℝ) {n : ℕ} (x : Fin n → Tor d) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, cut T (wT (Qf Ω ρ) (x '' {i}ᶜ) (x i))

lemma measurable_avg (ρ : ℝ) {T : ℝ} (hT : 0 < T) (n : ℕ) :
    Measurable (avg Ω ρ T : (Fin n → Tor d) → ℝ) :=
  (Finset.measurable_sum _ fun i _ =>
    (continuous_cut hT).measurable.comp (measurable_node (Qf Ω ρ) i)).const_mul _

lemma average_mem {n : ℕ} (hn : 0 < n) {T : ℝ} {f : Fin n → ℝ} (h0 : ∀ i, 0 ≤ f i)
    (h : ∀ i, f i ≤ T) : 0 ≤ (n : ℝ)⁻¹ * ∑ i, f i ∧ (n : ℝ)⁻¹ * ∑ i, f i ≤ T := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => h0 i), ?_⟩
  rw [inv_mul_le_iff₀ hn0]
  calc ∑ i, f i ≤ ∑ _i : Fin n, T := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- Mean square distance of the average to a number `e`, for a finite number of nodes. -/
lemma avg_sq_le {ρ T C e δ : ℝ} {L m : ℕ} (hρ : 0 < ρ)
    (hL : 2 * ((2 * L + 1 : ℕ) : ℝ) ≤ ρ) (hT : 0 < T) (hC : 0 ≤ C) (hm : 1 ≤ m)
    (hfar : ∀ (F : Set (Fin d → ℝ) → ℝ), (∀ S, 0 ≤ F S ∧ F S ≤ T) →
        (∀ k, Measurable fun u : Fin k → Fin d → ℝ => F (range u)) →
        ∀ j j' : Fin (m + 2), j ≠ j' →
          ∫ x : Fin (m + 2) → Tor d,
              (if 2 * L / ρ < ‖x j - x j'‖ then
                F (cfg ρ L (x '' {j}ᶜ) (x j)) * F (cfg ρ L (x '' {j'}ᶜ) (x j')) else 0) ≤
            (1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) *
              (∫ x : Fin m → Tor d, F (cfg ρ L (range x) 0)) ^ 2 + C * T ^ 2 / (m : ℝ) ^ 2)
    (hδ : ∫ z : Smp d (m + 1), (wT (Qf Ω ρ) (locS ρ L (range z.1) z.2) z.2 -
      wT (Qf Ω ρ) (range z.1) z.2) ≤ δ) :
    ∫ x : Fin (m + 2) → Tor d, (avg Ω ρ T x - e) ^ 2 ≤
      T ^ 2 / ((m + 2 : ℕ) : ℝ) + (((1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) * mcut Ω ρ T m ^ 2 +
        C * T ^ 2 / (m : ℝ) ^ 2) + T ^ 2 * (2 * ((2 * L + 1 : ℕ) : ℝ) / ρ) ^ d) +
        2 * T * (T ^ 2 * δ) - 2 * e * mcut Ω ρ T (m + 1) + e ^ 2 := by
  set Q := Qf Ω ρ with hQ
  have hL' : 2 * (L : ℝ) ≤ ρ := by push_cast at hL; linarith [Nat.cast_nonneg (α := ℝ) L]
  set F := locF (d := d) Q ρ T with hF
  have hadm : Adm F T := adm_locF Q ρ hT
  have hF0 : ∀ S, 0 ≤ F S := fun S => (cut_pos hT _).le
  have hn : 0 < m + 2 := by omega
  set A : (Fin (m + 2) → Tor d) → ℝ := avg Ω ρ T with hA
  set AL : (Fin (m + 2) → Tor d) → ℝ := fun x =>
    ((m + 2 : ℕ) : ℝ)⁻¹ * ∑ i, F (cfg ρ L (x '' {i}ᶜ) (x i)) with hAL
  have hAb : ∀ x, 0 ≤ A x ∧ A x ≤ T := fun x =>
    average_mem hn (fun i => (cut_pos hT _).le) fun i => cut_le hT _
  have hALb : ∀ x, 0 ≤ AL x ∧ AL x ≤ T := fun x =>
    average_mem hn (fun i => hF0 _) fun i => (le_abs_self _).trans (hadm.bd _)
  have hle : ∀ x, AL x ≤ A x := fun x => by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    exact locF_ge Q hρ hT L _ _
  have hmFi : ∀ l : Fin (m + 2), Measurable fun x : Fin (m + 2) → Tor d =>
      F (cfg ρ L (x '' {l}ᶜ) (x l)) := fun l => by
    have h1 : ∀ x : Fin (m + 2) → Tor d, x '' {l}ᶜ = range fun i => x (l.succAbove i) :=
      fun x => by rw [← Fin.range_succAbove, ← range_comp]; rfl
    simp only [h1]
    exact measurable_cfg hadm ρ L (fun i => measurable_pi_apply _) (measurable_pi_apply l)
  have hAm : Measurable A := measurable_avg ρ hT _
  have hALm : Measurable AL := (Finset.measurable_sum _ fun i _ => hmFi i).const_mul _
  have iA : Integrable A := integrable_of_abs_le hAm fun x => by
    rw [abs_of_nonneg (hAb x).1]; exact (hAb x).2
  have iAL : Integrable AL := integrable_of_abs_le hALm fun x => by
    rw [abs_of_nonneg (hALb x).1]; exact (hALb x).2
  have iAL2 : Integrable fun x => AL x ^ 2 :=
    integrable_of_abs_le (C := T ^ 2) (hALm.pow_const 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hALb x).1 (hALb x).2 2
  -- means
  have i1 : ∀ i : Fin (m + 2), Integrable fun x : Fin (m + 2) → Tor d =>
      cut T (wT Q (x '' {i}ᶜ) (x i)) := fun i =>
    integrable_of_abs_le ((continuous_cut hT).measurable.comp (measurable_node Q i))
      fun x => abs_cut_le hT _
  have i2 : ∀ i : Fin (m + 2), Integrable fun x : Fin (m + 2) → Tor d =>
      F (cfg ρ L (x '' {i}ᶜ) (x i)) := fun i => integrable_of_abs_le (hmFi i) fun x => hadm.bd _
  have hn0 : (((m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hEA : ∫ x, A x = mcut Ω ρ T (m + 1) := by
    simp only [hA, avg]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => i1 i]
    simp_rw [fun i : Fin (m + 2) => integral_node i fun S y => cut T (wT Q S y)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hn0]; rfl
  have hEAL : ∫ x, AL x = ∫ z : Smp d (m + 1), F (cfg ρ L (range z.1) z.2) := by
    simp only [hAL]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => i2 i]
    simp_rw [fun i : Fin (m + 2) => integral_node i fun S y => F (cfg ρ L S y)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hn0]
  have hmS := measurable_smp (d := d) Q (m + 1)
  have hmL : Measurable fun z : Smp d (m + 1) => F (cfg ρ L (range z.1) z.2) :=
    measurable_cfg hadm ρ L (fun i => (measurable_pi_apply i).comp measurable_fst) measurable_snd
  have hmW : Measurable fun z : Smp d (m + 1) => wT Q (locS ρ L (range z.1) z.2) z.2 := by
    have h3 := measurable_cfg (adm_wT_proj Q ρ) ρ L (α := Smp d (m + 1)) (u := fun z => z.1)
      (y := fun z => z.2) (fun i => (measurable_pi_apply i).comp measurable_fst) measurable_snd
    have h4 : (fun z : Smp d (m + 1) => wT Q (locS ρ L (range z.1) z.2) z.2) =
        fun z => wT Q (projR ρ '' cfg ρ L (range z.1) z.2) 0 :=
      funext fun z => (wT_proj_cfg Q hρ L _ _).symm
    rw [h4]; exact h3
  have hED : (∫ x, A x) - ∫ x, AL x ≤ T ^ 2 * δ := by
    have j1 : Integrable fun z : Smp d (m + 1) => cut T (wT Q (range z.1) z.2) :=
      integrable_of_abs_le ((continuous_cut hT).measurable.comp hmS) fun z => abs_cut_le hT _
    have j2 : Integrable fun z : Smp d (m + 1) => F (cfg ρ L (range z.1) z.2) :=
      integrable_of_abs_le hmL fun z => hadm.bd _
    rw [hEA, hEAL, mcut, ← integral_sub j1 j2]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hδ (sq_nonneg T))
    rw [← integral_const_mul]
    have b1 : ∀ S : Set (Tor d), ∀ y, |wT Q S y| ≤ 1 := fun S y => by
      rw [abs_of_nonneg (wT_nonneg _ _ _)]; exact wT_le_one _ _ _
    refine integral_mono (j1.sub j2)
      (((integrable_of_abs_le hmW fun z => b1 _ _).sub
        (integrable_of_abs_le hmS fun z => b1 _ _)).const_mul _) fun z => ?_
    simp only [hF, Function.comp, Pi.sub_apply]
    rw [locF_cfg Q hρ]
    exact cut_sub_le hT (wT_anti (fun x hx => hx.1) _)
  -- second moment of the local average
  have hE0 : 0 ≤ ∫ x : Fin m → Tor d, F (cfg ρ L (range x) 0) := integral_nonneg fun _ => hF0 _
  have hE1 : ∫ x : Fin m → Tor d, F (cfg ρ L (range x) 0) ≤ mcut Ω ρ T m := by
    rw [← integral_cfg_smp hρ hL' hadm m]
    refine integral_mono (integrable_of_abs_le (measurable_cfg hadm ρ L
      (fun i => (measurable_pi_apply i).comp measurable_fst) measurable_snd) fun z => hadm.bd _)
      (integrable_of_abs_le ((continuous_cut hT).measurable.comp (measurable_smp Q m))
        fun z => abs_cut_le hT _) fun z => ?_
    exact locF_ge Q hρ hT L _ _
  have hS := second_moment_local (B := (1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) *
      (∫ x : Fin m → Tor d, F (cfg ρ L (range x) 0)) ^ 2 + C * T ^ 2 / (m : ℝ) ^ 2) hρ hL
    (by positivity) hT hadm hF0
    (hfar F (fun S => ⟨hF0 S, (le_abs_self _).trans (hadm.bd S)⟩) hadm.meas)
  have hS2 : (1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) *
      (∫ x : Fin m → Tor d, F (cfg ρ L (range x) 0)) ^ 2 ≤
      (1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) * mcut Ω ρ T m ^ 2 := by gcongr
  have hpt : ∀ x, (A x - e) ^ 2 ≤ AL x ^ 2 + 2 * T * (A x - AL x) - 2 * e * A x + e ^ 2 := by
    intro x
    have h1 := hle x
    have h2 := (hAb x).2
    have h3 := (hALb x).2
    have h4 : A x ^ 2 - AL x ^ 2 ≤ 2 * T * (A x - AL x) := by nlinarith
    nlinarith
  have e1 : Integrable fun x => 2 * T * (A x - AL x) := (iA.sub iAL).const_mul (2 * T)
  have e2 : Integrable fun x => AL x ^ 2 + 2 * T * (A x - AL x) := iAL2.add e1
  have e3 : Integrable fun x => 2 * e * A x := iA.const_mul (2 * e)
  have e4 : Integrable fun x => AL x ^ 2 + 2 * T * (A x - AL x) - 2 * e * A x := e2.sub e3
  have e5 : Integrable fun x => AL x ^ 2 + 2 * T * (A x - AL x) - 2 * e * A x + e ^ 2 :=
    e4.add (integrable_const _)
  have e6 : Integrable fun x => (A x - e) ^ 2 :=
    integrable_of_abs_le (C := (T + |e|) ^ 2) ((hAm.sub_const e).pow_const 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
      rw [abs_of_nonneg (hAb x).1]; linarith [(hAb x).2]
  have hmono := integral_mono e6 e5 hpt
  refine hmono.trans ?_
  have hcalc : ∫ x, (AL x ^ 2 + 2 * T * (A x - AL x) - 2 * e * A x + e ^ 2) =
      (∫ x, AL x ^ 2) + 2 * T * ((∫ x, A x) - ∫ x, AL x) - 2 * e * (∫ x, A x) + e ^ 2 := by
    rw [integral_add e4 (integrable_const _), integral_sub e2 e3, integral_add iAL2 e1,
      integral_const_mul, integral_const_mul, integral_sub iA iAL]
    simp
  have h9 : 2 * T * ((∫ x, A x) - ∫ x, AL x) ≤ 2 * T * (T ^ 2 * δ) := by gcongr
  have h10 : ∫ x, AL x ^ 2 ≤ T ^ 2 / ((m + 2 : ℕ) : ℝ) + (((1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) *
      (∫ x : Fin m → Tor d, F (cfg ρ L (range x) 0)) ^ 2 + C * T ^ 2 / (m : ℝ) ^ 2) +
        T ^ 2 * (2 * ((2 * L + 1 : ℕ) : ℝ) / ρ) ^ d) := hS
  rw [hcalc]
  rw [hEA] at h9 ⊢
  linarith

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim3
