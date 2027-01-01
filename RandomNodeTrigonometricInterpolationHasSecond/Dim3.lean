/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.LimitMean
public import RandomNodeTrigonometricInterpolationHasSecond.FarPairs
public import RandomNodeTrigonometricInterpolationHasSecond.Dim3Lim

/-!
# Dimension at least three: the finite limit (Section 12)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace Dim3

open PoissonLimit FarPairs

/-- Mean of the truncated reciprocal of the limiting residual. -/
def ecut (Ω : Set (Fin d → ℝ)) (γ T : ℝ) : ℝ :=
  ∫ ω, cut T (wP Ω (pppPoints ω) 0) ∂(pppMeasure d (pppIntensity Ω γ))

/-- The average of the truncated reciprocals converges in mean square. -/
lemma avg_sq_small (hd : 3 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {ρ : ℕ → ℝ} {n : ℕ → ℕ}
    (hρ : Tendsto ρ atTop atTop) (hn : Tendsto (fun j => (pc Ω (ρ j) : ℝ) / n j) atTop (𝓝 γ))
    {T η : ℝ} (hT : 1 ≤ T) (hη : 0 < η) :
    ∀ᶠ j in atTop, ∫ x : Fin (n j) → Tor d, (avg Ω (ρ j) T x - ecut Ω γ T) ^ 2 ≤ η := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hT0 : 0 < T := by linarith
  have hV := volume_pos hΩ
  have hγ0 : 0 < γ := by linarith
  set e := ecut Ω γ T with he
  set δ : ℝ := η / (4 * T ^ 3) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨L, hL⟩ := delta_small hd2 hΩ hγ hδ0
  have hreg1 := nodeRegime_sub hd1 hΩ hγ hρ hn 1
  have hreg2 := nodeRegime_sub hd1 hΩ hγ hρ hn 2
  have hdel := hL L le_rfl ρ _ hreg1
  set lam : ℝ := (volume Ω).toReal / γ with hlam
  have hlam0 : 0 < lam := by positivity
  obtain ⟨C, hC, hfar⟩ := far_pairs hd1 L (a := lam / 2) (b := 2 * lam) (by positivity)
    (by positivity)
  have hm2 := tendsto_node_div hd1 hΩ hγ hρ hn 2
  have htop := tendsto_node_top hd1 hΩ hγ hρ hn
  have htop2 : Tendsto (fun j => n j - 2) atTop atTop := (tendsto_sub_atTop_nat 2).comp htop
  have htopR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp htop
  have htopR2 : Tendsto (fun j => ((n j - 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp htop2
  have hα : Tendsto (fun j => mcut Ω (ρ j) T (n j - 1)) atTop (𝓝 e) :=
    tendsto_law_wT hd2 hΩ hγ hreg1 (continuous_cut hT0)
  have hβ : Tendsto (fun j => mcut Ω (ρ j) T (n j - 2)) atTop (𝓝 e) :=
    tendsto_law_wT hd2 hΩ hγ hreg2 (continuous_cut hT0)
  have t1 : Tendsto (fun j => T ^ 2 / (n j : ℝ)) atTop (𝓝 0) := htopR.const_div_atTop _
  have t2 : Tendsto (fun j => C * ((n j - 2 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp htopR2).const_mul C
  have t3 : Tendsto (fun j => C * T ^ 2 / ((n j - 2 : ℕ) : ℝ) ^ 2) atTop (𝓝 0) :=
    ((tendsto_pow_atTop two_ne_zero).comp htopR2).const_div_atTop _
  have t4 : Tendsto (fun j => T ^ 2 * (2 * ((2 * L + 1 : ℕ) : ℝ) / ρ j) ^ d) atTop (𝓝 0) := by
    have := ((hρ.const_div_atTop (2 * ((2 * L + 1 : ℕ) : ℝ))).pow d).const_mul (T ^ 2)
    rwa [zero_pow (by omega), mul_zero] at this
  have hlim := (((t1.add (((((tendsto_const_nhds (x := (1 : ℝ))).add t2).mul (hβ.pow 2)).add
    t3).add t4)).add (tendsto_const_nhds (x := 2 * T * (T ^ 2 * δ)))).sub
      (hα.const_mul (2 * e))).add (tendsto_const_nhds (x := e ^ 2))
  have hval : 0 + (((1 + 0) * e ^ 2 + 0) + 0) + 2 * T * (T ^ 2 * δ) - 2 * e * e + e ^ 2 < η := by
    have : 2 * T * (T ^ 2 * δ) = η / 2 := by rw [hδ]; field_simp; ring
    rw [this]; nlinarith
  filter_upwards [hlim.eventually (gt_mem_nhds hval), hdel, htop.eventually_ge_atTop 3,
    hρ.eventually_ge_atTop (4 * ((L : ℝ) + 1)),
    hm2.eventually (lt_mem_nhds (by linarith : lam / 2 < lam)),
    hm2.eventually (gt_mem_nhds (by linarith : lam < 2 * lam))] with j h1 h2 h3 h4 h5 h6
  refine le_trans ?_ h1.le
  have hρ0 : 0 < ρ j := by linarith [Nat.cast_nonneg (α := ℝ) L]
  have hρd : 0 < ρ j ^ d := by positivity
  rw [lt_div_iff₀ hρd] at h5
  rw [div_lt_iff₀ hρd] at h6
  generalize n j = k at *
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have e1 : m + 2 - 2 = m := by omega
  have e2 : m + 2 - 1 = m + 1 := by omega
  rw [e1] at h5 h6 ⊢
  rw [e2] at h2 ⊢
  have hm1 : 1 ≤ m := by omega
  exact avg_sq_le hρ0 (by push_cast; linarith) hT0 hC.le hm1
    (fun F hF hFm j₁ j₂ hj => hfar (ρ j) m h4 hm1 h5.le h6.le F T hT hF hFm j₁ j₂ hj) h2

/-- Union bound that reduces the convergence of the variance factor to truncated averages. -/
lemma prob_le (hΩ : IsBody Ω) {R T N ε e v : ℝ} {m : ℕ} (hT : 0 < T) (hTN : T ≤ N) (hε : 0 < ε)
    (hmp : m + 1 ≤ pc Ω R)
    (hv : |((m + 1 : ℕ) : ℝ) / pc Ω R * e - v| ≤ ε / 4) :
    volume.real {x : Fin (m + 1) → Tor d | ε ≤ |noiseV Ω R x - v|} ≤
      ((m + 1 : ℕ) : ℝ) * volume.real {z : Smp d m | wT (Qf Ω R) (range z.1) z.2 < 1 / N} +
      4 / ε * (∫ z : Smp d m, (cut N (wT (Qf Ω R) (range z.1) z.2) -
          cut T (wT (Qf Ω R) (range z.1) z.2))) +
      16 / ε ^ 2 * ∫ x : Fin (m + 1) → Tor d, (avg Ω R T x - e) ^ 2 := by
  have hN : 0 < N := hT.trans_le hTN
  set Q := Qf Ω R with hQ
  set p : ℝ := ((pc Ω R : ℕ) : ℝ) with hp
  have hp0 : 0 < p := by rw [hp]; exact_mod_cast pc_pos hΩ R
  set W : Fin (m + 1) → (Fin (m + 1) → Tor d) → ℝ := fun i x => wT Q (x '' {i}ᶜ) (x i) with hW
  set Dx : (Fin (m + 1) → Tor d) → ℝ := fun x => avg Ω R N x - avg Ω R T x with hDx
  have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hnp : ((m + 1 : ℕ) : ℝ) / p ≤ 1 := by
    rw [div_le_one hp0, hp]; exact_mod_cast hmp
  have hnp0 : 0 ≤ ((m + 1 : ℕ) : ℝ) / p := by positivity
  have hDn : ∀ x, 0 ≤ Dx x := fun x => sub_nonneg.2
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => cut_mono hT hTN _) (by positivity))
  have iW : ∀ {S : ℝ}, 0 < S → ∀ i, Integrable fun x : Fin (m + 1) → Tor d =>
      cut S (wT Q (x '' {i}ᶜ) (x i)) := fun hS i =>
    integrable_of_abs_le ((continuous_cut hS).measurable.comp (measurable_node Q i))
      fun x => abs_cut_le hS _
  have hmean : ∀ {S : ℝ}, 0 < S → ∫ x : Fin (m + 1) → Tor d, avg Ω R S x =
      ∫ z : Smp d m, cut S (wT Q (range z.1) z.2) := fun {S} hS => by
    simp only [avg]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => iW hS i]
    simp_rw [fun i : Fin (m + 1) => integral_node i fun B y => cut S (wT Q B y)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [inv_mul_cancel_left₀ hn0.ne']
  have iavg : ∀ {S : ℝ}, 0 < S → Integrable fun x : Fin (m + 1) → Tor d => avg Ω R S x :=
    fun hS => (integrable_finsetSum _ fun i _ => iW hS i).const_mul _
  have iS : ∀ {S : ℝ}, 0 < S → Integrable fun z : Smp d m => cut S (wT Q (range z.1) z.2) :=
    fun hS => integrable_of_abs_le ((continuous_cut hS).measurable.comp (measurable_smp Q m))
      fun z => abs_cut_le hS _
  have hED : ∫ x, Dx x = ∫ z : Smp d m, (cut N (wT Q (range z.1) z.2) -
      cut T (wT Q (range z.1) z.2)) := by
    rw [integral_sub (iavg hN) (iavg hT), integral_sub (iS hN) (iS hT), hmean hN, hmean hT]
  -- the exceptional sets
  set E0 : Set (Fin (m + 1) → Tor d) := {x | (gram Ω R x).det = 0} with hE0
  set E1 : Set (Fin (m + 1) → Tor d) := ⋃ i, {x | W i x < 1 / N} with hE1
  set E2 : Set (Fin (m + 1) → Tor d) := {x | ε / 4 ≤ Dx x} with hE2
  set E3 : Set (Fin (m + 1) → Tor d) := {x | ε ^ 2 / 16 ≤ (avg Ω R T x - e) ^ 2} with hE3
  have hsub : {x : Fin (m + 1) → Tor d | ε ≤ |noiseV Ω R x - v|} ⊆ E0 ∪ E1 ∪ E2 ∪ E3 := by
    intro x hx
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := hcon
    have h0' : (gram Ω R x).det ≠ 0 := h0
    have h1' : ∀ i, 1 / N ≤ W i x := fun i => by
      by_contra hc
      exact h1 (mem_iUnion.2 ⟨i, not_le.1 hc⟩)
    have h2' : Dx x < ε / 4 := not_le.1 h2
    have h3' : (avg Ω R T x - e) ^ 2 < (ε / 4) ^ 2 := by
      have := not_le.1 (show ¬ ε ^ 2 / 16 ≤ (avg Ω R T x - e) ^ 2 from h3)
      calc _ < ε ^ 2 / 16 := this
        _ = _ := by ring
    have h4 : |avg Ω R T x - e| < ε / 4 := by
      have := sq_lt_sq.1 h3'
      rwa [abs_of_pos (by positivity : 0 < ε / 4)] at this
    have h5 : noiseV Ω R x = ((m + 1 : ℕ) : ℝ) / p * (Dx x + avg Ω R T x) := by
      rw [noiseV_eq hΩ R x h0']
      have h6 : ∀ i, (wT Q (x '' {i}ᶜ) (x i))⁻¹ = cut N (wT Q (x '' {i}ᶜ) (x i)) := fun i =>
        (cut_eq hN (by rw [← one_div]; exact h1' i)).symm
      simp only [hDx, sub_add_cancel, avg]
      rw [Finset.sum_congr rfl fun i _ => h6 i]
      have h7 : ∀ S : ℝ, ((m + 1 : ℕ) : ℝ) / p * ((((m + 1 : ℕ) : ℝ))⁻¹ * S) = p⁻¹ * S :=
        fun S => by rw [← mul_assoc, div_mul_eq_mul_div, mul_inv_cancel₀ hn0.ne', one_div]
      exact (h7 _).symm
    have h7 : noiseV Ω R x - v = ((m + 1 : ℕ) : ℝ) / p * Dx x +
        ((m + 1 : ℕ) : ℝ) / p * (avg Ω R T x - e) + (((m + 1 : ℕ) : ℝ) / p * e - v) := by
      rw [h5]; ring
    have h8 : |noiseV Ω R x - v| ≤ Dx x + |avg Ω R T x - e| +
        |((m + 1 : ℕ) : ℝ) / p * e - v| := by
      rw [h7]
      refine (abs_add_three _ _ _).trans (add_le_add_left (add_le_add ?_ ?_) _)
      · rw [abs_mul, abs_of_nonneg hnp0, abs_of_nonneg (hDn x)]
        exact mul_le_of_le_one_left (hDn x) hnp
      · rw [abs_mul, abs_of_nonneg hnp0]
        exact mul_le_of_le_one_left (abs_nonneg _) hnp
    have h9 : ε ≤ |noiseV Ω R x - v| := hx
    linarith
  have m0 : volume.real E0 = 0 := by
    have := ae_gram_det_ne_zero hΩ R hmp
    rw [ae_iff] at this
    rw [measureReal_def]
    have h1 : E0 = {x : Fin (m + 1) → Tor d | ¬ (gram Ω R x).det ≠ 0} := by
      ext x; simp [hE0]
    rw [h1, this, ENNReal.toReal_zero]
  have m1 : volume.real E1 ≤ ((m + 1 : ℕ) : ℝ) *
      volume.real {z : Smp d m | wT Q (range z.1) z.2 < 1 / N} := by
    refine (measureReal_iUnion_fintype_le _).trans (le_of_eq ?_)
    simp_rw [hW, fun i : Fin (m + 1) => measureReal_node i fun S y => wT Q S y < 1 / N]
    simp
  have m2 : volume.real E2 ≤ 4 / ε * ∫ z : Smp d m, (cut N (wT Q (range z.1) z.2) -
      cut T (wT Q (range z.1) z.2)) := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all volume hDn)
      ((iavg hN).sub (iavg hT)) (ε / 4)
    rw [hED] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    have h' : ε / 4 * volume.real E2 ≤ ∫ z : Smp d m, (cut N (wT Q (range z.1) z.2) -
      cut T (wT Q (range z.1) z.2)) := h
    linarith
  have m3 : volume.real E3 ≤ 16 / ε ^ 2 * ∫ x : Fin (m + 1) → Tor d, (avg Ω R T x - e) ^ 2 := by
    have hb : ∀ x : Fin (m + 1) → Tor d, |avg Ω R T x| ≤ T := fun x => by
      have := average_mem (Nat.succ_pos m) (T := T)
        (f := fun i => cut T (wT Q (x '' {i}ᶜ) (x i)))
        (fun i => (cut_pos hT _).le) fun i => cut_le hT _
      rw [avg, abs_of_nonneg this.1]; exact this.2
    have i3 : Integrable fun x : Fin (m + 1) → Tor d => (avg Ω R T x - e) ^ 2 :=
      integrable_of_abs_le (C := (T + |e|) ^ 2)
        (((measurable_avg R hT _).sub_const e).pow_const 2) fun x => by
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith [hb x])) 2
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all volume fun x => sq_nonneg _) i3
      (ε ^ 2 / 16)
    have h' : ε ^ 2 / 16 * volume.real E3 ≤
      ∫ x : Fin (m + 1) → Tor d, (avg Ω R T x - e) ^ 2 := h
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  calc _ ≤ volume.real (E0 ∪ E1 ∪ E2 ∪ E3) := measureReal_mono hsub
    _ ≤ volume.real E0 + volume.real E1 + volume.real E2 + volume.real E3 :=
        (measureReal_union_le _ _).trans (add_le_add_left ((measureReal_union_le _ _).trans
          (add_le_add_left (measureReal_union_le _ _) _)) _)
    _ ≤ _ := by linarith

/-- Convergence in probability of the variance factor. -/
lemma tendsto_noiseV (hd : 3 ≤ d) (hΩ : IsBody Ω) {γ v : ℝ} (hγ : 1 < γ)
    (hv : Tendsto (fun n : ℕ => ecut Ω γ (n + 1)) atTop (𝓝 (γ * v))) {R : ℕ → ℝ} {n : ℕ → ℕ}
    (hR : Regime Ω γ R n) : ProbTendsto n (fun m x => noiseV Ω (R m) x) v := by
  have hd1 : 1 ≤ d := by omega
  have hγ0 : 0 < γ := by linarith
  have hρ := hR.R_top
  have hn : Tendsto (fun j => (pc Ω (R j) : ℝ) / n j) atTop (𝓝 γ) := by
    simp_rw [pc_eq_ncard hΩ]; exact hR.ratio
  set γ₁ := (1 + γ) / 2 with hγ₁
  have h1 : 1 < γ₁ := by rw [hγ₁]; linarith
  have h2 : γ₁ < γ := by rw [hγ₁]; linarith
  obtain ⟨C, t₀, c, hC, ht, hc, htail⟩ := tail_bounds hd hΩ h1
  have htop := tendsto_node_top hd1 hΩ hγ hρ hn
  have htopR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp htop
  intro ε hε
  rw [← ENNReal.tendsto_toReal_iff (fun _ => measure_ne_top _ _) ENNReal.zero_ne_top,
    ENNReal.toReal_zero]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun _ =>
    ha.trans_le ENNReal.toReal_nonneg, fun θ hθ => ?_⟩
  -- the truncation level
  have hN1 : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hT1 : Tendsto (fun k : ℕ => 4 / ε * (4 * C * ((k : ℝ) + 1) ^ (-(1 / 4) : ℝ))) atTop
      (𝓝 0) := by
    have := (((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hN1).const_mul
      (4 * C)).const_mul (4 / ε)
    simpa using this
  have hT2 : Tendsto (fun k : ℕ => γ⁻¹ * ecut Ω γ (k + 1)) atTop (𝓝 v) := by
    have := hv.const_mul γ⁻¹
    rwa [inv_mul_cancel_left₀ hγ0.ne'] at this
  obtain ⟨k, hk1, hk2, hk3⟩ := ((hT1.eventually (gt_mem_nhds (by positivity : 0 < θ / 4))).and
    ((hT2.eventually (Metric.ball_mem_nhds v (by positivity : 0 < ε / 8))).and
      (hN1.eventually_ge_atTop t₀))).exists
  set T : ℝ := (k : ℝ) + 1 with hT
  have hT0 : 0 < T := by positivity
  have hTone : 1 ≤ T := by rw [hT]; linarith [Nat.cast_nonneg (α := ℝ) k]
  set e := ecut Ω γ T with he
  have hη : 0 < θ * ε ^ 2 / 64 := by positivity
  have hsq := avg_sq_small hd hΩ hγ hρ hn hTone hη
  have hratio : Tendsto (fun j => (n j : ℝ) / pc Ω (R j) * e) atTop (𝓝 (γ⁻¹ * e)) := by
    refine Tendsto.mul_const e ((hn.inv₀ hγ0.ne').congr fun j => ?_)
    rw [inv_div]
  have hsmall : Tendsto (fun j => C / (n j : ℝ)) atTop (𝓝 0) := htopR.const_div_atTop _
  have hexp : ∀ᶠ j in atTop, ((n j : ℝ)) ^ 2 ≤ Real.exp (c * R j) := by
    have hdiv := tendsto_node_div hd1 hΩ hγ hρ hn 0
    set lam := (volume Ω).toReal / γ
    have h3 := hdiv.eventually (gt_mem_nhds (lt_add_one lam))
    have h4 := (isLittleO_pow_exp_pos_mul_atTop (d * 2) hc).comp_tendsto hρ
    have hK : 0 < ((lam + 1) ^ 2 + 1)⁻¹ := by positivity
    filter_upwards [h3, h4.bound hK, hρ.eventually_ge_atTop 1] with j h5 h6 h7
    have hRj : 0 < R j := by linarith
    simp only [Function.comp, Nat.sub_zero] at h5 h6
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
      le_inv_mul_iff₀ (by positivity)] at h6
    rw [div_lt_iff₀ (by positivity)] at h5
    have h8 : 0 ≤ R j ^ (d * 2) := by positivity
    calc (n j : ℝ) ^ 2 ≤ ((lam + 1) * R j ^ d) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h5.le 2
      _ = (lam + 1) ^ 2 * R j ^ (d * 2) := by rw [mul_pow, ← pow_mul]
      _ ≤ ((lam + 1) ^ 2 + 1) * R j ^ (d * 2) := by nlinarith
      _ ≤ _ := h6
  filter_upwards [hsq, hratio.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 8)),
    hsmall.eventually (gt_mem_nhds (by positivity : 0 < θ / 4)), hexp,
    eventually_card_le (by linarith) h2 hn, hρ.eventually_ge_atTop 1,
    htopR.eventually_ge_atTop T, htop.eventually_ge_atTop 1] with j j1 j2 j3 j4 j5 j6 j7 j8
  change volume.real {x : Fin (n j) → Tor d | ε ≤ |noiseV Ω (R j) x - v|} < θ
  generalize n j = q at *
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
  set M : ℝ := ((m + 1 : ℕ) : ℝ) with hM
  have hM1 : 1 ≤ M := by rw [hM]; exact_mod_cast j8
  have hM0 : 0 < M := by linarith
  have hTM : T ≤ M ^ 2 := by nlinarith
  have hcard : (m : ℝ) + 1 ≤ pc Ω (R j) / γ₁ := by rw [hM] at j5; push_cast at j5; exact j5
  have hmp : m + 1 ≤ pc Ω (R j) := by
    have h9 : (pc Ω (R j) : ℝ) / γ₁ ≤ pc Ω (R j) := div_le_self (Nat.cast_nonneg _) h1.le
    have : (((m + 1 : ℕ)) : ℝ) ≤ pc Ω (R j) := j5.trans h9
    exact_mod_cast this
  have hve : |M / pc Ω (R j) * e - v| ≤ ε / 4 := by
    have a1 : |M / pc Ω (R j) * e - γ⁻¹ * e| < ε / 8 := by simpa [Real.dist_eq] using j2
    have a2 : |γ⁻¹ * e - v| < ε / 8 := by simpa [Real.dist_eq] using hk2
    have a3 := abs_sub_le (M / pc Ω (R j) * e) (γ⁻¹ * e) v
    linarith
  obtain ⟨b1, b2⟩ := htail (R j) j6 m hcard T (M ^ 2) hk3 hTM j4
  refine (prob_le hΩ hT0 hTM hε hmp hve).trans_lt ?_
  have c1 : M * volume.real {z : Smp d m | wT (Qf Ω (R j)) (range z.1) z.2 < 1 / M ^ 2} ≤
      C / M := by
    have b3 : (M ^ 2) ^ (-(5 / 4) : ℝ) ≤ (M ^ 2)⁻¹ := by
      rw [← Real.rpow_neg_one (M ^ 2)]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hM1) (by norm_num)
    calc _ ≤ M * (C * (M ^ 2)⁻¹) := by
          refine mul_le_mul_of_nonneg_left (b1.trans ?_) hM0.le
          exact mul_le_mul_of_nonneg_left b3 hC.le
      _ = _ := by field_simp
  have c2 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 4 / ε)
  have c3 := mul_le_mul_of_nonneg_left j1 (by positivity : 0 ≤ 16 / ε ^ 2)
  have c4 : 16 / ε ^ 2 * (θ * ε ^ 2 / 64) = θ / 4 := by field_simp; norm_num
  rw [c4] at c3
  linarith

lemma recip_facts (hd : 3 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    recip Ω γ ≠ ⊤ ∧
      Tendsto (fun n : ℕ => ecut Ω γ (n + 1)) atTop (𝓝 (recip Ω γ).toReal) := by
  obtain ⟨K, hK⟩ := cut_limit_bound hd hΩ hγ
  exact recip_of_bound (by omega) hΩ hK

lemma d3LimitV_eq (hΩ : IsBody Ω) (γ : ℝ) : d3LimitV Ω γ = 1 / γ * (recip Ω γ).toReal := by
  rw [d3LimitV, recip_eq hΩ]

lemma d3LimitV_ge (hd : 3 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    1 / (γ - 1) ≤ d3LimitV Ω γ := by
  have hγ0 : 0 < γ := by linarith
  have h1 := recip_ge (by omega : 2 ≤ d) hΩ hγ (recip_facts hd hΩ hγ).1
  rw [d3LimitV_eq hΩ]
  calc 1 / (γ - 1) = 1 / γ * (γ / (γ - 1)) := by
        have : γ - 1 ≠ 0 := by linarith
        field_simp
    _ ≤ _ := by gcongr

end Dim3

open Dim3

/-- **Part (c) of the theorem** (Section 12): the finite limit in dimension at least three and the
properties of the limit function. -/
theorem dim3_main (hd : 3 ≤ d) (hΩ : IsBody Ω) :
    (∀ γ > 1,
      (∫⁻ ω, invENN (pwValSup Ω (pppPoints ω)) ∂(pppMeasure d (pppIntensity Ω γ))) ≠ ⊤ ∧
      0 < d3LimitV Ω γ ∧
      1 / (γ - 1) ≤ d3LimitV Ω γ ∧
      ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => noiseV Ω (R m) x) (d3LimitV Ω γ)) ∧
    StrictAntiOn (d3LimitV Ω) (Set.Ioi 1) ∧
    Tendsto (d3LimitV Ω) (𝓝[>] 1) atTop ∧
    Tendsto (fun γ => γ * d3LimitV Ω γ) atTop (𝓝 1) := by
  have hd2 : 2 ≤ d := by omega
  have hpos : ∀ γ > 1, 0 < d3LimitV Ω γ := fun γ hγ =>
    (one_div_pos.2 (by linarith)).trans_le (d3LimitV_ge hd hΩ hγ)
  refine ⟨fun γ hγ => ⟨?_, hpos γ hγ, d3LimitV_ge hd hΩ hγ, fun R n hR => ?_⟩, ?_, ?_, ?_⟩
  · rw [recip_eq hΩ]; exact (recip_facts hd hΩ hγ).1
  · refine tendsto_noiseV hd hΩ hγ ?_ hR
    have h := (recip_facts hd hΩ hγ).2
    have hγ0 : γ ≠ 0 := by linarith [show (1 : ℝ) < γ from hγ]
    rwa [d3LimitV_eq hΩ, ← mul_assoc, mul_one_div_cancel hγ0, one_mul]
  · intro γ hγ γ' hγ' hlt
    have h1 : (1 : ℝ) < γ := hγ
    have h2 : (1 : ℝ) < γ' := hγ'
    have h3 := ENNReal.toReal_mono (recip_facts hd hΩ h1).1
      (recip_anti (by omega : 1 ≤ d) hΩ (by linarith) hlt.le)
    have h4 := hpos γ h1
    rw [d3LimitV_eq hΩ] at h4 ⊢
    rw [d3LimitV_eq hΩ]
    have h5 : 0 < (recip Ω γ).toReal := (mul_pos_iff_of_pos_left (by positivity)).1 h4
    calc 1 / γ' * (recip Ω γ').toReal ≤ 1 / γ' * (recip Ω γ).toReal := by gcongr
      _ < _ := mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt (by linarith) hlt) h5
  · have h1 : Tendsto (fun γ : ℝ => 1 / (γ - 1)) (𝓝[>] 1) atTop := by
      have h2 : Tendsto (fun γ : ℝ => γ - 1) (𝓝[>] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun γ : ℝ => γ - 1) (𝓝 1) (𝓝 (1 - 1)) :=
            tendsto_id.sub_const 1
          rw [sub_self] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with γ hγ
          exact sub_pos.2 hγ
      simp_rw [one_div]
      exact tendsto_inv_nhdsGT_zero.comp h2
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [self_mem_nhdsWithin] with γ hγ using d3LimitV_ge hd hΩ hγ
  · refine (tendsto_recip hd2 hΩ fun γ hγ => (recip_facts hd hΩ hγ).1).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with γ hγ
    rw [d3LimitV_eq hΩ, ← mul_assoc, mul_one_div_cancel hγ.ne', one_mul]

end

end RandomNodeTrigonometricInterpolationHasSecond
