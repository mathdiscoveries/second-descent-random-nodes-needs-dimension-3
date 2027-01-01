/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.MeanLog
public import RandomNodeTrigonometricInterpolationHasSecond.Sublevel
public import RandomNodeTrigonometricInterpolationHasSecond.PutBack
public import RandomNodeTrigonometricInterpolationHasSecond.ChainAux
public import RandomNodeTrigonometricInterpolationHasSecond.ChainAsymp
public import RandomNodeTrigonometricInterpolationHasSecond.ChainInt

/-!
# The chain argument (Propositions 7 and 9, Corollary 8)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace Chain

lemma Dead.mono {Q : Finset (Fin d → ℤ)} {N : ℕ} {r : ℝ} {T T' : Set (Tor d)} (h : T ⊆ T')
    (hT : Dead Q N r T) : Dead Q N r T' := by
  obtain ⟨b, hb⟩ := hT
  exact ⟨b, fun y hy => (wT_anti h y).trans_lt (hb y hy)⟩

/-- A sample as one family of `m + 1` iid points, the distinguished point first. -/
lemma measurePreserving_cons (d m : ℕ) :
    MeasurePreserving (fun z : Smp d m => (Fin.cons z.2 z.1 : Fin (m + 1) → Tor d))
      volume volume := by
  have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Tor d) 0).symm
  have h2 : MeasurePreserving (Prod.swap : (Fin m → Tor d) × Tor d → Tor d × (Fin m → Tor d))
      volume volume := Measure.measurePreserving_swap
  have h3 := h1.comp h2
  convert h3 using 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]

end Chain

open Chain

/-- **Proposition 7.** Outside dead cubes it is very unlikely that the residual at a node stays
below `exp (-ζ ρ)` after the deletion of any few other nodes. -/
theorem chain_J (hd : 1 ≤ d) (hΩ : IsBody Ω) {ζ κ B A : ℝ} (hζ : 0 < ζ) (hκ : 0 < κ) (hB : 0 < B)
    (hA : 0 < A) :
    ∃ R₀ : ℝ, ∀ ρ, R₀ ≤ ρ → ∀ m : ℕ, (m : ℝ) ≤ A * ρ ^ d →
      volume.real {z : Smp d m | ¬ DeadB Ω ρ (insert z.2 (range z.1)) ∧
        ∀ J : Finset (Fin m), (J.card : ℝ) ≤ κ * ρ / Real.log ρ →
          wT (Qf Ω ρ) (z.1 '' (J : Set (Fin m))ᶜ) z.2 ≤ Real.exp (-ζ * ρ)} ≤
        Real.exp (-B * ρ) := by
  obtain ⟨c, C, hc, hC, hlow⟩ := volume_low_le hΩ
  have hA1 : 0 < A + 1 := by linarith
  obtain ⟨R₀, hR⟩ := eventually_atTop.1 (((ev_chain hd (B := B) hζ hκ hA1 hc hC).and
    (ev_cellN_le hd)).and (eventually_ge_atTop 1))
  refine ⟨R₀, fun ρ hρ m hm => ?_⟩
  obtain ⟨⟨⟨ht, hσ1, hfin⟩, hNρ⟩, hρ1⟩ := hR ρ hρ
  set n : ℝ := (A + 1) * ρ ^ d with hn
  set N := cellN d ρ with hN
  set σ := 16 * n ^ 2 * Real.exp (-ζ * ρ + ρ / N) with hσ
  set δ := C * σ ^ (c * (N / ρ)) with hδ
  set M := ⌊κ * ρ / Real.log ρ⌋₊ with hM
  set τ := 8 * n ^ 2 * Real.exp (-ζ * ρ) with hτ
  have hρd : 1 ≤ ρ ^ d := one_le_pow₀ hρ1
  have hn0 : 0 < n := by positivity
  have hσ0 : 0 < σ := by positivity
  have hcard : ((m + 1 : ℕ) : ℝ) ≤ n := by push_cast; rw [hn]; nlinarith
  have hτσ : τ < σ * Real.exp (-(ρ / N)) := by
    have h1 : σ * Real.exp (-(ρ / N)) = 16 * n ^ 2 * Real.exp (-ζ * ρ) := by
      rw [hσ, mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [h1, hτ]
    have : 0 < n ^ 2 * Real.exp (-ζ * ρ) := by positivity
    linarith
  have hQ : (Qf Ω ρ).Nonempty := ⟨0, zero_mem_Qf hΩ ρ⟩
  have hsub : {z : Smp d m | ¬ DeadB Ω ρ (insert z.2 (range z.1)) ∧
      ∀ J : Finset (Fin m), (J.card : ℝ) ≤ κ * ρ / Real.log ρ →
        wT (Qf Ω ρ) (z.1 '' (J : Set (Fin m))ᶜ) z.2 ≤ Real.exp (-ζ * ρ)} ⊆
      (fun z : Smp d m => (Fin.cons z.2 z.1 : Fin (m + 1) → Tor d)) ⁻¹'
        badChain (Qf Ω ρ) τ (ENNReal.ofReal δ) M Finset.univ := by
    rintro z ⟨hz, hJ⟩
    set x : Fin (m + 1) → Tor d := Fin.cons z.2 z.1 with hx
    have hrange : range x = insert z.2 (range z.1) := Fin.range_cons _ _
    refine mem_badChain hQ (Real.exp_pos _) ht le_rfl _ x 0 M Finset.univ (Finset.mem_univ _)
      (by simpa using hcard) (fun I' _ => ?_) fun J hJs hJc => ?_
    · refine hlow ρ N (one_le_cellN d hρ1) hNρ _ (fun h => hz ?_) σ ⟨hσ0, hσ1⟩ τ hτσ
      exact Dead.mono (hrange ▸ image_subset_range _ _) h
    · set J' : Finset (Fin m) := Finset.univ.filter fun i => i.succ ∈ J with hJ'
      have hcJ : J'.card ≤ J.card := by
        refine Finset.card_le_card_of_injOn Fin.succ (fun i hi => ?_)
          (Fin.succ_injective _).injOn
        exact (Finset.mem_filter.1 hi).2
      have hfl : (M : ℝ) ≤ κ * ρ / Real.log ρ :=
        Nat.floor_le (div_nonneg (by positivity) (Real.log_nonneg hρ1))
      have h1 := hJ J' (le_trans (by exact_mod_cast hcJ.trans hJc) hfl)
      refine le_of_eq_of_le (congrArg (fun T => wT (Qf Ω ρ) T (x 0)) ?_) h1
      ext y
      simp only [mem_image, Finset.mem_coe, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ,
        and_true, mem_compl_iff, hJ', Finset.mem_filter, true_and]
      constructor
      · rintro ⟨i, ⟨hi0, hiJ⟩, rfl⟩
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 hi0
        exact ⟨i, hiJ, by simp [hx]⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i.succ, ⟨Fin.succ_ne_zero _, hi⟩, by simp [hx]⟩
  have hvol : volume {z : Smp d m | ¬ DeadB Ω ρ (insert z.2 (range z.1)) ∧
      ∀ J : Finset (Fin m), (J.card : ℝ) ≤ κ * ρ / Real.log ρ →
        wT (Qf Ω ρ) (z.1 '' (J : Set (Fin m))ᶜ) z.2 ≤ Real.exp (-ζ * ρ)} ≤
      ENNReal.ofReal (Real.exp (-B * ρ)) := by
    refine (measure_mono hsub).trans ?_
    rw [(measurePreserving_cons d m).measure_preimage
      (measurableSet_badChain _ _ _ _).nullMeasurableSet]
    refine (volume_badChain_le τ (ENNReal.ofReal δ) (n := ENNReal.ofReal n) M Finset.univ
      ?_).trans ?_
    · rw [Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcard
    · rw [← ENNReal.ofReal_mul hn0.le, ← ENNReal.ofReal_pow (by positivity)]
      exact ENNReal.ofReal_le_ofReal hfin
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le hvol

namespace Chain

lemma prod_univ_le_prod_image {m : ℕ} (x : Fin m → Tor d) (f : Tor d → ℝ) (h0 : ∀ u, 0 ≤ f u)
    (h1 : ∀ u, f u ≤ 1) (J : Finset (Fin m)) :
    ∏ i, f (x i) ≤ ∏ p ∈ J.image x, f p := by
  have h2 : ∏ i ∈ J, f (x i) ≤ ∏ p ∈ J.image x, f p := by
    induction J using Finset.induction_on with
    | empty => simp
    | insert i J hi ih =>
      rw [Finset.prod_insert hi, Finset.image_insert]
      by_cases hx : x i ∈ J.image x
      · rw [Finset.insert_eq_of_mem hx]
        exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => h0 _) (h1 _)).trans ih
      · rw [Finset.prod_insert hx]
        exact mul_le_mul_of_nonneg_left ih (h0 _)
  exact (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ J) (fun i _ => h0 _)
    fun i _ _ => h1 _).trans h2

/-- The use of Lemma 6 in the proof of Corollary 8. -/
lemma prod_le_of_put_back {ε ϑ c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hput : ∀ ρ ε : ℝ, 1 ≤ ρ → 0 < ε → ε ≤ 1 / 8 →
      ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ c₀ * ε * ρ →
        ∀ (S : Set (Tor d)) (J : Finset (Tor d)) (y : Tor d), (J : Set (Tor d)) ⊆ S →
          J.card ≤ M → y ∉ S →
          C₀⁻¹ * (c₀ * ε / M) ^ (2 * M) * (∏ j ∈ J, min 1 (ρ * ‖y - j‖)) ^ 2 *
              wT (Qf Ω ((1 - ε) * ρ)) (S \ J) y ≤ wT (Qf Ω ρ) S y)
    (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hϑ : 0 < ϑ) {ρ : ℝ} (hρ2 : 2 ≤ (1 - ε) * ρ)
    (hM : 1 ≤ ⌊ϑ / 16 * ((1 - ε) * ρ) / Real.log ((1 - ε) * ρ)⌋₊)
    (hlog : ϑ / 16 / (c₀ * ε) ≤ Real.log ((1 - ε) * ρ))
    {m : ℕ} (z : Smp d m) {s : ℝ} (hs : 0 < s) (hW : wT (Qf Ω ρ) (range z.1) z.2 < s)
    (J : Finset (Fin m))
    (hJ : (J.card : ℝ) ≤ ϑ / 16 * ((1 - ε) * ρ) / Real.log ((1 - ε) * ρ))
    (hJW : Real.exp (-(ϑ / 2) * ((1 - ε) * ρ)) <
      wT (Qf Ω ((1 - ε) * ρ)) (z.1 '' (J : Set (Fin m))ᶜ) z.2) :
    (∏ i, min 1 (ρ * ‖z.2 - z.1 i‖)) ^ 2 ≤ C₀ * (s * Real.exp (ϑ * ρ)) := by
  by_cases hmem : z.2 ∈ range z.1
  · obtain ⟨i, hi⟩ := hmem
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, sub_self, norm_zero, mul_zero]; simp),
      zero_pow two_ne_zero]
    positivity
  set ρ' := (1 - ε) * ρ with hρ'
  have hρ0 : 0 < ρ := by
    by_contra h; push Not at h; nlinarith
  have hρ'ρ : ρ' ≤ ρ := by rw [hρ']; nlinarith
  have hρρ' : ρ ≤ 2 * ρ' := by rw [hρ']; nlinarith
  have hL : 0 < Real.log ρ' := Real.log_pos (by linarith)
  set M := ⌊ϑ / 16 * ρ' / Real.log ρ'⌋₊ with hMdef
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hfl : (M : ℝ) ≤ ϑ / 16 * ρ' / Real.log ρ' := Nat.floor_le (by positivity)
  have hML : M * Real.log ρ' ≤ ϑ / 16 * ρ' := (le_div_iff₀ hL).1 hfl
  have hMc : (M : ℝ) ≤ c₀ * ε * ρ := by
    rw [div_le_iff₀ (by positivity)] at hlog
    have h1 : M * Real.log ρ' ≤ c₀ * ε * ρ' * Real.log ρ' := by
      calc M * Real.log ρ' ≤ ϑ / 16 * ρ' := hML
        _ ≤ (Real.log ρ' * (c₀ * ε)) * ρ' := by gcongr
        _ = _ := by ring
    exact (le_of_mul_le_mul_right h1 hL).trans (by gcongr)
  have hJS : ((J.image z.1 : Finset (Tor d)) : Set (Tor d)) ⊆ range z.1 := by
    rw [Finset.coe_image]; exact image_subset_range _ _
  have hJM : (J.image z.1).card ≤ M := Finset.card_image_le.trans (Nat.le_floor hJ)
  have h := (hput ρ ε (by linarith) hε hε' M hM hMc (range z.1) (J.image z.1) z.2 hJS hJM
    hmem).trans hW.le
  set Pr := (∏ j ∈ J.image z.1, min 1 (ρ * ‖z.2 - j‖)) ^ 2 with hPr
  have hPr0 : 0 ≤ Pr := sq_nonneg _
  have hW' : Real.exp (-(ϑ / 2) * ρ') ≤
      wT (Qf Ω ρ') (range z.1 \ (J.image z.1 : Finset (Tor d))) z.2 := by
    refine hJW.le.trans (wT_anti ?_ _)
    rintro _ ⟨⟨i, rfl⟩, hi⟩
    refine ⟨i, fun hiJ => hi ?_, rfl⟩
    exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hiJ)
  have hfac : Real.exp (-(ϑ / 4 * ρ')) ≤ (c₀ * ε / M) ^ (2 * M) := by
    have h1 : (ρ' ^ 2)⁻¹ ≤ c₀ * ε / M := by
      rw [le_div_iff₀ hM0, inv_mul_le_iff₀ (by positivity)]
      have h2 : ρ ≤ ρ' ^ 2 := by nlinarith
      calc (M : ℝ) ≤ c₀ * ε * ρ := hMc
        _ ≤ c₀ * ε * ρ' ^ 2 := by gcongr
        _ = _ := by ring
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) h1 (2 * M))
    have h3 : ρ' ^ 2 = Real.exp (2 * Real.log ρ') := by
      rw [two_mul, Real.exp_add, Real.exp_log (by linarith), sq]
    rw [h3, ← Real.exp_neg, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast
    linarith
  have h4 : C₀⁻¹ * Real.exp (-(ϑ / 4 * ρ')) * Pr * Real.exp (-(ϑ / 2) * ρ') ≤ s := by
    refine le_trans ?_ h
    gcongr
  have h5 : Pr ≤ C₀ * (s * Real.exp (3 * ϑ / 4 * ρ')) := by
    have h6 : Real.exp (-(ϑ / 4 * ρ')) * Real.exp (-(ϑ / 2) * ρ') *
        Real.exp (3 * ϑ / 4 * ρ') = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
    calc Pr = C₀ * ((C₀⁻¹ * Real.exp (-(ϑ / 4 * ρ')) * Pr * Real.exp (-(ϑ / 2) * ρ')) *
          Real.exp (3 * ϑ / 4 * ρ')) := by
          have h7 : C₀ * C₀⁻¹ = 1 := mul_inv_cancel₀ hC₀.ne'
          linear_combination (-Pr) * h6 - Real.exp (-(ϑ / 4 * ρ')) * Real.exp (-(ϑ / 2) * ρ') *
            Real.exp (3 * ϑ / 4 * ρ') * Pr * h7
      _ ≤ _ := by gcongr
  have h8 : (∏ i, min 1 (ρ * ‖z.2 - z.1 i‖)) ^ 2 ≤ Pr := by
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun i _ => le_min zero_le_one (by positivity)) ?_ 2
    exact prod_univ_le_prod_image z.1 (fun u => min 1 (ρ * ‖z.2 - u‖))
      (fun u => le_min zero_le_one (by positivity)) (fun u => min_le_left _ _) J
  refine h8.trans (h5.trans ?_)
  gcongr
  nlinarith

end Chain

/-- **Corollary 8.** -/
theorem chain_tail (hd : 1 ≤ d) (hΩ : IsBody Ω) {ε q ϑ B A : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (hq : 0 < q) (hq' : q < d / 2) (hϑ : 0 < ϑ) (hB : 0 < B) (hA : 0 < A) :
    ∃ C R₀ : ℝ, 0 < C ∧ ∀ ρ, R₀ ≤ ρ → ∀ m : ℕ, (m : ℝ) ≤ A * ρ ^ d → ∀ s : ℝ, 0 < s →
      volume.real {z : Smp d m | wT (Qf Ω ρ) (range z.1) z.2 < s ∧
        ¬ DeadB Ω ((1 - ε) * ρ) (insert z.2 (range z.1))} ≤
        C * (s * Real.exp (ϑ * ρ)) ^ q + Real.exp (-B * ρ) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hput⟩ := put_back hd hΩ
  obtain ⟨C₁, hC₁, htail⟩ := exists_prod_tail hd hq hq' hA
  have hκ : 0 < ϑ / 16 := by positivity
  obtain ⟨R₁, hR₁⟩ := chain_J hd hΩ (show 0 < ϑ / 2 by positivity) hκ
    (show 0 < 2 * B by positivity) (show 0 < A * 2 ^ d by positivity)
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 ((ev_floor hκ).and
    (Real.tendsto_log_atTop.eventually_ge_atTop (ϑ / 16 / (c₀ * ε))))
  refine ⟨C₁ * C₀ ^ q, 2 * max (max R₁ R₂) 2, by positivity, fun ρ hρ m hm s hs => ?_⟩
  have hmax : max (max R₁ R₂) 2 ≤ ρ / 2 := by linarith
  have hρ4 : 2 ≤ ρ / 2 := (le_max_right _ _).trans hmax
  have hρ'2 : ρ / 2 ≤ (1 - ε) * ρ := by nlinarith
  set ρ' := (1 - ε) * ρ with hρ'
  have hR1' : R₁ ≤ ρ' := ((le_max_left _ _).trans (le_max_left _ _)).trans (hmax.trans hρ'2)
  have hR2' : R₂ ≤ ρ' := ((le_max_right _ _).trans (le_max_left _ _)).trans (hmax.trans hρ'2)
  obtain ⟨⟨hM, _⟩, hlog⟩ := hR₂ ρ' hR2'
  have hm' : (m : ℝ) ≤ A * 2 ^ d * ρ' ^ d := by
    have h3 : ρ ≤ 2 * ρ' := by linarith
    have h4 : 0 ≤ ρ := by linarith
    refine hm.trans ?_
    rw [mul_assoc, ← mul_pow]
    gcongr
  have h1 := hR₁ ρ' hR1' m hm'
  have hsE : 0 < s * Real.exp (ϑ * ρ) := by positivity
  have h2 := htail ρ (by linarith) m hm (C₀ * (s * Real.exp (ϑ * ρ))) (by positivity)
  have h2' : volume.real {z : Smp d m | (∏ i, min 1 (ρ * ‖z.2 - z.1 i‖)) ^ 2 ≤
      C₀ * (s * Real.exp (ϑ * ρ))} ≤ C₁ * C₀ ^ q * (s * Real.exp (ϑ * ρ)) ^ q := by
    refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h2).trans_eq ?_
    rw [Real.mul_rpow hC₀.le hsE.le, mul_assoc]
  refine (measureReal_mono (fun z hz => ?_)).trans ((measureReal_union_le _ _).trans
    (add_le_add h2' (h1.trans (Real.exp_le_exp.2 (by nlinarith)))))
  by_cases hJ : ∀ J : Finset (Fin m), (J.card : ℝ) ≤ ϑ / 16 * ρ' / Real.log ρ' →
      wT (Qf Ω ρ') (z.1 '' (J : Set (Fin m))ᶜ) z.2 ≤ Real.exp (-(ϑ / 2) * ρ')
  · exact Or.inr ⟨hz.2, hJ⟩
  · push Not at hJ
    obtain ⟨J, hJc, hJW⟩ := hJ
    exact Or.inl (prod_le_of_put_back hc₀ hC₀ hput hε hε' hϑ (hρ4.trans hρ'2) hM hlog z hs hz.1 J
      hJc hJW)

namespace Chain

lemma volume_closedBall_tor {N : ℕ} (hN : 1 ≤ N) (b : Tor d) :
    volume (Metric.closedBall b (1 / (2 * (N : ℝ)))) = ENNReal.ofReal ((1 / (N : ℝ)) ^ d) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 2 * (1 / (2 * (N : ℝ))) = 1 / N := by field_simp
  have h2 : (1 : ℝ) / N ≤ 1 := (div_le_one (by linarith)).2 hN1
  rw [volume_pi_closedBall _ (by positivity)]
  simp only [AddCircle.volume_closedBall, h1, min_eq_right h2, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (by positivity)]

/-- Markov's inequality for the mean logarithm. -/
lemma volume_dead_le {Q : Finset (Fin d → ℤ)} {m N : ℕ} (hm : m < Q.card) (hN : 1 ≤ N) {r : ℝ}
    (hr : 0 < r) :
    volume {x : Fin m → Tor d | Dead Q N r (range x)} ≤
      ENNReal.ofReal ((Q.card : ℝ) / (Q.card - m) * Real.log Q.card / (r * (1 / (N : ℝ)) ^ d)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hw : Measurable fun z : Smp d m => wT Q (range z.1) z.2 :=
    measurable_wT_range (fun i => (continuous_apply i).comp continuous_fst) continuous_snd
  have hw' : Measurable fun z : Smp d m => ENNReal.ofReal (-Real.log (wT Q (range z.1) z.2)) :=
    (Real.measurable_log.comp hw).neg.ennreal_ofReal
  let F : (Fin m → Tor d) → ℝ≥0∞ := fun x =>
    ∫⁻ y, ENNReal.ofReal (-Real.log (wT Q (range x) y))
  have hF : Measurable F := hw'.lintegral_prod_right'
  have hFint : ∫⁻ x, F x ≤ ENNReal.ofReal ((Q.card : ℝ) / (Q.card - m) * Real.log Q.card) := by
    refine le_of_eq_of_le ?_ (mean_log hm)
    exact (lintegral_prod _ hw'.aemeasurable).symm
  set θ : ℝ := r * (1 / (N : ℝ)) ^ d with hθ
  have hθ0 : 0 < θ := by positivity
  have hae : ∀ᵐ x : Fin m → Tor d, ∀ᵐ y : Tor d, 0 < wT Q (range x) y :=
    Measure.ae_ae_of_ae_prod (ae_wT_pos hm)
  have hsub : ∀ᵐ x : Fin m → Tor d, Dead Q N r (range x) → ENNReal.ofReal θ ≤ F x := by
    filter_upwards [hae] with x hx hdead
    obtain ⟨b, hb⟩ := hdead
    calc ENNReal.ofReal θ = ∫⁻ _y in Metric.closedBall b (1 / (2 * (N : ℝ))), ENNReal.ofReal r := by
          rw [setLIntegral_const, volume_closedBall_tor hN, ← ENNReal.ofReal_mul hr.le]
      _ ≤ ∫⁻ y in Metric.closedBall b (1 / (2 * (N : ℝ))),
            ENNReal.ofReal (-Real.log (wT Q (range x) y)) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_of_ae hx,
            ae_restrict_mem Metric.isClosed_closedBall.measurableSet] with y hy hyb
          refine ENNReal.ofReal_le_ofReal ?_
          have := (Real.log_le_iff_le_exp hy).2 (hb y hyb).le
          linarith
      _ ≤ F x := setLIntegral_le_lintegral _ _
  have h1 : volume {x : Fin m → Tor d | Dead Q N r (range x)} ≤
      volume {x : Fin m → Tor d | ENNReal.ofReal θ ≤ F x} := measure_mono_ae hsub
  have h2 := mul_meas_ge_le_lintegral hF (ENNReal.ofReal θ) (μ := volume)
  have hθt : ENNReal.ofReal θ ≠ 0 := (ENNReal.ofReal_pos.2 hθ0).ne'
  refine h1.trans ?_
  rw [ENNReal.ofReal_div_of_pos hθ0, ENNReal.le_div_iff_mul_le (Or.inl hθt)
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h2.trans hFint

/-- The remark after (6.1). -/
lemma ev_dead (hd : 1 ≤ d) (hΩ : IsBody Ω) {Γ : ℝ} (hΓ : 0 < Γ) : ∀ᶠ ρ : ℝ in atTop,
    Γ * Real.log (pc Ω ρ) / (ρ / cellN d ρ * (1 / (cellN d ρ : ℝ)) ^ d) ≤
      ρ ^ (-(1 / 2) : ℝ) / 2 := by
  obtain ⟨C, hC, hpc⟩ := PutBack.pc_le hd hΩ
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  set D : ℝ := Γ * (|Real.log C| + d) * 2 ^ (d + 1) with hD
  have hD0 : 0 < D := by positivity
  filter_upwards [ev_log_le (2 * D) (show (0 : ℝ) < 1 / 4 by norm_num),
    Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop 1] with ρ h1 h2 h3
  have hρ : 0 < ρ := by linarith
  set N : ℝ := (cellN d ρ : ℝ) with hN
  have hN1 : 1 ≤ N := by rw [hN]; exact_mod_cast one_le_cellN d h3
  have hN0 : 0 < N := by linarith
  have hp1 : (1 : ℝ) ≤ pc Ω ρ := by exact_mod_cast pc_pos hΩ ρ
  have hlog : Real.log (pc Ω ρ) ≤ (|Real.log C| + d) * Real.log ρ := by
    calc Real.log (pc Ω ρ) ≤ Real.log (C * ρ ^ d) := Real.log_le_log (by linarith) (hpc ρ h3)
      _ = Real.log C + d * Real.log ρ := by
          rw [Real.log_mul hC.ne' (by positivity), Real.log_pow]
      _ ≤ |Real.log C| * Real.log ρ + d * Real.log ρ := by
          have h4 := le_abs_self (Real.log C)
          have h5 : |Real.log C| * 1 ≤ |Real.log C| * Real.log ρ := by gcongr
          linarith
      _ = _ := by ring
  have hNpow : N ^ (d + 1) ≤ 2 ^ (d + 1) * ρ ^ (1 / 8 : ℝ) := by
    calc N ^ (d + 1) ≤ (2 * ρ ^ (1 / (16 * (d : ℝ)))) ^ (d + 1) := by
          gcongr; exact cellN_le d h3
      _ = 2 ^ (d + 1) * ρ ^ (1 / (16 * (d : ℝ)) * ((d + 1 : ℕ) : ℝ)) := by
          rw [mul_pow, Real.rpow_mul hρ.le, Real.rpow_natCast]
      _ ≤ _ := by
          gcongr
          push_cast
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
  have hlogpc0 : 0 ≤ Real.log (pc Ω ρ) := Real.log_nonneg hp1
  have hmain : Γ * Real.log (pc Ω ρ) * N ^ (d + 1) ≤ ρ ^ (1 / 2 : ℝ) / 2 := by
    calc Γ * Real.log (pc Ω ρ) * N ^ (d + 1)
        ≤ Γ * ((|Real.log C| + d) * Real.log ρ) * (2 ^ (d + 1) * ρ ^ (1 / 8 : ℝ)) := by gcongr
      _ = (2 * D * Real.log ρ) * ρ ^ (1 / 8 : ℝ) / 2 := by rw [hD]; ring
      _ ≤ ρ ^ (1 / 4 : ℝ) * ρ ^ (1 / 8 : ℝ) / 2 := by gcongr
      _ = ρ ^ (3 / 8 : ℝ) / 2 := by rw [← Real.rpow_add hρ]; norm_num
      _ ≤ _ := by
          have h7 : ρ ^ (3 / 8 : ℝ) ≤ ρ ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h3 (by norm_num)
          linarith
  have heq : Γ * Real.log (pc Ω ρ) / (ρ / N * (1 / N) ^ d) =
      Γ * Real.log (pc Ω ρ) * N ^ (d + 1) / ρ := by
    rw [one_div, inv_pow, pow_succ]; field_simp
  rw [heq, div_le_iff₀ hρ]
  refine hmain.trans_eq ?_
  have h6 : ρ ^ (1 / 2 : ℝ) = ρ ^ (-(1 / 2) : ℝ) * ρ := by
    nth_rewrite 3 [← Real.rpow_one ρ]
    rw [← Real.rpow_add hρ]; norm_num
  rw [h6]; ring

end Chain

/-- Inequality (6.1): dead cubes are unlikely. -/
theorem dead_mean (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ R₀ : ℝ, ∀ ρ, R₀ ≤ ρ → ∀ m : ℕ, (m : ℝ) ≤ pc Ω ρ / γ →
      volume.real {x : Fin m → Tor d | DeadB Ω ρ (range x)} ≤ ρ ^ (-(1 / 2) : ℝ) / 2 := by
  have hΓ : 0 < γ / (γ - 1) := div_pos (by linarith) (by linarith)
  obtain ⟨R₀, hR⟩ := eventually_atTop.1 ((ev_dead hd hΩ hΓ).and (eventually_ge_atTop 1))
  refine ⟨R₀, fun ρ hρ m hm => ?_⟩
  obtain ⟨h1, h2⟩ := hR ρ hρ
  have hρ0 : 0 < ρ := by linarith
  have hp : (0 : ℝ) < pc Ω ρ := by exact_mod_cast pc_pos hΩ ρ
  have hp1 : (1 : ℝ) ≤ pc Ω ρ := by exact_mod_cast pc_pos hΩ ρ
  have hγ0 : 0 < γ := by linarith
  have hmγ : (m : ℝ) * γ ≤ pc Ω ρ := (le_div_iff₀ hγ0).1 hm
  have hmp : (m : ℝ) < pc Ω ρ := by
    rcases (Nat.cast_nonneg (α := ℝ) m).eq_or_lt with h0 | h0
    · rw [← h0]; exact hp
    · nlinarith
  have hmlt : m < (Qf Ω ρ).card := by exact_mod_cast hmp
  have hN := one_le_cellN d h2
  have hN0 : (0 : ℝ) < cellN d ρ := by exact_mod_cast hN
  have h3 := volume_dead_le hmlt hN (show 0 < ρ / cellN d ρ by positivity)
  refine (ENNReal.toReal_le_of_le_ofReal ?_ h3).trans (le_trans ?_ h1)
  · have : 0 ≤ Real.log ((Qf Ω ρ).card : ℝ) := Real.log_nonneg hp1
    have h4 : 0 < ((Qf Ω ρ).card : ℝ) - m := sub_pos.2 hmp
    positivity
  · change (pc Ω ρ : ℝ) / (pc Ω ρ - m) * Real.log (pc Ω ρ) / _ ≤ _
    have h4 : 0 ≤ Real.log (pc Ω ρ : ℝ) := Real.log_nonneg hp1
    have h5 : (pc Ω ρ : ℝ) / (pc Ω ρ - m) ≤ γ / (γ - 1) := by
      rw [div_le_div_iff₀ (sub_pos.2 hmp) (by linarith)]
      nlinarith
    gcongr

namespace Chain

lemma tendsto_pc_div (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    Tendsto (fun ρ : ℝ => (pc Ω ρ : ℝ) / ρ ^ d) atTop (𝓝 (volume Ω).toReal) := by
  obtain ⟨C, hC, h⟩ := pc_asymptotic hΩ
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun ρ : ℝ => C * ρ⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_ge_atTop 1] with ρ hρ
  have hρ0 : 0 < ρ := by linarith
  have h2 : (pc Ω ρ : ℝ) / ρ ^ d - (volume Ω).toReal =
      ((pc Ω ρ : ℝ) - (volume Ω).toReal * ρ ^ d) / ρ ^ d := by field_simp
  rw [h2, Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < ρ ^ d by positivity),
    div_le_iff₀ (by positivity)]
  refine (h ρ hρ).trans_eq ?_
  have h3 : ρ ^ d = ρ * ρ ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
  rw [h3, mul_assoc, inv_mul_cancel_left₀ hρ0.ne']

/-- The choice of `ε` in the proof of Proposition 9. -/
lemma exists_eps (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ γ' : ℝ} (hγ' : 0 < γ') (h : γ' < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 8 ∧ ∀ᶠ ρ : ℝ in atTop,
      (pc Ω ρ : ℝ) / γ ≤ pc Ω ((1 - ε) * ρ) / γ' := by
  have hγ : 0 < γ := hγ'.trans h
  have hV : 0 < (volume Ω).toReal := volume_body_toReal_pos hΩ.compact hΩ.int
  have h1 : Tendsto (fun ε : ℝ => (1 - ε) ^ d) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun ε : ℝ => (1 - ε) ^ d := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, hε1, hε0, hε8⟩ := ((h1.eventually (lt_mem_nhds ((div_lt_one hγ).2 h))).and
    (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 8 by norm_num))).exists
  refine ⟨ε, hε0, hε8, ?_⟩
  have hε' : 0 < 1 - ε := by linarith
  have h2 := (tendsto_pc_div hd hΩ).const_mul γ'
  have h3 := (((tendsto_pc_div hd hΩ).comp (tendsto_id.const_mul_atTop hε')).const_mul
    ((1 - ε) ^ d)).const_mul γ
  have h4 : γ' * (volume Ω).toReal < γ * ((1 - ε) ^ d * (volume Ω).toReal) := by
    rw [div_lt_iff₀ hγ] at hε1
    nlinarith
  filter_upwards [h2.eventually_lt h3 h4, eventually_gt_atTop 0] with ρ h5 hρ
  simp only [Function.comp_apply, id_eq] at h5
  have hρd : 0 < ρ ^ d := by positivity
  have h6 : (1 - ε) ^ d * ((pc Ω ((1 - ε) * ρ) : ℝ) / ((1 - ε) * ρ) ^ d) =
      (pc Ω ((1 - ε) * ρ) : ℝ) / ρ ^ d := by rw [mul_pow]; field_simp
  rw [h6, mul_div_assoc', mul_div_assoc', div_lt_div_iff_of_pos_right hρd] at h5
  rw [div_le_div_iff₀ hγ hγ']
  linarith

lemma measure_preimage_le {X Y : Type*} [MeasureSpace X] [MeasureSpace Y] {f : X → Y}
    (hf : MeasurePreserving f volume volume) (E : Set Y) :
    volume (f ⁻¹' E) ≤ volume E := by
  calc volume (f ⁻¹' E) ≤ volume (f ⁻¹' toMeasurable volume E) :=
        measure_mono (preimage_mono (subset_toMeasurable _ _))
    _ = volume E := by
        rw [hf.measure_preimage (measurableSet_toMeasurable _ _).nullMeasurableSet,
          measure_toMeasurable]

/-- The union bound over the nodes in the proof of Proposition 9 is negligible. -/
lemma ev_union (d : ℕ) (A C : ℝ) {ξ : ℝ} (hξ : 0 < ξ) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ ρ : ℝ in atTop,
    A * ρ ^ d * (C * (Real.exp (-ξ * ρ) * Real.exp (ξ / 2 * ρ)) ^ (1 / 4 : ℝ) + Real.exp (-1 * ρ)) ≤
      ρ ^ (-(1 / 2) : ℝ) / 4 := by
  filter_upwards [ev_poly_le_exp_one (8 * (A * C)) (d + 1 / 2) (show 0 < ξ / 8 by positivity),
    ev_poly_le_exp_one (8 * A) (d + 1 / 2) one_pos, eventually_gt_atTop 0] with ρ h1 h2 hρ
  have h3 : (Real.exp (-ξ * ρ) * Real.exp (ξ / 2 * ρ)) ^ (1 / 4 : ℝ) =
      (Real.exp (ξ / 8 * ρ))⁻¹ := by
    rw [← Real.exp_add, ← Real.exp_mul, ← Real.exp_neg]; congr 1; ring
  have h4 : Real.exp (-1 * ρ) = (Real.exp (1 * ρ))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
  have h5 : ρ ^ ((d : ℝ) + 1 / 2) = ρ ^ d * ρ ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_add hρ, Real.rpow_natCast]
  have hs : 0 < ρ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hρ _
  rw [h5] at h1 h2
  rw [h3, h4, Real.rpow_neg hρ.le]
  have h6 : A * ρ ^ d * C * (Real.exp (ξ / 8 * ρ))⁻¹ ≤ (ρ ^ (1 / 2 : ℝ))⁻¹ / 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc A * ρ ^ d * C = (ρ ^ (1 / 2 : ℝ))⁻¹ / 8 * (8 * (A * C) * (ρ ^ d * ρ ^ (1 / 2 : ℝ))) := by
          field_simp
      _ ≤ _ := by gcongr
  have h7 : A * ρ ^ d * (Real.exp (1 * ρ))⁻¹ ≤ (ρ ^ (1 / 2 : ℝ))⁻¹ / 8 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    calc A * ρ ^ d = (ρ ^ (1 / 2 : ℝ))⁻¹ / 8 * (8 * A * (ρ ^ d * ρ ^ (1 / 2 : ℝ))) := by
          field_simp
      _ ≤ _ := by gcongr
  linarith

end Chain

/-- **Proposition 9.** A first bound for all residuals at the nodes. -/
theorem first_eig (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ ξ : ℝ} (hγ : 1 < γ) (hξ : 0 < ξ) :
    ∃ R₀ : ℝ, ∀ ρ, R₀ ≤ ρ → ∀ m : ℕ, (m : ℝ) ≤ pc Ω ρ / γ →
      volume.real {x : Fin m → Tor d |
        ∃ i, wT (Qf Ω ρ) (x '' {i}ᶜ) (x i) < Real.exp (-ξ * ρ)} ≤ ρ ^ (-(1 / 2) : ℝ) := by
  have hγ1 : 1 < (1 + γ) / 2 := by linarith
  obtain ⟨ε, hε, hε8, hεγ⟩ := exists_eps hd hΩ (show 0 < (1 + γ) / 2 by linarith)
    (show (1 + γ) / 2 < γ by linarith)
  obtain ⟨A, hA, hpc⟩ := PutBack.pc_le hd hΩ
  obtain ⟨R₁, hR₁⟩ := dead_mean hd hΩ hγ1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨C, R₂, hC, hR₂⟩ := chain_tail hd hΩ hε hε8 (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (1 : ℝ) / 4 < d / 2 by linarith) (show 0 < ξ / 2 by positivity) one_pos hA
  obtain ⟨R₃, hR₃⟩ := eventually_atTop.1 (hεγ.and (ev_union d A C hξ hA hC))
  refine ⟨max (max (2 * |R₁|) R₂) (max R₃ 1), fun ρ hρ m hm => ?_⟩
  have hρ1 : 1 ≤ ρ := ((le_max_right _ _).trans (le_max_right _ _)).trans hρ
  have hρR₁ : 2 * |R₁| ≤ ρ := ((le_max_left _ _).trans (le_max_left _ _)).trans hρ
  have hρR₂ : R₂ ≤ ρ := ((le_max_right _ _).trans (le_max_left _ _)).trans hρ
  have hρR₃ : R₃ ≤ ρ := ((le_max_left _ _).trans (le_max_right _ _)).trans hρ
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨hεp, hun⟩ := hR₃ ρ hρR₃
  have hγ0 : 0 < γ := by linarith
  have hp0 : (0 : ℝ) ≤ pc Ω ρ := Nat.cast_nonneg _
  have hmA : (m : ℝ) ≤ A * ρ ^ d := (hm.trans (div_le_self hp0 hγ.le)).trans (hpc ρ hρ1)
  have hρ' : ρ / 2 ≤ (1 - ε) * ρ := by nlinarith
  have hdead := hR₁ ((1 - ε) * ρ) (by linarith [le_abs_self R₁]) m (hm.trans hεp)
  have hroot : ((1 - ε) * ρ) ^ (-(1 / 2) : ℝ) / 2 ≤ 3 / 4 * ρ ^ (-(1 / 2) : ℝ) := by
    have h1 : 4 / 9 * ρ ≤ (1 - ε) * ρ := by nlinarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1
      (show (-(1 / 2) : ℝ) ≤ 0 by norm_num)
    have h3 : (4 / 9 : ℝ) ^ (-(1 / 2) : ℝ) = 3 / 2 := by
      rw [show (4 / 9 : ℝ) = (3 / 2) ^ (-2 : ℝ) by
        rw [Real.rpow_neg (by norm_num), Real.rpow_two]; norm_num,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [Real.mul_rpow (x := 4 / 9) (by norm_num) hρ0.le, h3] at h2
    linarith
  set b : ℝ := C * (Real.exp (-ξ * ρ) * Real.exp (ξ / 2 * ρ)) ^ (1 / 4 : ℝ) + Real.exp (-1 * ρ)
    with hb
  have hb0 : 0 ≤ b := by positivity
  have hnode : ∀ i : Fin m, volume.real {x : Fin m → Tor d |
      wT (Qf Ω ρ) (x '' {i}ᶜ) (x i) < Real.exp (-ξ * ρ) ∧
        ¬ DeadB Ω ((1 - ε) * ρ) (range x)} ≤ b := by
    intro i
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.pos; omega⟩
    have hk : (k : ℝ) ≤ A * ρ ^ d := le_trans (by push_cast; linarith) hmA
    refine le_trans ?_ (hR₂ ρ hρR₂ k hk (Real.exp (-ξ * ρ)) (Real.exp_pos _))
    have hmp := MeanLog.measurePreserving_smp (d := d) (Fin.succAbove_right_injective (p := i))
      (i := i) fun k => Fin.succAbove_ne i k
    refine ENNReal.toReal_mono (measure_ne_top _ _)
      (le_trans (measure_mono ?_) (measure_preimage_le hmp _))
    rintro x ⟨hx1, hx2⟩
    have h1 : range (fun k => x (i.succAbove k)) = x '' {i}ᶜ := by
      rw [← Fin.range_succAbove i, ← range_comp]; rfl
    have h2 : insert (x i) (x '' {i}ᶜ) = range x := by
      rw [← image_insert_eq, ← image_univ]; congr 1; ext j; simp [em]
    refine ⟨?_, ?_⟩
    · change wT (Qf Ω ρ) (range fun k => x (i.succAbove k)) (x i) < _
      rw [h1]; exact hx1
    · change ¬ DeadB Ω ((1 - ε) * ρ) (insert (x i) (range fun k => x (i.succAbove k)))
      rw [h1, h2]; exact hx2
  have hsub : {x : Fin m → Tor d | ∃ i, wT (Qf Ω ρ) (x '' {i}ᶜ) (x i) < Real.exp (-ξ * ρ)} ⊆
      {x : Fin m → Tor d | DeadB Ω ((1 - ε) * ρ) (range x)} ∪
        ⋃ i ∈ (Finset.univ : Finset (Fin m)), {x : Fin m → Tor d |
          wT (Qf Ω ρ) (x '' {i}ᶜ) (x i) < Real.exp (-ξ * ρ) ∧
            ¬ DeadB Ω ((1 - ε) * ρ) (range x)} := by
    rintro x ⟨i, hi⟩
    by_cases h : DeadB Ω ((1 - ε) * ρ) (range x)
    · exact Or.inl h
    · exact Or.inr (mem_biUnion (Finset.mem_univ i) ⟨hi, h⟩)
  have hsum : volume.real (⋃ i ∈ (Finset.univ : Finset (Fin m)), {x : Fin m → Tor d |
          wT (Qf Ω ρ) (x '' {i}ᶜ) (x i) < Real.exp (-ξ * ρ) ∧
            ¬ DeadB Ω ((1 - ε) * ρ) (range x)}) ≤ ρ ^ (-(1 / 2) : ℝ) / 4 := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun i _ =>
      hnode i).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hmA hb0).trans hun
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  linarith [hdead.trans hroot]

end

end RandomNodeTrigonometricInterpolationHasSecond
