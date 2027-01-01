/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.DeadRare
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Auxiliary steps for the reduction to a local problem
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.LocalReduction

open MeasureTheory Filter Topology Set Cells DeadRare
open scoped Classical ENNReal

noncomputable section

variable {d m : ℕ} {Ω : Set (Fin d → ℝ)}

/-! ### Probability of a bad cell -/

/-- One node against the others, as one point against independent points. -/
lemma volume_node (Q : Finset (Fin d → ℤ)) (τ : ℝ) (i : Fin (m + 1)) :
    volume.real {x : Fin (m + 1) → Tor d | wT Q (x '' {i}ᶜ) (x i) < τ} =
      volume.real {z : Smp d m | wT Q (range z.1) z.2 < τ} := by
  have hmp : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Tor d) i).trans
        MeasurableEquiv.prodComm) (volume : Measure (Fin (m + 1) → Tor d))
      (volume : Measure (Smp d m)) :=
    (Measure.measurePreserving_swap).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure (Tor d))) i)
  rw [Measure.real, Measure.real, ← hmp.measure_preimage_equiv]
  congr 2
  ext x
  have h1 : (range fun j : Fin m => x (i.succAbove j)) = x '' {i}ᶜ := by
    rw [← Fin.range_succAbove, ← range_comp]; rfl
  change _ ↔ wT Q (range fun j : Fin m => x (i.succAbove j)) (x i) < τ
  rw [h1]; rfl

/-- Union bound over the nodes of a cell. -/
lemma pbad_le {Q : Finset (Fin d → ℤ)} {τ b k₀ : ℝ} (hb : 0 ≤ b) (hk₀ : 0 ≤ k₀)
    (h : ∀ m : ℕ, (m + 1 : ℝ) ≤ k₀ →
      volume.real {z : Smp d m | wT Q (range z.1) z.2 < τ} ≤ b) (k : ℕ) (hk : (k : ℝ) ≤ k₀) :
    pbad Q τ k ≤ k₀ * b := by
  rcases k with _ | k
  · have : {x : Fin 0 → Tor d | ∃ i, wT Q (x '' {i}ᶜ) (x i) < τ} = ∅ := by
      ext x; simp
    rw [pbad, this, measureReal_empty]; positivity
  · have h1 : {x : Fin (k + 1) → Tor d | ∃ i, wT Q (x '' {i}ᶜ) (x i) < τ} =
        ⋃ i, {x | wT Q (x '' {i}ᶜ) (x i) < τ} := by ext x; simp
    push_cast at hk
    rw [pbad, h1]
    refine (measureReal_iUnion_fintype_le _).trans ?_
    simp_rw [volume_node]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul hk (h k hk) measureReal_nonneg hk₀

lemma tendsto_pow_mul_exp_neg_mul (n : ℕ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun l : ℝ => l ^ n * Real.exp (-b * l)) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop hb)).const_mul ((b ^ n)⁻¹)
  rw [mul_zero] at h
  refine h.congr fun l => ?_
  simp only [Function.comp_apply, id]
  rw [mul_pow, neg_mul]; field_simp

/-- Growth comparison for the mean number of deleted nodes. -/
lemma mean_growth (hd : 2 ≤ d) {C C₁ η ξ c : ℝ} (hC : 0 < C) (hC₁ : 0 < C₁) (hη : 0 < η)
    (hξ : 0 < ξ) (hc : 0 < c) :
    ∃ ℓ₀ : ℝ, ∀ l, ℓ₀ ≤ l → 4 ^ d * (C * l ^ d * (C * l ^ d * ((C₁ + 1) * Real.exp (-ξ * l / 4))) +
      η⁻¹ * Real.exp (-c * l ^ d)) ≤ l ^ d * Real.exp (-ξ * l / 9) := by
  have h1 : Tendsto (fun l : ℝ => 4 ^ d * C ^ 2 * (C₁ + 1) *
      (l ^ (2 * d) * Real.exp (-(ξ * (5 / 36)) * l))) atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_mul (2 * d) (b := ξ * (5 / 36)) (by positivity)).const_mul
      (4 ^ d * C ^ 2 * (C₁ + 1))
    simpa using this
  have h2 : Tendsto (fun l : ℝ => 4 ^ d * η⁻¹ * (l ^ 0 * Real.exp (-1 * l))) atTop (𝓝 0) := by
    have := (tendsto_pow_mul_exp_neg_mul 0 (b := 1) one_pos).const_mul (4 ^ d * η⁻¹)
    simpa using this
  obtain ⟨ℓ₀, H⟩ := eventually_atTop.1 ((h1.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and
    ((h2.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)).and
      ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop ((ξ / 9 + 1) / c)))))
  refine ⟨ℓ₀, fun l hl => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := H l hl
  have hl0 : 0 < l := by linarith
  set E := Real.exp (-ξ * l / 9) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have f1 : Real.exp (-ξ * l / 4) = Real.exp (-(ξ * (5 / 36)) * l) * E := by
    rw [hE, ← Real.exp_add]; congr 1; ring
  have f2 : Real.exp (-c * l ^ d) ≤ Real.exp (-1 * l) * E := by
    rw [hE, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [div_le_iff₀ hc] at e4
    have g1 : l ^ 2 ≤ l ^ d := pow_le_pow_right₀ e3 hd
    have g2 := mul_le_mul_of_nonneg_left g1 hc.le
    have g3 := mul_le_mul_of_nonneg_right e4 hl0.le
    nlinarith
  have f3 : 1 ≤ l ^ d := one_le_pow₀ e3
  rw [f1]
  calc _ ≤ 4 ^ d * (C * l ^ d * (C * l ^ d * ((C₁ + 1) * (Real.exp (-(ξ * (5 / 36)) * l) * E))) +
        η⁻¹ * (Real.exp (-1 * l) * E)) := by gcongr
    _ = (4 ^ d * C ^ 2 * (C₁ + 1) * (l ^ (2 * d) * Real.exp (-(ξ * (5 / 36)) * l)) +
        4 ^ d * η⁻¹ * (l ^ 0 * Real.exp (-1 * l))) * E := by ring
    _ ≤ 1 * E := by gcongr; linarith
    _ ≤ l ^ d * E := by gcongr

/-! ### Comparison of the residuals before and after the deletion -/

lemma measurableSet_eq_of_mem {X : Type*} [MeasurableSpace X] {G : X → Finset (Fin m)}
    (hG : ∀ i, MeasurableSet {x | i ∈ G x}) (I : Finset (Fin m)) :
    MeasurableSet {x | G x = I} := by
  have h1 : {x | G x = I} = ⋂ i, {x | i ∈ G x ↔ i ∈ I} := by
    ext x
    have : G x = I ↔ ∀ i, (i ∈ G x ↔ i ∈ I) := Finset.ext_iff
    simpa using this
  rw [h1]
  refine MeasurableSet.iInter fun i => ?_
  by_cases h : i ∈ I
  · simpa [h] using hG i
  · simp only [h, iff_false]; exact (hG i).compl

/-- (F2) and Markov's inequality for the points that were deleted. -/
lemma markov_removed {Q : Finset (Fin d → ℤ)} (hQ : Q.Nonempty)
    {G : (Fin m → Tor d) → Finset (Fin m)} (hG : ∀ i, MeasurableSet {x | i ∈ G x}) {t : ℝ}
    (ht : 0 < t) :
    volume.real {z : Smp d m | t ≤ wT Q ((G z.1).image z.1 : Finset (Tor d)) z.2 -
        wT Q (range z.1) z.2} ≤
      (∑ i, volume.real {x : Fin m → Tor d | i ∉ G x}) / (Q.card * t) := by
  have hQc : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ.card_pos
  set E := {z : Smp d m | t ≤ wT Q ((G z.1).image z.1 : Finset (Tor d)) z.2 -
        wT Q (range z.1) z.2} with hE
  have hEm : MeasurableSet E := by
    have h1 : E = ⋃ I : Finset (Fin m), (Prod.fst ⁻¹' {x | G x = I}) ∩
        {z : Smp d m | t ≤ wT Q (z.1 '' (I : Set (Fin m))) z.2 - wT Q (range z.1) z.2} := by
      ext z
      simp only [hE, mem_iUnion, mem_inter_iff, mem_preimage]
      constructor
      · intro h
        refine ⟨G z.1, rfl, ?_⟩
        have h' : t ≤ wT Q ((G z.1).image z.1 : Finset (Tor d)) z.2 - wT Q (range z.1) z.2 := h
        rw [Finset.coe_image] at h'; exact h'
      · rintro ⟨I, h1, h2⟩
        have h1' : G z.1 = I := h1
        subst h1'
        change t ≤ wT Q ((G z.1).image z.1 : Finset (Tor d)) z.2 - wT Q (range z.1) z.2
        rw [Finset.coe_image]; exact h2
    rw [h1]
    refine MeasurableSet.iUnion fun I =>
      (measurable_fst (measurableSet_eq_of_mem hG I)).inter (measurableSet_le measurable_const ?_)
    exact (measurable_wT_image (fun i => (continuous_apply i).comp continuous_fst) continuous_snd
      _).sub (measurable_wT_range (fun i => (continuous_apply i).comp continuous_fst)
        continuous_snd)
  have h2 : ∀ x : Fin m → Tor d, volume (Prod.mk x ⁻¹' E) ≤
      ∑ i, {x : Fin m → Tor d | i ∉ G x}.indicator
        (fun _ => ENNReal.ofReal (1 / (Q.card * t))) x := by
    intro x
    set S : Set (Tor d) := (((G x).image x : Finset (Tor d)) : Set (Tor d)) with hS
    set J : Finset (Tor d) := (G x)ᶜ.image x with hJ
    have hun : S ∪ J = range x := by
      rw [hS, hJ, Finset.coe_image, Finset.coe_image, ← image_union, Finset.coe_compl,
        union_compl_self, image_univ]
    have h3 := integral_wT_sub_le hQ S J
    rw [hun] at h3
    have hint : Integrable fun y => wT Q S y - wT Q (range x) y :=
      (integrable_wT _ _).sub (integrable_wT _ _)
    have h4 := mul_meas_ge_le_integral_of_nonneg (μ := (volume : Measure (Tor d)))
      (ae_of_all _ fun y => sub_nonneg.2 (wT_anti (hun ▸ subset_union_left) y)) hint t
    have h5 : volume.real {y | t ≤ wT Q S y - wT Q (range x) y} ≤
        ((G x)ᶜ.card : ℝ) * (1 / (Q.card * t)) := by
      have h6 : (J.card : ℝ) ≤ (G x)ᶜ.card := by exact_mod_cast Finset.card_image_le
      have h7 : (J.card : ℝ) / Q.card ≤ ((G x)ᶜ.card : ℝ) / Q.card := by gcongr
      have h8 := h4.trans (h3.trans h7)
      rw [mul_comm, ← le_div_iff₀ ht] at h8
      refine h8.trans_eq ?_
      field_simp
    have h9 : volume (Prod.mk x ⁻¹' E) ≤ ENNReal.ofReal (((G x)ᶜ.card : ℝ) * (1 / (Q.card * t))) :=
      (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 h5
    refine h9.trans_eq ?_
    have e2 : ∀ i, {x : Fin m → Tor d | i ∉ G x}.indicator
        (fun _ => ENNReal.ofReal (1 / (Q.card * t))) x =
        if i ∈ (G x)ᶜ then ENNReal.ofReal (1 / (Q.card * t)) else 0 := fun i => by
      rw [indicator_apply]
      exact if_congr (by rw [Finset.mem_compl]; rfl) rfl rfl
    simp_rw [e2]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have h3 : volume E ≤ ENNReal.ofReal
      ((∑ i, volume.real {x : Fin m → Tor d | i ∉ G x}) / (Q.card * t)) := by
    have hind : ∀ i ∈ (Finset.univ : Finset (Fin m)), Measurable
        ({x : Fin m → Tor d | i ∉ G x}.indicator
          fun _ => ENNReal.ofReal (1 / (Q.card * t))) := fun i _ =>
      measurable_const.indicator (hG i).compl
    calc volume E = ∫⁻ x : Fin m → Tor d, volume (Prod.mk x ⁻¹' E) := Measure.prod_apply hEm
      _ ≤ _ := lintegral_mono h2
      _ = ∑ i, ENNReal.ofReal (1 / (Q.card * t)) * volume {x : Fin m → Tor d | i ∉ G x} := by
          rw [lintegral_finsetSum _ hind]
          exact Finset.sum_congr rfl fun i _ => lintegral_indicator_const (hG i).compl _
      _ = _ := by
          rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
          refine Finset.sum_congr rfl fun i _ => ?_
          have e3 : volume.real {x : Fin m → Tor d | i ∉ G x} / (Q.card * t) =
              volume.real {x : Fin m → Tor d | i ∉ G x} * (1 / (Q.card * t)) :=
            div_eq_mul_one_div _ _
          rw [e3, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal, mul_comm]
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (Finset.sum_nonneg fun i _ => measureReal_nonneg) (by positivity)) h3

/-- From square roots to the residuals. -/
lemma sq_compare {u b s e : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hs : 0 ≤ s) (he : 0 ≤ e)
    (he1 : e ≤ 1) (hu : 0 ≤ u) (h : (1 - u) * √b - e ≤ √s) : (1 - 2 * u) * b - 2 * e ≤ s := by
  have h1 : √b ^ 2 = b := Real.sq_sqrt hb0
  have h2 : √s ^ 2 = s := Real.sq_sqrt hs
  have h3 : √b ≤ 1 := by simpa using Real.sqrt_le_sqrt hb1
  have h4 := Real.sqrt_nonneg b
  have h5 := Real.sqrt_nonneg s
  rcases le_total 1 u with hu1 | hu1
  · nlinarith
  · have h6 : (1 - u) * √b ≤ 1 := by nlinarith
    have h7 : 0 ≤ (1 - u) * √b := mul_nonneg (by linarith) h4
    have h8 : (1 - 2 * u) * b ≤ ((1 - u) * √b) ^ 2 := by
      rw [mul_pow, h1]; nlinarith [mul_nonneg (sq_nonneg u) hb0]
    rcases le_total ((1 - u) * √b) e with h9 | h9
    · nlinarith
    · have h10 : ((1 - u) * √b - e) ^ 2 ≤ √s ^ 2 := pow_le_pow_left₀ (by linarith) h 2
      nlinarith

/-- The value `r` at the additional node of a function of norm `n` against its residual. -/
lemma sqrt_compare {u a s e n r : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) (he : 0 ≤ e) (hn : 0 ≤ n)
    (hr0 : 0 ≤ r) (hnu : n ≤ 1 + u) (h : r ^ 2 ≤ n ^ 2 * s) (hr : a - e ≤ r) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) : (1 - u) * a - e ≤ √s := by
  have h1 : r ≤ n * √s := by
    have h2 : √(r ^ 2) ≤ √(n ^ 2 * s) := Real.sqrt_le_sqrt h
    rwa [Real.sqrt_sq hr0, Real.sqrt_mul (sq_nonneg n), Real.sqrt_sq hn] at h2
  have h3 := Real.sqrt_nonneg s
  have h4 : a - e ≤ (1 + u) * √s := hr.trans (h1.trans (mul_le_mul_of_nonneg_right hnu h3))
  have h5 : (1 + u) * ((1 - u) * a - e) ≤ (1 + u) * √s := by
    have h6 : 0 ≤ u ^ 2 * a := by positivity
    have h7 : 0 ≤ u * e := by positivity
    nlinarith
  exact le_of_mul_le_mul_left h5 (by linarith)

/-- Corollary 16, from the comparison of the local residual with the residual after deletion. -/
lemma localise_step (hd : 1 ≤ d) (hΩ : IsBody Ω) {C₂ c₃ ε : ℝ} (hC₂ : 0 < C₂) (hc₃ : 0 < c₃)
    (hε : 0 < ε) :
    ∃ ℓ₁ : ℝ, 1 ≤ ℓ₁ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₁ * K ≤ ρ →
      ∀ (m : ℕ) (G : (Fin m → Tor d) → Finset (Fin m)), (∀ i, MeasurableSet {x | i ∈ G x}) →
        ∑ i, volume.real {x : Fin m → Tor d | i ∉ G x} ≤
          ρ ^ d * Real.exp (-(c₃ * ε) * (ρ / K) / 9) →
        ∀ w : Smp d m → ℝ, (∀ z, 0 ≤ w z ∧ w z ≤ 1) →
          (∀ z, (1 - C₂ * (ε + K / ρ)) * √(w z) - Real.exp (-2 * (c₃ * ε) * (ρ / K)) ≤
            √(wT (Qf Ω ρ) ((G z.1).image z.1 : Finset (Tor d)) z.2)) →
          volume.real {z : Smp d m | wT (Qf Ω ρ) (range z.1) z.2 <
            (1 - 4 * C₂ * ε) * w z - Real.exp (-(c₃ / 20 * ε) * (ρ / K))} ≤
              Real.exp (-(c₃ / 20 * ε) * (ρ / K)) := by
  obtain ⟨a, C, ρ₀, ha, hC, hρ₀, hpcu, hpcl⟩ := pc_bounds hd hΩ
  set ξ := c₃ * ε with hξ
  have hξ0 : 0 < ξ := by positivity
  refine ⟨max (max 1 ρ₀) (max (1 / ε) (max (4 / ξ) (180 / (a * ξ)))), le_max_of_le_left
    (le_max_left _ _), fun K ρ hK hρ m G hG hsum w hw hcmp => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set l := ρ / K with hl
  have hll := (le_div_iff₀ hK0).2 hρ
  rw [← hl] at hll
  have g1 : 1 ≤ l := (le_max_left _ _).trans ((le_max_left _ _).trans hll)
  have g2 : ρ₀ ≤ l := (le_max_right _ _).trans ((le_max_left _ _).trans hll)
  have g3 : 1 / ε ≤ l := (le_max_left _ _).trans ((le_max_right _ _).trans hll)
  have g4 : 4 / ξ ≤ l :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hll))
  have g5 : 180 / (a * ξ) ≤ l :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hll))
  have hl0 : 0 < l := by linarith
  have hρl : ρ = l * K := by rw [hl]; field_simp
  have hlρ : l ≤ ρ := by rw [hρl]; exact le_mul_of_one_le_right hl0.le hK1
  have hρ0 : 0 < ρ := by linarith
  have hKρ : K / ρ = 1 / l := by rw [hl]; field_simp
  have hKε : K / ρ ≤ ε := by
    rw [hKρ, div_le_iff₀ hl0]; rw [div_le_iff₀ hε] at g3; linarith
  set e₀ := Real.exp (-(c₃ / 20 * ε) * l) with he₀
  have he₀0 : 0 < e₀ := Real.exp_pos _
  set e₁ := Real.exp (-2 * ξ * l) with he₁
  have he₁1 : e₁ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [mul_pos hξ0 hl0])
  rw [div_le_iff₀ hξ0] at g4
  have he : 4 * e₁ ≤ e₀ := by
    have h1 : e₀ = e₁ * Real.exp (39 / 20 * (l * ξ)) := by
      rw [he₀, he₁, ← Real.exp_add]; congr 1; rw [hξ]; ring
    have h2 : 4 ≤ Real.exp (39 / 20 * (l * ξ)) := by
      linarith [Real.add_one_le_exp (39 / 20 * (l * ξ))]
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
  have hsub : {z : Smp d m | wT (Qf Ω ρ) (range z.1) z.2 < (1 - 4 * C₂ * ε) * w z - e₀} ⊆
      {z | e₀ / 2 ≤ wT (Qf Ω ρ) ((G z.1).image z.1 : Finset (Tor d)) z.2 -
        wT (Qf Ω ρ) (range z.1) z.2} := by
    intro z hz
    have hz' : wT (Qf Ω ρ) (range z.1) z.2 < (1 - 4 * C₂ * ε) * w z - e₀ := hz
    have h1 : (1 - C₂ * (2 * ε)) * √(w z) - e₁ ≤
        √(wT (Qf Ω ρ) ((G z.1).image z.1 : Finset (Tor d)) z.2) := by
      refine le_trans ?_ (hcmp z)
      have : C₂ * (ε + K / ρ) ≤ C₂ * (2 * ε) := by gcongr; linarith
      have h2 := Real.sqrt_nonneg (w z)
      have := mul_le_mul_of_nonneg_right this h2
      linarith
    have h2 := sq_compare (hw z).1 (hw z).2 (wT_nonneg _ _ _) (Real.exp_nonneg _) he₁1
      (by positivity) h1
    change e₀ / 2 ≤ _
    have h3 : (1 - 2 * (C₂ * (2 * ε))) * w z = (1 - 4 * C₂ * ε) * w z := by ring
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((markov_removed
    ⟨0, zero_mem_Qf hΩ ρ⟩ hG (by positivity)).trans ?_)
  have hp : a * ρ ^ d ≤ ((Qf Ω ρ).card : ℝ) := hpcl ρ (g2.trans hlρ)
  have hρd : 0 < ρ ^ d := by positivity
  have hp0 : 0 < ((Qf Ω ρ).card : ℝ) := lt_of_lt_of_le (by positivity) hp
  rw [div_le_iff₀ (mul_pos hp0 (half_pos he₀0))]
  refine hsum.trans ?_
  have h1 : Real.exp (-ξ * l / 9) * Real.exp (1 / 90 * (l * ξ)) = e₀ * e₀ := by
    rw [he₀, ← Real.exp_add, ← Real.exp_add]; congr 1; rw [hξ]; ring
  have h2 : 2 / a ≤ Real.exp (1 / 90 * (l * ξ)) := by
    have h3 := Real.add_one_le_exp (1 / 90 * (l * ξ))
    rw [div_le_iff₀ (by positivity)] at g5
    rw [div_le_iff₀ ha]
    have h4 := mul_le_mul_of_nonneg_right h3 ha.le
    nlinarith
  have h3 : 2 / a * Real.exp (-ξ * l / 9) ≤ e₀ * e₀ := by
    rw [← h1, mul_comm]; gcongr
  have h4 : Real.exp (-ξ * l / 9) ≤ a * (e₀ * e₀) / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha] at h3; linarith
  calc ρ ^ d * Real.exp (-ξ * l / 9) ≤ ρ ^ d * (a * (e₀ * e₀) / 2) := by gcongr
    _ = a * ρ ^ d * (e₀ * e₀ / 2) := by ring
    _ ≤ (Qf Ω ρ).card * (e₀ * e₀ / 2) := by gcongr
    _ = _ := by ring

end

end RandomNodeTrigonometricInterpolationHasSecond.LocalReduction
