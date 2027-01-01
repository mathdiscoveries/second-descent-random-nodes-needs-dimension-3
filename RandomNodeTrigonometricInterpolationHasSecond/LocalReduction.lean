/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.LocalReductionAux

/-!
# Reduction to a local problem, uniformly in the scale (Propositions 15 and 17, Corollary 16)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace LocalReduction

open DeadRare Cells

/-- Second alternative of a bad cell, from Corollary 14 (ii). -/
lemma pbad_crude {γ₁ ξ C₁ R₁ ε l : ℝ} (hξ : 0 < ξ) (hC₁ : 0 < C₁) (hε0 : 0 < ε) (hε : ε ≤ 1 / 8)
    (hl : 0 < l) (hR : R₁ ≤ (1 - ε) * l) (hk₀ : 0 ≤ (pc Ω ((1 - ε) * l) : ℝ) / γ₁ - 1)
    (h : ∀ ρ, R₁ ≤ ρ → ∀ m : ℕ, (m + 1 : ℝ) ≤ pc Ω ρ / γ₁ → ∀ s : ℝ, 0 < s →
      volume.real {z : Smp d m | wT (Qf Ω ρ) (range z.1) z.2 < s} ≤
        C₁ * (s * Real.exp (ξ / 2 * ρ)) ^ (1 / 2 : ℝ) + Real.exp (-ξ * ρ))
    (k : ℕ) (hk : (k : ℝ) ≤ (pc Ω ((1 - ε) * l) : ℝ) / γ₁ - 1) :
    pbad (Qf Ω ((1 - ε) * l)) (Real.exp (-ξ * l)) k ≤
      ((pc Ω ((1 - ε) * l) : ℝ) / γ₁ - 1) * ((C₁ + 1) * Real.exp (-ξ * l / 4)) := by
  refine pbad_le (by positivity) hk₀ (fun m hm => ?_) k hk
  refine (h _ hR m (by linarith) _ (Real.exp_pos _)).trans ?_
  have h1 : (1 - ε) * l ≤ l := mul_le_of_le_one_left hl.le (by linarith)
  have h2 : 1 / 2 * l ≤ (1 - ε) * l := by gcongr; linarith
  have h3 : (Real.exp (-ξ * l) * Real.exp (ξ / 2 * ((1 - ε) * l))) ^ (1 / 2 : ℝ) ≤
      Real.exp (-ξ * l / 4) := by
    rw [← Real.exp_add, ← Real.exp_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h1 hξ.le
    linarith
  have h4 : Real.exp (-ξ * ((1 - ε) * l)) ≤ Real.exp (-ξ * l / 4) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left h2 hξ.le
    have := mul_pos hξ hl
    linarith
  have h5 := mul_le_mul_of_nonneg_left h3 hC₁.le
  linarith

end LocalReduction

/-- **Proposition 15.** Few nodes have to be removed for a well-conditioned set. -/
theorem good_subset (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ c₀ : ℝ} (hγ : 1 < γ) (hc₀ : 0 < c₀) :
    ∃ ε₁ c₃ A : ℝ, 0 < ε₁ ∧ ε₁ ≤ 1 / 8 ∧ 0 < c₃ ∧ c₃ ≤ c₀ ∧ 1 ≤ A ∧
      ∀ ε, 0 < ε → ε ≤ ε₁ → ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₀ * K ≤ ρ →
        ∀ m : ℕ, (m : ℝ) ≤ pc Ω ρ / γ →
          ∃ G : (Fin m → Tor d) → Finset (Fin m),
            (∀ i, MeasurableSet {x | i ∈ G x}) ∧
            (∀ x, CountBd ((G x).image x) K (A * (ρ / K) ^ d) ∧
              WellCond (Qf Ω ρ) ((G x).image x) (Real.exp (2 * (c₃ * ε) * (ρ / K)))) ∧
            ∑ i, volume.real {x : Fin m → Tor d | i ∉ G x} ≤
              ρ ^ d * Real.exp (-(c₃ * ε) * (ρ / K) / 9) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨ε₁, hε₁0, hε₁8, hband⟩ := DeadRare.band_const hd1 hγ
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁, γ₁ = (1 + γ) / 2 := ⟨_, rfl⟩
  rw [← hγ₁] at hband
  have hγ₁1 : 1 < γ₁ := by rw [hγ₁]; linarith
  have hγ₁0 : 0 < γ₁ := by linarith
  obtain ⟨c₁, hc₁, hpatch⟩ := patch hd1 hΩ
  obtain ⟨a, C, ρ₀, ha, hC, hρ₀, hpcu, hpcl⟩ := DeadRare.pc_bounds hd1 hΩ
  obtain ⟨c₃, hc₃⟩ : ∃ c₃, c₃ = min c₀ c₁ := ⟨_, rfl⟩
  have hc₃0 : 0 < c₃ := by rw [hc₃]; exact lt_min hc₀ hc₁
  have hc₃1 : c₃ ≤ c₁ := by rw [hc₃]; exact min_le_right _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max 1 (9 ^ d * C) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact le_max_left _ _
  refine ⟨ε₁, c₃, A, hε₁0, hε₁8, hc₃0, by rw [hc₃]; exact min_le_left _ _, hA1,
    fun ε hε0 hεε => ?_⟩
  have hε8 : ε ≤ 1 / 8 := hεε.trans hε₁8
  have hξ0 : 0 < c₃ * ε := by positivity
  obtain ⟨ℓ₁, hℓ₁, hpatch⟩ := hpatch ε (c₃ * ε) A hε0 (by linarith) hξ0 (by gcongr) hA1
  generalize c₃ * ε = ξ at *
  obtain ⟨C₁, R₁, hC₁, htail⟩ := tail_crude (q := 1 / 2) (ϑ := ξ / 2) (B := ξ) hd hΩ hγ₁1
    (by norm_num) (by
      have : (2 : ℝ) ≤ d := by exact_mod_cast hd
      linarith) (by positivity) hξ0
  obtain ⟨θ, η₀, c, ℓ₃, hθ, hη₀, hc, hℓ₃, hgap⟩ := Cells.chernoff_gap (γ := γ) (δ := ε) hd1 hΩ
    hγ₁0 hε0.le (by linarith) (hband ε hε0.le hεε)
  obtain ⟨ℓ₄, hgrow⟩ := LocalReduction.mean_growth hd (C := C) (C₁ := C₁) (η := η₀) (ξ := ξ)
    (c := c) (by linarith) hC₁ hη₀ hξ0 hc
  have hR₁ := le_abs_self R₁
  have hR₁' := abs_nonneg R₁
  have hℓ₄ := le_abs_self ℓ₄
  have hℓ₄' := abs_nonneg ℓ₄
  have r1 : 0 < γ₁ / a := by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = ℓ₁ + |R₁| + ℓ₃ + |ℓ₄| + ρ₀ + γ₁ / a := ⟨_, rfl⟩
  refine ⟨2 * L, by linarith, fun K ρ hK hρ m hm => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hll : 2 * L ≤ ρ / K := (le_div_iff₀ hK0).2 hρ
  obtain ⟨l, hl⟩ : ∃ l, l = ρ / (K : ℝ) := ⟨_, rfl⟩
  have hρl : ρ = l * K := by rw [hl]; field_simp
  rw [← hl] at hll
  have hl0 : 0 < l := by linarith
  have hρ0 : 0 < ρ := by rw [hρl]; positivity
  have hρ'L : L ≤ (1 - ε) * l := by
    have h1 : 1 / 2 * l ≤ (1 - ε) * l := by gcongr; linarith
    linarith
  have hlK : ∀ L', L' ≤ L → L' * K ≤ ρ := fun L' h => by
    rw [hρl]; gcongr; linarith
  obtain ⟨hk₀0, hk₀C⟩ := DeadRare.k0_bounds hd1 hΩ (γ₁ := γ₁) hγ₁1 ha hε0 hε8 hpcu hpcl (l := l)
    (by linarith) (by linarith) (by linarith)
  have hβb := LocalReduction.pbad_crude hξ0 hC₁ hε0 hε8 hl0 (by linarith) hk₀0 htail
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = (pc Ω ((1 - ε) * l) : ℝ) / γ₁ - 1 := ⟨_, rfl⟩
  rw [← hk₀] at hk₀0 hk₀C hβb
  refine ⟨fun x => Cells.goodI (Qf Ω ((1 - ε) * l)) k₀ (Real.exp (-ξ * l)) K x,
    fun i => Cells.measurableSet_mem_goodI _ _ _ _ i, fun x => ?_, ?_⟩
  · have h := DeadRare.good_wellCond hΩ hK hpatch (hlK _ (by linarith)) hρ0.le hk₀0
      (by rw [← hl]; exact hk₀C) (by rw [hA]; exact le_max_right _ _) x
    rw [← hl] at h ⊢
    exact h
  · have hβ0 : 0 ≤ k₀ * ((C₁ + 1) * Real.exp (-ξ * l / 4)) := by positivity
    refine (Cells.sum_not_good_le hK hk₀0 hβ0 hβb hθ.le hη₀).trans ?_
    have hg := hgap K ρ hK (hlK _ (by linarith)) m hm η₀ hη₀.le le_rfl
    rw [← hl, ← hk₀] at hg
    rw [← hl]
    calc (4 * (K : ℝ)) ^ d * (k₀ * (k₀ * ((C₁ + 1) * Real.exp (-ξ * l / 4))) + η₀⁻¹ *
          Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp (θ + η₀) - 1) - θ * k₀))
        ≤ (4 * (K : ℝ)) ^ d * (C * l ^ d * (C * l ^ d * ((C₁ + 1) * Real.exp (-ξ * l / 4))) +
          η₀⁻¹ * Real.exp (-c * l ^ d)) := by gcongr
      _ = (K : ℝ) ^ d * (4 ^ d * (C * l ^ d * (C * l ^ d * ((C₁ + 1) *
          Real.exp (-ξ * l / 4))) + η₀⁻¹ * Real.exp (-c * l ^ d))) := by rw [mul_pow]; ring
      _ ≤ (K : ℝ) ^ d * (l ^ d * Real.exp (-ξ * l / 9)) := by
          exact mul_le_mul_of_nonneg_left (hgrow l (by linarith)) (by positivity)
      _ = ρ ^ d * Real.exp (-ξ * l / 9) := by rw [hρl, mul_pow]; ring

/-- **Corollary 16.** The residual is bounded below by the local one at scale `ℓ = ρ / K`. -/
theorem localise (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C ε₁ c₃ : ℝ, 0 < C ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 8 ∧ 0 < c₃ ∧ ∀ ε, 0 < ε → ε ≤ ε₁ →
      ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₀ * K ≤ ρ →
        ∀ m : ℕ, (m : ℝ) ≤ pc Ω ρ / γ →
          volume.real {z : Smp d m | wT (Qf Ω ρ) (range z.1) z.2 <
            (1 - C * ε) * wT (Qf Ω ((1 - ε) * (ρ / K))) (nearS K (1 / 2) (range z.1) z.2)
              (K • z.2) - Real.exp (-(c₃ * ε) * (ρ / K))} ≤
            Real.exp (-(c₃ * ε) * (ρ / K)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c₂, C₂, hc₂, hC₂, htr⟩ := transfer_wT hd1 hΩ
  obtain ⟨ε₁, c₃, A, hε₁0, hε₁8, hc₃0, hc₃2, hA1, hgood⟩ :=
    good_subset hd hΩ hγ (by positivity : 0 < c₂ / 2)
  refine ⟨4 * C₂, ε₁, c₃ / 20, by positivity, hε₁0, hε₁8, by positivity, fun ε hε0 hεε => ?_⟩
  obtain ⟨ℓ₁, hℓ₁, hgood⟩ := hgood ε hε0 hεε
  obtain ⟨ℓ₂, hℓ₂, htr⟩ := htr ε (1 / 2) (c₃ * ε) A hε0 (by linarith) (by norm_num) le_rfl
    (by positivity) (by nlinarith) hA1
  obtain ⟨ℓ₃, hℓ₃, hstep⟩ := LocalReduction.localise_step hd1 hΩ hC₂ hc₃0 hε0
  refine ⟨max ℓ₁ (max ℓ₂ ℓ₃), le_max_of_le_left hℓ₁, fun K ρ hK hρ m hm => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hle : ∀ L, L ≤ max ℓ₁ (max ℓ₂ ℓ₃) → L * K ≤ ρ := fun L h =>
    (mul_le_mul_of_nonneg_right h hK0.le).trans hρ
  obtain ⟨G, hGm, hGw, hGs⟩ := hgood K ρ hK (hle _ (le_max_left _ _)) m hm
  refine hstep K ρ hK (hle _ ((le_max_right _ _).trans (le_max_right _ _))) m G hGm hGs
    (fun z => wT (Qf Ω ((1 - ε) * (ρ / K))) (nearS K (1 / 2) (range z.1) z.2) (K • z.2))
    (fun z => ⟨wT_nonneg _ _ _, wT_le_one _ _ _⟩) fun z => ?_
  refine (htr K ρ hK (hle _ ((le_max_left _ _).trans (le_max_right _ _))) _ (hGw z.1).1
    (hGw z.1).2 z.2 (nearS K (1 / 2) (range z.1) z.2) ?_).2 rfl
  rintro _ ⟨s, ⟨hs, hsn⟩, rfl⟩
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
  exact ⟨z.1 i, ⟨⟨i, rfl⟩, hsn⟩, rfl⟩

/-- The same with the local problem posed in the band `(1 - ε) ρ` of the large torus. -/
theorem localise_big (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C ε₁ c₃ : ℝ, 0 < C ∧ 0 < ε₁ ∧ ε₁ ≤ 1 / 8 ∧ 0 < c₃ ∧ ∀ ε, 0 < ε → ε ≤ ε₁ →
      ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₀ * K ≤ ρ →
        ∀ m : ℕ, (m : ℝ) ≤ pc Ω ρ / γ →
          volume.real {z : Smp d m | wT (Qf Ω ρ) (range z.1) z.2 <
            (1 - C * ε) * wT (Qf Ω ((1 - ε) * ρ))
              {x | x ∈ range z.1 ∧ ‖x - z.2‖ < 1 / 2 / K} z.2 -
                Real.exp (-(c₃ * ε) * (ρ / K))} ≤
            Real.exp (-(c₃ * ε) * (ρ / K)) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨c₂, C₂, hc₂, hC₂, htr⟩ := transfer_big hd1 hΩ
  obtain ⟨ε₁, c₃, A, hε₁0, hε₁8, hc₃0, hc₃2, hA1, hgood⟩ :=
    good_subset hd hΩ hγ (by positivity : 0 < c₂ / 2)
  refine ⟨4 * C₂, ε₁, c₃ / 20, by positivity, hε₁0, hε₁8, by positivity, fun ε hε0 hεε => ?_⟩
  obtain ⟨ℓ₁, hℓ₁, hgood⟩ := hgood ε hε0 hεε
  obtain ⟨ℓ₂, hℓ₂, htr⟩ := htr ε (1 / 2) (c₃ * ε) A hε0 (by linarith) (by norm_num) le_rfl
    (by positivity) (by nlinarith) hA1
  obtain ⟨ℓ₃, hℓ₃, hstep⟩ := LocalReduction.localise_step hd1 hΩ hC₂ hc₃0 hε0
  refine ⟨max ℓ₁ (max ℓ₂ ℓ₃), le_max_of_le_left hℓ₁, fun K ρ hK hρ m hm => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hle : ∀ L, L ≤ max ℓ₁ (max ℓ₂ ℓ₃) → L * K ≤ ρ := fun L h =>
    (mul_le_mul_of_nonneg_right h hK0.le).trans hρ
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) (hle ℓ₁ (le_max_left _ _))
  obtain ⟨G, hGm, hGw, hGs⟩ := hgood K ρ hK (hle _ (le_max_left _ _)) m hm
  refine hstep K ρ hK (hle _ ((le_max_right _ _).trans (le_max_right _ _))) m G hGm hGs
    (fun z => wT (Qf Ω ((1 - ε) * ρ)) {x | x ∈ range z.1 ∧ ‖x - z.2‖ < 1 / 2 / K} z.2)
    (fun z => ⟨wT_nonneg _ _ _, wT_le_one _ _ _⟩) fun z => ?_
  obtain ⟨f, hf0, hf1, hfy⟩ := exists_extremal_ev (Qf Ω ((1 - ε) * ρ))
    {x | x ∈ range z.1 ∧ ‖x - z.2‖ < 1 / 2 / K} z.2
  obtain ⟨F, hF0, hFy, _, hFn⟩ := htr K ρ hK (hle _ ((le_max_left _ _).trans (le_max_right _ _)))
    _ (hGw z.1).1 (hGw z.1).2 z.2 f hf1 fun s hs hsn => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hs
      exact hf0 _ ⟨⟨i, rfl⟩, hsn⟩
  have h1 := norm_ev_sq_le (S := ((G z.1).image z.1 : Finset (Tor d))) hF0 z.2
  rw [hfy] at hFy
  refine LocalReduction.sqrt_compare (by positivity) (wT_nonneg _ _ _) (Real.exp_nonneg _)
    (norm_nonneg F) (norm_nonneg _) hFn h1 ?_ (Real.sqrt_nonneg _)
    (by simpa using Real.sqrt_le_sqrt (wT_le_one _ _ _))
  have h2 := norm_sub_norm_le (√(wT (Qf Ω ((1 - ε) * ρ))
    {x | x ∈ range z.1 ∧ ‖x - z.2‖ < 1 / 2 / K} z.2) : ℂ) (ev F z.2)
  rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)] at h2
  have h3 : Real.exp (-4 * (c₃ * ε) * (ρ / K)) ≤ Real.exp (-2 * (c₃ * ε) * (ρ / K)) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 < c₃ * ε * (ρ / K) := by positivity
    linarith
  linarith

namespace LocalReduction

open DeadRare Cells

/-- Tail for the origin instead of an additional uniform point. -/
lemma volume_origin (Q : Finset (Fin d → ℤ)) (k : ℕ) (s : ℝ) :
    volume {v : Fin k → Tor d | wT Q (range v) 0 < s} =
      volume {z : Smp d k | wT Q (range z.1) z.2 < s} := by
  have hm : MeasurableSet {z : Smp d k | wT Q (range z.1) z.2 < s} := measurableSet_lt
    (measurable_wT_range (fun i => (continuous_apply i).comp continuous_fst) continuous_snd)
    measurable_const
  have hm0 : MeasurableSet {v : Fin k → Tor d | wT Q (range v) 0 < s} := measurableSet_lt
    (measurable_wT_range (fun i => continuous_apply i) continuous_const) measurable_const
  have h1 : ∀ y : Tor d, volume ((fun v : Fin k → Tor d => (v, y)) ⁻¹'
      {z : Smp d k | wT Q (range z.1) z.2 < s}) =
        volume {v : Fin k → Tor d | wT Q (range v) 0 < s} := fun y => by
    have hmp : MeasurePreserving (fun (v : Fin k → Tor d) i => v i - y) :=
      measurePreserving_pi (fun _ : Fin k => (volume : Measure (Tor d))) (fun _ => volume)
        fun _ => measurePreserving_sub_right volume y
    rw [← hmp.measure_preimage hm0.nullMeasurableSet]
    congr 1
    ext v
    have h2 : (range fun i => v i - y) = (fun x => x - y) '' range v := by rw [← range_comp]; rfl
    change wT Q (range v) y < s ↔ wT Q (range fun i => v i - y) 0 < s
    rw [h2, ← sub_self y, wT_sub_right]
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hm]
  simp_rw [h1]
  rw [lintegral_const, measure_univ, mul_one]

/-- Tail of the local residual when the cell holds few nodes. -/
lemma local_tail {m : ℕ} {Q : Finset (Fin d → ℤ)} {K : ℕ} (hK : 1 ≤ K) {k₀ s b : ℝ} (hb : 0 ≤ b)
    (h : ∀ k : ℕ, (k : ℝ) ≤ k₀ →
      volume.real {z : Smp d k | wT Q (range z.1) z.2 < s} ≤ b) :
    volume.real {z : Smp d m | ((nearI K z.1 z.2).card : ℝ) ≤ k₀ ∧
      wT Q (nearS K (1 / 2) (range z.1) z.2) (K • z.2) < s} ≤ b := by
  set E := {z : Smp d m | ((nearI K z.1 z.2).card : ℝ) ≤ k₀ ∧
      wT Q (nearS K (1 / 2) (range z.1) z.2) (K • z.2) < s} with hE
  have hcK : Continuous fun x : Tor d => K • x := continuous_id.const_smul K
  have hEm : MeasurableSet E := by
    have h1 : E = ⋃ I : Finset (Fin m), {z : Smp d m | nearI K z.1 z.2 = I} ∩
        ({_z | (I.card : ℝ) ≤ k₀} ∩
          {z | wT Q ((fun i => K • z.1 i) '' (I : Set (Fin m))) (K • z.2) < s}) := by
      ext z
      simp only [hE, mem_iUnion]
      constructor
      · rintro ⟨h1, h2⟩
        rw [nearS_range] at h2
        exact ⟨_, rfl, h1, h2⟩
      · rintro ⟨I, h1, h2, h3⟩
        have h1' : nearI K z.1 z.2 = I := h1
        subst h1'
        refine ⟨h2, ?_⟩
        rw [nearS_range]; exact h3
    rw [h1]
    refine MeasurableSet.iUnion fun I => MeasurableSet.inter ?_
      ((MeasurableSet.const _).inter (measurableSet_lt (measurable_wT_image
        (fun i => hcK.comp ((continuous_apply i).comp continuous_fst))
        (hcK.comp continuous_snd) _) measurable_const))
    refine measurableSet_eq_of_mem (G := fun z : Smp d m => nearI K z.1 z.2) (fun i => ?_) I
    have h2 : {z : Smp d m | i ∈ nearI K z.1 z.2} = {z | ‖z.1 i - z.2‖ < 1 / 2 / K} := by
      ext z; simp [nearI]
    rw [h2]
    exact measurableSet_lt (((continuous_apply i).comp continuous_fst).sub
      continuous_snd).norm.measurable measurable_const
  let f : Finset (Fin m) → (Fin m → Tor d) → ℝ≥0∞ := fun I w =>
    {w | (I.card : ℝ) ≤ k₀ ∧ wT Q (w '' (I : Set (Fin m))) 0 < s}.indicator (fun _ => 1) w
  have hfm : ∀ I : Finset (Fin m), MeasurableSet {w : Fin m → Tor d | (I.card : ℝ) ≤ k₀ ∧
      wT Q (w '' (I : Set (Fin m))) 0 < s} := fun I =>
    (MeasurableSet.const _).inter (measurableSet_lt
      (measurable_wT_image (fun i => continuous_apply i) continuous_const _) measurable_const)
  have hf : ∀ I, ∫⁻ w, f I w ≤ ENNReal.ofReal b := fun I => by
    simp only [f]
    refine (lintegral_indicator_one (hfm I)).trans_le ?_
    by_cases hI : (I.card : ℝ) ≤ k₀
    · let e : Fin I.card → Fin m := fun j => (I.equivFin.symm j : Fin m)
      have he : Function.Injective e := Subtype.val_injective.comp I.equivFin.symm.injective
      have hr : range e = (I : Set (Fin m)) := by
        ext i
        constructor
        · rintro ⟨j, rfl⟩; exact (I.equivFin.symm j).2
        · intro hi; exact ⟨I.equivFin ⟨i, hi⟩, by simp [e]⟩
      have hmp := measurePreserving_comp_inj he (volume : Measure (Tor d))
      have hm0 : MeasurableSet {v : Fin I.card → Tor d | wT Q (range v) 0 < s} := measurableSet_lt
        (measurable_wT_range (fun i => continuous_apply i) continuous_const) measurable_const
      have h1 := hmp.measure_preimage hm0.nullMeasurableSet
      have h2 : {w : Fin m → Tor d | (I.card : ℝ) ≤ k₀ ∧ wT Q (w '' (I : Set (Fin m))) 0 < s} =
          (fun w : Fin m → Tor d => w ∘ e) ⁻¹' {v | wT Q (range v) 0 < s} := by
        ext w
        change (_ ∧ _) ↔ wT Q (range (w ∘ e)) 0 < s
        rw [range_comp, hr]
        exact and_iff_right hI
      rw [h2]
      refine (h1.trans (volume_origin Q I.card s)).trans_le ?_
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hb).2 (h _ hI)
    · have : {w : Fin m → Tor d | (I.card : ℝ) ≤ k₀ ∧ wT Q (w '' (I : Set (Fin m))) 0 < s} = ∅ :=
        eq_empty_of_forall_notMem fun w hw => hI hw.1
      rw [this, measure_empty]; exact bot_le
  have h1 : ∀ y : Tor d, volume ((fun x : Fin m → Tor d => (x, y)) ⁻¹' E) ≤ ENNReal.ofReal b := by
    intro y
    have h2 : ∀ x : Fin m → Tor d, ((fun x : Fin m → Tor d => (x, y)) ⁻¹' E).indicator
        (fun _ => (1 : ℝ≥0∞)) x = f (nearI K x y) (fun i => K • (x i - y)) := fun x => by
      have h3 : wT Q (nearS K (1 / 2) (range x) y) (K • y) =
          wT Q ((fun i => K • (x i - y)) '' (nearI K x y : Set (Fin m))) 0 := by
        rw [nearS_range, ← wT_sub_right Q _ (K • y) (K • y), sub_self, image_image]
        simp_rw [smul_sub]
      simp only [f, indicator_apply]
      refine if_congr ?_ rfl rfl
      change (((nearI K x y).card : ℝ) ≤ k₀ ∧ wT Q (nearS K (1 / 2) (range x) y) (K • y) < s) ↔ _
      rw [h3]; rfl
    have hpm : MeasurableSet ((fun x : Fin m → Tor d => (x, y)) ⁻¹' E) :=
      (measurable_id.prodMk measurable_const) hEm
    rw [← lintegral_indicator_one hpm]
    change ∫⁻ x, ((fun x : Fin m → Tor d => (x, y)) ⁻¹' E).indicator (fun _ => (1 : ℝ≥0∞)) x ≤ _
    simp_rw [h2]
    rw [near_law hK y f fun I => measurable_const.indicator (hfm I)]
    have h4 := near_law (m := m) hK y (fun _ _ => 1) fun _ => measurable_const
    simp only [lintegral_one, measure_univ, mul_one] at h4
    calc _ ≤ ∑ I : Finset (Fin m), ENNReal.ofReal (((K : ℝ) ^ d)⁻¹ ^ I.card *
          (1 - ((K : ℝ) ^ d)⁻¹) ^ (m - I.card)) * ENNReal.ofReal b :=
          Finset.sum_le_sum fun I _ => mul_le_mul_right (hf I) _
      _ = _ := by rw [← Finset.sum_mul, ← h4, one_mul]
  refine ENNReal.toReal_le_of_le_ofReal hb ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hEm]
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The number of nodes in the cell about the additional node. -/
lemma near_markov_pair {m K : ℕ} (hK : 1 ≤ K) {θ a : ℝ} (hθ : 0 < θ) :
    volume.real {z : Smp d m | a < (nearI K z.1 z.2).card} ≤
      Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp θ - 1) - θ * a) := by
  have hEm : MeasurableSet {z : Smp d m | a < (nearI K z.1 z.2).card} := by
    have h1 : {z : Smp d m | a < (nearI K z.1 z.2).card} = ⋃ I : Finset (Fin m),
        {z : Smp d m | nearI K z.1 z.2 = I} ∩ {_z | a < I.card} := by
      ext z; simp
    rw [h1]
    refine MeasurableSet.iUnion fun I => MeasurableSet.inter ?_ (MeasurableSet.const _)
    refine measurableSet_eq_of_mem (G := fun z : Smp d m => nearI K z.1 z.2) (fun i => ?_) I
    have h2 : {z : Smp d m | i ∈ nearI K z.1 z.2} = {z | ‖z.1 i - z.2‖ < 1 / 2 / K} := by
      ext z; simp [nearI]
    rw [h2]
    exact measurableSet_lt (((continuous_apply i).comp continuous_fst).sub
      continuous_snd).norm.measurable measurable_const
  refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ?_
  rw [Measure.volume_eq_prod, Measure.prod_apply_symm hEm]
  refine (lintegral_mono fun y => (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _)
    (Real.exp_nonneg _)).2 (near_markov (m := m) hK y (a := a) hθ)).trans ?_
  rw [lintegral_const, measure_univ, mul_one]

/-- The choice of the scale `ℓ` between `H log t` and `2 H log t`. -/
lemma exists_scale {ρ u : ℝ} (hu : 0 < u) (h : u ≤ ρ) :
    ∃ K : ℕ, 1 ≤ K ∧ u * K ≤ ρ ∧ ρ / K ≤ 2 * u := by
  have h1 : 1 ≤ ρ / u := (one_le_div hu).2 h
  have h2 : 1 ≤ ⌊ρ / u⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have h3 : (1 : ℝ) ≤ ⌊ρ / u⌋₊ := by exact_mod_cast h2
  refine ⟨⌊ρ / u⌋₊, h2, ?_, ?_⟩
  · have := Nat.floor_le (by linarith : 0 ≤ ρ / u)
    rw [le_div_iff₀ hu] at this; linarith
  · rw [div_le_iff₀ (by linarith)]
    have := Nat.lt_floor_add_one (ρ / u)
    rw [div_lt_iff₀ hu] at this
    nlinarith

end LocalReduction

/-- **Proposition 17.** Tail of the reciprocal residual, uniformly in the scale. -/
theorem W_tail (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ q : ℝ} (hγ : 1 < γ) (hq : 0 < q)
    (hq' : q < min ((d : ℝ) / 2) 2) :
    ∃ C t₀ c : ℝ, 0 < C ∧ 1 ≤ t₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ m : ℕ,
      (m + 1 : ℝ) ≤ pc Ω ρ / γ → ∀ t : ℝ, t₀ ≤ t → t ≤ Real.exp (c * ρ) →
        volume.real {z : Smp d m | wT (Qf Ω ρ) (range z.1) z.2 < 1 / t} ≤ C * t ^ (-q) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨q₂, hqq, hq₂⟩ := exists_between hq'
  have hq₂0 : 0 < q₂ := hq.trans hqq
  have hq2 : q < 2 := hq'.trans_le (min_le_right _ _)
  obtain ⟨C₀, ε₁, c₃, hC₀, hε₁0, hε₁8, hc₃0, hloc⟩ := localise hd hΩ hγ
  obtain ⟨δ₀, hδ₀0, hδ₀8, hband⟩ := DeadRare.band_const hd1 hγ
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁, γ₁ = (1 + γ) / 2 := ⟨_, rfl⟩
  rw [← hγ₁] at hband
  have hγ₁1 : 1 < γ₁ := by rw [hγ₁]; linarith
  have hγ₁0 : 0 < γ₁ := by linarith
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min ε₁ (min δ₀ (1 / (2 * C₀))) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min hε₁0 (lt_min hδ₀0 (by positivity))
  have hε1 : ε ≤ ε₁ := by rw [hε]; exact min_le_left _ _
  have hε2 : ε ≤ δ₀ := by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hε3 : C₀ * ε ≤ 1 / 2 := by
    have : ε ≤ 1 / (2 * C₀) := by rw [hε]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have hε8 : ε ≤ 1 / 8 := hε1.trans hε₁8
  obtain ⟨ℓ₁, hℓ₁, hloc⟩ := hloc ε hε0 hε1
  have hξ0 : 0 < c₃ * ε := by positivity
  generalize c₃ * ε = ξ at *
  obtain ⟨H, hH⟩ : ∃ H, H = 2 / ξ := ⟨_, rfl⟩
  have hH0 : 0 < H := by rw [hH]; positivity
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ, ϑ = (q₂ - q) / (2 * H * q₂) := ⟨_, rfl⟩
  have hϑ0 : 0 < ϑ := by rw [hϑ]; exact div_pos (by linarith) (by positivity)
  obtain ⟨C₁, R₁, hC₁, htail⟩ := tail_crude (q := q₂) (ϑ := ϑ) (B := 4 / H) hd hΩ hγ₁1
    hq₂0 (hq₂.trans_le (min_le_left _ _)) hϑ0 (by positivity)
  obtain ⟨θ, η₀, c, ℓ₃, hθ, hη₀, hc, hℓ₃, hgap⟩ := Cells.chernoff_gap (γ := γ) (δ := ε) hd1 hΩ
    hγ₁0 hε0.le (by linarith) (hband ε hε0.le hε2)
  have hR₁ := le_abs_self R₁
  have hR₁' := abs_nonneg R₁
  obtain ⟨L, hL⟩ : ∃ L, L = ℓ₁ + 2 * |R₁| + ℓ₃ + 2 / (c * H) := ⟨_, rfl⟩
  have r1 : 0 < 2 / (c * H) := by positivity
  have hL1 : 1 ≤ L := by linarith
  refine ⟨C₁ * 4 ^ q₂ + 3, Real.exp (L / H), 1 / H, by positivity,
    Real.one_le_exp (by positivity), by positivity, fun ρ hρ1 m hm t ht htρ => ?_⟩
  have ht0 : 0 < t := (Real.exp_pos _).trans_le ht
  have ht1 : 1 ≤ t := (Real.one_le_exp (by positivity)).trans ht
  obtain ⟨u, hu⟩ : ∃ u, u = H * Real.log t := ⟨_, rfl⟩
  have huL : L ≤ u := by
    have := (Real.le_log_iff_exp_le ht0).2 ht
    rw [div_le_iff₀ hH0] at this; rw [hu]; linarith
  have huρ : u ≤ ρ := by
    have := (Real.log_le_iff_le_exp ht0).2 htρ
    rw [div_mul_eq_mul_div, le_div_iff₀ hH0] at this; rw [hu]; linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨K, hK, hKu, hKl⟩ := LocalReduction.exists_scale hu0 huρ
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hlu : u ≤ ρ / K := (le_div_iff₀ hK0).2 hKu
  have hle : ∀ L', L' ≤ L → L' * K ≤ ρ := fun L' h =>
    (mul_le_mul_of_nonneg_right (h.trans huL) hK0.le).trans hKu
  have hm' : (m : ℝ) ≤ pc Ω ρ / γ := by linarith
  have hP1 := hloc K ρ hK (hle _ (by linarith)) m hm'
  have hg := hgap K ρ hK (hle _ (by linarith)) m hm' 0 le_rfl hη₀.le
  obtain ⟨l, hl⟩ : ∃ l, l = ρ / (K : ℝ) := ⟨_, rfl⟩
  rw [← hl] at hP1 hg hlu hKl
  have hl0 : 0 < l := by linarith
  have ht2 : ∀ x, 2 * Real.log t ≤ x → Real.exp (-x) ≤ t ^ (-q) := fun x hx => by
    rw [Real.rpow_def_of_pos ht0]
    refine Real.exp_le_exp.2 ?_
    have : Real.log t * q ≤ Real.log t * 2 := by
      have := Real.log_nonneg ht1
      gcongr
    linarith
  have hlogu : ∀ x, 0 < x → 2 / H * u ≤ x → 2 * Real.log t ≤ x := fun x _ hx => by
    have : 2 / H * u = 2 * Real.log t := by rw [hu]; field_simp
    linarith
  -- the error of the localisation
  have he : Real.exp (-ξ * l) ≤ 1 / t := by
    rw [one_div, ← Real.exp_log ht0, ← Real.exp_neg]
    refine Real.exp_le_exp.2 ?_
    have h1 : ξ * u = 2 * Real.log t := by rw [hu, hH]; field_simp
    have h2 := mul_le_mul_of_nonneg_left hlu hξ0.le
    have := Real.log_nonneg ht1
    linarith
  have hE1 : Real.exp (-ξ * l) ≤ t ^ (-q) := by
    rw [neg_mul]
    refine ht2 _ ?_
    have h1 : ξ * u = 2 * Real.log t := by rw [hu, hH]; field_simp
    have h2 := mul_le_mul_of_nonneg_left hlu hξ0.le
    linarith
  -- the number of nodes in the cell
  have hP2 := LocalReduction.near_markov_pair (d := d) (m := m) hK
    (a := (pc Ω ((1 - ε) * l) : ℝ) / γ₁ - 1) hθ
  rw [add_zero] at hg
  have hE2 : Real.exp (-c * l ^ d) ≤ t ^ (-q) := by
    rw [neg_mul]
    refine ht2 _ (hlogu _ (by positivity) ?_)
    have h1 : 1 ≤ l := by linarith
    have h2 : l ^ 2 ≤ l ^ d := pow_le_pow_right₀ h1 hd
    have h3 : 2 / (c * H) ≤ l := by linarith
    rw [div_le_iff₀ (by positivity)] at h3
    rw [div_mul_eq_mul_div, div_le_iff₀ hH0]
    calc 2 * u ≤ l * (c * H) * l := by gcongr
      _ = c * l ^ 2 * H := by ring
      _ ≤ c * l ^ d * H := by gcongr
  -- the local residual
  have hhalf : 1 / 2 * l ≤ (1 - ε) * l := by gcongr; linarith
  have hful : (1 - ε) * l ≤ l := mul_le_of_le_one_left hl0.le (by linarith)
  have hE3 : Real.exp (-(4 / H) * ((1 - ε) * l)) ≤ t ^ (-q) := by
    rw [neg_mul]
    refine ht2 _ (hlogu _ (mul_pos (by positivity) (by linarith)) ?_)
    have h1 : 4 / H * (1 / 2 * u) ≤ 4 / H * ((1 - ε) * l) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : 4 / H * (1 / 2 * u) = 2 / H * u := by ring
    linarith
  have hE4 : (4 / t * Real.exp (ϑ * ((1 - ε) * l))) ^ q₂ ≤ 4 ^ q₂ * t ^ (-q) := by
    have h1 : Real.exp (ϑ * ((1 - ε) * l)) ≤ t ^ (2 * H * ϑ) := by
      rw [Real.rpow_def_of_pos ht0]
      refine Real.exp_le_exp.2 ?_
      calc ϑ * ((1 - ε) * l) ≤ ϑ * (2 * u) :=
            mul_le_mul_of_nonneg_left (by linarith) hϑ0.le
        _ = Real.log t * (2 * H * ϑ) := by rw [hu]; ring
    have h2 : 4 / t * Real.exp (ϑ * ((1 - ε) * l)) ≤ 4 * t ^ (2 * H * ϑ - 1) := by
      rw [Real.rpow_sub_one ht0.ne']
      calc _ ≤ 4 / t * t ^ (2 * H * ϑ) := by gcongr
        _ = _ := by ring
    refine (Real.rpow_le_rpow (by positivity) h2 hq₂0.le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht0.le]
    congr 2
    rw [hϑ]; field_simp; ring
  have hP3 := LocalReduction.local_tail (m := m) (Q := Qf Ω ((1 - ε) * l)) hK
    (k₀ := (pc Ω ((1 - ε) * l) : ℝ) / γ₁ - 1) (s := 4 / t) (b := C₁ * (4 ^ q₂ * t ^ (-q)) +
      t ^ (-q)) (by positivity) fun k hk =>
    (htail _ (by linarith) k (by linarith) (4 / t) (by positivity)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hE4 hC₁.le) hE3)
  have hun := DeadRare.real_le_add (subset_refl _) (hP1.trans hE1)
    (DeadRare.real_le_add (subset_refl _) (hP2.trans ((Real.exp_le_exp.2 hg).trans hE2)) hP3)
  refine (measureReal_mono (fun z hz => ?_) (measure_ne_top _ _)).trans (hun.trans_eq (by ring))
  have hz' : wT (Qf Ω ρ) (range z.1) z.2 < 1 / t := hz
  by_contra hcon
  simp only [mem_union, not_or] at hcon
  obtain ⟨n1, n2, n3⟩ := hcon
  have n1' : (1 - C₀ * ε) * wT (Qf Ω ((1 - ε) * l)) (nearS K (1 / 2) (range z.1) z.2) (K • z.2) -
      Real.exp (-ξ * l) ≤ wT (Qf Ω ρ) (range z.1) z.2 := not_lt.1 fun h => n1 h
  have n2' : ((nearI K z.1 z.2).card : ℝ) ≤ (pc Ω ((1 - ε) * l) : ℝ) / γ₁ - 1 := not_lt.1 fun h => n2 h
  have n3' : 4 / t ≤ wT (Qf Ω ((1 - ε) * l)) (nearS K (1 / 2) (range z.1) z.2) (K • z.2) :=
    not_lt.1 fun h => n3 ⟨n2', h⟩
  have h1 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) / 2 ≤ 1 - C₀ * ε)
    (wT_nonneg (Qf Ω ((1 - ε) * l)) (nearS K (1 / 2) (range z.1) z.2) (K • z.2))
  have h2 : 1 / 2 * (4 / t) = 1 / t + 1 / t := by ring
  linarith

end

end RandomNodeTrigonometricInterpolationHasSecond
