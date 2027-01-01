/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.LocaliserSums

/-!
# Localisation of functions (Lemma 11 and Corollary 12)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace Transfer

open Localiser

/-- An even localiser has derivative `0` at its centre. -/
lemma hasDerivAt_loc {Q : Finset (Fin d → ℤ)} {g : Tor d → ℂ} (hg : g ∈ TP Q)
    (hev : ∀ x, g (-x) = g x) (ρ : ℝ) (u : Fin d → ℝ) :
    HasDerivAt (fun t => g (path ρ u t)) 0 0 := by
  obtain ⟨G, rfl⟩ := exists_ev_eq hg
  have h := hasDerivAt_ev G ρ 0 u
  simp only [zero_add] at h
  have h1 : HasDerivAt (fun t => ev G (path ρ u (-t))) (-⟪dv Q ρ 0 u, G⟫_ℂ) 0 := by
    have h2 : HasDerivAt (fun t : ℝ => ev G (path ρ u t)) ⟪dv Q ρ 0 u, G⟫_ℂ (-0) := by
      rwa [neg_zero]
    have h5 := h2.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [neg_one_smul] at h5
    exact h5
  simp only [path_neg, hev] at h1
  have h3 := h.unique h1
  have h4 : ⟪dv Q ρ 0 u, G⟫_ℂ = 0 := self_eq_neg.1 h3
  rwa [h4] at h

/-- The product has the same derivative at the centre as the function that is localised. -/
lemma inner_dv_product {Q Q' : Finset (Fin d → ℤ)} {φ g : Tor d → ℂ} (hg : g ∈ TP Q')
    (hev : ∀ x, g (-x) = g x) (h0 : g 0 = 1) {y : Tor d} {F : HQ Q}
    (hF : ∀ x, ev F x = φ x * g (x - y)) {ρ : ℝ} {u : Fin d → ℝ} {D : ℂ}
    (hD : HasDerivAt (fun t => φ (y + path ρ u t)) D 0) : ⟪dv Q ρ y u, F⟫_ℂ = D := by
  have h1 := hasDerivAt_ev F ρ y u
  have h2 := hD.mul (hasDerivAt_loc hg hev ρ u)
  have h3 : (fun t => ev F (y + path ρ u t)) =
      (fun t => φ (y + path ρ u t)) * fun t => g (path ρ u t) := by
    ext t; simp [hF]
  rw [h3] at h1
  have h4 := h1.unique h2
  simpa [path_zero, h0] using h4

/-- The values of the product on `S` in the proof of Lemma 11. -/
lemma sum_sq_le {N K : ℕ} {a B : ℝ} {φ g : Tor d → ℂ} {Q : Finset (Fin d → ℤ)} {F₀ : HQ Q}
    {y : Tor d} (hbd : LocBd g N a) (hK : 1 ≤ K) (ha : 0 < a) (haK : a ≤ 1 / K)
    (hN : d + 2 ≤ N) {S : Finset (Tor d)} (hS : CountBd S K B) (hφ1 : ∀ x, ‖φ x‖ ≤ 1)
    (hφ0 : ∀ s ∈ S, ‖s - y‖ < a → φ s = 0) (hF₀ : ∀ x, ev F₀ x = φ x * g (x - y)) :
    ∑ s ∈ S, ‖ev F₀ s‖ ^ 2 ≤ Real.exp (-N) * (Real.exp (-N) * (Cd d * B)) := by
  rw [← Finset.sum_filter_add_sum_filter_not S fun s => ‖s - y‖ < a]
  have h1 : ∑ s ∈ S.filter (fun s => ‖s - y‖ < a), ‖ev F₀ s‖ ^ 2 = 0 :=
    Finset.sum_eq_zero fun s hs => by
      obtain ⟨h2, h3⟩ := Finset.mem_filter.1 hs
      rw [hF₀, hφ0 s h2 h3]; simp
  rw [h1, zero_add]
  simp only [not_lt]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hbd.sum_far hK ha haK hN hS y) (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have h3 := (Finset.mem_filter.1 hs).2
  have h4 : ‖g (s - y)‖ ≤ Real.exp (-N) := by
    refine (hbd.far _ h3).trans (mul_le_of_le_one_right (Real.exp_pos _).le ?_)
    exact pow_le_one₀ (by positivity) ((div_le_one (ha.trans_le h3)).2 h3)
  have h5 : ‖ev F₀ s‖ ≤ ‖g (s - y)‖ := by
    rw [hF₀, norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hφ1 _)
  calc ‖ev F₀ s‖ ^ 2 ≤ ‖g (s - y)‖ ^ 2 := by gcongr
    _ = ‖g (s - y)‖ * ‖g (s - y)‖ := sq _
    _ ≤ _ := by gcongr

/-- The numerical estimate for the correction term in the proof of Lemma 11. -/
lemma correction_le {C₀ A ℓ ξ κ x : ℝ} {N : ℕ} (hℓ0 : 0 < ℓ)
    (hℓ1 : Real.exp 2 * ((C₀ + 1) ^ 2 * Cd d * A) * ℓ ^ (d + 2) ≤ Real.exp (κ * ℓ))
    (hN' : κ * ℓ - 1 ≤ N) (h2 : 10 * ξ * ℓ ≤ κ * ℓ)
    (h1 : x ^ 2 ≤ Real.exp (2 * ξ * ℓ) *
      (Real.exp (-N) * (Real.exp (-N) * (Cd d * (A * ℓ ^ d))))) (hC₀ : 0 ≤ C₀) :
    (C₀ + 1) * x ≤ Real.exp (-4 * ξ * ℓ) * ℓ⁻¹ := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have h3 : (C₀ + 1) ^ 2 * Cd d * A * ℓ ^ (d + 2) ≤ Real.exp (2 * N - 10 * ξ * ℓ) := by
    have h4 : Real.exp 2 * ((C₀ + 1) ^ 2 * Cd d * A * ℓ ^ (d + 2)) ≤ Real.exp 2 * Real.exp (2 * N - 10 * ξ * ℓ) := by
      rw [← mul_assoc]
      refine hℓ1.trans ?_
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    exact le_of_mul_le_mul_left h4 (Real.exp_pos 2)
  have h5 : Real.exp (2 * ξ * ℓ) * (Real.exp (-N) * Real.exp (-N)) *
      Real.exp (2 * N - 10 * ξ * ℓ) = Real.exp (-4 * ξ * ℓ) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  calc ((C₀ + 1) * x) ^ 2 = (C₀ + 1) ^ 2 * x ^ 2 := mul_pow _ _ _
    _ ≤ (C₀ + 1) ^ 2 * (Real.exp (2 * ξ * ℓ) *
      (Real.exp (-N) * (Real.exp (-N) * (Cd d * (A * ℓ ^ d))))) := by gcongr
    _ = Real.exp (2 * ξ * ℓ) * (Real.exp (-N) * Real.exp (-N)) * ((C₀ + 1) ^ 2 * Cd d * A * ℓ ^ (d + 2)) *
        (ℓ⁻¹) ^ 2 := by rw [pow_add]; field_simp
    _ ≤ Real.exp (2 * ξ * ℓ) * (Real.exp (-N) * Real.exp (-N)) *
        Real.exp (2 * N - 10 * ξ * ℓ) * (ℓ⁻¹) ^ 2 := by gcongr
    _ = _ := by rw [h5, mul_pow]

/-- The common part of the forms of Lemma 11: the product with the localiser is corrected by a small
function that interpolates its values on `S`. -/
lemma core (hΩ : IsBody Ω) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ δ β ξ A : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < β → β ≤ 1 / 2 →
      0 < ξ → ξ ≤ c₂ * δ * β → 1 ≤ A →
      ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₀ * K ≤ ρ →
        ∀ (S : Finset (Tor d)), CountBd S K (A * (ρ / K) ^ d) →
          WellCond (Qf Ω ρ) S (Real.exp (2 * ξ * (ρ / K))) → ∀ y : Tor d,
          ∃ (N : ℕ) (g : Tor d → ℂ), d + 2 ≤ N ∧ LocBd g N (β / K) ∧ Continuous g ∧
            Real.exp (-N) ≤ K / ρ ∧
            ∀ φ ∈ TP (Qf Ω ((1 - δ) * ρ)), (∀ x, ‖φ x‖ ≤ 1) →
              (∀ s ∈ S, ‖s - y‖ < β / K → φ s = 0) →
              ∃ F₀ F : HQ (Qf Ω ρ), (∀ x, ev F₀ x = φ x * g (x - y)) ∧ (∀ s ∈ S, ev F s = 0) ∧
                ‖ev F y - φ y‖ ≤ Real.exp (-4 * ξ * (ρ / K)) ∧
                (∀ (u : Fin d → ℝ) (D : ℂ), ‖u‖ ≤ 1 →
                  HasDerivAt (fun t => φ (y + path ρ u t)) D 0 →
                  ‖⟪dv _ ρ y u, F⟫_ℂ - D‖ ≤ Real.exp (-4 * ξ * (ρ / K))) ∧
                ‖F‖ ≤ ‖F₀‖ + K / ρ := by
  obtain ⟨c, hc, -, hloc⟩ := exists_localiser hΩ
  obtain ⟨C₀, hC₀, hdv⟩ := exists_norm_dv_le hΩ
  refine ⟨c / 10, by positivity, fun δ β ξ A hδ hδ1 hβ hβ1 hξ hξc hA => ?_⟩
  have hκ : 0 < c * δ * β := by positivity
  set M : ℝ := (C₀ + 1) ^ 2 * Cd d * A with hM
  have hM0 : 0 < M := by have := Cd_pos d; positivity
  obtain ⟨L₁, hL₁, hg₁⟩ := exists_growth hκ (Real.exp 2 * M) (d + 2)
  obtain ⟨L₂, hL₂, hg₂⟩ := exists_growth hκ (Real.exp 1) 1
  refine ⟨max (max L₁ L₂) ((d + 3) / (c * δ * β)),
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K ρ hK hρ S hS hW y => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hℓ := (le_div_iff₀ hK0).2 hρ
  have hinv : (K : ℝ) / ρ = (ρ / K)⁻¹ := (inv_div _ _).symm
  have hρe : ρ = K * (ρ / K) := by field_simp
  rw [hinv]
  generalize hℓd : ρ / K = ℓ at *
  have hℓ1 := hg₁ ℓ (((le_max_left _ _).trans (le_max_left _ _)).trans hℓ)
  have hℓ2 := hg₂ ℓ (((le_max_right _ _).trans (le_max_left _ _)).trans hℓ)
  have hℓ3 := (div_le_iff₀ hκ).1 ((le_max_right _ _).trans hℓ)
  have hℓ1' : 1 ≤ ℓ := (hL₁.trans ((le_max_left _ _).trans (le_max_left _ _))).trans hℓ
  have hℓ0 : 0 < ℓ := by linarith
  have hρ0 : 0 < ρ := by rw [hρe]; positivity
  have ha : 0 < β / K := by positivity
  have ha1 : β / K ≤ 1 / 2 := (div_le_self hβ.le hK1).trans hβ1
  have haK : β / K ≤ 1 / K := by gcongr; linarith
  obtain ⟨N, g, hN, hgT, hg0, hgev, hg1, hgfar⟩ := hloc δ (β / K) ρ hδ ha ha1 hρ0
  have hN' : c * δ * β * ℓ - 1 ≤ N := by
    refine le_trans (le_of_eq ?_) hN
    rw [← hℓd]; ring
  have hNd : d + 2 ≤ N := by
    have : ((d + 2 : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  have hbd : LocBd g N (β / K) := ⟨hg1, hgfar⟩
  refine ⟨N, g, hNd, hbd, continuous_of_mem_TP hgT, ?_, fun φ hφ hφ1 hφ0 => ?_⟩
  · rw [Real.exp_neg]
    refine inv_anti₀ hℓ0 ?_
    have h1 : Real.exp 1 * ℓ ≤ Real.exp 1 * Real.exp N := by
      rw [pow_one] at hℓ2
      refine hℓ2.trans ?_
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    exact le_of_mul_le_mul_left h1 (Real.exp_pos 1)
  obtain ⟨F₀, hF₀⟩ := exists_product hΩ hδ hδ1 hρ0 hφ hgT y
  obtain ⟨h, hh, hhn⟩ := hW (ev F₀)
  have hsum := sum_sq_le hbd hK ha haK hNd hS hφ1 hφ0 hF₀
  have h2 : 10 * ξ * ℓ ≤ c * δ * β * ℓ := by
    have : 10 * ξ ≤ c * δ * β := by linarith
    gcongr
  have hhs := correction_le hℓ0 hℓ1 hN' h2
    (hhn.trans (mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le)) hC₀.le
  have hinv1 : ℓ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ1'
  have hexp1 : Real.exp (-4 * ξ * ℓ) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : 0 < ξ * ℓ := by positivity
                              linarith)
  have hs1 : (C₀ + 1) * ‖h‖ ≤ Real.exp (-4 * ξ * ℓ) :=
    hhs.trans (mul_le_of_le_one_right (Real.exp_pos _).le hinv1)
  have hs2 : (C₀ + 1) * ‖h‖ ≤ ℓ⁻¹ := hhs.trans (mul_le_of_le_one_left (by positivity) hexp1)
  have hn := norm_nonneg h
  have hh1 : ‖h‖ ≤ (C₀ + 1) * ‖h‖ := le_mul_of_one_le_left hn (by linarith)
  refine ⟨F₀, F₀ - h, hF₀, fun s hs => by rw [ev_sub, hh s hs, sub_self], ?_, fun u D hu hD => ?_, ?_⟩
  · have h1 : ev (F₀ - h) y - φ y = -ev h y := by
      rw [ev_sub, hF₀, sub_self, hg0, mul_one]; ring
    rw [h1, norm_neg]
    refine (norm_ev_le (Qf_nonempty hΩ ρ) h y).trans (hh1.trans hs1)
  · rw [inner_sub_right, inner_dv_product hgT hgev hg0 hF₀ hD, sub_sub_cancel_left, norm_neg]
    refine (norm_inner_le_norm _ _).trans (le_trans ?_ hs1)
    exact mul_le_mul_of_nonneg_right ((hdv ρ hρ0 y u hu).trans (by linarith)) hn
  · exact (norm_sub_le _ _).trans (add_le_add_right (hh1.trans hs2) _)

lemma le_one_add_of_sq_le {x b : ℝ} (hb : 0 ≤ b) (h : x ^ 2 ≤ (1 + b) ^ 2) : x ≤ 1 + b :=
  (abs_le_of_sq_le_sq' h (by linarith)).2

lemma le_sq_one_add {X : ℝ} (hX : 0 ≤ X) : X ≤ (1 + X) ^ 2 := by nlinarith

lemma mul_le_sq_one_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (1 + u) * (1 + v) ≤ (1 + (u + v)) ^ 2 := by nlinarith [mul_nonneg hu hv]

/-- Arithmetic of Corollary 12 (ii). -/
lemma real_first {x μ w C : ℝ} (hx0 : 0 ≤ x) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hw0 : 0 ≤ w)
    (hC : 0 < C) (h2 : x ≤ μ ^ 2 + C * √w) : (2 * C ^ 2 + C + 2)⁻¹ * x ^ 2 - μ ≤ w := by
  have hs2 := Real.sq_sqrt hw0
  have h3 : x ^ 2 ≤ 2 * (μ ^ 2) ^ 2 + 2 * C ^ 2 * w := by
    calc x ^ 2 ≤ (μ ^ 2 + C * √w) ^ 2 := by gcongr
      _ ≤ 2 * (μ ^ 2) ^ 2 + 2 * C ^ 2 * (√w) ^ 2 := by nlinarith [sq_nonneg (μ ^ 2 - C * √w)]
      _ = _ := by rw [hs2]
  have hE : 0 < 2 * C ^ 2 + C + 2 := by positivity
  have h5 : (μ ^ 2) ^ 2 ≤ μ := by
    rw [← pow_mul]; exact pow_le_of_le_one hμ0.le hμ1 (by norm_num)
  have h6 : 0 ≤ (2 * C ^ 2 + C) * μ := by positivity
  have h7 : 0 ≤ (C + 2) * w := by positivity
  rw [sub_le_iff_le_add, inv_mul_le_iff₀ hE]
  linarith

/-- Arithmetic of Corollary 12 (i). -/
lemma real_second {x ν μ s C t : ℝ} (hx0 : 0 ≤ x) (hν0 : 0 < ν) (hνμ : ν ≤ μ)
    (hC : 0 < C) (ht : 0 < t) (h : x ≤ ν + (1 + C * t) * s) :
    (1 - (2 * C ^ 2 + C + 2) * t) * x - μ ≤ s := by
  have hb0 : 0 < C * t := by positivity
  have h4 : (1 - C * t) * x - ν ≤ s := by
    have h5 : (1 + C * t) * ((1 - C * t) * x - ν) ≤ (1 + C * t) * s := by
      have h6 : 0 ≤ (C * t) ^ 2 * x := by positivity
      have h7 : 0 ≤ C * t * ν := by positivity
      linarith
    exact le_of_mul_le_mul_left h5 (by linarith)
  have h6 : 0 ≤ (2 * C ^ 2 + 2) * t * x := by positivity
  linarith

end Transfer

open Localiser Transfer

/-- **Lemma 11** for a function at the large scale: `f` in the band `(1 - δ) ρ` that vanishes at the
points of `S` near `y` is close at `y`, in value and first derivatives, to some `F` in the band `ρ`
that vanishes on `S`. -/
theorem transfer_big (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧ ∀ δ β ξ A : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < β → β ≤ 1 / 2 →
      0 < ξ → ξ ≤ c₂ * δ * β → 1 ≤ A →
      ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₀ * K ≤ ρ →
        ∀ (S : Finset (Tor d)), CountBd S K (A * (ρ / K) ^ d) →
          WellCond (Qf Ω ρ) S (Real.exp (2 * ξ * (ρ / K))) → ∀ y : Tor d,
          ∀ f : HQ (Qf Ω ((1 - δ) * ρ)), ‖f‖ ≤ 1 →
            (∀ s ∈ S, ‖s - y‖ < β / K → ev f s = 0) →
            ∃ F : HQ (Qf Ω ρ), (∀ s ∈ S, ev F s = 0) ∧
              ‖ev F y - ev f y‖ ≤ Real.exp (-4 * ξ * (ρ / K)) ∧
              (∀ u : Fin d → ℝ, ‖u‖ ≤ 1 →
                ‖⟪dv _ ρ y u, F⟫_ℂ - ⟪dv _ ρ y u, f⟫_ℂ‖ ≤ Real.exp (-4 * ξ * (ρ / K))) ∧
              ‖F‖ ≤ 1 + C₂ * (δ + K / ρ) := by
  obtain ⟨c₂, hc₂, hcore⟩ := core hΩ
  obtain ⟨C, ℓ₁, hC, hℓ₁, hratio⟩ := exists_pc_ratio hd hΩ
  refine ⟨c₂, C + 1, hc₂, by positivity, fun δ β ξ A hδ hδ1 hβ hβ1 hξ hξc hA => ?_⟩
  obtain ⟨ℓ₀, hℓ₀, h⟩ := hcore δ β ξ A hδ hδ1 hβ hβ1 hξ hξc hA
  refine ⟨max ℓ₀ ℓ₁, hℓ₀.trans (le_max_left _ _), fun K ρ hK hρ S hS hW y f hf hf0 => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hρ₀ : ℓ₀ * K ≤ ρ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hK0.le).trans hρ
  have hρ₁ : ℓ₁ * K ≤ ρ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hK0.le).trans hρ
  have hρ0 : 0 < ρ := by nlinarith
  obtain ⟨N, g, hN, hbd, hgc, -, hφ⟩ := h K ρ hK hρ₀ S hS hW y
  obtain ⟨F₀, F, hF₀, hF, hFy, hFd, hFn⟩ := hφ (ev f) (ev_mem_TP f)
    (fun x => (norm_ev_le (Qf_nonempty hΩ _) f x).trans hf) hf0
  refine ⟨F, hF, hFy, fun u hu => hFd u _ hu (hasDerivAt_ev f ρ y u), hFn.trans ?_⟩
  have hr := hratio δ 1 ρ hδ hδ1 le_rfl (by push_cast; nlinarith)
  simp only [Nat.cast_one, one_pow, one_mul, div_one] at hr
  have hpσ : (0 : ℝ) < pc Ω ((1 - δ) * ρ) := Nat.cast_pos.2 (pc_pos hΩ _)
  have h1 : ‖F₀‖ ^ 2 ≤ 1 + C * (δ + K / ρ) := by
    have he : (pc Ω ((1 - δ) * ρ) : ℝ)⁻¹ * ‖f‖ ^ 2 = ∫ x : Tor d, ‖ev f x‖ ^ 2 :=
      (integral_norm_ev_sq f).symm
    have h2 : ‖F₀‖ ^ 2 ≤ pc Ω ρ * ((pc Ω ((1 - δ) * ρ) : ℝ)⁻¹ * ‖f‖ ^ 2) := by
      rw [norm_sq_eq_integral (Qf_nonempty hΩ ρ), he]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hint : ∀ {F : Tor d → ℝ}, Continuous F → Integrable F := fun hF =>
        hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine integral_mono (hint ((continuous_ev _).norm.pow 2))
        (hint ((continuous_ev _).norm.pow 2)) fun x => ?_
      simp only [hF₀, norm_mul]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right (norm_nonneg _) (hbd.one _)) 2
    have h3 : ‖f‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hf
    calc ‖F₀‖ ^ 2 ≤ pc Ω ρ * ((pc Ω ((1 - δ) * ρ) : ℝ)⁻¹ * ‖f‖ ^ 2) := h2
      _ ≤ ((1 + C * (δ + 1 / ρ)) * pc Ω ((1 - δ) * ρ)) * ((pc Ω ((1 - δ) * ρ) : ℝ)⁻¹ * 1) := by gcongr
      _ = 1 + C * (δ + 1 / ρ) := by
          generalize (pc Ω ((1 - δ) * ρ) : ℝ) = p at hpσ ⊢
          field_simp
      _ ≤ _ := by gcongr
  have hb : 0 ≤ C * (δ + K / ρ) := by positivity
  have h4 := le_one_add_of_sq_le hb (h1.trans (by nlinarith))
  linarith

/-- **Lemma 11** for a function on the torus of scale `ℓ = ρ / K`. -/
theorem transfer_loc (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧ ∀ δ β ξ A : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < β → β ≤ 1 / 2 →
      0 < ξ → ξ ≤ c₂ * δ * β → 1 ≤ A →
      ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₀ * K ≤ ρ →
        ∀ (S : Finset (Tor d)), CountBd S K (A * (ρ / K) ^ d) →
          WellCond (Qf Ω ρ) S (Real.exp (2 * ξ * (ρ / K))) → ∀ y : Tor d,
          ∀ f : HQ (Qf Ω ((1 - δ) * (ρ / K))), ‖f‖ ≤ 1 →
            (∀ s ∈ S, ‖s - y‖ < β / K → ev f (K • s) = 0) →
            ∃ F : HQ (Qf Ω ρ), (∀ s ∈ S, ev F s = 0) ∧
              ‖ev F y - ev f (K • y)‖ ≤ Real.exp (-4 * ξ * (ρ / K)) ∧
              (∀ u : Fin d → ℝ, ‖u‖ ≤ 1 →
                ‖⟪dv _ ρ y u, F⟫_ℂ - ⟪dv _ (ρ / K) (K • y) u, f⟫_ℂ‖ ≤
                  Real.exp (-4 * ξ * (ρ / K))) ∧
              ‖F‖ ≤ C₂ ∧ (β = 1 / 2 → ‖F‖ ≤ 1 + C₂ * (δ + K / ρ)) := by
  obtain ⟨c₂, hc₂, hcore⟩ := core hΩ
  obtain ⟨C, ℓ₁, hC, hℓ₁, hratio⟩ := exists_pc_ratio hd hΩ
  have hCd := Cd_pos d
  set D : ℝ := Cd d * 3 ^ d with hD
  have hD0 : 0 < D := by positivity
  set M₀ : ℝ := (1 + Cd d) * 3 ^ d with hM₀
  have hM₀0 : 0 < M₀ := by positivity
  refine ⟨c₂, M₀ * (1 + 2 * C) + C + D + 3, hc₂, by positivity,
    fun δ β ξ A hδ hδ1 hβ hβ1 hξ hξc hA => ?_⟩
  obtain ⟨ℓ₀, hℓ₀, h⟩ := hcore δ β ξ A hδ hδ1 hβ hβ1 hξ hξc hA
  refine ⟨max ℓ₀ ℓ₁, hℓ₀.trans (le_max_left _ _), fun K ρ hK hρ S hS hW y f hf hf0 => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hρ₀ : ℓ₀ * K ≤ ρ := (mul_le_mul_of_nonneg_right (le_max_left _ _) hK0.le).trans hρ
  have hρ₁ : ℓ₁ * K ≤ ρ := (mul_le_mul_of_nonneg_right (le_max_right _ _) hK0.le).trans hρ
  have hρ0 : 0 < ρ := by nlinarith
  obtain ⟨N, g, hN, hbd, hgc, hgN, hφ⟩ := h K ρ hK hρ₀ S hS hW y
  have hband := TP_comp_nsmul_Qf hΩ K (ev_mem_TP f)
  rw [show (K : ℝ) * ((1 - δ) * (ρ / K)) = (1 - δ) * ρ by field_simp] at hband
  obtain ⟨F₀, F, hF₀, hF, hFy, hFd, hFn⟩ := hφ _ hband
    (fun x => (norm_ev_le (Qf_nonempty hΩ _) f _).trans hf) hf0
  refine ⟨F, hF, hFy, fun u hu => hFd u _ hu ?_, ?_⟩
  · have := hasDerivAt_ev f (ρ / K) (K • y) u
    simpa only [smul_add, nsmul_path hK] using this
  have hr := hratio δ K ρ hδ hδ1 hK hρ₁
  have hpσ : (0 : ℝ) < pc Ω ((1 - δ) * (ρ / K)) := Nat.cast_pos.2 (pc_pos hΩ _)
  set b : ℝ := δ + K / ρ with hb
  have hKρ : (K : ℝ) / ρ ≤ 1 := (div_le_one hρ0).2 (by nlinarith)
  have hKρ0 : 0 < (K : ℝ) / ρ := by positivity
  have hb0 : 0 < b := by positivity
  have hb2 : b ≤ 2 := by linarith
  have ha : 0 < β / K := by positivity
  have haK : β / K ≤ 1 / K := by gcongr; linarith
  have key : ∀ M : ℝ, 0 ≤ M → (∀ x, ∑ z ∈ lat K x, ‖g (z - y)‖ ≤ M) →
      ‖F₀‖ ^ 2 ≤ M * (1 + C * b) := by
    intro M hM hsum
    have h1 : ∫ x : Tor d, ‖ev F₀ x‖ ^ 2 ≤ M / K ^ d * ((pc Ω ((1 - δ) * (ρ / K)) : ℝ)⁻¹ * ‖f‖ ^ 2) := by
      have he : (pc Ω ((1 - δ) * (ρ / K)) : ℝ)⁻¹ * ‖f‖ ^ 2 = ∫ x : Tor d, ‖ev f x‖ ^ 2 :=
        (integral_norm_ev_sq f).symm
      rw [he]
      have h2 := integral_nsmul_mul_le hK (φ := fun x => ‖ev f x‖ ^ 2)
        (G := fun x => ‖g (x - y)‖ ^ 2) ((continuous_ev _).norm.pow 2)
        ((hgc.comp (continuous_id.sub continuous_const)).norm.pow 2) (fun x => by positivity)
        (M := M) fun x => (Finset.sum_le_sum fun z _ => ?_).trans (hsum x)
      · simpa only [hF₀, norm_mul, mul_pow] using h2
      · exact pow_le_of_le_one (norm_nonneg _) (hbd.one _) two_ne_zero
    have h3 : ‖f‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hf
    rw [norm_sq_eq_integral (Qf_nonempty hΩ ρ)]
    calc ((Qf Ω ρ).card : ℝ) * ∫ x : Tor d, ‖ev F₀ x‖ ^ 2
        ≤ ((1 + C * b) * (K ^ d * pc Ω ((1 - δ) * (ρ / K)))) *
            (M / K ^ d * ((pc Ω ((1 - δ) * (ρ / K)) : ℝ)⁻¹ * 1)) := by
          refine mul_le_mul hr (h1.trans ?_) (integral_nonneg fun x => by positivity)
            (by positivity)
          gcongr
      _ = _ := by
          generalize (pc Ω ((1 - δ) * (ρ / K)) : ℝ) = p at hpσ ⊢
          field_simp
  have hCb : 0 ≤ C * b := by positivity
  constructor
  · have h1 := key M₀ hM₀0.le fun x => hbd.sum_le' hK ha haK hN (countBd_lat hK x) y
    have h2 : M₀ * (1 + C * b) ≤ M₀ * (1 + 2 * C) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left hb2 hC.le]) hM₀0.le
    have h3 : 0 ≤ M₀ * (1 + 2 * C) := by positivity
    have h4 : ‖F₀‖ ≤ 1 + M₀ * (1 + 2 * C) := le_one_add_of_sq_le h3
      (h1.trans (h2.trans (le_sq_one_add h3)))
    linarith
  · intro hβ2
    have h1 := key (1 + D * (K / ρ)) (by positivity) fun x => by
      refine (hbd.sum_le hK ha haK hN (countBd_lat hK x) y).trans (add_le_add ?_ ?_)
      · exact card_near_lat_le_one hK (by rw [hβ2]; exact le_of_eq (by ring)) x y
      · rw [mul_comm]; exact mul_le_mul_of_nonneg_left hgN hD0.le
    have h2 : 1 + D * (K / ρ) ≤ 1 + D * b := by gcongr; linarith
    have hDb : 0 ≤ D * b := by positivity
    have h3 : ‖F₀‖ ≤ 1 + (D * b + C * b) := le_one_add_of_sq_le (by positivity) (by
      refine h1.trans ((mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_)
      exact mul_le_sq_one_add hDb hCb)
    have h4 : 0 ≤ (M₀ * (1 + 2 * C) + 2) * b := by positivity
    have h5 : (K : ℝ) / ρ ≤ b := by linarith
    have h6 : (M₀ * (1 + 2 * C) + C + D + 3) * b =
        (M₀ * (1 + 2 * C) + 2) * b + (D * b + C * b) + b := by ring
    rw [h6]
    linarith

/-- **Corollary 12.** -/
theorem transfer_wT (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ c₂ C₂ : ℝ, 0 < c₂ ∧ 0 < C₂ ∧ ∀ δ β ξ A : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < β → β ≤ 1 / 2 →
      0 < ξ → ξ ≤ c₂ * δ * β → 1 ≤ A →
      ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₀ * K ≤ ρ →
        ∀ (S : Finset (Tor d)), CountBd S K (A * (ρ / K) ^ d) →
          WellCond (Qf Ω ρ) S (Real.exp (2 * ξ * (ρ / K))) → ∀ y : Tor d,
          ∀ T : Set (Tor d), nearS K β S y ⊆ T →
            C₂⁻¹ * wT (Qf Ω ((1 - δ) * (ρ / K))) T (K • y) - Real.exp (-2 * ξ * (ρ / K)) ≤
              wT (Qf Ω ρ) S y ∧
            (β = 1 / 2 →
              (1 - C₂ * (δ + K / ρ)) * √(wT (Qf Ω ((1 - δ) * (ρ / K))) T (K • y)) -
                Real.exp (-2 * ξ * (ρ / K)) ≤ √(wT (Qf Ω ρ) S y)) := by
  obtain ⟨c₂, C, hc₂, hC, hloc⟩ := transfer_loc hd hΩ
  refine ⟨c₂, 2 * C ^ 2 + C + 2, hc₂, by positivity, fun δ β ξ A hδ hδ1 hβ hβ1 hξ hξc hA => ?_⟩
  obtain ⟨ℓ₀, hℓ₀, h⟩ := hloc δ β ξ A hδ hδ1 hβ hβ1 hξ hξc hA
  refine ⟨ℓ₀, hℓ₀, fun K ρ hK hρ S hS hW y T hT => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hρ0 : 0 < ρ := by nlinarith
  obtain ⟨f, hf0, hf1, hfy⟩ := exists_extremal_ev (Qf Ω ((1 - δ) * (ρ / K))) T (K • y)
  obtain ⟨F, hF, hFy, -, hFn, hFn'⟩ := h K ρ hK hρ S hS hW y f hf1
    fun s hs hsy => hf0 _ (hT ⟨s, ⟨hs, hsy⟩, rfl⟩)
  have hFw : ‖ev F y‖ ≤ ‖F‖ * √(wT (Qf Ω ρ) S y) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, Real.sq_sqrt (wT_nonneg _ _ _)]
    exact norm_ev_sq_le (fun s hs => hF s hs) y
  set w := wT (Qf Ω ρ) S y with hw
  have hw0 : 0 ≤ w := wT_nonneg _ _ _
  have hx2 := Real.sq_sqrt (wT_nonneg (Qf Ω ((1 - δ) * (ρ / K))) T (K • y))
  have hx0 := Real.sqrt_nonneg (wT (Qf Ω ((1 - δ) * (ρ / K))) T (K • y))
  rw [← hx2, Real.sqrt_sq hx0]
  rw [hfy] at hFy
  set x := √(wT (Qf Ω ((1 - δ) * (ρ / K))) T (K • y)) with hx
  set ν := Real.exp (-4 * ξ * (ρ / K)) with hν
  set μ := Real.exp (-2 * ξ * (ρ / K)) with hμ
  have hξℓ : 0 < ξ * (ρ / K) := by positivity
  have hμ0 : 0 < μ := Real.exp_pos _
  have hμ1 : μ ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hνμ : ν = μ ^ 2 := by
    rw [hν, hμ, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hνle : ν ≤ μ := by rw [hνμ]; nlinarith
  have hν0 : 0 < ν := Real.exp_pos _
  have hs0 := Real.sqrt_nonneg w
  have hs2 := Real.sq_sqrt hw0
  have h1 : x ≤ ν + ‖F‖ * √w := by
    have h2 : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hx0]
    have h3 : ‖(x : ℂ)‖ ≤ ‖ev F y - x‖ + ‖ev F y‖ := by
      rw [norm_sub_rev]
      calc ‖(x : ℂ)‖ = ‖((x : ℂ) - ev F y) + ev F y‖ := by rw [sub_add_cancel]
        _ ≤ _ := norm_add_le _ _
    linarith
  constructor
  · exact real_first hx0 hμ0 hμ1 hw0 hC (hνμ ▸ h1.trans (by gcongr))
  · intro hβ2
    exact real_second hx0 hν0 hνle hC (by positivity) (h1.trans (by gcongr; exact hFn' hβ2))

end

end RandomNodeTrigonometricInterpolationHasSecond
