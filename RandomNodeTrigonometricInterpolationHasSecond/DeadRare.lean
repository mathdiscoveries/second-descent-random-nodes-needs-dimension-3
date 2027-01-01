/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Chain
public import RandomNodeTrigonometricInterpolationHasSecond.Patch
public import RandomNodeTrigonometricInterpolationHasSecond.Transfer
public import RandomNodeTrigonometricInterpolationHasSecond.DeadRareAux
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Dead cubes are very rare from dimension two on (Proposition 13 and Corollary 14)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate
open Cells (goodI good_countBd good_wT pbad)

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace DeadRare

/-- The scales of the proof of Proposition 13, for `ρ = t ^ 16`: `K` is about `t ^ 12` and
`N ^ d` about `t`. -/
lemma scales (hd : 1 ≤ d) {t : ℝ} (ht8 : 8 ≤ t) :
    t ^ 12 ≤ (⌈t ^ 12⌉₊ : ℝ) ∧ (⌈t ^ 12⌉₊ : ℝ) ≤ 2 * t ^ 12 ∧ 1 ≤ ⌈t ^ 12⌉₊ ∧
      1 ≤ cellN d (t ^ 16) ∧ (cellN d (t ^ 16) : ℝ) ^ d ≤ 2 ^ d * t ∧
      (cellN d (t ^ 16) : ℝ) ≤ 2 * t ∧ 4 * cellN d (t ^ 16) ≤ ⌈t ^ 12⌉₊ := by
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hKl : t ^ 12 ≤ (⌈t ^ 12⌉₊ : ℝ) := Nat.le_ceil _
  have hKu : (⌈t ^ 12⌉₊ : ℝ) ≤ 2 * t ^ 12 := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ t ^ 12)).le
    have h2 : 1 ≤ t ^ 12 := one_le_pow₀ ht1
    linarith
  have hK0 : (0 : ℝ) < (⌈t ^ 12⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) hKl
  set s : ℝ := (t ^ 16) ^ (1 / (16 * (d : ℝ))) with hs
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hρ1 : 1 ≤ t ^ 16 := one_le_pow₀ ht1
  have hs1 : 1 ≤ s := Real.one_le_rpow hρ1 (by positivity)
  have hsd : s ^ d = t := by
    rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul ht0.le]
    have : ((16 : ℕ) : ℝ) * (1 / (16 * (d : ℝ)) * d) = 1 := by push_cast; field_simp
    rw [this, Real.rpow_one]
  have hNl : s ≤ cellN d (t ^ 16) := Nat.le_ceil _
  have hNu : (cellN d (t ^ 16) : ℝ) ≤ 2 * s := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ s)).le
    change ((⌈s⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hN0 : (0 : ℝ) < cellN d (t ^ 16) := by linarith
  have hst : s ≤ t := by rw [← hsd]; exact le_self_pow₀ hs1 (by omega)
  have hNt : (cellN d (t ^ 16) : ℝ) ≤ 2 * t := by linarith
  refine ⟨hKl, hKu, by exact_mod_cast Nat.cast_pos.1 hK0, by exact_mod_cast Nat.cast_pos.1 hN0,
    ?_, hNt, ?_⟩
  · calc (cellN d (t ^ 16) : ℝ) ^ d ≤ (2 * s) ^ d := by gcongr
      _ = 2 ^ d * t := by rw [mul_pow, hsd]
  · have h1 : 8 * t ≤ t ^ 12 := by
      have h2 : t ≤ t ^ 11 := le_self_pow₀ ht1 (by norm_num)
      calc 8 * t ≤ t ^ 11 * t := by gcongr; linarith
        _ = t ^ 12 := by ring
    have : (4 : ℝ) * cellN d (t ^ 16) ≤ (⌈t ^ 12⌉₊ : ℝ) := by linarith
    exact_mod_cast this

/-- Proposition 9 at the scale of a cell. -/
lemma pbad_first {γ₁ ξ R₁ δ l t : ℝ} (hγ₁ : 0 < γ₁) (hξ : 0 < ξ) (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (ht : 0 < t) (hl : t ^ 4 / 2 ≤ l) (hR : R₁ ≤ (1 - δ) * l)
    (hfirst : ∀ ρ, R₁ ≤ ρ → ∀ m : ℕ, (m : ℝ) ≤ pc Ω ρ / γ₁ →
      volume.real {x : Fin m → Tor d |
        ∃ i, wT (Qf Ω ρ) (x '' {i}ᶜ) (x i) < Real.exp (-ξ * ρ)} ≤ ρ ^ (-(1 / 2) : ℝ))
    (k : ℕ) (hk : (k : ℝ) ≤ (pc Ω ((1 - δ) * l) : ℝ) / γ₁ - 1) :
    pbad (Qf Ω ((1 - δ) * l)) (Real.exp (-ξ * l)) k ≤ 2 / t ^ 2 := by
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hl
  have h1 := hfirst _ hR k (by linarith)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (h1.trans ?_)
  · rintro x ⟨i, hi⟩
    refine ⟨i, lt_of_lt_of_le hi (Real.exp_le_exp.2 ?_)⟩
    have h2 : (1 - δ) * l ≤ l := mul_le_of_le_one_left hl0.le (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h2 hξ.le
    linarith
  · have h3 : 1 / 2 * l ≤ (1 - δ) * l := by gcongr; linarith
    have h2 : (t ^ 2 / 2) ^ 2 ≤ (1 - δ) * l := by
      have : (t ^ 2 / 2) ^ 2 = t ^ 4 / 4 := by ring
      rw [this]; linarith
    calc ((1 - δ) * l) ^ (-(1 / 2) : ℝ) ≤ ((t ^ 2 / 2) ^ 2) ^ (-(1 / 2) : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2 (by norm_num)
      _ = 2 / t ^ 2 := by
          rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq (by positivity), inv_div]

/-- `exp (-r)` is negligible against the volume of a cube of side `1 / N`. -/
lemma exp_small {c' t N : ℝ} (hc' : 0 < c') (ht : 1 ≤ t) (hN : 0 < N) (hNd : N ^ d ≤ 2 ^ d * t)
    (hNt : N ≤ 2 * t) (hq : 8 * 4 ^ d / c' ≤ t) :
    Real.exp (-(t ^ 16 / N)) ≤ c' * (1 / (2 * N)) ^ d / 4 := by
  have ht0 : 0 < t := by linarith
  have e1 : t ^ 15 / 2 ≤ t ^ 16 / N := by
    rw [le_div_iff₀ hN]
    calc t ^ 15 / 2 * N ≤ t ^ 15 / 2 * (2 * t) := by gcongr
      _ = t ^ 16 := by ring
  have e2 : Real.exp (-(t ^ 16 / N)) ≤ 2 / t ^ 15 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith [Real.add_one_le_exp (t ^ 16 / N)]
  have e3 : (2 * N) ^ d ≤ 4 ^ d * t := by
    rw [mul_pow]
    calc 2 ^ d * N ^ d ≤ 2 ^ d * (2 ^ d * t) := by gcongr
      _ = 4 ^ d * t := by rw [← mul_assoc, ← mul_pow]; norm_num
  refine e2.trans ?_
  rw [div_pow, one_pow, mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [div_le_iff₀ hc'] at hq
  have e4 : t * t ≤ t ^ 15 := by
    rw [← sq]; exact pow_le_pow_right₀ ht (by norm_num)
  calc 2 * ((2 * N) ^ d * 4) ≤ 2 * (4 ^ d * t * 4) := by gcongr
    _ = 8 * 4 ^ d * t := by ring
    _ ≤ t * c' * t := by gcongr
    _ = c' * (t * t) := by ring
    _ ≤ c' * t ^ 15 := by gcongr

/-- The gain `η b` from many deleted nodes against the number of cells. -/
lemma gain_lower {c' a C t N K l p c₈ : ℝ} (hc' : 0 < c') (ha : 0 < a) (hC : 0 < C) (ht : 0 < t)
    (hN : 0 < N) (hK : 0 < K) (hl : 0 < l) (hNd : N ^ d ≤ 2 ^ d * t)
    (hp : a * (l * K) ^ d ≤ p) (hc₈ : c₈ = c' * a / (4 * 16 ^ d * C)) :
    2 * c₈ / t ≤ 1 / (C * l ^ d) * (c' * p / (2 * 4 ^ d * (2 * N) ^ d)) / K ^ d := by
  have hc₈0 : 0 < c₈ := by rw [hc₈]; positivity
  have h2 : 1 / (C * l ^ d) * (c' * p / (2 * 4 ^ d * (2 * N) ^ d)) / K ^ d =
      c' * p / (2 * 4 ^ d * (2 * N) ^ d * C * (l * K) ^ d) := by
    rw [mul_pow l]; field_simp
  rw [h2, div_le_div_iff₀ ht (by positivity)]
  calc 2 * c₈ * (2 * 4 ^ d * (2 * N) ^ d * C * (l * K) ^ d)
      = 4 * c₈ * 4 ^ d * 2 ^ d * C * (l * K) ^ d * N ^ d := by rw [mul_pow 2 N]; ring
    _ ≤ 4 * c₈ * 4 ^ d * 2 ^ d * C * (l * K) ^ d * (2 ^ d * t) := by gcongr
    _ = c' * (a * (l * K) ^ d) * t := by
        have e1 : (16 : ℝ) ^ d = 4 ^ d * 2 ^ d * 2 ^ d := by
          rw [← mul_pow, ← mul_pow]; norm_num
        rw [hc₈, e1]; field_simp
    _ ≤ c' * p * t := by gcongr

/-- The final comparison of exponents. -/
lemma exponent_le (hd : 2 ≤ d) {t K c₈ X G : ℝ} (ht : 1 ≤ t) (hK : t ^ 12 ≤ K) (hc₈ : 0 < c₈)
    (hq : (2 * d + 1) / c₈ ≤ t) (hX : X ≤ c₈ / t) (hG : 2 * c₈ / t ≤ G / K ^ d) :
    4 ^ d * Real.exp (K ^ d * X - G) ≤ Real.exp (-t ^ 18) := by
  have ht0 : 0 < t := by linarith
  have hK1 : 1 ≤ K := (one_le_pow₀ ht).trans hK
  have hKd : t ^ 24 ≤ K ^ d := by
    calc t ^ 24 = (t ^ 12) ^ 2 := by ring
      _ ≤ K ^ 2 := by gcongr
      _ ≤ K ^ d := pow_le_pow_right₀ hK1 hd
  have hKd0 : 0 < K ^ d := by positivity
  have hE5 : K ^ d * X - G ≤ -(c₈ * t ^ 23) := by
    have h1 := mul_le_mul_of_nonneg_left hX hKd0.le
    have h2 := mul_le_mul_of_nonneg_left hG hKd0.le
    have h3 : K ^ d * (G / K ^ d) = G := by field_simp
    have h4 : t ^ 24 * (c₈ / t) ≤ K ^ d * (c₈ / t) := by gcongr
    have h5 : t ^ 24 * (c₈ / t) = c₈ * t ^ 23 := by field_simp
    have h6 : K ^ d * (2 * c₈ / t) = 2 * (K ^ d * (c₈ / t)) := by ring
    linarith
  have h4e : (4 : ℝ) ^ d ≤ Real.exp (2 * d) := by
    rw [mul_comm, Real.exp_nat_mul]
    gcongr
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_one_gt_d9]
  calc (4 : ℝ) ^ d * Real.exp _ ≤ Real.exp (2 * d) * Real.exp (-(c₈ * t ^ 23)) := by gcongr
    _ = Real.exp (2 * d - c₈ * t ^ 23) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := by
        refine Real.exp_le_exp.2 ?_
        rw [div_le_iff₀ hc₈] at hq
        have h1 : t ^ 18 ≤ t ^ 22 := pow_le_pow_right₀ ht (by norm_num)
        have h2 : 1 ≤ t ^ 22 := one_le_pow₀ ht
        have h3 : t ^ 22 * (2 * d + 1) ≤ t ^ 22 * (t * c₈) := by gcongr
        have h4 : t ^ 22 * (t * c₈) = c₈ * t ^ 23 := by ring
        have h5 : (2 * d : ℝ) * 1 ≤ 2 * d * t ^ 22 := by gcongr
        linarith

/-- The count threshold `k₀` of a good cell. -/
lemma k0_bounds (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ₁ a C ρ₀ δ l : ℝ} (hγ₁ : 1 < γ₁) (ha : 0 < a)
    (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 8)
    (hpcu : ∀ ρ, 1 ≤ ρ → (pc Ω ρ : ℝ) ≤ C * ρ ^ d) (hpcl : ∀ ρ, ρ₀ ≤ ρ → a * ρ ^ d ≤ pc Ω ρ)
    (h1 : 1 ≤ (1 - δ) * l) (h2 : ρ₀ ≤ (1 - δ) * l) (h3 : γ₁ / a ≤ (1 - δ) * l) :
    0 ≤ (pc Ω ((1 - δ) * l) : ℝ) / γ₁ - 1 ∧ (pc Ω ((1 - δ) * l) : ℝ) / γ₁ - 1 ≤ C * l ^ d := by
  have hl0 : 0 < l := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - δ) (not_lt.1 h)
    linarith
  have hll : (1 - δ) * l ≤ l := mul_le_of_le_one_left hl0.le (by linarith)
  constructor
  · rw [sub_nonneg, one_le_div (by linarith)]
    refine le_trans ?_ (hpcl _ h2)
    have h4 : (1 - δ) * l ≤ ((1 - δ) * l) ^ d := le_self_pow₀ h1 (by omega)
    rw [div_le_iff₀ ha] at h3
    have h5 := mul_le_mul_of_nonneg_left h4 ha.le
    linarith
  · have h4 : (pc Ω ((1 - δ) * l) : ℝ) ≤ pc Ω l := by
      exact_mod_cast pc_mono hΩ (by linarith) hll
    have h5 : (pc Ω ((1 - δ) * l) : ℝ) / γ₁ ≤ pc Ω ((1 - δ) * l) :=
      div_le_self (Nat.cast_nonneg _) hγ₁.le
    linarith [hpcu l (by linarith)]

/-- The deterministic core of Proposition 13: a dead cube forces many deleted nodes. -/
lemma dead_subset {m : ℕ} (hΩ : IsBody Ω) {γ₁ c₀ β C₂ ξ c' ρ ρ' k₀ τ : ℝ} {K : ℕ} (hγ₁ : 0 < γ₁)
    (hc₀ : c₀ = (1 - 1 / γ₁) / 2) (hβ0 : 0 < β) (hβ4 : β ≤ 1 / 4)
    (hβ : 1 - c₀ ≤ (1 - 2 * β) ^ d) (hC₂ : 0 < C₂) (hc' : c' = C₂⁻¹ * c₀ / 2) (hc'0 : 0 < c')
    (hξ : 0 < ξ) (hl : 1 / (2 * ξ * c') ≤ ρ / K) (hk₀ : k₀ = (pc Ω ρ' : ℝ) / γ₁ - 1)
    (hk₀0 : 0 ≤ k₀) {N : ℕ} (hN : N = cellN d ρ) (hN1 : 1 ≤ N) (hNK : 4 * N ≤ K)
    (hexp : Real.exp (-(ρ / N)) ≤ c' * (1 / (2 * (N : ℝ))) ^ d / 4) (x : Fin m → Tor d)
    (hlow : ∀ (y : Tor d) (T : Set (Tor d)),
      nearS K β ((goodI (Qf Ω ρ') k₀ τ K x).image x : Finset (Tor d)) y ⊆ T →
        C₂⁻¹ * wT (Qf Ω ρ') T (K • y) - Real.exp (-2 * ξ * (ρ / K)) ≤
          wT (Qf Ω ρ) ((goodI (Qf Ω ρ') k₀ τ K x).image x : Finset (Tor d)) y)
    (hx : DeadB Ω ρ (range x)) :
    4 ^ d * (c' * (pc Ω ρ : ℝ) / (2 * 4 ^ d * (2 * N) ^ d)) <
      ((goodI (Qf Ω ρ') k₀ τ K x)ᶜ).card := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hp0 : (0 : ℝ) < pc Ω ρ := by exact_mod_cast pc_pos hΩ ρ
  have hk₀p : k₀ / (Qf Ω ρ').card ≤ 1 / γ₁ := by
    have h1 : (0 : ℝ) < (Qf Ω ρ').card := Nat.cast_pos.2 (pc_pos hΩ ρ')
    rw [div_le_iff₀ h1]
    have : (pc Ω ρ' : ℝ) = (Qf Ω ρ').card := rfl
    rw [hk₀, this]
    have e : 1 / γ₁ * ((Qf Ω ρ').card : ℝ) = ((Qf Ω ρ').card : ℝ) / γ₁ := by ring
    rw [e]; linarith
  have he : Real.exp (-2 * ξ * (ρ / K)) ≤ c' := by
    rw [div_le_iff₀ (by positivity)] at hl
    have h2 : -2 * ξ * (ρ / K) = -(2 * ξ * (ρ / K)) := by ring
    rw [h2, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hc'0, ← one_div, div_le_iff₀ hc'0]
    have h3 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (2 * ξ * (ρ / K))) hc'0.le
    have h4 : (2 * ξ * (ρ / K) + 1) * c' = ρ / K * (2 * ξ * c') + c' := by ring
    linarith
  have h4 : c₀ ≤ (1 - 2 * β) ^ d - k₀ / (Qf Ω ρ').card := by
    have : 1 - c₀ - 1 / γ₁ = c₀ := by rw [hc₀]; ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hC₂.le)
  have h6 : C₂⁻¹ * c₀ = 2 * c' := by rw [hc']; ring
  subst hN
  have h3 := dead_card (r := ρ / cellN d ρ) (⟨0, zero_mem_Qf hΩ ρ⟩ : (Qf Ω ρ).Nonempty)
    (⟨0, zero_mem_Qf hΩ ρ'⟩ : (Qf Ω ρ').Nonempty) hN1 hNK hβ0.le (by linarith)
    (inv_nonneg.2 hC₂.le) (Real.exp_nonneg (-2 * ξ * (ρ / K))) hk₀0 x hc'0.le (by linarith)
    hlow hx
  set N := cellN d ρ
  have h8 : c' * (1 / (2 * (N : ℝ))) ^ d * (3 / 4) ≤
      (((goodI (Qf Ω ρ') k₀ τ K x)ᶜ).card : ℝ) / pc Ω ρ := by
    have : (pc Ω ρ : ℝ) = (Qf Ω ρ).card := rfl
    rw [this]; linarith
  rw [le_div_iff₀ hp0] at h8
  refine lt_of_lt_of_le ?_ h8
  have e5 : 4 ^ d * (c' * (pc Ω ρ : ℝ) / (2 * 4 ^ d * (2 * N) ^ d)) =
      c' * (1 / (2 * (N : ℝ))) ^ d * (1 / 2) * pc Ω ρ := by
    rw [div_pow, one_pow]; field_simp
  rw [e5]
  have : 0 < c' * (1 / (2 * (N : ℝ))) ^ d := by positivity
  linarith [mul_pos this hp0]

/-- Lemma 10 and Corollary 12 for the nodes that lie in no bad cell. -/
lemma good_wellCond {m : ℕ} (hΩ : IsBody Ω) {δ ξ A C k₀ ρ ℓ₁ : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hpatch : ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₁ * K ≤ ρ → ∀ S : Finset (Tor d),
        CountBd S K (A * (ρ / K) ^ d) →
        (∀ s ∈ S, Real.exp (-ξ * (ρ / K)) ≤
          wT (Qf Ω ((1 - δ) * (ρ / K))) (nearS K (3 / 8) ((S : Set (Tor d)) \ {s}) s) (K • s)) →
        WellCond (Qf Ω ρ) S (Real.exp (2 * ξ * (ρ / K))))
    (hρ : ℓ₁ * K ≤ ρ) (hρ0 : 0 ≤ ρ) (hk₀ : 0 ≤ k₀) (hk₀C : k₀ ≤ C * (ρ / K) ^ d)
    (hA : 9 ^ d * C ≤ A) (x : Fin m → Tor d) :
    CountBd ((goodI (Qf Ω ((1 - δ) * (ρ / K))) k₀ (Real.exp (-ξ * (ρ / K))) K x).image x) K
        (A * (ρ / K) ^ d) ∧
      WellCond (Qf Ω ρ)
        ((goodI (Qf Ω ((1 - δ) * (ρ / K))) k₀ (Real.exp (-ξ * (ρ / K))) K x).image x)
        (Real.exp (2 * ξ * (ρ / K))) := by
  have hcount : CountBd ((goodI (Qf Ω ((1 - δ) * (ρ / K))) k₀ (Real.exp (-ξ * (ρ / K))) K
      x).image x) K (A * (ρ / K) ^ d) := fun b' =>
    (good_countBd hK hk₀ x b').trans (by
      calc (9 : ℝ) ^ d * k₀ ≤ 9 ^ d * (C * (ρ / K) ^ d) := by gcongr
        _ = 9 ^ d * C * (ρ / K) ^ d := by ring
        _ ≤ A * (ρ / K) ^ d := by gcongr)
  exact ⟨hcount, hpatch K ρ hK hρ _ hcount (good_wT hK x)⟩

/-- Proposition 13 with `ρ = t ^ 16`, so that all scales are powers of `t`. -/
lemma dead_rare_pow (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ t₀ : ℝ, 1 ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ m : ℕ, (m : ℝ) ≤ pc Ω (t ^ 16) / γ →
      volume.real {x : Fin m → Tor d | DeadB Ω (t ^ 16) (range x)} ≤ Real.exp (-t ^ 18) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨δ, hδ0, hδ8, hδ⟩ := band_const hd1 hγ
  have hδγ := hδ δ hδ0.le le_rfl
  obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁, γ₁ = (1 + γ) / 2 := ⟨_, rfl⟩
  rw [← hγ₁] at hδγ
  have hγ₁1 : 1 < γ₁ := by rw [hγ₁]; linarith
  have hγ₁0 : 0 < γ₁ := by linarith
  obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = (1 - 1 / γ₁) / 2 := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by
    have : 1 / γ₁ < 1 := (div_lt_one hγ₁0).2 hγ₁1
    rw [hc₀]; linarith
  obtain ⟨β, hβ0, hβ4, hβ⟩ := beta_const d hc₀0
  obtain ⟨c₁, hc₁, hpatch⟩ := patch hd1 hΩ
  obtain ⟨c₂, C₂, hc₂, hC₂, htr⟩ := transfer_wT hd1 hΩ
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = min (c₁ * δ) (c₂ * δ * β) := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := by rw [hξ]; exact lt_min (by positivity) (by positivity)
  obtain ⟨a, C, ρ₀, ha, hC, hρ₀, hpcu, hpcl⟩ := pc_bounds hd1 hΩ
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = max 1 (9 ^ d * C) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by rw [hA]; exact le_max_left _ _
  obtain ⟨ℓ₁, hℓ₁, hpatch⟩ := hpatch δ ξ A hδ0 (by linarith) hξ0
    (by rw [hξ]; exact min_le_left _ _) hA1
  obtain ⟨ℓ₂, hℓ₂, htr⟩ := htr δ β ξ A hδ0 (by linarith) hβ0 (by linarith) hξ0
    (by rw [hξ]; exact min_le_right _ _) hA1
  obtain ⟨R₁, hfirst⟩ := first_eig (ξ := ξ) hd1 hΩ hγ₁1 hξ0
  obtain ⟨θ, η₀, c, ℓ₃, hθ, hη₀, hc, hℓ₃, hgap⟩ := Cells.chernoff_gap (γ := γ) (δ := δ) hd1 hΩ
    hγ₁0 hδ0.le (by linarith) hδγ
  obtain ⟨c', hc'⟩ : ∃ c', c' = C₂⁻¹ * c₀ / 2 := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; positivity
  obtain ⟨c₈, hc₈⟩ : ∃ c₈, c₈ = c' * a / (4 * 16 ^ d * C) := ⟨_, rfl⟩
  have hc₈0 : 0 < c₈ := by rw [hc₈]; positivity
  have hR₁ : 0 ≤ |R₁| := abs_nonneg _
  have r1 : 0 < γ₁ / a := by positivity
  have r2 : 0 < 1 / (C * η₀) := by positivity
  have r3 : 0 < 1 / (2 * ξ * c') := by positivity
  obtain ⟨L, hL⟩ : ∃ L, L = ℓ₁ + ℓ₂ + |R₁| + ℓ₃ + ρ₀ + γ₁ / a + 1 / (C * η₀) +
    1 / (2 * ξ * c') := ⟨_, rfl⟩
  have hL0 : 0 < L := by rw [hL]; positivity
  have p1 : 0 < 4 * L := by positivity
  have p2 : 0 < 8 * 4 ^ d / c' := by positivity
  have p3 : 0 < (6 + 2 / c) / c₈ := by positivity
  have p4 : 0 < (2 * d + 1) / c₈ := by positivity
  refine ⟨4 * L + 8 * 4 ^ d / c' + (6 + 2 / c) / c₈ + (2 * d + 1) / c₈ + 8, by linarith, ?_⟩
  intro t ht m hm
  have ht8 : 8 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have q1 : 4 * L ≤ t := by linarith
  have q2 : 8 * 4 ^ d / c' ≤ t := by linarith
  have q3 : (6 + 2 / c) / c₈ ≤ t := by linarith
  have q4 : (2 * d + 1) / c₈ ≤ t := by linarith
  clear ht p1 p2 p3 p4
  obtain ⟨hKl, hKu, hK1, hN1, hNd, hNt, hNK⟩ := scales hd1 ht8
  generalize hKe : ⌈t ^ 12⌉₊ = K at *
  generalize hNe : cellN d (t ^ 16) = N at *
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK1
  obtain ⟨l, hl⟩ : ∃ l, l = t ^ 16 / (K : ℝ) := ⟨_, rfl⟩
  have hll : t ^ 4 / 2 ≤ l := by
    rw [hl, le_div_iff₀ hK0]
    calc t ^ 4 / 2 * K ≤ t ^ 4 / 2 * (2 * t ^ 12) := by gcongr
      _ = t ^ 16 := by ring
  have ht4 : t ≤ t ^ 4 := le_self_pow₀ ht1 (by norm_num)
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) hll
  have hρl : t ^ 16 = l * K := by rw [hl]; field_simp
  have hρ'L : L ≤ (1 - δ) * l := by
    have h1 : 1 / 2 * l ≤ (1 - δ) * l := by gcongr; linarith
    linarith
  have hlL : L ≤ l := hρ'L.trans (mul_le_of_le_one_left hl0.le (by linarith))
  have hl1 : 1 ≤ l := by linarith
  have hlK : ∀ L', L' ≤ L → L' * K ≤ t ^ 16 := fun L' h => by
    rw [hρl]; gcongr; linarith
  obtain ⟨hk₀0, hk₀C⟩ := k0_bounds hd1 hΩ (γ₁ := γ₁) hγ₁1 ha hδ0 hδ8 hpcu hpcl (l := l)
    (by linarith) (by linarith) (by linarith)
  have hβb := pbad_first hγ₁0 hξ0 hδ0 hδ8 ht0 hll (by linarith [le_abs_self R₁]) hfirst
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, k₀ = (pc Ω ((1 - δ) * l) : ℝ) / γ₁ - 1 := ⟨_, rfl⟩
  rw [← hk₀] at hk₀0 hk₀C hβb
  have hexp := exp_small hc'0 ht1 hN0 hNd hNt q2
  -- a dead cube needs many deleted nodes
  have hsub : {x : Fin m → Tor d | DeadB Ω (t ^ 16) (range x)} ⊆
      {x | 4 ^ d * (c' * (pc Ω (t ^ 16) : ℝ) / (2 * 4 ^ d * (2 * N) ^ d)) <
        ((goodI (Qf Ω ((1 - δ) * l)) k₀ (Real.exp (-ξ * l)) K x)ᶜ).card} := by
    intro x hx
    obtain ⟨h1, h2⟩ := good_wellCond hΩ hK1 hpatch (hlK _ (by linarith)) (by positivity) hk₀0
      (by rw [← hl]; exact hk₀C) (by rw [hA]; exact le_max_right _ _) x
    have hlow := htr K (t ^ 16) hK1 (hlK _ (by linarith)) _ h1 h2
    rw [← hl] at hlow
    exact dead_subset hΩ hγ₁0 hc₀ hβ0 hβ4 hβ hC₂ hc' hc'0 hξ0 (by rw [← hl]; linarith) hk₀ hk₀0
      hNe.symm hN1 hNK hexp x (fun y T hT => by rw [← hl]; exact (hlow y T hT).1) hx
  have hη0 : 0 < 1 / (C * l ^ d) := by positivity
  have hld1 : l ≤ l ^ d := le_self_pow₀ hl1 (by omega)
  have hηη : 1 / (C * l ^ d) ≤ η₀ := by
    have h1 : 1 / (C * η₀) ≤ l ^ d := by linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ (by positivity)]; linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((Cells.card_not_good_tail
    (β := 2 / t ^ 2) (θ := θ) (η := 1 / (C * l ^ d)) hK1 (by positivity) hβb hθ.le
    hη0.le).trans ?_)
  -- the exponent
  have hg := hgap K (t ^ 16) hK1 (hlK _ (by linarith)) m hm _ hη0.le hηη
  rw [← hl, ← hk₀] at hg
  refine exponent_le hd ht1 hKl hc₈0 q4 ?_ (gain_lower hc'0 ha (by linarith) ht0 hN0 hK0 hl0 hNd
    (by rw [← hρl]; exact hpcl _ (by
      have h1 : l ≤ t ^ 16 := by
        rw [hρl]; exact le_mul_of_one_le_right hl0.le (by exact_mod_cast hK1)
      linarith)) hc₈)
  have hE1 : Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp (θ + 1 / (C * l ^ d)) - 1) - θ * k₀) ≤
      2 / c / t ^ 2 := by
    refine (Real.exp_le_exp.2 hg).trans ?_
    have h1 : c * (t ^ 2 / 2) ≤ c * l ^ d := by
      have : t ^ 2 ≤ t ^ 4 := pow_le_pow_right₀ ht1 (by norm_num)
      gcongr; linarith
    rw [neg_mul, Real.exp_neg, div_div, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    linarith [Real.add_one_le_exp (c * l ^ d)]
  have hE2 : Real.exp (1 / (C * l ^ d) * k₀) ≤ 3 := by
    have h1 : 1 / (C * l ^ d) * k₀ ≤ 1 := by
      rw [one_div, ← div_eq_inv_mul, div_le_one (by positivity)]; exact hk₀C
    exact (Real.exp_le_exp.2 h1).trans (by linarith [Real.exp_one_lt_d9])
  have h1 : 2 / t ^ 2 * Real.exp (1 / (C * l ^ d) * k₀) ≤ 2 / t ^ 2 * 3 := by gcongr
  have h2 : (6 + 2 / c) / t ^ 2 ≤ c₈ / t := by
    rw [div_le_iff₀ hc₈0] at q3
    rw [div_le_div_iff₀ (by positivity) ht0]
    calc (6 + 2 / c) * t ≤ t * c₈ * t := by gcongr
      _ = c₈ * t ^ 2 := by ring
  have h3 : 2 / t ^ 2 * 3 + 2 / c / t ^ 2 = (6 + 2 / c) / t ^ 2 := by ring
  linarith

/-- Subcriticality with an additional node gives a power bound of the number of nodes. -/
lemma card_le_pow {C γ ρ : ℝ} (hγ : 1 < γ) (hpc : (pc Ω ρ : ℝ) ≤ C * ρ ^ d) {m : ℕ}
    (hm : (m + 1 : ℝ) ≤ pc Ω ρ / γ) : (m : ℝ) ≤ C * ρ ^ d := by
  have : (pc Ω ρ : ℝ) / γ ≤ pc Ω ρ := div_le_self (Nat.cast_nonneg _) hγ.le
  linarith

/-- The dead event for the nodes together with the additional node. -/
lemma volume_dead_insert (ρ : ℝ) (m : ℕ) :
    volume.real {z : Smp d m | DeadB Ω ρ (insert z.2 (range z.1))} =
      volume.real {x : Fin (m + 1) → Tor d | DeadB Ω ρ (range x)} := by
  have hmp : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Tor d) 0).trans
        MeasurableEquiv.prodComm) (volume : Measure (Fin (m + 1) → Tor d))
      (volume : Measure (Smp d m)) :=
    (Measure.measurePreserving_swap).comp
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure (Tor d))) 0)
  rw [Measure.real, Measure.real, ← hmp.measure_preimage_equiv]
  congr 2
  ext x
  have h1 : insert (x 0) (range fun i : Fin m => x i.succ) = range x := by
    ext z
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
    · rintro ⟨i, rfl⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Or.inl rfl
      · exact Or.inr ⟨j, rfl⟩
  change DeadB Ω ρ (insert (x 0) (range fun i : Fin m => x (Fin.succAbove 0 i))) ↔ _
  simp only [Fin.succAbove_zero]
  rw [h1]; rfl

end DeadRare

/-- **Proposition 13.** -/
theorem dead_rare (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ R₀ : ℝ, ∀ ρ, R₀ ≤ ρ → ∀ m : ℕ, (m : ℝ) ≤ pc Ω ρ / γ →
      volume.real {x : Fin m → Tor d | DeadB Ω ρ (range x)} ≤
        Real.exp (-ρ ^ (9 / 8 : ℝ)) := by
  obtain ⟨t₀, ht₀, h⟩ := DeadRare.dead_rare_pow hd hΩ hγ
  refine ⟨t₀ ^ 16, fun ρ hρ m hm => ?_⟩
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have h1 : (ρ ^ (1 / 16 : ℝ)) ^ 16 = ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; norm_num
  have h2 : t₀ ≤ ρ ^ (1 / 16 : ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 16) (by norm_num) (by positivity) ?_
    rw [h1]; exact hρ
  have h3 := h _ h2 m (by rwa [h1])
  have h4 : (ρ ^ (1 / 16 : ℝ)) ^ 18 = ρ ^ (9 / 8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]; norm_num
  rwa [h1, h4] at h3

/-- **Corollary 14 (i).** -/
theorem tail_J (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ ζ κ B : ℝ} (hγ : 1 < γ) (hζ : 0 < ζ) (hκ : 0 < κ)
    (hB : 0 < B) :
    ∃ R₀ : ℝ, ∀ ρ, R₀ ≤ ρ → ∀ m : ℕ, (m + 1 : ℝ) ≤ pc Ω ρ / γ →
      volume.real {z : Smp d m |
        ∀ J : Finset (Fin m), (J.card : ℝ) ≤ κ * ρ / Real.log ρ →
          wT (Qf Ω ρ) (z.1 '' (J : Set (Fin m))ᶜ) z.2 ≤ Real.exp (-ζ * ρ)} ≤
        Real.exp (-B * ρ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨a, C, ρ₀, ha, hC, hρ₀, hpcu, hpcl⟩ := DeadRare.pc_bounds hd1 hΩ
  obtain ⟨R₁, h1⟩ := chain_J hd1 hΩ hζ hκ (by linarith : 0 < B + 1) (by linarith : 0 < C)
  obtain ⟨R₂, h2⟩ := dead_rare hd hΩ hγ
  refine ⟨max (max R₁ R₂) (max 1 ((B + 1) ^ 8)), fun ρ hρ m hm => ?_⟩
  have hR₁ : R₁ ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hR₂ : R₂ ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
  have hρ1 : 1 ≤ ρ := (le_max_left _ _).trans ((le_max_right _ _).trans hρ)
  have hρB : (B + 1) ^ 8 ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hρ)
  have e1 := h1 ρ hR₁ m (DeadRare.card_le_pow hγ (hpcu ρ hρ1) hm)
  have e2 := h2 ρ hR₂ (m + 1) (by push_cast; exact hm)
  rw [← DeadRare.volume_dead_insert] at e2
  have e3 := DeadRare.exp_pow_le hB hρ1 hρB
  refine (DeadRare.real_le_add (fun z hz => ?_) e1 e2).trans ?_
  · by_cases h : DeadB Ω ρ (insert z.2 (range z.1))
    · exact Or.inr h
    · exact Or.inl ⟨h, hz⟩
  · exact e3

/-- **Corollary 14 (ii).** -/
theorem tail_crude (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ q ϑ B : ℝ} (hγ : 1 < γ) (hq : 0 < q)
    (hq' : q < d / 2) (hϑ : 0 < ϑ) (hB : 0 < B) :
    ∃ C R₀ : ℝ, 0 < C ∧ ∀ ρ, R₀ ≤ ρ → ∀ m : ℕ, (m + 1 : ℝ) ≤ pc Ω ρ / γ → ∀ s : ℝ, 0 < s →
      volume.real {z : Smp d m | wT (Qf Ω ρ) (range z.1) z.2 < s} ≤
        C * (s * Real.exp (ϑ * ρ)) ^ q + Real.exp (-B * ρ) := by
  have hd1 : 1 ≤ d := by omega
  obtain ⟨a, C, ρ₀, ha, hC, hρ₀, hpcu, hpcl⟩ := DeadRare.pc_bounds hd1 hΩ
  obtain ⟨δ, hδ0, hδ8, ρ₁, hδ⟩ := DeadRare.pc_band hd1 hΩ hγ
  have hδ8' : δ ≤ 1 / 8 := hδ8
  obtain ⟨C₁, R₁, hC₁, h1⟩ := chain_tail hd1 hΩ hδ0 hδ8' hq hq' hϑ (by linarith : 0 < B + 1)
    (by linarith : 0 < C)
  obtain ⟨R₂, h2⟩ := dead_rare hd hΩ (by linarith : 1 < (1 + γ) / 2)
  refine ⟨C₁, max (max R₁ (2 * |R₂|)) (max (max 2 ρ₁) (2 * (2 * B + 1 + 1) ^ 8)), hC₁,
    fun ρ hρ m hm s hs => ?_⟩
  have hR₁ : R₁ ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans hρ)
  have hR₂ : 2 * |R₂| ≤ ρ := (le_max_right _ _).trans ((le_max_left _ _).trans hρ)
  have hρ1 : 2 ≤ ρ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hρ))
  have hρ₁ : ρ₁ ≤ ρ :=
    (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hρ))
  have hρB : 2 * (2 * B + 1 + 1) ^ 8 ≤ ρ := (le_max_right _ _).trans ((le_max_right _ _).trans hρ)
  have hhalf : ρ / 2 ≤ (1 - δ) * ρ := by nlinarith
  have e1 := h1 ρ hR₁ m (DeadRare.card_le_pow hγ (hpcu ρ (by linarith)) hm) s hs
  have e2 := h2 ((1 - δ) * ρ) (by linarith [le_abs_self R₂]) (m + 1)
    (by push_cast; exact hm.trans (hδ ρ hρ₁))
  rw [← DeadRare.volume_dead_insert] at e2
  have e3 := DeadRare.exp_pow_le (B := 2 * B + 1) (ρ := (1 - δ) * ρ) (by linarith) (by linarith)
    (by linarith)
  refine (DeadRare.real_le_add (fun z hz => ?_) e1 e2).trans ?_
  · by_cases h : DeadB Ω ((1 - δ) * ρ) (insert z.2 (range z.1))
    · exact Or.inr h
    · exact Or.inl ⟨hz, h⟩
  · have e4 : Real.exp (-(B + 1) * ρ) ≤ Real.exp (-B * ρ) / 2 := by
      have e5 : -(B + 1) * ρ = -B * ρ + -ρ := by ring
      rw [e5, Real.exp_add, div_eq_mul_one_div]
      gcongr
      rw [Real.exp_neg, one_div]
      gcongr
      linarith [Real.add_one_le_exp ρ]
    have e6 : Real.exp (-((1 - δ) * ρ) ^ (9 / 8 : ℝ)) ≤ Real.exp (-B * ρ) / 2 := by
      have e7 : Real.exp (-((1 - δ) * ρ) ^ (9 / 8 : ℝ)) ≤ Real.exp (-(2 * B + 1) * ((1 - δ) * ρ)) :=
        by linarith [Real.exp_nonneg (-(2 * B + 1 + 1) * ((1 - δ) * ρ))]
      refine e7.trans ?_
      have e8 : Real.exp (-(2 * B + 1) * ((1 - δ) * ρ)) ≤ Real.exp (-B * ρ + -(ρ / 2)) :=
        Real.exp_le_exp.2 (by nlinarith)
      refine e8.trans ?_
      have e9 : Real.exp (-(ρ / 2)) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        gcongr
        linarith [Real.add_one_le_exp (ρ / 2)]
      have e10 := mul_le_mul_of_nonneg_left e9 (Real.exp_nonneg (-B * ρ))
      rw [Real.exp_add]
      linarith
    linarith

end

end RandomNodeTrigonometricInterpolationHasSecond
