/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Node

/-!
# The variance factor on the good event (Section 16.6, Steps 1 and 3)

On an event that is described by the numbers of near nodes and by the exponential statistics of
Lemma 26, the local interpolants are patched, transferred to the full band, and summed.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Node

open MeasureTheory Filter Topology Set Dim1Strip
open scoped Classical Real ENNReal ComplexConjugate Polynomial

noncomputable section

variable {Ω : Set (Fin 1 → ℝ)}

/-- The other nodes. -/
def oth {k : ℕ} (x : Fin (k + 1) → Tor 1) (j : Fin (k + 1)) : Fin k → Tor 1 :=
  fun i => x (j.succAbove i)

/-- The second half of Lemma 26 as a property of the data `(G, m, C)`. -/
def DualProp (δ C : ℝ) {N : ℕ} (G : Fin N → UnitAddCircle → ℝ) (μ : Fin N → ℝ) : Prop :=
  ∀ (M : ℕ) {ι : Type} (I : Finset ι) (t : ι → UnitAddCircle), I.card ≤ M →
    (∀ a ∈ I, t a ≠ 0) →
    ∃ i, ∃ P : ℂ[X], P.natDegree ≤ M ∧ P.eval 1 = 1 ∧ (∀ a ∈ I, P.eval (ce (t a)) = 0) ∧
      ∀ u, ‖P.eval (ce u)‖ ≤ Real.exp (∑ a ∈ I, G i (t a) - M * μ i + 17 * δ * M + C)

/-- Lemma 26 at one node. -/
lemma local_lower (hΩ : IsBody Ω) {K : ℕ} (hK : 1 ≤ K) {δ C : ℝ} {N : ℕ}
    {G : Fin N → UnitAddCircle → ℝ} {μ : Fin N → ℝ} (hdual : DualProp δ C G μ) {b : ℝ} {M : ℕ}
    (hM : pc Ω b = M + 1) {k : ℕ} (z : Fin k → Tor 1) (y : Tor 1) (hy : ∀ i, z i ≠ y)
    (hc : (nearI K z y).card ≤ M) :
    ∃ i, (((M : ℝ) + 1) * Real.exp (2 * (17 * δ * M + C)) *
      Real.exp (2 * (st K (G i) z y - M * μ i)))⁻¹ ≤
        wT (Qf Ω b) (nearS K (1 / 2) (range z) y) (K • y) := by
  obtain ⟨i, P, hP, hP1, hP0, hPb⟩ := hdual M (nearI K z y) (fun i => (K • (z i - y)) 0) hc
    fun i hi h0 => by
      have h1 : ‖z i - y‖ < 1 / 2 / K := (Finset.mem_filter.1 hi).2
      rw [norm_tor_one] at h1
      have h2 := eq_zero_of_nsmul hK h1 h0
      exact hy i (sub_eq_zero.1 (by ext l; rw [Subsingleton.elim l 0]; exact h2))
  refine ⟨i, ?_⟩
  have h := le_wT_of_poly (T := nearS K (1 / 2) (range z) y) (y := K • y) hΩ
    (b := b) (by omega) hP1 (by
      rw [nearS_range]
      rintro _ ⟨i, hi, rfl⟩
      have := hP0 i hi
      simp only [smul_sub] at this ⊢
      exact this) hPb
  refine le_trans (le_of_eq ?_) h
  rw [hM]
  push_cast
  rw [mul_assoc, ← Real.exp_add]
  congr 3
  rw [st]; ring

/-- The bound for `V` on the good event. -/
theorem noiseV_le_of_good (hΩ : IsBody Ω) {k K : ℕ} (hK : 1 ≤ K) {ρ ε ξ A C₂ δ C w₀ : ℝ} {N : ℕ}
    {G : Fin N → UnitAddCircle → ℝ} {μ : Fin N → ℝ} (hdual : DualProp δ C G μ)
    (hpatch : ∀ S : Finset (Tor 1), CountBd S K (A * (ρ / K) ^ 1) →
      (∀ s ∈ S, Real.exp (-ξ * (ρ / K)) ≤
        wT (Qf Ω ((1 - ε) * (ρ / K))) (nearS K (3 / 8) ((S : Set (Tor 1)) \ {s}) s) (K • s)) →
      WellCond (Qf Ω ρ) S (Real.exp (2 * ξ * (ρ / K))))
    (htrans : ∀ S : Finset (Tor 1), CountBd S K (A * (ρ / K) ^ 1) →
      WellCond (Qf Ω ρ) S (Real.exp (2 * ξ * (ρ / K))) → ∀ y : Tor 1,
        (1 - C₂ * (ε + K / ρ)) *
            √(wT (Qf Ω ((1 - ε) * (ρ / K))) (nearS K (1 / 2) S y) (K • y)) -
          Real.exp (-2 * ξ * (ρ / K)) ≤ √(wT (Qf Ω ρ) S y))
    {M : ℕ} (hM : pc Ω ((1 - ε) * (ρ / K)) = M + 1)
    (n1 : Real.exp (-ξ * (ρ / K)) ≤
      (((M : ℝ) + 1) * Real.exp (2 * (17 * δ * M + C)) * Real.exp (2 * w₀))⁻¹)
    (n2 : Real.exp (-2 * ξ * (ρ / K)) ≤ 1 / 4 *
      √(((M : ℝ) + 1) * Real.exp (2 * (17 * δ * M + C)) * Real.exp (2 * w₀))⁻¹)
    (n3 : 3 / 4 ≤ 1 - C₂ * (ε + K / ρ)) (n4 : ((M + 1 : ℕ) : ℝ) * 6 ≤ A * (ρ / K) ^ 1)
    {θ : Fin N → ℝ} (hθ0 : ∀ i, 0 < θ i) (hθ2 : ∀ i, θ i ≤ 2)
    (x : Fin (k + 1) → Tor 1) (hdet : (gram Ω ρ x).det ≠ 0)
    (hcount : ∀ j, (nearI K (oth x j) (x j)).card ≤ M)
    (hA : ∑ j, ∑ i, Real.exp (θ i * (st K (G i) (oth x j) (x j) - M * μ i - w₀)) ≤ 1) :
    noiseV Ω ρ x ≤ (pc Ω ρ : ℝ)⁻¹ *
      (4 * (((M : ℝ) + 1) * Real.exp (2 * (17 * δ * M + C)) * Real.exp (2 * w₀))) := by
  set U := ((M : ℝ) + 1) * Real.exp (2 * (17 * δ * M + C)) with hU
  have hU0 : 0 < U := by positivity
  have hne : ∀ j i, oth x j i ≠ x j := fun j i h => by
    have h1 := (gram_inv_diag hΩ ρ x hdet j).1
    rw [wT_eq_zero_of_mem] at h1
    · exact lt_irrefl _ h1
    · rw [image_compl_eq_range]; exact ⟨i, h⟩
  have hinj : Function.Injective x := fun a b h => by
    by_contra hab
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hab
    exact hne b i h
  let S : Finset (Tor 1) := Finset.univ.image x
  have hSj : ∀ j, (S : Set (Tor 1)) \ {x j} = range (oth x j) := fun j => by
    rw [show range (oth x j) = x '' {j}ᶜ from (image_compl_eq_range x j).symm]
    simp only [S, Finset.coe_image, Finset.coe_univ, image_univ]
    rw [← image_singleton, ← image_univ, ← image_diff hinj, compl_eq_univ_diff]
  -- the statistics at each node
  let a : Fin (k + 1) → Fin N → ℝ := fun j i =>
    Real.exp (θ i * (st K (G i) (oth x j) (x j) - M * μ i - w₀))
  have ha0 : ∀ j i, 0 ≤ a j i := fun j i => Real.exp_nonneg _
  have ha1 : ∀ j i, a j i ≤ ∑ i, a j i := fun j i =>
    Finset.single_le_sum (fun i _ => ha0 j i) (Finset.mem_univ i)
  have ha2 : ∀ j, ∑ i, a j i ≤ 1 := fun j =>
    (Finset.single_le_sum (f := fun j => ∑ i, a j i)
      (fun j _ => Finset.sum_nonneg fun i _ => ha0 j i) (Finset.mem_univ j)).trans hA
  have hloc : ∀ j, ∃ r : ℝ, 0 < r ∧ r ≤ Real.exp (2 * w₀) * ∑ i, a j i ∧
      r ≤ Real.exp (2 * w₀) ∧ (U * r)⁻¹ ≤
        wT (Qf Ω ((1 - ε) * (ρ / K))) (nearS K (1 / 2) (range (oth x j)) (x j)) (K • x j) :=
    fun j => by
    obtain ⟨i, hi⟩ := local_lower hΩ hK hdual hM (oth x j) (x j) (hne j) (hcount j)
    set D := st K (G i) (oth x j) (x j) - M * μ i with hD
    have h1 : θ i * (D - w₀) ≤ 0 := Real.exp_le_one_iff.1 ((ha1 j i).trans (ha2 j))
    have h2 : D ≤ w₀ := by
      by_contra h; push Not at h; nlinarith [mul_pos (hθ0 i) (sub_pos.2 h)]
    refine ⟨_, Real.exp_pos _, ?_, Real.exp_le_exp.2 (by linarith), hi⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha1 j i) (Real.exp_nonneg _))
    simp only [a]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [← hD]
    nlinarith [mul_nonneg (sub_nonneg.2 (hθ2 i)) (sub_nonneg.2 h2)]
  -- Step 1
  have hcb : CountBd S K (A * (ρ / K) ^ 1) := by
    refine countBd_of_near (m := M + 1) hK (fun s hs => ?_) n4
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
    refine le_trans (Finset.card_le_card (t := insert (x j)
      ((nearI K (oth x j) (x j)).image (oth x j))) fun u hu => ?_)
      ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ (Finset.card_image_le.trans (hcount j))))
    obtain ⟨hu1, hu2⟩ := Finset.mem_filter.1 hu
    rw [Finset.mem_insert, Finset.mem_image]
    refine or_iff_not_imp_left.2 fun hne => ?_
    have : u ∈ (S : Set (Tor 1)) \ {x j} := ⟨hu1, hne⟩
    rw [hSj] at this
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hu2⟩, rfl⟩
  have hwc : WellCond (Qf Ω ρ) S (Real.exp (2 * ξ * (ρ / K))) := by
    refine hpatch S hcb fun s hs => ?_
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨r, hr0, -, hr, hw⟩ := hloc j
    rw [hSj]
    have hsub : nearS K (3 / 8) (range (oth x j)) (x j) ⊆
        nearS K (1 / 2) (range (oth x j)) (x j) := image_mono fun u hu =>
      ⟨hu.1, hu.2.trans_le (div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg K))⟩
    refine (n1.trans ?_).trans (hw.trans (wT_anti hsub _))
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hr hU0.le)
  -- the sharp bound at each node
  have hnode : ∀ j, (wT (Qf Ω ρ) (x '' {j}ᶜ) (x j))⁻¹ ≤
      4 * (U * Real.exp (2 * w₀)) * ∑ i, a j i := fun j => by
    obtain ⟨r, hr0, hr1, hr, hw⟩ := hloc j
    have hsub : S.erase (x j) ⊆ S := Finset.erase_subset _ _
    have hcb' : CountBd (S.erase (x j)) K (A * (ρ / K) ^ 1) := fun b =>
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hsub)) (hcb b)
    have ht := htrans _ hcb' (hwc.subset hsub) (x j)
    rw [Finset.coe_erase, hSj] at ht
    rw [show x '' {j}ᶜ = range (oth x j) from image_compl_eq_range x j]
    set W := wT (Qf Ω ((1 - ε) * (ρ / K))) (nearS K (1 / 2) (range (oth x j)) (x j)) (K • x j)
    set w := wT (Qf Ω ρ) (range (oth x j)) (x j)
    have h1 : √(U * Real.exp (2 * w₀))⁻¹ ≤ √W := Real.sqrt_le_sqrt
      ((inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hr hU0.le)).trans hw)
    have h2 : 1 / 2 * √W ≤ √w := by
      have := mul_le_mul_of_nonneg_right n3 (Real.sqrt_nonneg W)
      linarith
    have hW0 : 0 < W := lt_of_lt_of_le (by positivity) hw
    have h3 : 1 / 4 * W ≤ w := by
      have h4 := pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow, Real.sq_sqrt hW0.le, Real.sq_sqrt (wT_nonneg _ _ _)] at h4
      linarith
    calc w⁻¹ ≤ (1 / 4 * W)⁻¹ := inv_anti₀ (by positivity) h3
      _ = 4 * W⁻¹ := by rw [mul_inv]; norm_num
      _ ≤ 4 * (U * r) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact inv_le_of_inv_le₀ (by positivity) hw
      _ ≤ 4 * (U * (Real.exp (2 * w₀) * ∑ i, a j i)) := by gcongr
      _ = _ := by ring
  rw [noiseV_eq hΩ ρ x hdet]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (Finset.sum_le_sum fun j _ => hnode j).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by positivity) hA

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Node
