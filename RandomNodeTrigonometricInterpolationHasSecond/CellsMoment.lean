/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.CellsBad

/-!
# Moments of the number of nodes in bad cells
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Cells

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

variable {d m : ℕ}

/-- Number of nodes in the cell about `b` if this cell is bad, and `0` otherwise. -/
def badN (Q : Finset (Fin d → ℤ)) (k₀ τ : ℝ) (K : ℕ) (x : Fin m → Tor d) (b : Tor d) : ℝ :=
  if BadAt Q k₀ τ K x b then ((nearI K x b).card : ℝ) else 0

lemma badN_nonneg (Q : Finset (Fin d → ℤ)) (k₀ τ : ℝ) (K : ℕ) (x : Fin m → Tor d) (b : Tor d) :
    0 ≤ badN Q k₀ τ K x b := by unfold badN; split_ifs <;> positivity

lemma measurable_badN (Q : Finset (Fin d → ℤ)) (k₀ τ : ℝ) (K : ℕ) (b : Tor d) :
    Measurable fun x : Fin m → Tor d => badN Q k₀ τ K x b := by
  have e1 : ∀ x : Fin m → Tor d, badN Q k₀ τ K x b = ∑ I : Finset (Fin m),
      ({x | nearI K x b = I} ∩ {x | BadAt Q k₀ τ K x b}).indicator (fun _ => (I.card : ℝ)) x := by
    intro x
    rw [Finset.sum_eq_single (nearI K x b)]
    · by_cases h : BadAt Q k₀ τ K x b
      · rw [indicator_of_mem (by exact ⟨rfl, h⟩), badN, if_pos h]
      · rw [indicator_of_notMem fun h' => h h'.2, badN, if_neg h]
    · intro I _ hI
      exact indicator_of_notMem (fun h' => hI h'.1.symm) _
    · simp
  simp_rw [e1]
  refine Finset.measurable_fun_sum _ fun I _ => ?_
  exact measurable_const.indicator
    ((measurableSet_nearI K b I).inter (measurableSet_badAt Q k₀ τ K b))

lemma badAt_iff {Q : Finset (Fin d → ℤ)} {k₀ τ : ℝ} {K : ℕ} (x : Fin m → Tor d) (b y : Tor d) :
    BadAt Q k₀ τ K x b ↔ BadE Q k₀ τ (nearI K x b) fun i => K • (x i - y) := by
  simp_rw [smul_sub]
  exact (badE_sub (fun i => K • x i) (K • y)).symm

/-- Upper bound on the number of deleted nodes by summing `badN` over the cells of the `4 ^ d` shifted grids. -/
lemma card_compl_goodI_le (Q : Finset (Fin d → ℤ)) (k₀ τ : ℝ) (K : ℕ) (x : Fin m → Tor d) :
    (((goodI Q k₀ τ K x)ᶜ).card : ℝ) ≤
      ∑ e : Fin d → Fin 4, ∑ κ : Fin d → Fin K, badN Q k₀ τ K x (off K e + cen K κ) := by
  have h1 : (goodI Q k₀ τ K x)ᶜ ⊆ Finset.univ.biUnion fun e : Fin d → Fin 4 =>
      Finset.univ.biUnion fun κ : Fin d → Fin K =>
        if BadAt Q k₀ τ K x (off K e + cen K κ) then nearI K x (off K e + cen K κ) else ∅ := by
    intro i hi
    have hi' : ∃ (e : Fin d → Fin 4) (κ : Fin d → Fin K),
        i ∈ nearI K x (off K e + cen K κ) ∧ BadAt Q k₀ τ K x (off K e + cen K κ) := by
      simpa [goodI] using hi
    obtain ⟨e, κ, h1, h2⟩ := hi'
    refine Finset.mem_biUnion.2 ⟨e, Finset.mem_univ _, Finset.mem_biUnion.2
      ⟨κ, Finset.mem_univ _, ?_⟩⟩
    rw [if_pos h2]; exact h1
  have h2 := (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum fun e _ => Finset.card_biUnion_le))
  refine (Nat.cast_le.2 h2).trans_eq ?_
  push_cast
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun κ _ => ?_
  unfold badN; split_ifs <;> simp

/-- Mean over the positions of an indicator of a bad cell with given node indices. -/
lemma lintegral_bad_le {Q : Finset (Fin d → ℤ)} {k₀ τ β : ℝ}
    (hβ : ∀ k : ℕ, (k : ℝ) ≤ k₀ → pbad Q τ k ≤ β) (I : Finset (Fin m)) {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ w : Fin m → Tor d, ENNReal.ofReal (if BadE Q k₀ τ I w then c else 0) ≤
      ENNReal.ofReal (c * if (I.card : ℝ) ≤ k₀ then β else 1) := by
  have h1 : ∀ w : Fin m → Tor d, ENNReal.ofReal (if BadE Q k₀ τ I w then c else 0) =
      {w | BadE Q k₀ τ I w}.indicator (fun _ => ENNReal.ofReal c) w := fun w => by
    by_cases h : BadE Q k₀ τ I w
    · rw [if_pos h, indicator_of_mem (by exact h)]
    · rw [if_neg h, indicator_of_notMem (by exact h), ENNReal.ofReal_zero]
  simp_rw [h1]
  rw [lintegral_indicator_const (measurableSet_badE Q k₀ τ I), ENNReal.ofReal_mul hc]
  gcongr
  split_ifs with h
  · rw [volume_badE_le h]; exact ENNReal.ofReal_le_ofReal (hβ _ h)
  · rw [ENNReal.ofReal_one]; exact prob_le_one

/-- Expansion of a product over the cells against the law of the cell indices. -/
lemma sum_assign_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {q u v φ : ℝ} (hq : 0 ≤ q)
    (h1 : (Fintype.card ι : ℝ) * q = 1) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∑ σ : Fin m → ι, q ^ m * ∏ κ, (v * Real.exp (φ * (Finset.univ.filter fun i => σ i = κ).card)
        + u) ≤ (v * Real.exp (m * q * (Real.exp φ - 1)) + u) ^ Fintype.card ι := by
  set E := Real.exp (m * q * (Real.exp φ - 1)) with hE
  have h2 : (v * E + u) ^ Fintype.card ι = ∑ A ∈ (Finset.univ : Finset ι).powerset,
      v ^ A.card * E ^ A.card * u ^ (Finset.univ \ A).card := by
    rw [← Finset.card_univ, ← Finset.prod_const, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.prod_const, Finset.prod_const, mul_pow]
  rw [h2]
  simp_rw [Finset.prod_add, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun A _ => ?_
  have h3 := sum_assign_exp (m := m) hq h1 A (θ := φ)
  calc _ = v ^ A.card * u ^ (Finset.univ \ A).card * ∑ σ : Fin m → ι, q ^ m *
        ∏ κ ∈ A, Real.exp (φ * (Finset.univ.filter fun i => σ i = κ).card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]; ring
    _ ≤ v ^ A.card * u ^ (Finset.univ \ A).card * E ^ A.card := by gcongr
    _ = _ := by ring

/-- Exponential moment of the number of nodes in the bad cells of one grid. -/
lemma grid_moment {Q : Finset (Fin d → ℤ)} {k₀ τ β θ η : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hβ0 : 0 ≤ β) (hβ : ∀ k : ℕ, (k : ℝ) ≤ k₀ → pbad Q τ k ≤ β) (hθ : 0 ≤ θ) (hη : 0 ≤ η)
    (y : Tor d) :
    ∫⁻ x : Fin m → Tor d, ENNReal.ofReal
        (Real.exp (η * ∑ κ : Fin d → Fin K, badN Q k₀ τ K x (y + cen K κ))) ≤
      ENNReal.ofReal (Real.exp ((K : ℝ) ^ d * (β * Real.exp (η * k₀) +
        Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp (θ + η) - 1) - θ * k₀)))) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set q : ℝ := ((K : ℝ) ^ d)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  have hcard : (Fintype.card (Fin d → Fin K) : ℝ) = (K : ℝ) ^ d := by simp
  let G : (Fin d → Fin K) → Finset (Fin m) → (Fin m → Tor d) → ℝ≥0∞ := fun _ I w =>
    ENNReal.ofReal (if BadE Q k₀ τ I w then Real.exp (η * I.card) else 1)
  have hG : ∀ κ I, Measurable (G κ I) := fun κ I => ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_badE Q k₀ τ I) measurable_const measurable_const)
  have hdep : ∀ κ I w w', (∀ i ∈ I, w i = w' i) → G κ I w = G κ I w' := fun κ I w w' h => by
    simp only [G, badE_congr h]
  have h1 : ∀ x : Fin m → Tor d, ENNReal.ofReal
      (Real.exp (η * ∑ κ : Fin d → Fin K, badN Q k₀ τ K x (y + cen K κ))) =
      ∏ κ, G κ (nearI K x (y + cen K κ)) (fun i => K • (x i - y)) := fun x => by
    rw [Finset.mul_sum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => Real.exp_nonneg _]
    refine Finset.prod_congr rfl fun κ _ => ?_
    simp only [G, badN, badAt_iff x (y + cen K κ) y]
    congr 1
    split_ifs <;> simp
  simp_rw [h1]
  rw [grid_lintegral hK y G hG hdep]
  set u : ℝ := 1 + β * Real.exp (η * k₀) with hu
  set v : ℝ := Real.exp (-(θ * k₀)) with hv
  have h2 : ∀ κ I, ∫⁻ w, G κ I w ≤ ENNReal.ofReal (v * Real.exp ((θ + η) * I.card) + u) :=
    fun κ I => by
    have e1 : ∀ w, G κ I w ≤ 1 + ENNReal.ofReal
        (if BadE Q k₀ τ I w then Real.exp (η * I.card) else 0) := fun w => by
      simp only [G]; split_ifs <;> simp
    refine (lintegral_mono e1).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_one, measure_univ, ← ENNReal.ofReal_one]
    refine (add_le_add_right (lintegral_bad_le hβ I (Real.exp_nonneg _)) _).trans ?_
    rw [← ENNReal.ofReal_add zero_le_one (by split_ifs <;> positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with h
    · have e2 : Real.exp (η * I.card) * β ≤ β * Real.exp (η * k₀) := by
        rw [mul_comm]; gcongr
      have : 0 ≤ v * Real.exp ((θ + η) * I.card) := by positivity
      linarith
    · have e2 : Real.exp (η * I.card) ≤ v * Real.exp ((θ + η) * I.card) := by
        rw [hv, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_nonneg hθ (sub_nonneg.2 (not_le.1 h).le)]
      have : 0 ≤ β * Real.exp (η * k₀) := by positivity
      linarith
  have hu0 : 0 ≤ u := by positivity
  have hv0 : 0 ≤ v := by positivity
  calc _ ≤ ∑ σ : Fin m → Fin d → Fin K, ENNReal.ofReal q ^ m * ∏ κ, ENNReal.ofReal
        (v * Real.exp ((θ + η) * (Finset.univ.filter fun i => σ i = κ).card) + u) := by
        refine Finset.sum_le_sum fun σ _ => mul_le_mul_right ?_ _
        exact Finset.prod_le_prod' fun κ _ => h2 κ _
    _ = ENNReal.ofReal (∑ σ : Fin m → Fin d → Fin K, q ^ m * ∏ κ,
        (v * Real.exp ((θ + η) * (Finset.univ.filter fun i => σ i = κ).card) + u)) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun σ _ => by positivity]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq0,
          ENNReal.ofReal_prod_of_nonneg fun κ _ =>
            add_nonneg (mul_nonneg hv0 (Real.exp_nonneg _)) hu0]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ((sum_assign_prod hq0 ?_ hu0 hv0).trans ?_)
        · rw [hcard, hq, mul_inv_cancel₀ (by positivity)]
        · rw [← hcard, Real.exp_nat_mul]
          refine pow_le_pow_left₀ (by positivity) ?_ _
          have e3 : v * Real.exp (m * q * (Real.exp (θ + η) - 1)) =
              Real.exp (m * q * (Real.exp (θ + η) - 1) - θ * k₀) := by
            rw [hv, ← Real.exp_add]; congr 1; ring
          rw [e3]
          refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
          rw [hu]; ring

/-- Mean number of nodes in a cell on the event that it is bad. -/
lemma cell_mean {Q : Finset (Fin d → ℤ)} {k₀ τ β θ η : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hk₀ : 0 ≤ k₀) (hβ0 : 0 ≤ β) (hβ : ∀ k : ℕ, (k : ℝ) ≤ k₀ → pbad Q τ k ≤ β) (hθ : 0 ≤ θ)
    (hη : 0 < η) (b : Tor d) :
    ∫⁻ x : Fin m → Tor d, ENNReal.ofReal (badN Q k₀ τ K x b) ≤
      ENNReal.ofReal (k₀ * β +
        η⁻¹ * Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp (θ + η) - 1) - θ * k₀)) := by
  let f : Finset (Fin m) → (Fin m → Tor d) → ℝ≥0∞ := fun I w =>
    ENNReal.ofReal (if BadE Q k₀ τ I w then (I.card : ℝ) else 0)
  have hf : ∀ I, Measurable (f I) := fun I => ENNReal.measurable_ofReal.comp
    (Measurable.ite (measurableSet_badE Q k₀ τ I) measurable_const measurable_const)
  let c₁ : ℝ := η⁻¹ * Real.exp (-(θ * k₀))
  have hc₁ : 0 ≤ c₁ := by positivity
  let g : Finset (Fin m) → (Fin m → Tor d) → ℝ≥0∞ := fun I _ =>
    ENNReal.ofReal (k₀ * β) + ENNReal.ofReal c₁ * ENNReal.ofReal (Real.exp ((θ + η) * I.card))
  have h1 : ∀ x : Fin m → Tor d, ENNReal.ofReal (badN Q k₀ τ K x b) =
      f (nearI K x b) (fun i => K • (x i - b)) := fun x => by
    simp only [f, badN, badAt_iff x b b]
  simp_rw [h1]
  rw [near_law hK b f hf]
  have h2 : ∀ I, ∫⁻ w, f I w ≤ ∫⁻ w, g I w := fun I => by
    refine (lintegral_bad_le hβ I (Nat.cast_nonneg _)).trans ?_
    simp only [g, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_mul hc₁, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    split_ifs with h
    · have : 0 ≤ c₁ * Real.exp ((θ + η) * I.card) := by positivity
      have : (I.card : ℝ) * β ≤ k₀ * β := by gcongr
      linarith
    · have e1 : c₁ * Real.exp ((θ + η) * I.card) =
          η⁻¹ * Real.exp (θ * (I.card - k₀) + η * I.card) := by
        simp only [c₁]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      have e2 : η * I.card ≤ Real.exp (θ * (I.card - k₀) + η * I.card) := by
        have := Real.add_one_le_exp (θ * (I.card - k₀) + η * I.card)
        nlinarith [mul_nonneg hθ (sub_nonneg.2 (not_le.1 h).le)]
      have e3 : (I.card : ℝ) ≤ η⁻¹ * Real.exp (θ * (I.card - k₀) + η * I.card) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hη]; linarith
      have : 0 ≤ k₀ * β := by positivity
      rw [e1, mul_one]; linarith
  refine (Finset.sum_le_sum fun I _ => mul_le_mul_right (h2 I) _).trans ?_
  rw [← near_law hK b g fun _ => measurable_const]
  simp only [g]
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_add (by positivity)
    (by positivity)]
  gcongr
  refine (mul_le_mul_right (near_exp hK b (θ + η)) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc₁]
  simp only [c₁]
  rw [mul_assoc, ← Real.exp_add]; congr 3; ring

/-- Mean number of deleted nodes. -/
lemma sum_not_good_le {Q : Finset (Fin d → ℤ)} {k₀ τ β θ η : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hk₀ : 0 ≤ k₀) (hβ0 : 0 ≤ β) (hβ : ∀ k : ℕ, (k : ℝ) ≤ k₀ → pbad Q τ k ≤ β) (hθ : 0 ≤ θ)
    (hη : 0 < η) :
    ∑ i, volume.real {x : Fin m → Tor d | i ∉ goodI Q k₀ τ K x} ≤
      (4 * K) ^ d * (k₀ * β +
        η⁻¹ * Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp (θ + η) - 1) - θ * k₀)) := by
  set B := k₀ * β +
        η⁻¹ * Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp (θ + η) - 1) - θ * k₀) with hB
  have hB0 : 0 ≤ B := by positivity
  have hms : ∀ i, MeasurableSet {x : Fin m → Tor d | i ∉ goodI Q k₀ τ K x} := fun i =>
    (measurableSet_mem_goodI Q k₀ τ K i).compl
  have hbm : ∀ b, Measurable fun x : Fin m → Tor d => ENNReal.ofReal (badN Q k₀ τ K x b) :=
    fun b => ENNReal.measurable_ofReal.comp (measurable_badN Q k₀ τ K b)
  have h1 : ∑ i, volume {x : Fin m → Tor d | i ∉ goodI Q k₀ τ K x} ≤
      ENNReal.ofReal ((4 * K) ^ d * B) := by
    calc ∑ i, volume {x : Fin m → Tor d | i ∉ goodI Q k₀ τ K x}
        = ∫⁻ x : Fin m → Tor d, ∑ i,
            {x : Fin m → Tor d | i ∉ goodI Q k₀ τ K x}.indicator (fun _ => 1) x := by
          rw [lintegral_finsetSum _ fun i _ => measurable_const.indicator (hms i)]
          exact Finset.sum_congr rfl fun i _ => (lintegral_indicator_one (hms i)).symm
      _ ≤ ∫⁻ x : Fin m → Tor d, ∑ e : Fin d → Fin 4, ∑ κ : Fin d → Fin K,
            ENNReal.ofReal (badN Q k₀ τ K x (off K e + cen K κ)) := by
          refine lintegral_mono fun x => ?_
          have e1 : ∑ i, {x : Fin m → Tor d | i ∉ goodI Q k₀ τ K x}.indicator
              (fun _ => (1 : ℝ≥0∞)) x = ENNReal.ofReal (((goodI Q k₀ τ K x)ᶜ).card : ℝ) := by
            rw [ENNReal.ofReal_natCast]
            have e2 : ∀ i, {x : Fin m → Tor d | i ∉ goodI Q k₀ τ K x}.indicator
                (fun _ => (1 : ℝ≥0∞)) x = if i ∈ (goodI Q k₀ τ K x)ᶜ then 1 else 0 := fun i => by
              rw [indicator_apply]
              exact if_congr (by rw [Finset.mem_compl]; rfl) rfl rfl
            simp_rw [e2]
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_one]
          rw [e1]
          simp_rw [← ENNReal.ofReal_sum_of_nonneg fun κ (_ : κ ∈ Finset.univ) =>
            badN_nonneg Q k₀ τ K x (off K _ + cen K κ)]
          rw [← ENNReal.ofReal_sum_of_nonneg fun e _ => Finset.sum_nonneg fun κ _ =>
            badN_nonneg Q k₀ τ K x _]
          exact ENNReal.ofReal_le_ofReal (card_compl_goodI_le Q k₀ τ K x)
      _ = ∑ e : Fin d → Fin 4, ∑ κ : Fin d → Fin K, ∫⁻ x : Fin m → Tor d,
            ENNReal.ofReal (badN Q k₀ τ K x (off K e + cen K κ)) := by
          rw [lintegral_finsetSum _ fun e _ => Finset.measurable_fun_sum _ fun κ _ => hbm _]
          exact Finset.sum_congr rfl fun e _ => lintegral_finsetSum _ fun κ _ => hbm _
      _ ≤ ∑ _e : Fin d → Fin 4, ∑ _κ : Fin d → Fin K, ENNReal.ofReal B :=
          Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun κ _ =>
            cell_mean hK hk₀ hβ0 hβ hθ hη _
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_natCast]
          push_cast
          rw [mul_assoc]; norm_num
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum fun i _ => measure_ne_top _ _]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) h1

/-- Tail of the number of deleted nodes. -/
lemma card_not_good_tail {Q : Finset (Fin d → ℤ)} {k₀ τ β θ η a : ℝ} {K : ℕ} (hK : 1 ≤ K)
    (hβ0 : 0 ≤ β) (hβ : ∀ k : ℕ, (k : ℝ) ≤ k₀ → pbad Q τ k ≤ β) (hθ : 0 ≤ θ) (hη : 0 ≤ η) :
    volume.real {x : Fin m → Tor d | 4 ^ d * a < ((goodI Q k₀ τ K x)ᶜ).card} ≤
      4 ^ d * Real.exp ((K : ℝ) ^ d * (β * Real.exp (η * k₀) +
        Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp (θ + η) - 1) - θ * k₀)) - η * a) := by
  set B := (K : ℝ) ^ d * (β * Real.exp (η * k₀) +
        Real.exp (m * ((K : ℝ) ^ d)⁻¹ * (Real.exp (θ + η) - 1) - θ * k₀)) with hB
  let N : (Fin d → Fin 4) → (Fin m → Tor d) → ℝ := fun e x =>
    ∑ κ : Fin d → Fin K, badN Q k₀ τ K x (off K e + cen K κ)
  have h1 : {x : Fin m → Tor d | 4 ^ d * a < ((goodI Q k₀ τ K x)ᶜ).card} ⊆
      ⋃ e : Fin d → Fin 4, {x | a < N e x} := by
    intro x hx
    by_contra h
    simp only [mem_iUnion, not_exists] at h
    have h2 : ∀ e, N e x ≤ a := fun e => not_lt.1 (h e)
    have h3 := (card_compl_goodI_le Q k₀ τ K x).trans (Finset.sum_le_sum fun e _ => h2 e)
    have hx' : 4 ^ d * a < (((goodI Q k₀ τ K x)ᶜ).card : ℝ) := hx
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul] at h3
    push_cast at h3
    linarith
  have h2 : ∀ e, volume.real {x : Fin m → Tor d | a < N e x} ≤ Real.exp (B - η * a) := by
    intro e
    refine ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) ?_
    have h3 := grid_moment (m := m) hK hβ0 hβ hθ hη (off K e)
    have h4 := (mul_le_mul_right h3 (ENNReal.ofReal (Real.exp (-(η * a)))))
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h4
    refine le_trans ?_ (h4.trans_eq (by congr 2; ring))
    have hsub : {x : Fin m → Tor d | a < N e x} ⊆ {x | 1 ≤ ENNReal.ofReal (Real.exp (-(η * a))) *
        ENNReal.ofReal (Real.exp (η * N e x))} := fun x hx => by
      have hx' : a < N e x := hx
      change 1 ≤ ENNReal.ofReal (Real.exp (-(η * a))) * ENNReal.ofReal (Real.exp (η * N e x))
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by nlinarith))
    refine (measure_mono hsub).trans ?_
    have h5 := meas_ge_le_lintegral_div (μ := (volume : Measure (Fin m → Tor d)))
      (f := fun x => ENNReal.ofReal (Real.exp (-(η * a))) *
        ENNReal.ofReal (Real.exp (η * N e x))) ?_ one_ne_zero ENNReal.one_ne_top
    · simpa using h5
    · refine (Measurable.const_mul (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
        (Measurable.const_mul ?_ _))) _).aemeasurable
      exact Finset.measurable_fun_sum _ fun κ _ => measurable_badN Q k₀ τ K _
  refine (measureReal_mono h1).trans ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun e _ => h2 e).trans_eq ?_))
  simp

end

end RandomNodeTrigonometricInterpolationHasSecond.Cells
