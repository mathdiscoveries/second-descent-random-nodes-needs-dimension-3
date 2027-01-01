/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Moment

/-!
# Concentration of the sum of the reciprocals for a fixed number of nodes (Section 15)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

lemma integral_abs_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Integrable f μ) (hf2 : Integrable (fun a => f a ^ 2) μ) :
    ∫ a, |f a| ∂μ ≤ √(∫ a, f a ^ 2 ∂μ) := by
  refine Real.le_sqrt_of_sq_le ?_
  set c := ∫ a, |f a| ∂μ with hc
  have h1 : 0 ≤ ∫ a, (|f a| - c) ^ 2 ∂μ := integral_nonneg fun a => sq_nonneg _
  have h2 : ∫ a, (|f a| - c) ^ 2 ∂μ = ∫ a, f a ^ 2 ∂μ - c ^ 2 := by
    have e : ∀ a, (|f a| - c) ^ 2 = f a ^ 2 - 2 * c * |f a| + c ^ 2 := fun a => by
      rw [← sq_abs (f a)]; ring
    simp_rw [e]
    have hi := hf.abs.const_mul (2 * c)
    have hi2 : Integrable (fun a => f a ^ 2 - 2 * c * |f a|) μ := hf2.sub hi
    rw [integral_add hi2 (integrable_const _), integral_sub hf2 hi, integral_const_mul, ← hc]
    simp; ring
  linarith

/-- The normalised sum of the reciprocal residuals. -/
def sumX (Ω : Set (Fin 2 → ℝ)) (ρ l : ℝ) {m : ℕ} (x : Fin (m + 1) → Tor 2) : ℝ :=
  ((m + 1 : ℝ) * l)⁻¹ * ∑ i, (wT (Qf Ω ρ) (range (nodeMap i x).1) (nodeMap i x).2)⁻¹

/-- Section 15 for a fixed number of nodes: first moments of the truncated reciprocals and a second
moment of the local ones control the normalised sum. -/
lemma sumX_conc {ρ l T T' K ε V : ℝ} {L m : ℕ} (hT : 0 < T) (hTT : T ≤ T') (hl : 0 < l)
    (hε : 0 < ε) (hV : ∫ x : Fin (m + 1) → Tor 2, (∑ i, locY Ω ρ L T (nodeMap i x)) ^ 2 ≤ V) :
    volume.real {x : Fin (m + 1) → Tor 2 | ε ≤ |sumX Ω ρ l x - K|} ≤
      (m + 1 : ℝ) * volume.real {z : Smp 2 m | wT (Qf Ω ρ) (range z.1) z.2 < 1 / T'} +
      ε⁻¹ * (((∫ z : Smp 2 m, fullX Ω ρ T' z) - ∫ z : Smp 2 m, locY Ω ρ L T z) / l +
        |(∫ z : Smp 2 m, locY Ω ρ L T z) / l - K| +
        √(V / ((m + 1 : ℝ) * l) ^ 2 - ((∫ z : Smp 2 m, locY Ω ρ L T z) / l) ^ 2)) := by
  have hT' : 0 < T' := hT.trans_le hTT
  set e := ∫ z : Smp 2 m, locY Ω ρ L T z with he
  set e' := ∫ z : Smp 2 m, fullX Ω ρ T' z with he'
  have hn : (0 : ℝ) < m + 1 := by positivity
  set q := ((m + 1 : ℝ) * l)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  let X : Fin (m + 1) → (Fin (m + 1) → Tor 2) → ℝ := fun i x => fullX Ω ρ T' (nodeMap i x)
  let Y : Fin (m + 1) → (Fin (m + 1) → Tor 2) → ℝ := fun i x => locY Ω ρ L T (nodeMap i x)
  have hXi : ∀ i, Integrable (X i) := fun i =>
    (mp_node i).integrable_comp_of_integrable (integrable_fullX hT')
  have hYi : ∀ i, Integrable (Y i) := fun i =>
    (mp_node i).integrable_comp_of_integrable (integrable_locY hT)
  have hXe : ∀ i, ∫ x, X i x = e' := fun i => integral_node i (measurable_fullX hT')
  have hYe : ∀ i, ∫ x, Y i x = e := fun i => integral_node i (measurable_locY hT)
  set A : (Fin (m + 1) → Tor 2) → ℝ := fun x => q * ∑ i, X i x with hA
  set B : (Fin (m + 1) → Tor 2) → ℝ := fun x => q * ∑ i, Y i x with hB
  have hAi : Integrable A := (integrable_finsetSum _ fun i _ => hXi i).const_mul q
  have hBi : Integrable B := (integrable_finsetSum _ fun i _ => hYi i).const_mul q
  have hAe : ∫ x, A x = e' / l := by
    rw [hA, integral_const_mul, integral_finsetSum _ fun i _ => hXi i]
    rw [Finset.sum_congr rfl fun i _ => hXe i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq]
    push_cast; field_simp
  have hBe : ∫ x, B x = e / l := by
    rw [hB, integral_const_mul, integral_finsetSum _ fun i _ => hYi i]
    rw [Finset.sum_congr rfl fun i _ => hYe i]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hq]
    push_cast; field_simp
  have hBA : ∀ x, B x ≤ A x := fun x =>
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => locY_le_fullX hT hTT _) hq0.le
  have hYm : Measurable fun x => ∑ i, Y i x := Finset.measurable_sum _ fun i _ =>
    (measurable_locY hT).comp (mp_node i).measurable
  have hB2 : Integrable fun x => B x ^ 2 := by
    refine Integrable.of_bound ((hYm.const_mul q).pow_const 2).aestronglyMeasurable
      ((q * ((m + 1 : ℕ) * T)) ^ 2) (ae_of_all _ fun x => ?_)
    have h0 : 0 ≤ ∑ i, Y i x := Finset.sum_nonneg fun i _ => locY_nonneg hT _
    have h1 : ∑ i, Y i x ≤ (m + 1 : ℕ) * T := by
      calc _ ≤ ∑ _i : Fin (m + 1), T := Finset.sum_le_sum fun i _ => locY_le hT _
        _ = _ := by simp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg hq0.le h0) (mul_le_mul_of_nonneg_left h1 hq0.le) 2
  have hvar : ∫ x, |B x - e / l| ≤ √(V / ((m + 1 : ℝ) * l) ^ 2 - (e / l) ^ 2) := by
    have e1 : ∀ x, (B x - e / l) ^ 2 = B x ^ 2 - 2 * (e / l) * B x + (e / l) ^ 2 := fun x => by ring
    have hi1 := hBi.const_mul (2 * (e / l))
    have hi3 : Integrable fun x => B x ^ 2 - 2 * (e / l) * B x := hB2.sub hi1
    have hi2 : Integrable fun x => (B x - e / l) ^ 2 := by
      simp_rw [e1]; exact hi3.add (integrable_const _)
    refine (integral_abs_le_sqrt (f := fun x => B x - e / l) (hBi.sub (integrable_const _))
      hi2).trans (Real.sqrt_le_sqrt ?_)
    simp_rw [e1]
    rw [integral_add hi3 (integrable_const _), integral_sub hB2 hi1, integral_const_mul, hBe]
    have h2 : ∫ x, B x ^ 2 ≤ V / ((m + 1 : ℝ) * l) ^ 2 := by
      have e2 : ∀ x, B x ^ 2 = q ^ 2 * (∑ i, Y i x) ^ 2 := fun x => mul_pow _ _ _
      simp_rw [e2]
      rw [integral_const_mul, div_eq_inv_mul, hq, inv_pow]
      exact mul_le_mul_of_nonneg_left hV (by positivity)
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  have habs : ∫ x, |A x - K| ≤ (e' - e) / l + |e / l - K| +
      √(V / ((m + 1 : ℝ) * l) ^ 2 - (e / l) ^ 2) := by
    have hi1 : Integrable fun x => A x - B x := hAi.sub hBi
    have hi2 : Integrable fun x => |B x - e / l| := (hBi.sub (integrable_const _)).abs
    have hi3 : Integrable fun x => (A x - B x) + |B x - e / l| := hi1.add hi2
    calc _ ≤ ∫ x, ((A x - B x) + |B x - e / l| + |e / l - K|) := by
          refine integral_mono (hAi.sub (integrable_const _)).abs (hi3.add (integrable_const _))
            fun x => ?_
          simp only
          have h3 : A x - K = (A x - B x) + (B x - e / l) + (e / l - K) := by ring
          rw [h3]
          refine (abs_add_le _ _).trans (add_le_add_left ((abs_add_le _ _).trans ?_) _)
          rw [abs_of_nonneg (sub_nonneg.2 (hBA x))]
      _ = (e' - e) / l + (∫ x, |B x - e / l|) + |e / l - K| := by
          rw [integral_add hi3 (integrable_const _), integral_add hi1 hi2, integral_sub hAi hBi,
            hAe, hBe, sub_div]
          simp
      _ ≤ _ := by linarith
  have hsub : {x : Fin (m + 1) → Tor 2 | ε ≤ |sumX Ω ρ l x - K|} ⊆
      (⋃ i, {x | wT (Qf Ω ρ) (range (nodeMap i x).1) (nodeMap i x).2 < 1 / T'}) ∪
        {x | ε ≤ |A x - K|} := by
    intro x hx
    by_cases h : ∃ i, wT (Qf Ω ρ) (range (nodeMap i x).1) (nodeMap i x).2 < 1 / T'
    · obtain ⟨i, hi⟩ := h; exact Or.inl (mem_iUnion.2 ⟨i, hi⟩)
    · push Not at h
      right
      have h2 : sumX Ω ρ l x = A x := by
        simp only [sumX, hA]
        congr 1
        exact Finset.sum_congr rfl fun i _ => (tr_eq_inv hT' (h i)).symm
      rw [mem_ofPred_eq, ← h2]; exact hx
  have h1 : volume.real (⋃ i, {x : Fin (m + 1) → Tor 2 |
      wT (Qf Ω ρ) (range (nodeMap i x).1) (nodeMap i x).2 < 1 / T'}) ≤
      (m + 1 : ℝ) * volume.real {z : Smp 2 m | wT (Qf Ω ρ) (range z.1) z.2 < 1 / T'} := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    have h2 : ∀ i, volume.real {x : Fin (m + 1) → Tor 2 |
        wT (Qf Ω ρ) (range (nodeMap i x).1) (nodeMap i x).2 < 1 / T'} =
        volume.real {z : Smp 2 m | wT (Qf Ω ρ) (range z.1) z.2 < 1 / T'} := fun i => by
      simp only [Measure.real]
      congr 1
      exact (mp_node i).measure_preimage (measurableSet_wT_lt (Qf Ω ρ) m _).nullMeasurableSet
    simp_rw [h2]
    simp
  have h2 : volume.real {x | ε ≤ |A x - K|} ≤ ε⁻¹ * ∫ x, |A x - K| := by
    have := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => abs_nonneg (A x - K))
      (hAi.sub (integrable_const K)).abs ε
    rw [le_inv_mul_iff₀ hε]; exact this
  calc _ ≤ _ := (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ _ := add_le_add h1 (h2.trans (mul_le_mul_of_nonneg_left habs (by positivity)))

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
