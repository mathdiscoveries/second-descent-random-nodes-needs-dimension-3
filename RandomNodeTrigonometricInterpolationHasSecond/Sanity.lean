/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Examples
public import RandomNodeTrigonometricInterpolationHasSecond.Main
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Sanity Receipts (`RandomNodeTrigonometricInterpolationHasSecond.Sanity`)

Named theorems only (no `example`), no `sorry`, standard axioms only:
1. Hypothesis-satisfiability witnesses for every compared theorem in `Challenge.lean`, including
   inner-domain witnesses (`Regime`, `IsUnitNoise`, nonsingular Gram matrices, finite-measure
   disjoint families).
2. Affirmative and negative tests exercising every definition in `Challenge.lean` / `Defs.lean`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Sanity

open RandomNodeTrigonometricInterpolationHasSecond
open MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

/-! ## 1. Hypothesis-satisfiability witnesses for all 8 compared theorems -/

/-- Exact binder witness for `noise_part_law`. -/
theorem noise_part_law_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (Ω : Set (Fin d → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω), True :=
  ⟨1, le_rfl, unitBox 1, unitBox_isCompact 1, unitBox_convex 1, unitBox_interior_nonempty 1,
    unitBox_symm 1, trivial⟩

/-- Inner-domain witness for `noise_part_law` across all three dimension regimes (`d = 1, 2, 3`)
with explicit `Regime` witnesses. -/
theorem noise_part_law_inner_nonvacuous :
    (∃ (d : ℕ) (_ : 1 ≤ d) (Ω : Set (Fin d → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω),
      ∃ (γ : ℝ) (_ : 1 < γ) (R : ℕ → ℝ) (n : ℕ → ℕ), Regime Ω γ R n) ∧
    (∃ (Ω : Set (Fin 2 → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω),
      ∃ (γ : ℝ) (_ : 1 < γ) (R : ℕ → ℝ) (n : ℕ → ℕ), Regime Ω γ R n) ∧
    (∃ (Ω : Set (Fin 3 → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω),
      ∃ (γ : ℝ) (_ : 1 < γ) (R : ℕ → ℝ) (n : ℕ → ℕ), Regime Ω γ R n) :=
  ⟨⟨1, le_rfl, unitBox 1, unitBox_isCompact 1, unitBox_convex 1, unitBox_interior_nonempty 1,
      unitBox_symm 1, 2, by norm_num, _, _, unitBox_regime 1 le_rfl⟩,
    ⟨unitBox 2, unitBox_isCompact 2, unitBox_convex 2, unitBox_interior_nonempty 2,
      unitBox_symm 2, 2, by norm_num, _, _, unitBox_regime 2 (by decide)⟩,
    ⟨unitBox 3, unitBox_isCompact 3, unitBox_convex 3, unitBox_interior_nonempty 3,
      unitBox_symm 3, 2, by norm_num, _, _, unitBox_regime 3 (by decide)⟩⟩

/-- Inner-domain witness for `part_a_dim1_exponent_and_eigenvalue` (which has no outer binders). -/
theorem part_a_dim1_exponent_and_eigenvalue_nonvacuous :
    ∃ (Ω : Set (Fin 1 → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω)
      (γ : ℝ) (_ : 1 < γ) (R : ℕ → ℝ) (n : ℕ → ℕ), Regime Ω γ R n :=
  ⟨unitBox 1, unitBox_isCompact 1, unitBox_convex 1, unitBox_interior_nonempty 1,
    unitBox_symm 1, 2, by norm_num, _, _, unitBox_regime 1 le_rfl⟩

/-- Exact binder witness for `part_b_dim2_log_law`. -/
theorem part_b_dim2_log_law_nonvacuous :
    ∃ (Ω : Set (Fin 2 → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω), True :=
  ⟨unitBox 2, unitBox_isCompact 2, unitBox_convex 2, unitBox_interior_nonempty 2,
    unitBox_symm 2, trivial⟩

/-- Inner-domain witness for `part_b_dim2_log_law` with a `Regime`. -/
theorem part_b_dim2_log_law_inner_nonvacuous :
    ∃ (Ω : Set (Fin 2 → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω)
      (γ : ℝ) (_ : 1 < γ) (R : ℕ → ℝ) (n : ℕ → ℕ), Regime Ω γ R n :=
  ⟨unitBox 2, unitBox_isCompact 2, unitBox_convex 2, unitBox_interior_nonempty 2,
    unitBox_symm 2, 2, by norm_num, _, _, unitBox_regime 2 (by decide)⟩

/-- Exact binder witness for `part_c_dim3_finite_limit`. -/
theorem part_c_dim3_finite_limit_nonvacuous :
    ∃ (d : ℕ) (_ : 3 ≤ d) (Ω : Set (Fin d → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω), True :=
  ⟨3, le_rfl, unitBox 3, unitBox_isCompact 3, unitBox_convex 3, unitBox_interior_nonempty 3,
    unitBox_symm 3, trivial⟩

/-- Inner-domain witness for `part_c_dim3_finite_limit` with a `Regime`. -/
theorem part_c_dim3_finite_limit_inner_nonvacuous :
    ∃ (d : ℕ) (_ : 3 ≤ d) (Ω : Set (Fin d → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω)
      (γ : ℝ) (_ : 1 < γ) (R : ℕ → ℝ) (n : ℕ → ℕ), Regime Ω γ R n :=
  ⟨3, le_rfl, unitBox 3, unitBox_isCompact 3, unitBox_convex 3, unitBox_interior_nonempty 3,
    unitBox_symm 3, 2, by norm_num, _, _, unitBox_regime 3 (by decide)⟩

/-- Exact binder witness for `limit_objects_every_dimension`. -/
theorem limit_objects_every_dimension_nonvacuous :
    ∃ (d : ℕ) (Ω : Set (Fin d → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω), True :=
  ⟨1, unitBox 1, unitBox_isCompact 1, unitBox_convex 1, unitBox_interior_nonempty 1,
    unitBox_symm 1, trivial⟩

/-- Exact binder witness for `part_d_risk_dichotomy`. -/
theorem part_d_risk_dichotomy_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (Ω : Set (Fin d → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω)
      (c : (Fin d → ℤ) →₀ ℂ) (_ : IsRealTrigPoly c) (σ : ℝ) (_ : 0 < σ), True :=
  ⟨1, le_rfl, halfBox 1, halfBox_isCompact 1, halfBox_convex 1,
    halfBox_interior_nonempty 1, halfBox_symm 1, 0, fun _ => by simp [trigPolyEval],
    1, one_pos, trivial⟩

/-- Inner-domain witness for `part_d_risk_dichotomy` including nonsingular Gram matrix and
unit-variance independent noise. -/
theorem part_d_risk_dichotomy_inner_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (Ω : Set (Fin d → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω)
      (c : (Fin d → ℤ) →₀ ℂ) (_ : IsRealTrigPoly c) (σ : ℝ) (_ : 0 < σ)
      (R : ℝ) (_ : 0 < R) (_ : (c.support : Set (Fin d → ℤ)) ⊆ freq Ω R)
      (n : ℕ) (x : Fin n → Fin d → UnitAddCircle) (_ : (gram Ω R x).det ≠ 0)
      (Ξ : Type) (_ : MeasurableSpace Ξ) (μΞ : Measure Ξ) (ξ : Fin n → Ξ → ℝ),
      IsUnitNoise μΞ ξ := by
  refine ⟨1, le_rfl, halfBox 1, halfBox_isCompact 1, halfBox_convex 1,
    halfBox_interior_nonempty 1, halfBox_symm 1, 0, ?_, 1, one_pos, 1, one_pos, ?_,
    1, fun _ _ => 0, ?_, Fin 1 → Bool, inferInstance, radMeasure 1, radNoise 1,
    radNoise_isUnitNoise 1⟩
  · intro x; simp [trigPolyEval]
  · simp
  · rw [gram_halfBox_one_single, Matrix.det_one]
    exact one_ne_zero

/-- Exact binder witness for `part_e_nonsingular_and_infinite_mean`. -/
theorem part_e_nonsingular_and_infinite_mean_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (Ω : Set (Fin d → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω), True :=
  ⟨1, le_rfl, unitBox 1, unitBox_isCompact 1, unitBox_convex 1,
    unitBox_interior_nonempty 1, unitBox_symm 1, trivial⟩

/-- Inner-domain witness for `part_e_nonsingular_and_infinite_mean` at `2 ≤ n ≤ p(R)`. -/
theorem part_e_nonsingular_and_infinite_mean_inner_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (Ω : Set (Fin d → ℝ)) (_ : IsCompact Ω) (_ : Convex ℝ Ω)
      (_ : (interior Ω).Nonempty) (_ : ∀ w ∈ Ω, -w ∈ Ω)
      (R : ℝ) (_ : 0 < R) (n : ℕ) (_ : 2 ≤ n) (_ : n ≤ (freq Ω R).ncard), True := by
  refine ⟨1, le_rfl, unitBox 1, unitBox_isCompact 1, unitBox_convex 1,
    unitBox_interior_nonempty 1, unitBox_symm 1, 1, one_pos, 2, le_rfl, ?_, trivial⟩
  have hcard : (freq (unitBox 1) 1).ncard = 3 := by
    simpa using ncard_freq_unitBox_nat 1 0
  omega

/-- Exact binder witness for `pppMeasure_is_homogeneous_ppp`. -/
theorem pppMeasure_is_homogeneous_ppp_nonvacuous :
    ∃ (d : ℕ) (_ : 1 ≤ d) (_ : ℝ≥0) (k : ℕ) (A : Fin k → Set (Fin d → ℝ))
      (_ : ∀ i, MeasurableSet (A i)) (_ : ∀ i, volume (A i) ≠ ⊤)
      (_ : Pairwise fun i j => Disjoint (A i) (A j)), True := by
  let A0 : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ => Set.Ico (0 : ℝ) 1
  let A1 : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ => Set.Ico (1 : ℝ) 2
  refine ⟨1, le_rfl, 1, 2, ![A0, A1], ?_, ?_, ?_, trivial⟩
  · intro i
    fin_cases i
    · exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
    · exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  · intro i
    fin_cases i
    · change volume A0 ≠ ⊤
      simp [A0, MeasureTheory.volume_pi_pi, Real.volume_Ico]
    · change volume A1 ≠ ⊤
      simp [A1, MeasureTheory.volume_pi_pi, Real.volume_Ico]
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h0 := hxi 0 (Set.mem_univ 0)
      have h1 := hxj 0 (Set.mem_univ 0)
      simp only [Set.mem_Ico] at h0 h1
      linarith
    · have h0 := hxj 0 (Set.mem_univ 0)
      have h1 := hxi 0 (Set.mem_univ 0)
      simp only [Set.mem_Ico] at h0 h1
      linarith
    · exact hij rfl

/-! ## 2. Affirmative and negative tests for every definition -/

theorem freq_value : (0 : Fin 1 → ℤ) ∈ freq (halfBox 1) 1 := by
  rw [freq_halfBox_one]
  exact Set.mem_singleton 0

theorem freq_rejects : (fun _ : Fin 1 => (1 : ℤ)) ∉ freq (halfBox 1) 1 := by
  rw [freq_halfBox_one, Set.mem_singleton_iff]
  intro h
  have h0 := congrFun h 0
  simp at h0

theorem gram_value :
    gram (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) 0 0 = 1 := by
  rw [gram_halfBox_one_single]
  simp

theorem gram_rejects :
    gram (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) 0 0 ≠ 0 := by
  rw [gram_value]
  exact one_ne_zero

theorem noiseV_value :
    noiseV (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) = 1 := by
  unfold noiseV
  rw [gram_halfBox_one_single, matrix_inv_one_fin1]
  simp [Matrix.trace]

theorem noiseV_rejects :
    noiseV (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) ≠ 0 := by
  rw [noiseV_value]
  exact one_ne_zero

theorem noiseVTop_value :
    noiseVTop (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) = 1 := by
  unfold noiseVTop
  rw [gram_halfBox_one_single, Matrix.det_one, noiseV_value]
  simp

theorem noiseVTop_rejects :
    noiseVTop (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) ≠ ⊤ := by
  rw [noiseVTop_value]
  exact ENNReal.one_ne_top

theorem gramMinEig_value :
    gramMinEig (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) = 1 := by
  unfold gramMinEig
  rw [gram_halfBox_one_single]
  have hset : {lam : ℝ | ∃ v : Fin 1 → ℂ, v ≠ 0 ∧ (1 : Matrix (Fin 1) (Fin 1) ℂ).mulVec v =
      (lam : ℂ) • v} = {1} := by
    ext lam
    simp only [Matrix.one_mulVec, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, hv, hlam⟩
      have hv0 : v 0 ≠ 0 := by
        intro h0
        apply hv
        ext i
        fin_cases i
        exact h0
      have h0 : v 0 = (lam : ℂ) * v 0 := by simpa using congrFun hlam 0
      have h1 : (lam : ℂ) = 1 := by
        apply mul_right_cancel₀ hv0
        simpa [one_mul] using h0.symm
      exact_mod_cast h1
    · rintro rfl
      refine ⟨fun _ => 1, ?_, ?_⟩
      · intro h; have := congrFun h 0; simp at this
      · ext i; simp
  rw [hset, csInf_singleton]

theorem gramMinEig_rejects :
    gramMinEig (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) ≠ 0 := by
  rw [gramMinEig_value]
  exact one_ne_zero

theorem probTendsto_value :
    ProbTendsto (d := 1) (fun _ => 1) (fun _ _ => 0) 0 := by
  intro ε hε
  dsimp only
  have hset : {x : Fin 1 → Fin 1 → UnitAddCircle | ε ≤ |(0 : ℝ) - 0|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => by
      change ε ≤ |(0 : ℝ) - 0| at h
      simp at h
      linarith
  simp_rw [hset, measure_empty]
  exact tendsto_const_nhds

theorem probTendsto_rejects :
    ¬ ProbTendsto (d := 1) (fun _ => 1) (fun _ _ => 0) 1 := by
  intro h
  have h1 := h (1 / 2) (by norm_num)
  dsimp only at h1
  have hset : {x : Fin 1 → Fin 1 → UnitAddCircle | (1 / 2 : ℝ) ≤ |(0 : ℝ) - 1|} = Set.univ :=
    Set.eq_univ_of_forall fun _ => show (1 / 2 : ℝ) ≤ |(0 : ℝ) - 1| by norm_num
  simp_rw [hset, volume_nodes_univ] at h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

theorem probTendstoAtTop_value :
    ProbTendstoAtTop (d := 1) (fun _ => 1) (fun m _ => (m : ℝ)) := by
  intro M
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.floor (max M 0) + 1) ?_
  intro m hm
  have hlt : M < (m : ℝ) := by
    have h1 : M ≤ max M 0 := le_max_left M 0
    have h2 : max M 0 < (Nat.floor (max M 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (Nat.floor (max M 0) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hemp : {x : Fin 1 → Fin 1 → UnitAddCircle | (m : ℝ) ≤ M} = ∅ := by
    ext x; simp [not_le.2 hlt]
  simp [hemp]

theorem probTendstoAtTop_rejects :
    ¬ ProbTendstoAtTop (d := 1) (fun _ => 1) (fun _ _ => 0) := by
  intro h
  have h0 := h 0
  dsimp only at h0
  have hset : {x : Fin 1 → Fin 1 → UnitAddCircle | (0 : ℝ) ≤ 0} = Set.univ :=
    Set.eq_univ_of_forall fun _ => show (0 : ℝ) ≤ 0 from le_rfl
  simp_rw [hset, volume_nodes_univ] at h0
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h0)

theorem probBounded_value :
    ProbBounded (d := 1) (fun _ => 1) (fun _ _ => 0) := by
  intro ε _
  refine ⟨1, Filter.Eventually.of_forall fun _ => ?_⟩
  have hemp : {x : Fin 1 → Fin 1 → UnitAddCircle | (1 : ℝ) < |(0 : ℝ)|} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h => by simp at h; linarith
  rw [hemp, measure_empty]
  exact zero_le

theorem probBounded_rejects :
    ¬ ProbBounded (d := 1) (fun _ => 1) (fun m _ => (m : ℝ)) := by
  intro h
  obtain ⟨M, hM⟩ := h (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hM
  let m := max N (Nat.floor (max M 0) + 1)
  have hm : volume {x : Fin 1 → Fin 1 → UnitAddCircle | M < |(m : ℝ)|} ≤ 1 / 2 :=
    hN m (le_max_left _ _)
  have hlt : M < |(m : ℝ)| := by
    rw [abs_of_nonneg (Nat.cast_nonneg m)]
    have h1 : M ≤ max M 0 := le_max_left M 0
    have h2 : max M 0 < (Nat.floor (max M 0) : ℝ) + 1 := Nat.lt_floor_add_one _
    have h3 : (Nat.floor (max M 0) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast le_max_right N (Nat.floor (max M 0) + 1)
    linarith
  have hset : {x : Fin 1 → Fin 1 → UnitAddCircle | M < |(m : ℝ)|} = Set.univ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact hlt
  rw [hset, volume_nodes_univ] at hm
  have : ¬ ((1 : ℝ≥0∞) ≤ 1 / 2) := by
    rw [not_le]
    exact ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top
  exact this hm

theorem regime_value :
    Regime (unitBox 1) 2 (fun m => (m : ℝ) + 1) (fun m => m + 1) := by
  simpa using unitBox_regime 1 le_rfl

theorem regime_rejects : ¬ Regime (unitBox 1) 2 (fun _ => 0) (fun _ => 1) := by
  intro h
  have htop := h.R_top
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (htop.eventually (Filter.eventually_ge_atTop (1 : ℝ)))
  linarith [hN N le_rfl]

theorem d1Integral_value : d1Integral 0 = Real.pi / 2 := by
  unfold d1Integral
  have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun t : ℝ => 2 * Real.arctan (Real.exp t))
        (Real.exp (0 * u) / Real.cosh u) u := by
    intro u _
    have h1 : HasDerivAt (fun t : ℝ => Real.arctan (Real.exp t))
        (1 / (1 + Real.exp u ^ 2) * Real.exp u) u :=
      (Real.hasDerivAt_arctan (Real.exp u)).comp u (Real.hasDerivAt_exp u)
    have h2 := h1.const_mul (2 : ℝ)
    convert h2 using 1
    rw [zero_mul, Real.exp_zero, Real.cosh_eq, Real.exp_neg]
    have hexp : Real.exp u ≠ 0 := Real.exp_ne_zero u
    have hpos : 0 < 1 + Real.exp u ^ 2 := by positivity
    field_simp [hexp, hpos.ne']
    ring
  have hnonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (0 * u) / Real.cosh u := by
    intro u _
    exact div_nonneg (Real.exp_nonneg _) (Real.cosh_pos u).le
  have htend : Tendsto (fun t : ℝ => 2 * Real.arctan (Real.exp t)) atTop (𝓝 Real.pi) := by
    have h1 : Tendsto (fun t : ℝ => Real.arctan (Real.exp t)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp Real.tendsto_exp_atTop
    have h2 := h1.const_mul (2 : ℝ)
    rwa [mul_div_cancel₀ _ (two_ne_zero)] at h2
  have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  rw [hint, Real.exp_zero, Real.arctan_one]
  ring

theorem d1Integral_rejects : d1Integral 0 ≠ 0 := by
  rw [d1Integral_value]
  positivity

private lemma exists_d1Theta_two :
    ∃ θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) 1 ∧ d1Integral θ = Real.pi * 2 / 2 := by
  have hbound_int : IntegrableOn (fun u : ℝ => 2 * Real.exp (-(1 / 4 : ℝ) * u)) (Set.Ioi 0) := by
    have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
        HasDerivAt (fun t : ℝ => -(8 : ℝ) * Real.exp (-(1 / 4 : ℝ) * t))
          (2 * Real.exp (-(1 / 4 : ℝ) * u)) u := by
      intro u _
      have h1 : HasDerivAt (fun t : ℝ => -(1 / 4 : ℝ) * t) (-(1 / 4 : ℝ)) u := by
        simpa using (hasDerivAt_id u).const_mul (-(1 / 4 : ℝ))
      have h2 := (h1.exp).const_mul (-(8 : ℝ))
      have heq : -(8 : ℝ) * (Real.exp (-(1 / 4 : ℝ) * u) * -(1 / 4 : ℝ)) =
          2 * Real.exp (-(1 / 4 : ℝ) * u) := by ring
      rwa [heq] at h2
    have hnonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ 2 * Real.exp (-(1 / 4 : ℝ) * u) :=
      fun u _ => by positivity
    have htend : Tendsto (fun t : ℝ => -(8 : ℝ) * Real.exp (-(1 / 4 : ℝ) * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => -(1 / 4 : ℝ) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(8 : ℝ))
    exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hderiv hnonneg htend
  have hcont : ContinuousOn d1Integral (Set.Icc 0 (3 / 4 : ℝ)) := by
    refine MeasureTheory.continuousOn_of_dominated
      (bound := fun u : ℝ => 2 * Real.exp (-(1 / 4 : ℝ) * u)) ?_ ?_ hbound_int ?_
    · intro θ _
      have hc : Continuous (fun u : ℝ => Real.exp (θ * u) / Real.cosh u) :=
        Continuous.div (by fun_prop) (by fun_prop) fun u => (Real.cosh_pos u).ne'
      exact hc.aestronglyMeasurable
    · intro θ hθ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu0 : 0 < u := hu
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (Real.cosh_pos u).le)]
      have hcosh : Real.exp u / 2 ≤ Real.cosh u := by
        rw [Real.cosh_eq]
        have : 0 ≤ Real.exp (-u) := Real.exp_nonneg _
        linarith
      have hdiv : Real.exp (θ * u) / Real.cosh u ≤ Real.exp (θ * u) / (Real.exp u / 2) :=
        div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hcosh
      refine hdiv.trans ?_
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]
      gcongr
      have hθle : θ ≤ 3 / 4 := hθ.2
      nlinarith
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      exact (Continuous.continuousOn (by fun_prop))
  have hge4 : (4 : ℝ) ≤ d1Integral (3 / 4) := by
    have hlow_int : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * u) = 4 := by
      have hderiv : ∀ u ∈ Set.Ici (0 : ℝ),
          HasDerivAt (fun t : ℝ => -(4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * t))
            (Real.exp (-(1 / 4 : ℝ) * u)) u := by
        intro u _
        have h1 : HasDerivAt (fun t : ℝ => -(1 / 4 : ℝ) * t) (-(1 / 4 : ℝ)) u := by
          simpa using (hasDerivAt_id u).const_mul (-(1 / 4 : ℝ))
        have h2 := (h1.exp).const_mul (-(4 : ℝ))
        have heq : -(4 : ℝ) * (Real.exp (-(1 / 4 : ℝ) * u) * -(1 / 4 : ℝ)) =
            Real.exp (-(1 / 4 : ℝ) * u) := by ring
        rwa [heq] at h2
      have hnonneg : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ Real.exp (-(1 / 4 : ℝ) * u) :=
        fun u _ => Real.exp_nonneg _
      have htend : Tendsto (fun t : ℝ => -(4 : ℝ) * Real.exp (-(1 / 4 : ℝ) * t)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun t : ℝ => -(1 / 4 : ℝ) * t) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (-(4 : ℝ))
      have hint := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
      rw [hint, mul_zero, Real.exp_zero]
      ring
    have hint1 : IntegrableOn (fun u : ℝ => Real.exp (-(1 / 4 : ℝ) * u)) (Set.Ioi 0) := by
      have hmul := hbound_int.const_mul (1 / 2 : ℝ)
      have hfun : (fun u : ℝ => (1 / 2 : ℝ) * (2 * Real.exp (-(1 / 4 : ℝ) * u))) =
          fun u : ℝ => Real.exp (-(1 / 4 : ℝ) * u) := by funext u; ring
      rwa [hfun] at hmul
    have hint2 : IntegrableOn (fun u : ℝ => Real.exp ((3 / 4 : ℝ) * u) / Real.cosh u)
        (Set.Ioi 0) := by
      have hc : Continuous (fun u : ℝ => Real.exp ((3 / 4 : ℝ) * u) / Real.cosh u) :=
        Continuous.div (by fun_prop) (by fun_prop) fun u => (Real.cosh_pos u).ne'
      refine hbound_int.mono' hc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (Real.cosh_pos u).le)]
      have hcosh : Real.exp u / 2 ≤ Real.cosh u := by
        rw [Real.cosh_eq]; linarith [Real.exp_nonneg (-u)]
      refine (div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) hcosh).trans ?_
      rw [div_div_eq_mul_div, mul_comm, mul_div_assoc, ← Real.exp_sub]
      gcongr
      nlinarith [hu.out]
    calc
      (4 : ℝ) = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * u) := hlow_int.symm
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), Real.exp ((3 / 4 : ℝ) * u) / Real.cosh u := by
        refine MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ioi ?_
        intro u hu
        have hcosh : Real.cosh u ≤ Real.exp u := by
          rw [Real.cosh_eq]
          have : Real.exp (-u) ≤ Real.exp u := Real.exp_le_exp.2 (by linarith [hu.out])
          linarith
        have h1 : Real.exp ((3 / 4 : ℝ) * u) / Real.exp u ≤
            Real.exp ((3 / 4 : ℝ) * u) / Real.cosh u :=
          div_le_div_of_nonneg_left (Real.exp_nonneg _) (Real.cosh_pos u) hcosh
        rwa [← Real.exp_sub, show (3 / 4 : ℝ) * u - u = -(1 / 4 : ℝ) * u by ring] at h1
  have hmem : Real.pi ∈ Set.Icc (d1Integral 0) (d1Integral (3 / 4)) := by
    rw [d1Integral_value]
    exact ⟨by linarith [Real.pi_pos], le_trans (le_of_lt Real.pi_lt_four) hge4⟩
  obtain ⟨θ, hθIcc, hθeq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 3 / 4) hcont hmem
  refine ⟨θ, ⟨?_, lt_of_le_of_lt hθIcc.2 (by norm_num)⟩, by linarith⟩
  rcases eq_or_lt_of_le hθIcc.1 with rfl | hpos
  · rw [d1Integral_value] at hθeq
    linarith [Real.pi_pos]
  · exact hpos

theorem d1Theta_value : d1Theta 2 ∈ Set.Ioo (0 : ℝ) 1 :=
  (Classical.epsilon_spec exists_d1Theta_two).1

theorem d1Theta_rejects : d1Theta 2 ≠ 0 :=
  d1Theta_value.1.ne'

theorem d1Tau_value : 1 < d1Tau 2 := by
  unfold d1Tau
  have hpos : 0 < d1Theta 2 := d1Theta_value.1
  have hlt1 : d1Theta 2 < 1 := d1Theta_value.2
  have hgt2 : (2 : ℝ) < 2 / d1Theta 2 := by
    rw [lt_div_iff₀ hpos]
    linarith
  linarith

theorem d1Tau_rejects : d1Tau 2 ≠ 0 := by
  linarith [d1Tau_value]

theorem catalanConstant_value : 0 < catalanConstant := by
  unfold catalanConstant
  let f : ℕ → ℝ := fun k => (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ 2
  have hf_sum : Summable f := by
    have hp : Summable (fun k : ℕ => (1 : ℝ) / ((k : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
    have hnorm : Summable (fun k : ℕ => ‖f k‖) := by
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        (hp.comp_injective Nat.succ_injective)
      simp only [f, Function.comp_apply, norm_div, norm_pow, norm_neg, norm_one, one_pow,
        Real.norm_natCast]
      have hge : ((k.succ : ℕ) : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k.succ ≤ 2 * k + 1)
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hge 2)
    exact hnorm.of_norm
  have heven : Summable (fun k : ℕ => f (2 * k)) :=
    hf_sum.comp_injective (fun _ _ h => by omega)
  have hodd : Summable (fun k : ℕ => f (2 * k + 1)) :=
    hf_sum.comp_injective (fun _ _ h => by omega)
  have hsplit : (∑' k : ℕ, f k) = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
    rw [← tsum_even_add_odd heven hodd, Summable.tsum_add heven hodd]
  change 0 < ∑' k : ℕ, f k
  rw [hsplit]
  have hpair_pos : ∀ k : ℕ, 0 < f (2 * k) + f (2 * k + 1) := by
    intro k
    have he : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    have ho : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp only [f, he, ho, neg_div]
    have h1 : (0 : ℝ) < ((2 * (2 * k) + 1 : ℕ) : ℝ) ^ 2 := by positivity
    have h2 : ((2 * (2 * k) + 1 : ℕ) : ℝ) < ((2 * (2 * k + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (2 * k) + 1 < 2 * (2 * k + 1) + 1)
    have h3 : ((2 * (2 * k) + 1 : ℕ) : ℝ) ^ 2 < ((2 * (2 * k + 1) + 1 : ℕ) : ℝ) ^ 2 :=
      pow_lt_pow_left₀ h2 (by positivity) (by decide)
    linarith [one_div_lt_one_div_of_lt h1 h3]
  exact (heven.add hodd).tsum_pos (fun k => (hpair_pos k).le) 0 (hpair_pos 0)

theorem catalanConstant_rejects : catalanConstant ≠ 0 :=
  catalanConstant_value.ne'

theorem secondMomentMatrix_value : secondMomentMatrix (unitBox 1) 0 0 = 1 / 3 := by
  unfold secondMomentMatrix
  have hvol : (volume (unitBox 1)).toReal = 2 := by
    rw [volume_unitBox 1]; norm_num
  rw [hvol]
  have hint : (∫ w in unitBox 1, w 0 * w 0) = 2 / 3 := by
    have hmp := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    have hpre : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' unitBox 1) = Set.Icc (-1 : ℝ) 1 := by
      ext t
      simp [unitBox, Pi.le_def]
    have hset := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
      (fun w : Fin 1 → ℝ => w 0 * w 0) (unitBox 1)
    rw [hpre] at hset
    calc
      (∫ w in unitBox 1, w 0 * w 0) =
          ∫ x in Set.Icc (-1 : ℝ) 1,
            (MeasurableEquiv.funUnique (Fin 1) ℝ).symm x 0 *
            (MeasurableEquiv.funUnique (Fin 1) ℝ).symm x 0 := hset.symm
      _ = ∫ x in Set.Icc (-1 : ℝ) 1, x ^ 2 := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
          simp [sq]
      _ = ∫ x in (-1 : ℝ)..1, x ^ 2 := by
          rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      _ = 2 / 3 := by rw [integral_pow]; norm_num
  rw [hint]
  norm_num

theorem secondMomentMatrix_rejects : secondMomentMatrix (unitBox 1) 0 0 ≠ 0 := by
  rw [secondMomentMatrix_value]
  norm_num

theorem pwFun_value : pwFun (halfBox 1) (fun _ => 1) 0 = 1 := by
  simp only [pwFun, Pi.zero_apply, mul_zero, Complex.ofReal_zero, Finset.sum_const_zero,
    Complex.exp_zero, mul_one, setIntegral_const]
  rw [Measure.real, volume_halfBox, ENNReal.toReal_one, one_smul]

theorem pwFun_rejects : pwFun (halfBox 1) (fun _ => 1) 0 ≠ 0 := by
  rw [pwFun_value]
  exact one_ne_zero

theorem pwNormSq_value : pwNormSq (halfBox 1) 0 = 0 := by
  simp [pwNormSq, pwFun]

theorem pwNormSq_rejects : pwNormSq (halfBox 1) (fun _ => 1) ≠ 0 := by
  unfold pwNormSq
  rw [volume_halfBox, ENNReal.toReal_one, one_mul]
  let f : ℝ → ℂ := fun u =>
    ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      Complex.exp (2 * Real.pi * Complex.I * ((t * u : ℝ) : ℂ))
  have h1d : ∀ x : Fin 1 → ℝ, pwFun (halfBox 1) (fun _ => 1) x = f (x 0) := by
    intro x
    unfold pwFun
    have hmp := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    have hpre : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm ⁻¹' halfBox 1) =
        Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
      ext t
      simp [halfBox, Pi.le_def]
    have hset := hmp.setIntegral_preimage_emb
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.measurableEmbedding
      (fun w : Fin 1 → ℝ =>
        (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 1, ((w i * x i : ℝ) : ℂ)))
      (halfBox 1)
    rw [hpre] at hset
    calc
      (∫ w in halfBox 1,
          (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin 1, ((w i * x i : ℝ) : ℂ))) =
          ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
            (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I *
              ∑ i : Fin 1, (((MeasurableEquiv.funUnique (Fin 1) ℝ).symm t i * x i : ℝ) : ℂ)) :=
        hset.symm
      _ = f (x 0) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          simp
  have hmp_int : (∫ x : Fin 1 → ℝ, ‖pwFun (halfBox 1) (fun _ => 1) x‖ ^ 2) =
      ∫ u : ℝ, ‖f u‖ ^ 2 := by
    have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
    have hcomp : (fun x : Fin 1 → ℝ => ‖pwFun (halfBox 1) (fun _ => 1) x‖ ^ 2) =
        (fun u : ℝ => ‖f u‖ ^ 2) ∘ (MeasurableEquiv.funUnique (Fin 1) ℝ) := by
      funext x
      simp [h1d x, MeasurableEquiv.funUnique]
    rw [hcomp]
    exact hmp.integral_comp' (g := fun u : ℝ => ‖f u‖ ^ 2)
  rw [hmp_int]
  have hf_cont : Continuous f := by
    refine MeasureTheory.continuous_of_dominated (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_
      (integrableOn_const (by simp [Real.volume_Icc])) ?_
    · intro u
      exact (Continuous.aestronglyMeasurable (by fun_prop))
    · intro u
      filter_upwards with t
      rw [show 2 * ↑Real.pi * Complex.I * ((t * u : ℝ) : ℂ) =
        ((2 * Real.pi * (t * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
      rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards with t
      fun_prop
  have hvol_icc : volume (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) = 1 := by
    rw [Real.volume_Icc]; norm_num
  have hf_le_one : ∀ u : ℝ, ‖f u‖ ≤ 1 := by
    intro u
    calc
      ‖f u‖ ≤ ∫ t in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          ‖Complex.exp (2 * Real.pi * Complex.I * ((t * u : ℝ) : ℂ))‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
      _ = ∫ _ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (1 : ℝ) := by
          refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
          rw [show 2 * ↑Real.pi * Complex.I * ((t * u : ℝ) : ℂ) =
            ((2 * Real.pi * (t * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
      _ = 1 := by rw [setIntegral_const, Measure.real, hvol_icc, ENNReal.toReal_one, one_smul]
  have hf_decay : ∀ u : ℝ, u ≠ 0 → ‖f u‖ ≤ 1 / |u| := by
    intro u hu
    have hc : (2 : ℂ) * ↑Real.pi * Complex.I * (u : ℂ) ≠ 0 := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      have hu' : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hu
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero) hu'
    have hftc : f u =
        (Complex.exp (2 * ↑Real.pi * Complex.I * (((1 / 2 : ℝ) * u : ℝ) : ℂ)) -
          Complex.exp (2 * ↑Real.pi * Complex.I * (((-(1 / 2 : ℝ)) * u : ℝ) : ℂ))) /
        ((2 : ℂ) * ↑Real.pi * Complex.I * (u : ℂ)) := by
      unfold f
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
      have hderiv : ∀ t ∈ Set.uIcc (-(1 / 2 : ℝ)) (1 / 2),
          HasDerivAt (fun s : ℝ =>
            Complex.exp (2 * ↑Real.pi * Complex.I * ((s * u : ℝ) : ℂ)) /
              ((2 : ℂ) * ↑Real.pi * Complex.I * (u : ℂ)))
            (Complex.exp (2 * ↑Real.pi * Complex.I * ((t * u : ℝ) : ℂ))) t := by
        intro t _
        have hlin : HasDerivAt (fun s : ℝ => ((s * u : ℝ) : ℂ)) (u : ℂ) t := by
          have h1 : HasDerivAt (fun s : ℝ => s * u) u t := by simpa using (hasDerivAt_id t).mul_const u
          exact h1.ofReal_comp
        have harg : HasDerivAt (fun s : ℝ => 2 * ↑Real.pi * Complex.I * ((s * u : ℝ) : ℂ))
            ((2 : ℂ) * ↑Real.pi * Complex.I * (u : ℂ)) t := by
          simpa using hlin.const_mul (2 * ↑Real.pi * Complex.I)
        have hdiv := (harg.cexp).div_const ((2 : ℂ) * ↑Real.pi * Complex.I * (u : ℂ))
        have hcancel : Complex.exp (2 * ↑Real.pi * Complex.I * ((t * u : ℝ) : ℂ)) *
            ((2 : ℂ) * ↑Real.pi * Complex.I * (u : ℂ)) /
            ((2 : ℂ) * ↑Real.pi * Complex.I * (u : ℂ)) =
            Complex.exp (2 * ↑Real.pi * Complex.I * ((t * u : ℝ) : ℂ)) :=
          mul_div_cancel_right₀ _ hc
        rwa [hcancel] at hdiv
      have hint : IntervalIntegrable
          (fun t : ℝ => Complex.exp (2 * ↑Real.pi * Complex.I * ((t * u : ℝ) : ℂ)))
          volume (-(1 / 2 : ℝ)) (1 / 2) :=
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, sub_div]
    rw [hftc, norm_div]
    have hnum : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (((1 / 2 : ℝ) * u : ℝ) : ℂ)) -
        Complex.exp (2 * ↑Real.pi * Complex.I * (((-(1 / 2 : ℝ)) * u : ℝ) : ℂ))‖ ≤ 2 := by
      have h1 : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (((1 / 2 : ℝ) * u : ℝ) : ℂ))‖ = 1 := by
        rw [show 2 * ↑Real.pi * Complex.I * (((1 / 2 : ℝ) * u : ℝ) : ℂ) =
          ((2 * Real.pi * ((1 / 2 : ℝ) * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have h2 : ‖Complex.exp (2 * ↑Real.pi * Complex.I * (((-(1 / 2 : ℝ)) * u : ℝ) : ℂ))‖ = 1 := by
        rw [show 2 * ↑Real.pi * Complex.I * (((-(1 / 2 : ℝ)) * u : ℝ) : ℂ) =
          ((2 * Real.pi * ((-(1 / 2 : ℝ)) * u) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      calc
        _ ≤ ‖Complex.exp (2 * ↑Real.pi * Complex.I * (((1 / 2 : ℝ) * u : ℝ) : ℂ))‖ +
            ‖Complex.exp (2 * ↑Real.pi * Complex.I * (((-(1 / 2 : ℝ)) * u : ℝ) : ℂ))‖ :=
          norm_sub_le _ _
        _ = 2 := by rw [h1, h2]; norm_num
    have hden : ‖(2 : ℂ) * ↑Real.pi * Complex.I * (u : ℂ)‖ = 2 * Real.pi * |u| := by
      simp [Complex.norm_real]
    rw [hden]
    have hpos : 0 < 2 * Real.pi * |u| := by positivity
    calc
      ‖Complex.exp (2 * ↑Real.pi * Complex.I * (((1 / 2 : ℝ) * u : ℝ) : ℂ)) -
          Complex.exp (2 * ↑Real.pi * Complex.I * (((-(1 / 2 : ℝ)) * u : ℝ) : ℂ))‖ /
          (2 * Real.pi * |u|)
        ≤ 2 / (2 * Real.pi * |u|) := div_le_div_of_nonneg_right hnum hpos.le
      _ = 1 / (Real.pi * |u|) := by field_simp [Real.pi_ne_zero, abs_ne_zero.2 hu]
      _ ≤ 1 / |u| := by
          apply div_le_div_of_nonneg_left zero_le_one (abs_pos.2 hu)
          nlinarith [Real.two_le_pi, abs_pos.2 hu]
  have hf_int : Integrable (fun u : ℝ => ‖f u‖ ^ 2) := by
    have hdom : Integrable (fun u : ℝ => 2 * (1 + u ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul 2
    refine hdom.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hu : |u| ≤ 1
    · have h1 : ‖f u‖ ^ 2 ≤ 1 := by nlinarith [hf_le_one u, norm_nonneg (f u)]
      have hsq : u ^ 2 ≤ 1 := by
        rw [← sq_abs u]
        nlinarith [abs_nonneg u]
      have h3 : (1 : ℝ) ≤ 2 * (1 + u ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div (by positivity)]
        linarith
      linarith
    · have hu' : 1 < |u| := lt_of_not_ge hu
      have hu0 : u ≠ 0 := fun h => by rw [h, abs_zero] at hu'; linarith
      have h1 : ‖f u‖ ^ 2 ≤ (1 / |u|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hf_decay u hu0) 2
      have h2 : (1 / |u|) ^ 2 = (u ^ 2)⁻¹ := by
        rw [one_div, inv_pow, sq_abs]
      have h3 : (u ^ 2)⁻¹ ≤ 2 * (1 + u ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 1 ≤ u ^ 2 := by rw [← sq_abs u]; nlinarith [abs_nonneg u]
        linarith
      linarith
  have hf0 : ‖f 0‖ ^ 2 ≠ 0 := by
    have : f 0 = 1 := by
      simp only [f, mul_zero, Complex.ofReal_zero, Complex.exp_zero, setIntegral_const]
      rw [Measure.real, hvol_icc, ENNReal.toReal_one, one_smul]
    rw [this]; norm_num
  have hpos : 0 < ∫ u : ℝ, ‖f u‖ ^ 2 :=
    MeasureTheory.integral_pos_of_integrable_nonneg_nonzero (by fun_prop) hf_int
      (fun _ => sq_nonneg _) hf0
  exact hpos.ne'

theorem pwValSup_value : pwValSup (halfBox 1) {0} = 0 := by
  unfold pwValSup
  have hset : {r : ℝ | ∃ G : (Fin 1 → ℝ) → ℂ, MemLp G 2 (volume.restrict (halfBox 1)) ∧
      pwNormSq (halfBox 1) G ≤ 1 ∧ (∀ x ∈ ({0} : Set (Fin 1 → ℝ)), pwFun (halfBox 1) G x = 0) ∧
      r = ‖pwFun (halfBox 1) G 0‖ ^ 2} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨G, _, _, h0, rfl⟩
      rw [h0 0 (Set.mem_singleton 0)]
      simp
    · rintro rfl
      refine ⟨0, MemLp.zero, ?_, ?_, ?_⟩
      · simp [pwNormSq, pwFun]
      · intro x _; simp [pwFun]
      · simp [pwFun]
  rw [hset, csSup_singleton]

theorem pwValSup_rejects : pwValSup (halfBox 1) {0} ≠ 1 := by
  rw [pwValSup_value]
  exact zero_ne_one

theorem pwGradSup_value : pwGradSup (halfBox 2) Set.univ ![1, 0] = 0 := by
  unfold pwGradSup
  have hset : {r : ℝ | ∃ G : (Fin 2 → ℝ) → ℂ, MemLp G 2 (volume.restrict (halfBox 2)) ∧
      pwNormSq (halfBox 2) G ≤ 1 ∧ pwFun (halfBox 2) G 0 = 0 ∧
      (∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), pwFun (halfBox 2) G x = 0) ∧
      r = ‖deriv (fun t : ℝ => pwFun (halfBox 2) G (t • ![1, 0])) 0‖ ^ 2} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨G, _, _, _, huniv, rfl⟩
      have hzero : (fun t : ℝ => pwFun (halfBox 2) G (t • ![1, 0])) = fun _ => 0 :=
        funext fun t => huniv _ (Set.mem_univ _)
      rw [hzero, deriv_const]
      simp
    · rintro rfl
      refine ⟨0, MemLp.zero, ?_, ?_, ?_, ?_⟩
      · simp [pwNormSq, pwFun]
      · simp [pwFun]
      · intro x _; simp [pwFun]
      · simp [pwFun]
  rw [hset, csSup_singleton]

theorem pwGradSup_rejects : pwGradSup (halfBox 2) Set.univ ![1, 0] ≠ 1 := by
  rw [pwGradSup_value]
  exact zero_ne_one

theorem pwGradMatrix_value : pwGradMatrix (halfBox 2) Set.univ = 0 := by
  have h0 : ∀ u : Fin 2 → ℝ, pwGradSup (halfBox 2) Set.univ u = 0 := by
    intro u
    unfold pwGradSup
    have hset : {r : ℝ | ∃ G : (Fin 2 → ℝ) → ℂ, MemLp G 2 (volume.restrict (halfBox 2)) ∧
        pwNormSq (halfBox 2) G ≤ 1 ∧ pwFun (halfBox 2) G 0 = 0 ∧
        (∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), pwFun (halfBox 2) G x = 0) ∧
        r = ‖deriv (fun t : ℝ => pwFun (halfBox 2) G (t • u)) 0‖ ^ 2} = {0} := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨G, _, _, _, huniv, rfl⟩
        have hzero : (fun t : ℝ => pwFun (halfBox 2) G (t • u)) = fun _ => 0 :=
          funext fun t => huniv _ (Set.mem_univ _)
        rw [hzero, deriv_const]; simp
      · rintro rfl
        refine ⟨0, MemLp.zero, by simp [pwNormSq, pwFun], by simp [pwFun],
          fun _ _ => by simp [pwFun], by simp [pwFun]⟩
    rw [hset, csSup_singleton]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pwGradMatrix, h0]

theorem pwGradMatrix_rejects : pwGradMatrix (halfBox 2) Set.univ ≠ 1 := by
  rw [pwGradMatrix_value]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp at h00

theorem invENN_value : invENN 2 = ENNReal.ofReal (1 / 2) := by
  simp [invENN]

theorem invENN_rejects : invENN 0 ≠ 0 := by
  simp [invENN]

theorem invSqrtDet_value : invSqrtDet (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  simp [invSqrtDet]

theorem invSqrtDet_rejects : invSqrtDet (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
  simp [invSqrtDet]

theorem unitCubeMeasure_value : unitCubeMeasure 1 Set.univ = 1 := by
  unfold unitCubeMeasure
  have hprob : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)) := by
    constructor
    simp [Real.volume_Ico]
  exact MeasureTheory.measure_univ

theorem unitCubeMeasure_rejects : unitCubeMeasure 1 Set.univ ≠ 0 := by
  rw [unitCubeMeasure_value]
  exact one_ne_zero

theorem pppSpace_value : Nonempty (PPPSpace 1) :=
  ⟨fun _ => (0, fun _ _ => 0)⟩

theorem pppSpace_rejects :
    (fun _ => (0, fun _ _ => 0) : PPPSpace 1) ≠ (fun _ => (1, fun _ _ => 0)) := by
  intro h
  have h0 := congrArg Prod.fst (congrFun h 0)
  simp at h0

theorem pppMeasure_value : pppMeasure 1 1 Set.univ = 1 := by
  unfold pppMeasure
  have huc : IsProbabilityMeasure (unitCubeMeasure 1) := ⟨unitCubeMeasure_value⟩
  have hinf : IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ => unitCubeMeasure 1) :=
    inferInstance
  have hprod : IsProbabilityMeasure
      ((ProbabilityTheory.poissonMeasure (1 : ℝ≥0)).prod
        (Measure.infinitePi fun _ : ℕ => unitCubeMeasure 1)) := inferInstance
  exact MeasureTheory.measure_univ

theorem pppMeasure_rejects : pppMeasure 1 1 Set.univ ≠ 0 := by
  rw [pppMeasure_value]
  exact one_ne_zero

theorem pppPoints_value : (0 : Fin 1 → ℝ) ∈ pppPoints (fun _ => (1, fun _ _ => 0)) :=
  ⟨0, 0, Nat.zero_lt_one, fun _ => by simp⟩

theorem pppPoints_rejects : (0 : Fin 1 → ℝ) ∉ pppPoints (fun _ => (0, fun _ _ => 0)) := by
  rintro ⟨_, i, hi, _⟩
  exact Nat.not_lt_zero i hi

theorem pppIntensity_value : pppIntensity (halfBox 1) 2 = 1 / 2 := by
  simp [pppIntensity, volume_halfBox]
  ext
  simp

theorem pppIntensity_rejects : pppIntensity (halfBox 1) 2 ≠ 0 := by
  rw [pppIntensity_value]
  norm_num

theorem d3LimitV_value : 0 ≤ d3LimitV (unitBox 3) 2 := by
  unfold d3LimitV
  positivity

theorem d3LimitV_rejects : d3LimitV (unitBox 3) 2 ≠ -1 := by
  linarith [d3LimitV_value]

theorem d2LimitC_value : 0 ≤ d2LimitC (unitBox 2) 2 := by
  unfold d2LimitC
  positivity

theorem d2LimitC_rejects : d2LimitC (unitBox 2) 2 ≠ -1 := by
  linarith [d2LimitC_value]

theorem trigPolyEval_value :
    trigPolyEval (Finsupp.single (0 : Fin 1 → ℤ) 1) (fun _ => 0) = 1 := by
  simp [trigPolyEval]

theorem trigPolyEval_rejects :
    trigPolyEval (Finsupp.single (0 : Fin 1 → ℤ) 1) (fun _ => 0) ≠ 0 := by
  rw [trigPolyEval_value]
  exact one_ne_zero

theorem isRealTrigPoly_value : IsRealTrigPoly (d := 1) 0 := by
  intro x
  simp [trigPolyEval]

theorem isRealTrigPoly_rejects :
    ¬ IsRealTrigPoly (d := 1) (Finsupp.single (0 : Fin 1 → ℤ) Complex.I) := by
  intro h
  have h0 := h (fun _ => 0)
  simp [trigPolyEval] at h0

theorem minNormCoeff_value :
    minNormCoeff (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle))
      (fun _ => 1) 0 = 1 := by
  unfold minNormCoeff
  rw [freq_halfBox_one, gram_halfBox_one_single, matrix_inv_one_fin1]
  simp

theorem minNormCoeff_rejects :
    minNormCoeff (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle))
      (fun _ => 1) 0 ≠ 0 := by
  rw [minNormCoeff_value]
  exact one_ne_zero

theorem minNormInterpolant_value :
    minNormInterpolant (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle))
      (fun _ => 1) (fun _ => 0) = 1 := by
  simp [minNormInterpolant, freq_halfBox_one, minNormCoeff_value]

theorem minNormInterpolant_rejects :
    minNormInterpolant (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle))
      (fun _ => 1) (fun _ => 0) ≠ 0 := by
  rw [minNormInterpolant_value]
  exact one_ne_zero

theorem interpBias_value :
    interpBias (halfBox 1) 1 0 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) = 0 := by
  simp [interpBias, trigPolyEval, minNormInterpolant, minNormCoeff]

theorem interpBias_rejects :
    interpBias (halfBox 1) 1 (Finsupp.single (fun _ : Fin 1 => (1 : ℤ)) 1)
      (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) ≠ 0 := by
  unfold interpBias
  have heval0 : trigPolyEval (Finsupp.single (fun _ : Fin 1 => (1 : ℤ)) 1) (fun _ => 0) = 1 := by
    simp [trigPolyEval]
  have hinterp : ∀ t : Fin 1 → UnitAddCircle,
      minNormInterpolant (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle))
        (fun _ => trigPolyEval (Finsupp.single (fun _ : Fin 1 => (1 : ℤ)) 1) (fun _ => 0)) t = 1 := by
    intro t
    simp [heval0, minNormInterpolant, freq_halfBox_one, minNormCoeff_value]
  have hfun : (fun t : Fin 1 → UnitAddCircle =>
      ‖minNormInterpolant (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle))
        (fun _ => trigPolyEval (Finsupp.single (fun _ : Fin 1 => (1 : ℤ)) 1) (fun _ => 0)) t -
        trigPolyEval (Finsupp.single (fun _ : Fin 1 => (1 : ℤ)) 1) t‖ ^ 2) =
      fun t => ‖(1 : ℂ) - fourier 1 (t 0)‖ ^ 2 := by
    funext t
    rw [hinterp t]
    simp [trigPolyEval]
  rw [hfun]
  have hpos : 0 < ∫ t : Fin 1 → UnitAddCircle, ‖(1 : ℂ) - fourier 1 (t 0)‖ ^ 2 := by
    have hcont : Continuous (fun t : Fin 1 → UnitAddCircle => ‖(1 : ℂ) - fourier 1 (t 0)‖ ^ 2) := by
      fun_prop
    have hint : Integrable (fun t : Fin 1 → UnitAddCircle => ‖(1 : ℂ) - fourier 1 (t 0)‖ ^ 2) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hne : ‖(1 : ℂ) - fourier 1 ((1 / 2 : ℝ) : UnitAddCircle)‖ ^ 2 ≠ 0 := by
      rw [fourier_coe_apply]
      have hpi : Complex.exp (2 * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(1 / 2 : ℝ) / ↑(1 : ℝ)) = -1 := by
        rw [show (2 : ℂ) * ↑Real.pi * Complex.I * ↑(1 : ℤ) * ↑(1 / 2 : ℝ) / ↑(1 : ℝ) =
          ↑Real.pi * Complex.I by push_cast; ring]
        exact Complex.exp_pi_mul_I
      rw [hpi]
      norm_num
    exact MeasureTheory.integral_pos_of_integrable_nonneg_nonzero
      (x := fun _ : Fin 1 => ((1 / 2 : ℝ) : UnitAddCircle)) hcont hint
      (fun _ => sq_nonneg _) hne
  exact hpos.ne'

theorem isUnitNoise_value : IsUnitNoise (radMeasure 1) (radNoise 1) :=
  radNoise_isUnitNoise 1

theorem isUnitNoise_rejects :
    ¬ IsUnitNoise (radMeasure 1) (fun (_ : Fin 1) (_ : Fin 1 → Bool) => (0 : ℝ)) := by
  intro h
  have hv := h.var_one 0
  simp at hv

theorem condRisk_value :
    condRisk (halfBox 1) 1 0 0 (radMeasure 1) (radNoise 1)
      (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) = 0 := by
  simp [condRisk, trigPolyEval, minNormInterpolant, minNormCoeff]

theorem condRisk_rejects :
    condRisk (halfBox 1) 1 0 1 (radMeasure 1) (radNoise 1)
      (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle)) ≠ 0 := by
  unfold condRisk
  have hinner : ∀ ω : Fin 1 → Bool,
      (∫ t : Fin 1 → UnitAddCircle,
        ‖minNormInterpolant (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle))
          (fun j => trigPolyEval (0 : (Fin 1 → ℤ) →₀ ℂ) (fun _ => 0) +
            (((1 : ℝ) * radNoise 1 j ω : ℝ) : ℂ)) t -
          trigPolyEval (0 : (Fin 1 → ℤ) →₀ ℂ) t‖ ^ 2) = 1 := by
    intro ω
    have hval : ∀ t : Fin 1 → UnitAddCircle,
        ‖minNormInterpolant (halfBox 1) 1 (fun (_ : Fin 1) (_ : Fin 1) => (0 : UnitAddCircle))
          (fun j => trigPolyEval (0 : (Fin 1 → ℤ) →₀ ℂ) (fun _ => 0) +
            (((1 : ℝ) * radNoise 1 j ω : ℝ) : ℂ)) t -
          trigPolyEval (0 : (Fin 1 → ℤ) →₀ ℂ) t‖ ^ 2 = 1 := by
      intro t
      simp only [trigPolyEval, Finsupp.sum_zero_index, zero_add, sub_zero, one_mul,
        minNormInterpolant, freq_halfBox_one, finsum_mem_singleton, minNormCoeff,
        Set.mem_singleton, ↓reduceIte, gram_halfBox_one_single, matrix_inv_one_fin1,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.zero_apply,
        fourier_zero, Finset.prod_singleton, star_one,
        Matrix.one_apply_eq, one_mul, mul_one]
      rw [Complex.norm_real]
      simp only [radNoise]
      split_ifs <;> norm_num
    simp_rw [hval]
    rw [integral_const, Measure.real, volume_torus_univ, ENNReal.toReal_one, one_smul]
  simp_rw [hinner]
  rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  exact one_ne_zero

end

end RandomNodeTrigonometricInterpolationHasSecond.Sanity
