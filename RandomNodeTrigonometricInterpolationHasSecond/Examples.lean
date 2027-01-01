/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Defs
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
# Concrete boxes, regimes and unit noise

The cubes `[-1, 1]^d` and `[-1/2, 1/2]^d` as frequency bodies, a proportional regime of ratio `2`
for the first, and independent random signs as unit noise. `Risk` uses the random signs to exclude
boundedness of the risk in dimensions one and two; `Sanity` uses all of them as examples.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

/-- Closed cube `[-1, 1]^d ⊆ ℝ^d`. -/
def unitBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc (-1 : ℝ) 1

/-- Closed unit-volume cube `[-1/2, 1/2]^d ⊆ ℝ^d`. -/
def halfBox (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)

lemma unitBox_isCompact (d : ℕ) : IsCompact (unitBox d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma unitBox_convex (d : ℕ) : Convex ℝ (unitBox d) :=
  convex_pi fun _ _ => convex_Icc (-1 : ℝ) 1

lemma unitBox_interior_nonempty (d : ℕ) : (interior (unitBox d)).Nonempty := by
  refine ⟨0, ?_⟩
  rw [unitBox, interior_pi_set Set.finite_univ]
  intro i _
  simp [interior_Icc]

lemma unitBox_symm (d : ℕ) : ∀ w ∈ unitBox d, -w ∈ unitBox d := by
  intro w hw i _
  have hi := hw i (Set.mem_univ i)
  simp only [Pi.neg_apply, Set.mem_Icc] at hi ⊢
  constructor <;> linarith

lemma halfBox_isCompact (d : ℕ) : IsCompact (halfBox d) :=
  isCompact_univ_pi fun _ => isCompact_Icc

lemma halfBox_convex (d : ℕ) : Convex ℝ (halfBox d) :=
  convex_pi fun _ _ => convex_Icc (-(1 / 2 : ℝ)) (1 / 2)

lemma halfBox_interior_nonempty (d : ℕ) : (interior (halfBox d)).Nonempty := by
  refine ⟨0, ?_⟩
  rw [halfBox, interior_pi_set Set.finite_univ]
  intro i _
  simp only [Pi.zero_apply, interior_Icc, Set.mem_Ioo]
  norm_num

lemma halfBox_symm (d : ℕ) : ∀ w ∈ halfBox d, -w ∈ halfBox d := by
  intro w hw i _
  have hi := hw i (Set.mem_univ i)
  simp only [Pi.neg_apply, Set.mem_Icc] at hi ⊢
  constructor <;> linarith

lemma volume_halfBox (d : ℕ) : volume (halfBox d) = 1 := by
  unfold halfBox
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]
  norm_num

lemma volume_unitBox (d : ℕ) : volume (unitBox d) = 2 ^ d := by
  unfold unitBox
  rw [MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]
  norm_num

lemma volume_torus_univ (d : ℕ) : volume (Set.univ : Set (Fin d → UnitAddCircle)) = 1 := by
  have h1 : volume (Set.univ : Set UnitAddCircle) = 1 := by simp [AddCircle.measure_univ]
  rw [show (Set.univ : Set (Fin d → UnitAddCircle)) = Set.pi Set.univ fun _ => Set.univ by
    ext x; simp]
  rw [MeasureTheory.volume_pi_pi]
  simp [h1]

lemma volume_nodes_univ (n d : ℕ) :
    volume (Set.univ : Set (Fin n → Fin d → UnitAddCircle)) = 1 := by
  rw [show (Set.univ : Set (Fin n → Fin d → UnitAddCircle)) =
      Set.pi Set.univ fun _ => Set.univ by ext x; simp]
  rw [MeasureTheory.volume_pi_pi]
  simp [volume_torus_univ]

lemma freq_halfBox_one : freq (halfBox 1) 1 = {0} := by
  ext k
  simp only [freq, Set.mem_ofPred_eq, one_smul, halfBox, Set.mem_pi, Set.mem_univ, true_implies,
    Set.mem_Icc, Set.mem_singleton_iff]
  constructor
  · intro hk
    ext i
    have hi := hk i
    have h1 : ((-1 : ℤ) : ℝ) < (k i : ℝ) := by push_cast; linarith
    have h2 : (k i : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
    have h1' : (-1 : ℤ) < k i := by exact_mod_cast h1
    have h2' : k i < (1 : ℤ) := by exact_mod_cast h2
    simp only [Pi.zero_apply]
    omega
  · rintro rfl i
    norm_num

lemma freq_unitBox_nat (d m : ℕ) :
    freq (unitBox d) ((m : ℝ) + 1) =
      (Fintype.piFinset fun _ : Fin d => Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) :
        Set (Fin d → ℤ)) := by
  ext k
  have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  simp only [freq, Set.mem_ofPred_eq, Set.mem_smul_set, Finset.mem_coe, Fintype.mem_piFinset,
    Finset.mem_Icc]
  constructor
  · rintro ⟨w, hw, hwk⟩ i
    have hi := hw i (Set.mem_univ i)
    simp only [Set.mem_Icc] at hi
    have hki : ((m : ℝ) + 1) * w i = (k i : ℝ) := congrFun hwk i
    have hlo : -((m : ℝ) + 1) ≤ (k i : ℝ) := by nlinarith
    have hhi : (k i : ℝ) ≤ (m : ℝ) + 1 := by nlinarith
    constructor
    · exact_mod_cast (by push_cast; exact hlo : ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (k i : ℝ))
    · exact_mod_cast (by push_cast; exact hhi : (k i : ℝ) ≤ (((m + 1 : ℕ) : ℤ) : ℝ))
  · intro hk
    refine ⟨fun i => (k i : ℝ) / ((m : ℝ) + 1), ?_, ?_⟩
    · intro i _
      have hi := hk i
      have hlo : -((m : ℝ) + 1) ≤ (k i : ℝ) := by
        have h' : ((-((m + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hi.1
        push_cast at h'; linarith
      have hhi : (k i : ℝ) ≤ (m : ℝ) + 1 := by
        have h' : (k i : ℝ) ≤ (((m + 1 : ℕ) : ℤ) : ℝ) := by exact_mod_cast hi.2
        push_cast at h'; linarith
      simp only [Set.mem_Icc]
      exact ⟨(le_div_iff₀ hm).2 (by linarith), (div_le_iff₀ hm).2 (by linarith)⟩
    · ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hm.ne']

lemma ncard_freq_unitBox_nat (d m : ℕ) :
    (freq (unitBox d) ((m : ℝ) + 1)).ncard = (2 * m + 3) ^ d := by
  rw [freq_unitBox_nat, Set.ncard_coe_finset, Fintype.card_piFinset]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  congr 1
  omega

lemma unitBox_regime (d : ℕ) (hd : 1 ≤ d) :
    Regime (unitBox d) 2 (fun m => (m : ℝ) + 1) (fun m => 2 ^ (d - 1) * (m + 1) ^ d) where
  R_top := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  ratio := by
    have hfun : (fun m : ℕ => ((freq (unitBox d) ((m : ℝ) + 1)).ncard : ℝ) /
        ((2 ^ (d - 1) * (m + 1) ^ d : ℕ) : ℝ)) =
        fun m : ℕ => (2 : ℝ) * (1 + (1 : ℝ) / (2 * ((m : ℝ) + 1))) ^ d := by
      funext m
      rw [ncard_freq_unitBox_nat]
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hpow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
        cases d with
        | zero => omega
        | succ k => simp [pow_succ']
      push_cast
      rw [show (1 : ℝ) + 1 / (2 * ((m : ℝ) + 1)) = (2 * (m : ℝ) + 3) / (2 * ((m : ℝ) + 1)) by
        field_simp [hm.ne']; ring]
      rw [div_pow, mul_pow, hpow]
      field_simp [hm.ne']
    rw [hfun]
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have hden : Tendsto (fun m : ℕ => 2 * ((m : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
      exact tendsto_const_nhds.div_atTop hden
    have h1 : Tendsto (fun m : ℕ => (2 : ℝ) * (1 + (1 : ℝ) / (2 * ((m : ℝ) + 1))) ^ d)
        atTop (𝓝 ((2 : ℝ) * (1 + 0) ^ d)) :=
      ((tendsto_const_nhds.add h0).pow d).const_mul 2
    simpa using h1

lemma gram_halfBox_one_single (x : Fin 1 → Fin 1 → UnitAddCircle) :
    gram (halfBox 1) 1 x = 1 := by
  ext i j
  fin_cases i; fin_cases j
  simp only [gram, freq_halfBox_one, finsum_mem_singleton, Pi.zero_apply, fourier_zero,
    Finset.prod_const_one, Matrix.one_apply_eq]

lemma matrix_inv_one_fin1 : ((1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹) = 1 :=
  Matrix.inv_eq_right_inv (mul_one (1 : Matrix (Fin 1) (Fin 1) ℂ))

/-- Fair coin probability measure on `Bool`. -/
def boolFair : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

instance boolFair_isProb : IsProbabilityMeasure boolFair := by
  constructor
  simp only [boolFair, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.add_halves 1

/-- Product measure of `n` i.i.d. fair coin flips on `Fin n → Bool`. -/
def radMeasure (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ : Fin n => boolFair

instance radMeasure_isProb (n : ℕ) : IsProbabilityMeasure (radMeasure n) := by
  unfold radMeasure
  infer_instance

/-- Rademacher random variables `±1` on `Fin n → Bool`. -/
def radNoise (n : ℕ) (j : Fin n) (ω : Fin n → Bool) : ℝ :=
  if ω j then 1 else -1

lemma radNoise_isUnitNoise (n : ℕ) : IsUnitNoise (radMeasure n) (radNoise n) where
  prob := radMeasure_isProb n
  memLp j := by
    refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun ω => ?_)
    · exact Measurable.ite (measurableSet_eq.preimage (measurable_pi_apply j))
        measurable_const measurable_const
    · simp only [radNoise]
      split_ifs <;> norm_num
  mean_zero j := by
    have hmp : MeasurePreserving (fun ω : Fin n → Bool => ω j) (radMeasure n) boolFair :=
      MeasureTheory.measurePreserving_eval (fun _ : Fin n => boolFair) j
    have heq : (∫ ω, radNoise n j ω ∂(radMeasure n)) =
        ∫ b : Bool, (if b then (1 : ℝ) else -1) ∂boolFair := by
      have hmap : (radMeasure n).map (fun ω : Fin n → Bool => ω j) = boolFair := hmp.map_eq
      rw [← hmap, integral_map (measurable_pi_apply j).aemeasurable
        (Measurable.of_discrete).aestronglyMeasurable]
      rfl
    rw [heq]
    unfold boolFair
    have hfin1 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have hfin2 : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    rw [integral_add_measure (Integrable.of_finite) (Integrable.of_finite),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
  var_one j := by
    have hsq : (fun ω : Fin n → Bool => (radNoise n j ω) ^ 2) = fun _ => (1 : ℝ) := by
      funext ω
      simp only [radNoise]
      split_ifs <;> norm_num
    rw [hsq, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  indep :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin n => boolFair)
      (X := fun (_ : Fin n) (b : Bool) => if b then (1 : ℝ) else -1)
      (fun _ => (Measurable.of_discrete).aemeasurable)

end

end RandomNodeTrigonometricInterpolationHasSecond
