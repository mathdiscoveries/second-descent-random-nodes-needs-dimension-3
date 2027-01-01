/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

/-!
# Core Definitions (`RandomNodeTrigonometricInterpolationHasSecond.Defs`)

Shared definitions for random-node trigonometric interpolation on `𝕋^d`, matching `Challenge.lean`
verbatim so `Solution.lean` and the proof library share identical types and definitional forms.
-/

/-! ## 1. Torus Frequencies, Gram Matrix, Variance `V`, and Convergence in Probability -/

/-- Integer frequencies `Q_R = (R • Ω) ∩ ℤ^d` inside the dilated frequency body `R • Ω`. -/
def freq {d : ℕ} (Ω : Set (Fin d → ℝ)) (R : ℝ) : Set (Fin d → ℤ) :=
  {k | (fun i => (k i : ℝ)) ∈ R • Ω}

/-- The `n × n` Gram matrix `Φ Φ*` with `(i, j)`-entry `∑_{k ∈ Q_R} exp(2πi k · (x_i - x_j))`. -/
def gram {d n : ℕ} (Ω : Set (Fin d → ℝ)) (R : ℝ) (x : Fin n → Fin d → UnitAddCircle) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∑ᶠ k ∈ freq Ω R, ∏ a, (fourier (k a) (x i a - x j a) : ℂ)

/-- Real-valued variance factor `V = tr((Φ Φ*)⁻¹)` (returning `0` where `Φ Φ*` is
singular, via `Matrix.inv`; for `n ≤ |Q_R|` this is a null set). -/
def noiseV {d n : ℕ} (Ω : Set (Fin d → ℝ)) (R : ℝ) (x : Fin n → Fin d → UnitAddCircle) : ℝ :=
  ((gram Ω R x)⁻¹).trace.re

/-- Extended-nonnegative variance factor `V`: equal to `tr((Φ Φ*)⁻¹)` when `Φ Φ*` is nonsingular
(rank `n`) and `⊤` (`∞`) when `Φ Φ*` is singular. -/
def noiseVTop {d n : ℕ} (Ω : Set (Fin d → ℝ)) (R : ℝ) (x : Fin n → Fin d → UnitAddCircle) :
    ℝ≥0∞ :=
  if (gram Ω R x).det = 0 then ⊤ else ENNReal.ofReal (noiseV Ω R x)

/-- For `n ≥ 1`, the smallest eigenvalue `λ_n` of the Hermitian Gram matrix `Φ Φ*`. For `n = 0` it
is `0`, the real infimum of the empty set. In C2, `n ≥ 1` holds eventually. -/
def gramMinEig {d n : ℕ} (Ω : Set (Fin d → ℝ)) (R : ℝ) (x : Fin n → Fin d → UnitAddCircle) : ℝ :=
  sInf {lam : ℝ | ∃ v : Fin n → ℂ, v ≠ 0 ∧ (gram Ω R x).mulVec v = (lam : ℂ) • v}

/-- Convergence in probability to a real limit `L` with respect to the uniform product probability
measure `volume` on `(𝕋^d)^n`. -/
def ProbTendsto {d : ℕ} (n : ℕ → ℕ)
    (Z : ∀ m, (Fin (n m) → Fin d → UnitAddCircle) → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun m => volume {x | ε ≤ |Z m x - L|}) atTop (𝓝 0)

/-- Divergence to `+∞` in probability with respect to `volume` on `(𝕋^d)^n`. -/
def ProbTendstoAtTop {d : ℕ} (n : ℕ → ℕ)
    (Z : ∀ m, (Fin (n m) → Fin d → UnitAddCircle) → ℝ) : Prop :=
  ∀ M : ℝ, Tendsto (fun m => volume {x | Z m x ≤ M}) atTop (𝓝 0)

/-- Stochastic boundedness (tightness) in probability with respect to `volume` on `(𝕋^d)^n`. -/
def ProbBounded {d : ℕ} (n : ℕ → ℕ)
    (Z : ∀ m, (Fin (n m) → Fin d → UnitAddCircle) → ℝ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℝ, ∀ᶠ m in atTop, volume {x | M < |Z m x|} ≤ ε

/-- Proportional overparameterized scaling regime: `R_m → ∞` and `|Q_{R_m}| / n_m → γ`. -/
structure Regime {d : ℕ} (Ω : Set (Fin d → ℝ)) (γ : ℝ) (R : ℕ → ℝ) (n : ℕ → ℕ) : Prop where
  R_top : Tendsto R atTop atTop
  ratio : Tendsto (fun m => ((freq Ω (R m)).ncard : ℝ) / n m) atTop (𝓝 γ)

/-! ## 2. Dimension-One Integral, Exponent `τ(γ)`, and Catalan's Constant -/

/-- The integral `I(θ) = ∫_0^∞ exp(θ u) / cosh(u) du`. -/
def d1Integral (θ : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (θ * u) / Real.cosh u

/-- The unique root `θ(γ) ∈ (0, 1)` of `I(θ) = π γ / 2` for `γ > 1`. -/
def d1Theta (γ : ℝ) : ℝ :=
  Classical.epsilon fun θ : ℝ => θ ∈ Set.Ioo (0 : ℝ) 1 ∧ d1Integral θ = Real.pi * γ / 2

/-- The dimension-one variance exponent `τ(γ) = 2 / θ(γ) - 1`. -/
def d1Tau (γ : ℝ) : ℝ :=
  2 / d1Theta γ - 1

/-- Catalan's constant `G = ∑_{k=0}^∞ (-1)^k / (2k + 1)^2`. -/
def catalanConstant : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k / ((2 * k + 1 : ℕ) : ℝ) ^ 2

/-! ## 3. Second Moment Matrix, Paley–Wiener Space `H`, and Poisson Point Process Limits -/

/-- Second moment matrix `M = (1 / |Ω|) ∫_Ω w wᵀ dw` of the frequency body `Ω`. -/
def secondMomentMatrix {d : ℕ} (Ω : Set (Fin d → ℝ)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => (volume Ω).toReal⁻¹ * ∫ w in Ω, w i * w j

/-- Paley–Wiener bandlimited function `g(x) = ∫_Ω G(w) exp(2πi w · x) dw` for `G ∈ L²(Ω)`. -/
def pwFun {d : ℕ} (Ω : Set (Fin d → ℝ)) (G : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ w in Ω, G w * Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ((w i * x i : ℝ) : ℂ))

/-- Squared Hilbert norm `‖g‖_H² = |Ω| ∫_{ℝ^d} |g(x)|² dx` in the Paley–Wiener space `H`. -/
def pwNormSq {d : ℕ} (Ω : Set (Fin d → ℝ)) (G : (Fin d → ℝ) → ℂ) : ℝ :=
  (volume Ω).toReal * ∫ x : Fin d → ℝ, ‖pwFun Ω G x‖ ^ 2

/-- Point-evaluation residual `w(Ω, Λ) = sup { |g(0)|² : g ∈ H, ‖g‖ ≤ 1, g = 0 on Λ }`. -/
def pwValSup {d : ℕ} (Ω : Set (Fin d → ℝ)) (Λ : Set (Fin d → ℝ)) : ℝ :=
  sSup {r : ℝ | ∃ G : (Fin d → ℝ) → ℂ, MemLp G 2 (volume.restrict Ω) ∧
    pwNormSq Ω G ≤ 1 ∧ (∀ x ∈ Λ, pwFun Ω G x = 0) ∧ r = ‖pwFun Ω G 0‖ ^ 2}

/-- Planar directional-derivative residual
`sup { |u · ∇g(0)|² : g ∈ H, ‖g‖ ≤ 1, g(0) = 0, g = 0 on Λ }`. -/
def pwGradSup (Ω : Set (Fin 2 → ℝ)) (Λ : Set (Fin 2 → ℝ)) (u : Fin 2 → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ G : (Fin 2 → ℝ) → ℂ, MemLp G 2 (volume.restrict Ω) ∧
    pwNormSq Ω G ≤ 1 ∧ pwFun Ω G 0 = 0 ∧ (∀ x ∈ Λ, pwFun Ω G x = 0) ∧
    r = ‖deriv (fun t : ℝ => pwFun Ω G (t • u)) 0‖ ^ 2}

/-- Real symmetric `2 × 2` matrix `q(Ω, Λ)` recovered from `pwGradSup` by polarization. -/
def pwGradMatrix (Ω : Set (Fin 2 → ℝ)) (Λ : Set (Fin 2 → ℝ)) : Matrix (Fin 2) (Fin 2) ℝ :=
  let e0 : Fin 2 → ℝ := ![1, 0]
  let e1 : Fin 2 → ℝ := ![0, 1]
  let q00 := pwGradSup Ω Λ e0
  let q11 := pwGradSup Ω Λ e1
  let q01 := (pwGradSup Ω Λ (e0 + e1) - q00 - q11) / 2
  !![q00, q01; q01, q11]

/-- Extended reciprocal `1 / w` in `ℝ≥0∞`, equal to `⊤` when `w ≤ 0`. -/
def invENN (w : ℝ) : ℝ≥0∞ :=
  if 0 < w then ENNReal.ofReal w⁻¹ else ⊤

/-- Extended inverse square-root determinant `(det A)^(-1/2)` in `ℝ≥0∞`, equal to `⊤` when
`det A ≤ 0`. -/
def invSqrtDet (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ≥0∞ :=
  if 0 < A.det then ENNReal.ofReal (Real.sqrt A.det)⁻¹ else ⊤

/-- Uniform probability measure on the unit cube `[0, 1)^d`. -/
def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict (Set.Ico (0 : ℝ) 1)

/-- Sample space of the canonical homogeneous Poisson point process on `ℝ^d`, tiled by integer unit
cubes `z + [0, 1)^d`. -/
abbrev PPPSpace (d : ℕ) : Type :=
  (Fin d → ℤ) → ℕ × (ℕ → Fin d → ℝ)

/-- Canonical homogeneous Poisson point process probability measure on `ℝ^d` of intensity `ρ`. -/
def pppMeasure (d : ℕ) (ρ : ℝ≥0) : Measure (PPPSpace d) :=
  Measure.infinitePi fun _ : Fin d → ℤ =>
    (ProbabilityTheory.poissonMeasure ρ).prod
      (Measure.infinitePi fun _ : ℕ => unitCubeMeasure d)

/-- Point configuration `Λ(ω) ⊆ ℝ^d` generated by a sample `ω : PPPSpace d`. -/
def pppPoints {d : ℕ} (ω : PPPSpace d) : Set (Fin d → ℝ) :=
  {x | ∃ (z : Fin d → ℤ) (i : ℕ), i < (ω z).1 ∧ ∀ a : Fin d, x a = (z a : ℝ) + (ω z).2 i a}

/-- Poisson point process intensity `|Ω| / γ` as a nonnegative real. -/
def pppIntensity {d : ℕ} (Ω : Set (Fin d → ℝ)) (γ : ℝ) : ℝ≥0 :=
  Real.toNNReal ((volume Ω).toReal / γ)

/-- Dimension `d ≥ 3` variance limit `v(Ω, γ) = (1 / γ) E[1 / w_γ]`. -/
def d3LimitV {d : ℕ} (Ω : Set (Fin d → ℝ)) (γ : ℝ) : ℝ :=
  (1 / γ) *
    (∫⁻ ω, invENN (pwValSup Ω (pppPoints ω)) ∂(pppMeasure d (pppIntensity Ω γ))).toReal

/-- Dimension `d = 2` logarithmic coefficient
`c(Ω, γ) = (π |Ω| / γ²) E[(det q_γ)^(-1/2)]`. -/
def d2LimitC (Ω : Set (Fin 2 → ℝ)) (γ : ℝ) : ℝ :=
  (Real.pi * (volume Ω).toReal / γ ^ 2) *
    (∫⁻ ω, invSqrtDet (pwGradMatrix Ω (pppPoints ω)) ∂(pppMeasure 2 (pppIntensity Ω γ))).toReal

/-! ## 4. Trigonometric Polynomials, Minimum-Norm Interpolant, and Conditional Risk -/

/-- Evaluation of a trigonometric polynomial with finitely supported Fourier coefficients `c` at
`x ∈ 𝕋^d`. -/
def trigPolyEval {d : ℕ} (c : (Fin d → ℤ) →₀ ℂ) (x : Fin d → UnitAddCircle) : ℂ :=
  c.sum fun k ck => ck * ∏ a : Fin d, (fourier (k a) (x a) : ℂ)

/-- Predicate that a trigonometric polynomial `c` takes real values everywhere on `𝕋^d`. -/
def IsRealTrigPoly {d : ℕ} (c : (Fin d → ℤ) →₀ ℂ) : Prop :=
  ∀ x : Fin d → UnitAddCircle, (trigPolyEval c x).im = 0

/-- Fourier coefficients `ĉ = Φ* (Φ Φ*)⁻¹ y` supported on `Q_R`. If `Q_R` is finite and `Φ` has
full row rank, they are the interpolating coefficients of minimum `ℓ²` norm for data `y` at nodes
`x`. If `Φ Φ*` is singular, `Matrix.inv` returns `0`, and so all these coefficients are `0`. -/
def minNormCoeff {d n : ℕ} (Ω : Set (Fin d → ℝ)) (R : ℝ)
    (x : Fin n → Fin d → UnitAddCircle) (y : Fin n → ℂ) (k : Fin d → ℤ) : ℂ :=
  if k ∈ freq Ω R then
    ∑ i : Fin n, ∑ j : Fin n,
      (∏ a : Fin d, star (fourier (k a) (x i a) : ℂ)) * (gram Ω R x)⁻¹ i j * y j
  else 0

/-- Trigonometric polynomial with the coefficients `minNormCoeff`. If `Q_R` is finite and `Φ` has
full row rank, it is the minimum-coefficient-norm interpolant of data `y` at nodes `x` with
frequencies in `Q_R`. If `Φ Φ*` is singular, it is `0` and can fail to interpolate `y`. -/
def minNormInterpolant {d n : ℕ} (Ω : Set (Fin d → ℝ)) (R : ℝ)
    (x : Fin n → Fin d → UnitAddCircle) (y : Fin n → ℂ)
    (t : Fin d → UnitAddCircle) : ℂ :=
  ∑ᶠ k ∈ freq Ω R, minNormCoeff Ω R x y k * ∏ a : Fin d, (fourier (k a) (t a) : ℂ)

/-- Conditional squared bias `B(x) = ∫_{𝕋^d} |f̂_{noiseless}(t) - f(t)|² dμ(t)` given nodes `x`. -/
def interpBias {d n : ℕ} (Ω : Set (Fin d → ℝ)) (R : ℝ) (c : (Fin d → ℤ) →₀ ℂ)
    (x : Fin n → Fin d → UnitAddCircle) : ℝ :=
  ∫ t : Fin d → UnitAddCircle,
    ‖minNormInterpolant Ω R x (fun j => trigPolyEval c (x j)) t - trigPolyEval c t‖ ^ 2

/-- Independent mean-zero unit-variance real noise variables `ξ_1, …, ξ_n` on a probability space
`(Ξ, μΞ)`. -/
structure IsUnitNoise {n : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (μΞ : Measure Ξ) (ξ : Fin n → Ξ → ℝ) : Prop where
  prob : IsProbabilityMeasure μΞ
  memLp : ∀ j, MemLp (ξ j) 2 μΞ
  mean_zero : ∀ j, ∫ ω, ξ j ω ∂μΞ = 0
  var_one : ∀ j, ∫ ω, (ξ j ω) ^ 2 ∂μΞ = 1
  indep : ProbabilityTheory.iIndepFun ξ μΞ

/-- Conditional expected squared `L²(μ)` test error (risk) of the minimum-norm interpolant given
the nodes `x`, averaged over the noise `ξ`. -/
def condRisk {d n : ℕ} {Ξ : Type} [MeasurableSpace Ξ]
    (Ω : Set (Fin d → ℝ)) (R : ℝ) (c : (Fin d → ℤ) →₀ ℂ) (σ : ℝ)
    (μΞ : Measure Ξ) (ξ : Fin n → Ξ → ℝ)
    (x : Fin n → Fin d → UnitAddCircle) : ℝ :=
  ∫ ω, (∫ t : Fin d → UnitAddCircle,
    ‖minNormInterpolant Ω R x (fun j => trigPolyEval c (x j) + ((σ * ξ j ω : ℝ) : ℂ)) t -
      trigPolyEval c t‖ ^ 2) ∂μΞ

end

end RandomNodeTrigonometricInterpolationHasSecond
