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
# Random-Node Trigonometric Interpolation: Second Descent from Dimension Three On (Specification)

Pure-kernel specification of all 8 compared theorems formalizing `sources/target.md`:
1. `noise_part_law`: headline dimension trichotomy for the noise variance `V = tr((Φ Φ*)⁻¹)`.
2. `part_a_dim1_exponent_and_eigenvalue`: full `d = 1` law, `τ(γ)` properties and Catalan-constant
   asymptotics, divergence of `V / n`, stochastic boundedness of `log V / log n`, and smallest
   eigenvalue exponent `log λ_n / log n → -τ(γ)`.
3. `part_b_dim2_log_law`: full `d = 2` law `V / log n → c(Ω, γ)`, quadratic-form property of `q_γ`,
   positive definiteness of `M`, finiteness, strict monotonicity, lower bound, and large-`γ`
   asymptotic ratio `1`.
4. `part_c_dim3_finite_limit`: full `d ≥ 3` law `V → v(Ω, γ)`, finiteness, strict monotonicity,
   lower bound `1 / (γ - 1)`, blow-up as `γ → 1+`, and `γ v(Ω, γ) → 1` as `γ → ∞`.
5. `part_d_risk_dichotomy`: for a real trigonometric polynomial `f`, the minimum-norm trigonometric
   interpolant and the exact bias–variance decomposition `Risk = B + σ² V` with
   `0 ≤ B ≤ ∫ f² dμ`, both for `R > 0`, all frequencies of `f` in `Q_R` and nonsingular `Φ Φ*`, and
   the risk dichotomy (`d ≥ 3` iff bounded in probability at every fixed ratio `γ > 1`).
6. `part_e_nonsingular_and_infinite_mean`: almost-sure nonsingularity of `Φ Φ*` for `1 ≤ n ≤ p(R)`
   and infinite mean of `V` for `d ∈ {1, 2}` and `2 ≤ n ≤ p(R)`.
7. `pppMeasure_is_homogeneous_ppp`: validation that `pppMeasure` is a homogeneous Poisson point
   process on `ℝ^d` of intensity `ρ`.
8. `limit_objects_every_dimension`: in every dimension, `M` is positive definite and
   `pwValSup Ω Λ ∈ [0, 1]` for every `Λ ⊆ ℝ^d`.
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

/-! ## 5. Main Theorem Statements (8 Compared Theorems) -/

/-- **C1 (Headline noise-part dimension trichotomy).**
For every dimension `d ≥ 1` and compact convex origin-symmetric body `Ω ⊆ ℝ^d` with nonempty
interior, under any proportional scaling regime `R_m → ∞` and `|Q_{R_m}| / n_m → γ > 1`:
- for `d ≥ 3`, `V` converges in probability to a positive strictly decreasing function `v(γ)`
  with `v(γ) → 0` as `γ → ∞`;
- for `d = 2`, `V / log n` converges in probability to a positive function `c(γ)`;
- for `d = 1`, the equation `∫_0^∞ exp(θ u) / cosh(u) du = π γ / 2` has exactly one solution
  `θ ∈ (0, 1)`, and for this `θ` the exponent `2 / θ - 1` is above `1` and `log V / log n` converges
  to it in probability. The equation does not contain `Ω`, so the exponent depends only on `γ`. -/
theorem noise_part_law {d : ℕ} (hd : 1 ≤ d) (Ω : Set (Fin d → ℝ)) (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (3 ≤ d → ∃ v : ℝ → ℝ, StrictAntiOn v (Set.Ioi 1) ∧ (∀ γ > 1, 0 < v γ) ∧
      Tendsto v atTop (𝓝 0) ∧
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => noiseV Ω (R m) x) (v γ)) ∧
    (d = 2 → ∃ c : ℝ → ℝ, (∀ γ > 1, 0 < c γ) ∧
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => noiseV Ω (R m) x / Real.log (n m)) (c γ)) ∧
    (d = 1 → ∀ γ > 1,
      (∃! θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) 1 ∧
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (θ * u) / Real.cosh u) = Real.pi * γ / 2) ∧
      ∀ θ ∈ Set.Ioo (0 : ℝ) 1,
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (θ * u) / Real.cosh u) = Real.pi * γ / 2 →
        1 < 2 / θ - 1 ∧
        ∀ R n, Regime Ω γ R n →
          ProbTendsto n (fun m x => Real.log (noiseV Ω (R m) x) / Real.log (n m))
            (2 / θ - 1)) := by
  sorry

/-- **C2 (Part (a): full `d = 1` exponent law, properties of `τ(γ)`, and smallest eigenvalue).**
The integral equation `I(θ) = π γ / 2` has a unique solution `θ(γ) ∈ (0, 1)` for every `γ > 1`,
defining `τ(γ) = 2 / θ(γ) - 1 > 1` independently of `Ω`. On `(1, ∞)`, `τ` is continuous and
strictly decreasing, satisfies `(γ - 1) τ(γ) → 8 G / π` as `γ → 1+` (with `G` Catalan's constant)
and `γ (τ(γ) - 1) → 8 / π` as `γ → ∞`. For every admissible body `Ω ⊆ ℝ^1`, every `γ > 1`, and
every `Regime Ω γ R n`:
- `log V / log n → τ(γ)` in probability,
- `V / n → ∞` in probability,
- `log V / log n` is bounded in probability, and
- `log λ_n / log n → -τ(γ)` in probability for the smallest eigenvalue `λ_n` of `Φ Φ*`. -/
theorem part_a_dim1_exponent_and_eigenvalue :
    (∀ γ > 1, (∃! θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) 1 ∧ d1Integral θ = Real.pi * γ / 2) ∧
      1 < d1Tau γ) ∧
    ContinuousOn d1Tau (Set.Ioi 1) ∧
    StrictAntiOn d1Tau (Set.Ioi 1) ∧
    Tendsto (fun γ => (γ - 1) * d1Tau γ) (𝓝[>] 1) (𝓝 (8 * catalanConstant / Real.pi)) ∧
    Tendsto (fun γ => γ * (d1Tau γ - 1)) atTop (𝓝 (8 / Real.pi)) ∧
    ∀ (Ω : Set (Fin 1 → ℝ)), IsCompact Ω → Convex ℝ Ω → (interior Ω).Nonempty →
      (∀ w ∈ Ω, -w ∈ Ω) →
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => Real.log (noiseV Ω (R m) x) / Real.log (n m)) (d1Tau γ) ∧
        ProbTendstoAtTop n (fun m x => noiseV Ω (R m) x / (n m : ℝ)) ∧
        ProbBounded n (fun m x => Real.log (noiseV Ω (R m) x) / Real.log (n m)) ∧
        ProbTendsto n (fun m x => Real.log (gramMinEig Ω (R m) x) / Real.log (n m))
          (-(d1Tau γ)) := by
  sorry

/-- **C3 (Part (b): full `d = 2` logarithmic law and Poisson limit constant `c(Ω, γ)`).**
For every compact convex origin-symmetric body `Ω ⊆ ℝ^2` with nonempty interior:
- the second moment matrix `M` is positive definite with `0 < det M`;
- for every point configuration `Λ ⊆ ℝ^2`, `pwGradMatrix Ω Λ` is symmetric positive semidefinite
  and represents the quadratic form `pwGradSup Ω Λ`;
- for every `γ > 1`, `E[(det q_γ)^(-1/2)] < ∞`, `0 < c(Ω, γ)`,
  `c(Ω, γ) ≥ |Ω| / (4 π γ² √(det M))`, and `V / log n → c(Ω, γ)` in probability along every
  `Regime Ω γ R n`;
- the ratio `c(Ω, γ) / (|Ω| / (4 π γ² √(det M)))` tends to `1` as `γ → ∞`, and `c(Ω, ·)` is
  strictly decreasing on `(1, ∞)`. -/
theorem part_b_dim2_log_law (Ω : Set (Fin 2 → ℝ)) (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (secondMomentMatrix Ω).PosDef ∧
    0 < (secondMomentMatrix Ω).det ∧
    (∀ Λ : Set (Fin 2 → ℝ), (pwGradMatrix Ω Λ).PosSemidef ∧
      ∀ u : Fin 2 → ℝ, (∑ i : Fin 2, ∑ j : Fin 2, u i * pwGradMatrix Ω Λ i j * u j) =
        pwGradSup Ω Λ u) ∧
    (∀ γ > 1,
      (∫⁻ ω, invSqrtDet (pwGradMatrix Ω (pppPoints ω))
        ∂(pppMeasure 2 (pppIntensity Ω γ))) ≠ ⊤ ∧
      0 < d2LimitC Ω γ ∧
      (volume Ω).toReal / (4 * Real.pi * γ ^ 2 * Real.sqrt (secondMomentMatrix Ω).det) ≤
        d2LimitC Ω γ ∧
      ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => noiseV Ω (R m) x / Real.log (n m)) (d2LimitC Ω γ)) ∧
    Tendsto
      (fun γ => d2LimitC Ω γ /
        ((volume Ω).toReal / (4 * Real.pi * γ ^ 2 * Real.sqrt (secondMomentMatrix Ω).det)))
      atTop (𝓝 1) ∧
    StrictAntiOn (d2LimitC Ω) (Set.Ioi 1) := by
  sorry

/-- **C4 (Part (c): full `d ≥ 3` finite Poisson limit `v(Ω, γ)` and properties).**
For every dimension `d ≥ 3` and every compact convex origin-symmetric body `Ω ⊆ ℝ^d` with
nonempty interior:
- for every `Λ ⊆ ℝ^d`, `pwValSup Ω Λ ∈ [0, 1]`;
- for every `γ > 1`, `E[1 / w_γ] < ∞`, `0 < v(Ω, γ)`, `1 / (γ - 1) ≤ v(Ω, γ)`, and
  `V → v(Ω, γ)` in probability along every `Regime Ω γ R n`;
- `v(Ω, ·)` is strictly decreasing on `(1, ∞)`, tends to `+∞` as `γ → 1+`, and satisfies
  `γ v(Ω, γ) → 1` as `γ → ∞`. -/
theorem part_c_dim3_finite_limit {d : ℕ} (hd : 3 ≤ d) (Ω : Set (Fin d → ℝ)) (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (∀ Λ : Set (Fin d → ℝ), pwValSup Ω Λ ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ γ > 1,
      (∫⁻ ω, invENN (pwValSup Ω (pppPoints ω)) ∂(pppMeasure d (pppIntensity Ω γ))) ≠ ⊤ ∧
      0 < d3LimitV Ω γ ∧
      1 / (γ - 1) ≤ d3LimitV Ω γ ∧
      ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => noiseV Ω (R m) x) (d3LimitV Ω γ)) ∧
    StrictAntiOn (d3LimitV Ω) (Set.Ioi 1) ∧
    Tendsto (d3LimitV Ω) (𝓝[>] 1) atTop ∧
    Tendsto (fun γ => γ * d3LimitV Ω γ) atTop (𝓝 1) := by
  sorry

/-- **C5 (Part (d): minimum-norm interpolation, bias–variance decomposition, and risk dichotomy).**
For every `d ≥ 1`, admissible body `Ω ⊆ ℝ^d`, real trigonometric polynomial `c`, and noise level
`σ > 0`:
1. Whenever `R > 0`, `↑c.support ⊆ freq Ω R`, `(gram Ω R x).det ≠ 0`, and `ξ` is independent
   mean-zero unit-variance noise: `minNormCoeff` interpolates any data `y` with minimum `ℓ²`
   coefficient norm among all interpolants supported on `freq Ω R`, `condRisk = interpBias + σ² V`,
   and `0 ≤ interpBias ≤ ∫ f² dμ`.
2. If `d = 1` or `d = 2`, then for every `γ > 1`, every `Regime Ω γ R n`, and every sequence of
   unit-noise models, `condRisk → ∞` in probability.
3. If `d ≥ 3`, then for every `γ > 1`, every `Regime Ω γ R n`, every sequence of unit-noise models,
   and every `η > 0`, the probability that
   `σ² v(Ω, γ) - η ≤ condRisk ≤ ∫ f² dμ + σ² v(Ω, γ) + η` tends to `1`, while the lower bound
   `σ² v(Ω, γ) → ∞` as `γ → 1+`.
4. The risk is bounded in probability at every fixed ratio `γ > 1` (for all regimes and unit-noise
   models) if and only if `d ≥ 3`. -/
theorem part_d_risk_dichotomy {d : ℕ} (hd : 1 ≤ d) (Ω : Set (Fin d → ℝ)) (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω)
    (c : (Fin d → ℤ) →₀ ℂ) (hreal : IsRealTrigPoly c) (σ : ℝ) (hσ : 0 < σ) :
    (∀ (R : ℝ), 0 < R → (c.support : Set (Fin d → ℤ)) ⊆ freq Ω R →
      ∀ (n : ℕ) (x : Fin n → Fin d → UnitAddCircle), (gram Ω R x).det ≠ 0 →
        (∀ y : Fin n → ℂ,
          (∀ j : Fin n, minNormInterpolant Ω R x y (x j) = y j) ∧
          ∀ b : (Fin d → ℤ) → ℂ, (∀ k, k ∉ freq Ω R → b k = 0) →
            (∀ j : Fin n,
              (∑ᶠ k ∈ freq Ω R, b k * ∏ a : Fin d, (fourier (k a) (x j a) : ℂ)) = y j) →
            (∑ᶠ k ∈ freq Ω R, ‖minNormCoeff Ω R x y k‖ ^ 2) ≤
              ∑ᶠ k ∈ freq Ω R, ‖b k‖ ^ 2) ∧
        (∀ (Ξ : Type) [MeasurableSpace Ξ] (μΞ : Measure Ξ) (ξ : Fin n → Ξ → ℝ),
          IsUnitNoise μΞ ξ →
          condRisk Ω R c σ μΞ ξ x = interpBias Ω R c x + σ ^ 2 * noiseV Ω R x) ∧
        0 ≤ interpBias Ω R c x ∧
        interpBias Ω R c x ≤ ∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2) ∧
    ((d = 1 ∨ d = 2) →
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ∀ (Ξ : ℕ → Type) [∀ m, MeasurableSpace (Ξ m)]
          (μΞ : ∀ m, Measure (Ξ m)) (ξ : ∀ m, Fin (n m) → Ξ m → ℝ),
          (∀ m, IsUnitNoise (μΞ m) (ξ m)) →
          ProbTendstoAtTop n (fun m x => condRisk Ω (R m) c σ (μΞ m) (ξ m) x)) ∧
    (3 ≤ d →
      Tendsto (fun γ => σ ^ 2 * d3LimitV Ω γ) (𝓝[>] 1) atTop ∧
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ∀ (Ξ : ℕ → Type) [∀ m, MeasurableSpace (Ξ m)]
          (μΞ : ∀ m, Measure (Ξ m)) (ξ : ∀ m, Fin (n m) → Ξ m → ℝ),
          (∀ m, IsUnitNoise (μΞ m) (ξ m)) →
          ∀ η > 0, Tendsto (fun m => volume {x : Fin (n m) → Fin d → UnitAddCircle |
            σ ^ 2 * d3LimitV Ω γ - η ≤ condRisk Ω (R m) c σ (μΞ m) (ξ m) x ∧
            condRisk Ω (R m) c σ (μΞ m) (ξ m) x ≤
              (∫ t : Fin d → UnitAddCircle, (trigPolyEval c t).re ^ 2) +
                σ ^ 2 * d3LimitV Ω γ + η}) atTop (𝓝 1)) ∧
    ((∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ∀ (Ξ : ℕ → Type) [∀ m, MeasurableSpace (Ξ m)]
          (μΞ : ∀ m, Measure (Ξ m)) (ξ : ∀ m, Fin (n m) → Ξ m → ℝ),
          (∀ m, IsUnitNoise (μΞ m) (ξ m)) →
          ProbBounded n (fun m x => condRisk Ω (R m) c σ (μΞ m) (ξ m) x)) ↔ 3 ≤ d) := by
  sorry

/-- **C6 (Almost-sure nonsingularity and infinite expectation of `V` for `d ≤ 2`).**
For every `d ≥ 1`, admissible body `Ω ⊆ ℝ^d`, `R > 0`, and `1 ≤ n ≤ p(R)`, `Φ Φ*` is nonsingular
almost surely. Moreover, if `d = 1` or `d = 2` and `2 ≤ n ≤ p(R)`, the expectation of `V` over
the i.i.d. uniform nodes is infinite (both for `ENNReal.ofReal (noiseV Ω R x)` and `noiseVTop`). -/
theorem part_e_nonsingular_and_infinite_mean {d : ℕ} (hd : 1 ≤ d) (Ω : Set (Fin d → ℝ))
    (hc : IsCompact Ω) (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (∀ R : ℝ, 0 < R → ∀ n : ℕ, 1 ≤ n → n ≤ (freq Ω R).ncard →
      volume {x : Fin n → Fin d → UnitAddCircle | (gram Ω R x).det = 0} = 0) ∧
    ((d = 1 ∨ d = 2) →
      ∀ R : ℝ, 0 < R → ∀ n : ℕ, 2 ≤ n → n ≤ (freq Ω R).ncard →
        (∫⁻ x : Fin n → Fin d → UnitAddCircle, ENNReal.ofReal (noiseV Ω R x)) = ⊤ ∧
        (∫⁻ x : Fin n → Fin d → UnitAddCircle, noiseVTop Ω R x) = ⊤) := by
  sorry

/-- **C7 (Homogeneous Poisson point process characterization of `pppMeasure`).**
For every `d ≥ 1`, intensity `ρ : ℝ≥0`, and finite family of pairwise disjoint measurable sets
`A : Fin k → Set (Fin d → ℝ)` of finite Lebesgue measure, the point counts
`ω ↦ #(pppPoints ω ∩ A i)` are mutually independent under `pppMeasure d ρ`, and each has law
`poissonMeasure (ρ * (volume (A i)).toNNReal)`. -/
theorem pppMeasure_is_homogeneous_ppp {d : ℕ} (hd : 1 ≤ d) (ρ : ℝ≥0) {k : ℕ}
    (A : Fin k → Set (Fin d → ℝ)) (hmeas : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, volume (A i) ≠ ⊤) (hdisj : Pairwise fun i j => Disjoint (A i) (A j)) :
    (∀ i : Fin k,
      ProbabilityTheory.HasLaw (fun ω : PPPSpace d => (pppPoints ω ∩ A i).ncard)
        (ProbabilityTheory.poissonMeasure (ρ * (volume (A i)).toNNReal))
        (pppMeasure d ρ)) ∧
    ProbabilityTheory.iIndepFun
      (fun (i : Fin k) (ω : PPPSpace d) => (pppPoints ω ∩ A i).ncard)
      (pppMeasure d ρ) := by
  sorry

/-- **C8 (Facts on the second moment matrix and the evaluation residual in every dimension).**
For every `d` and every compact convex origin-symmetric body `Ω ⊆ ℝ^d` with nonempty interior, the
`d × d` second moment matrix `M` is positive definite, and `pwValSup Ω Λ ∈ [0, 1]` for every point
configuration `Λ ⊆ ℝ^d`. -/
theorem limit_objects_every_dimension {d : ℕ} (Ω : Set (Fin d → ℝ)) (hc : IsCompact Ω)
    (hv : Convex ℝ Ω) (hi : (interior Ω).Nonempty) (hs : ∀ w ∈ Ω, -w ∈ Ω) :
    (secondMomentMatrix Ω).PosDef ∧
    ∀ Λ : Set (Fin d → ℝ), pwValSup Ω Λ ∈ Set.Icc (0 : ℝ) 1 := by
  sorry

end

end RandomNodeTrigonometricInterpolationHasSecond
