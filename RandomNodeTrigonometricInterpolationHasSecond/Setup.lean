/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.TorusSpace
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Samples, dead cubes and local configurations

Definitions shared by the probabilistic parts of the proof. In the unit torus the written proof's
scale `ℓ = R / K` corresponds to the maximum-norm distance `1 / K`, and its passage from a cube of
side `ℓ` in `𝕋_R` to the torus `𝕋_ℓ` is the map `x ↦ K • x`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- `m` independent uniform nodes together with one further independent uniform node. -/
abbrev Smp (d m : ℕ) : Type := (Fin m → Tor d) × Tor d

/-- Number of cells for each side in the definition of a dead cube: `⌈ρ^{1/(16 d)}⌉`. -/
def cellN (d : ℕ) (ρ : ℝ) : ℕ := ⌈ρ ^ (1 / (16 * (d : ℝ)))⌉₊

/-- Some cube of side `1 / N` on which `wT Q T` stays below `exp (-r)`. -/
def Dead (Q : Finset (Fin d → ℤ)) (N : ℕ) (r : ℝ) (T : Set (Tor d)) : Prop :=
  ∃ b : Tor d, ∀ y ∈ Metric.closedBall b (1 / (2 * (N : ℝ))), wT Q T y < Real.exp (-r)

/-- Dead cubes at scale `ρ`: side `r = ρ / N` in rescaled length, `N = cellN d ρ`. -/
def DeadB (Ω : Set (Fin d → ℝ)) (ρ : ℝ) (T : Set (Tor d)) : Prop :=
  Dead (Qf Ω ρ) (cellN d ρ) (ρ / cellN d ρ) T

/-- The points of `S` at distance below `β / K` from `y`, magnified by `K`. -/
def nearS (K : ℕ) (β : ℝ) (S : Set (Tor d)) (y : Tor d) : Set (Tor d) :=
  (fun x => K • x) '' {x | x ∈ S ∧ ‖x - y‖ < β / K}

/-- Every closed ball of radius `1 / K` contains at most `A` points of `S`. -/
def CountBd (S : Finset (Tor d)) (K : ℕ) (A : ℝ) : Prop :=
  ∀ b : Tor d, ((S.filter fun x => ‖x - b‖ ≤ 1 / K).card : ℝ) ≤ A

/-- Matrix of the form `u ↦ sup |u·∇f(y)|²` over `f` with `‖f‖ ≤ 1` that vanish on `S ∪ {y}`; the
gradient is taken in the coordinate rescaled by `ρ`. -/
def gT {d : ℕ} (e : Fin 2 → Fin d → ℝ) (Q : Finset (Fin d → ℤ)) (ρ : ℝ) (S : Set (Tor d))
    (y : Tor d) : Matrix (Fin 2) (Fin 2) ℝ :=
  gradForm (kv Q '' insert y S) fun i => dv Q ρ y (e i)

/-- The standard basis of the plane. -/
def stdE (i : Fin 2) : Fin 2 → ℝ := Pi.single i 1

end

end RandomNodeTrigonometricInterpolationHasSecond
