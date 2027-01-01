/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarFar
public import RandomNodeTrigonometricInterpolationHasSecond.PlanarDet

/-!
# Pairs of points in the plane (Section 13)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- **Proposition 21 (i).** Without a very close neighbour the residual has a lighter tail. -/
theorem planar_tail_far {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C t₀ c : ℝ, 0 < C ∧ 1 ≤ t₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ m : ℕ,
      (m + 1 : ℝ) ≤ pc Ω ρ / γ → ∀ t : ℝ, t₀ ≤ t → t ≤ Real.exp (c * ρ) →
        volume.real {z : Smp 2 m | wT (Qf Ω ρ) (range z.1) z.2 < 1 / t ∧
          ∀ i, t ^ (-(1 / 2) + 1 / 16 : ℝ) ≤ ρ * ‖z.1 i - z.2‖} ≤
          C * t ^ (-1 - 1 / 512 : ℝ) :=
  Planar.tail_far hΩ hγ

/-- **Proposition 21 (ii).** Tail of the inverse square root determinant of the gradient form. -/
theorem planar_tail_det {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∃ C t₀ c : ℝ, 0 < C ∧ 1 ≤ t₀ ∧ 0 < c ∧ ∀ ρ : ℝ, 1 ≤ ρ → ∀ m : ℕ,
      (m + 1 : ℝ) ≤ pc Ω ρ / γ → ∀ h : ℝ, t₀ ≤ h → h ≤ Real.exp (c * ρ) →
        volume.real {z : Smp 2 m |
          (gT stdE (Qf Ω ρ) ρ (range z.1) z.2).det < (h ^ 2)⁻¹} ≤
          C * h ^ (-(17 / 16) : ℝ) :=
  Planar.tail_det hΩ hγ

end

end RandomNodeTrigonometricInterpolationHasSecond
