/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Residual
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Topology.Instances.Matrix

/-!
# Residuals of finite families through the Gram matrix

For a finite family with nonsingular Gram matrix `A` the projections to `van` satisfy
`⟪P w, P w'⟫ = ⟪w, w'⟫ - b* A⁻¹ b'`. Hence they converge when all inner products converge to
those of a linearly independent limit family and of limit vectors, although the Hilbert spaces
change along the sequence.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

namespace KernelLimit

open Set Topology Filter
open scoped InnerProductSpace ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Formula

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The formula `W = 1 - b* A⁻¹ b` of Section 11, for two vectors. -/
lemma inner_proj_eq (v : ι → H) (h : (Matrix.gram ℂ v).det ≠ 0) (w w' : H) :
    ⟪(van (range v)).starProjection w, (van (range v)).starProjection w'⟫_ℂ =
      ⟪w, w'⟫_ℂ - ∑ i, ∑ k, ⟪w, v i⟫_ℂ * (Matrix.gram ℂ v)⁻¹ i k * ⟪v k, w'⟫_ℂ := by
  set A := Matrix.gram ℂ v with hA
  let c : ι → ℂ := fun i => ∑ k, A⁻¹ i k * ⟪v k, w'⟫_ℂ
  let u : H := ∑ i, c i • v i
  have hu : ∀ l, ⟪v l, u⟫_ℂ = ⟪v l, w'⟫_ℂ := fun l => by
    have h1 : (A * A⁻¹).mulVec (fun k => ⟪v k, w'⟫_ℂ) l = ⟪v l, w'⟫_ℂ := by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 h), Matrix.one_mulVec]
    rw [← h1, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, inner_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_smul_right, mul_comm]
    rfl
  have hP : (van (range v)).starProjection w' = w' - u := by
    refine Submodule.eq_starProjection_of_mem_orthogonal' (K := van (range v)) (z := u)
      (mem_van.2 ?_) (Submodule.le_orthogonal_orthogonal _ ?_) (sub_add_cancel _ _).symm
    · rintro _ ⟨l, rfl⟩
      rw [inner_sub_right, hu, sub_self]
    · exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  rw [Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _), hP,
    inner_sub_right, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_smul_right, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

lemma det_gram_ne_zero {v : ι → H} (h : LinearIndependent ℂ v) : (Matrix.gram ℂ v).det ≠ 0 :=
  (Matrix.posDef_gram_of_linearIndependent h).det_pos.ne'

end Formula

lemma tendsto_matrix_inv {A : ℕ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ} (h : Tendsto A atTop (𝓝 B))
    (hB : B.det ≠ 0) : Tendsto (fun j => (A j)⁻¹) atTop (𝓝 B⁻¹) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  have h1 : Tendsto (fun j => (A j).det) atTop (𝓝 B.det) :=
    ((continuous_id.matrix_det).tendsto B).comp h
  have h2 : Tendsto (fun j => (A j).adjugate) atTop (𝓝 B.adjugate) :=
    ((continuous_id.matrix_adjugate).tendsto B).comp h
  exact (h1.inv₀ hB).smul h2

/-- Convergence of inner products of projections, step (11.1). -/
lemma tendsto_inner_proj {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℂ (E j)] [∀ j, CompleteSpace (E j)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {v : ∀ j, ι → E j} {v' : ι → H} {w z : ∀ j, E j} {w' z' : H}
    (hv : ∀ i k, Tendsto (fun j => ⟪v j i, v j k⟫_ℂ) atTop (𝓝 ⟪v' i, v' k⟫_ℂ))
    (hw : ∀ i, Tendsto (fun j => ⟪w j, v j i⟫_ℂ) atTop (𝓝 ⟪w', v' i⟫_ℂ))
    (hz : ∀ i, Tendsto (fun j => ⟪v j i, z j⟫_ℂ) atTop (𝓝 ⟪v' i, z'⟫_ℂ))
    (hwz : Tendsto (fun j => ⟪w j, z j⟫_ℂ) atTop (𝓝 ⟪w', z'⟫_ℂ))
    (hli : LinearIndependent ℂ v') :
    Tendsto (fun j => ⟪(van (range (v j))).starProjection (w j),
      (van (range (v j))).starProjection (z j)⟫_ℂ) atTop
      (𝓝 ⟪(van (range v')).starProjection w', (van (range v')).starProjection z'⟫_ℂ) := by
  have hdet := det_gram_ne_zero hli
  have hA : Tendsto (fun j => Matrix.gram ℂ (v j)) atTop (𝓝 (Matrix.gram ℂ v')) :=
    tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun k => hv i k
  have hinv := tendsto_matrix_inv hA hdet
  have hev : ∀ᶠ j in atTop, (Matrix.gram ℂ (v j)).det ≠ 0 :=
    (((continuous_id.matrix_det).tendsto _).comp hA).eventually_ne hdet
  rw [inner_proj_eq v' hdet]
  refine Tendsto.congr' (hev.mono fun j hj => (inner_proj_eq (v j) hj _ _).symm) ?_
  refine hwz.sub (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun k _ => ?_)
  exact ((hw i).mul (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hinv i) k)).mul (hz k)

lemma resid_eq_re_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : Set H) (v : H) :
    resid A v = (⟪(van A).starProjection v, (van A).starProjection v⟫_ℂ).re := by
  rw [resid, inner_self_eq_norm_sq_to_K]; norm_cast

end

end KernelLimit

end RandomNodeTrigonometricInterpolationHasSecond
