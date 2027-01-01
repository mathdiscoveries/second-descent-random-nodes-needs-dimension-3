/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.Semicontinuity.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Squared distance of a vector to the closed span of a set

For a set `A` of a complex Hilbert space, `van A` is the orthogonal complement of the span of `A`
(for evaluation vectors: the functions that vanish on the points), and `resid A v` is the squared
norm of the projection of `v` to `van A`, that is the squared distance of `v` to the closed span.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open Set Topology Filter
open scoped InnerProductSpace

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Orthogonal complement of the span of `A`. -/
def van (A : Set H) : Submodule ℂ H := (Submodule.span ℂ A)ᗮ

instance van_hasOrthogonalProjection (A : Set H) : (van A).HasOrthogonalProjection := by
  unfold van; infer_instance

/-- Squared distance of `v` to the closed span of `A`. -/
def resid (A : Set H) (v : H) : ℝ := ‖(van A).starProjection v‖ ^ 2

omit [CompleteSpace H] in
lemma mem_van {A : Set H} {g : H} : g ∈ van A ↔ ∀ a ∈ A, ⟪a, g⟫_ℂ = 0 := by
  constructor
  · intro h a ha
    exact (Submodule.mem_orthogonal _ _).1 h a (Submodule.subset_span ha)
  · intro h
    refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul c x _ hx => rw [inner_smul_left, hx, mul_zero]

omit [CompleteSpace H] in
lemma van_anti {A B : Set H} (h : A ⊆ B) : van B ≤ van A := fun _ hg =>
  mem_van.2 fun a ha => mem_van.1 hg a (h ha)

lemma resid_nonneg (A : Set H) (v : H) : 0 ≤ resid A v := sq_nonneg _

lemma resid_le (A : Set H) (v : H) : resid A v ≤ ‖v‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) ((van A).norm_starProjection_apply_le v) 2

/-- (F1): the residual decreases when the set grows. -/
lemma resid_anti {A B : Set H} (h : A ⊆ B) (v : H) : resid B v ≤ resid A v := by
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have h1 : (van B).starProjection v = (van B).starProjection ((van A).starProjection v) := by
    have := Submodule.starProjection_comp_starProjection_of_le (van_anti h)
    exact (DFunLike.congr_fun this v).symm
  rw [h1]
  exact (van B).norm_starProjection_apply_le _

/-- A vector orthogonal to `A` bounds the residual from below. -/
lemma norm_inner_sq_le_resid {A : Set H} {g : H} (hg : g ∈ van A) (v : H) :
    ‖⟪v, g⟫_ℂ‖ ^ 2 ≤ ‖g‖ ^ 2 * resid A v := by
  have h1 : ⟪v, g⟫_ℂ = ⟪(van A).starProjection v, g⟫_ℂ := by
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hg]
  rw [h1, resid, ← mul_pow, mul_comm]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2

/-- The extremal vector: `g = P v` lies in `van A`, `‖g‖² = resid` and `⟪v, g⟫ = resid`. -/
lemma exists_extremal (A : Set H) (v : H) :
    ∃ g ∈ van A, ‖g‖ ^ 2 = resid A v ∧ ⟪v, g⟫_ℂ = (resid A v : ℂ) := by
  refine ⟨(van A).starProjection v, Submodule.starProjection_apply_mem _ _, rfl, ?_⟩
  have h1 : ⟪v, (van A).starProjection v⟫_ℂ =
      ⟪(van A).starProjection v, (van A).starProjection v⟫_ℂ := by
    conv_rhs => rw [Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 (Submodule.starProjection_apply_mem _ _)]
  rw [h1, inner_self_eq_norm_sq_to_K, resid]
  norm_cast

/-- If the residual is positive, some vector of `van A` has inner product `1` with `v` and
squared norm `1 / resid`. -/
lemma exists_normalized {A : Set H} {v : H} (h : 0 < resid A v) :
    ∃ g ∈ van A, ⟪v, g⟫_ℂ = 1 ∧ ‖g‖ ^ 2 = (resid A v)⁻¹ := by
  obtain ⟨g, hg, h1, h2⟩ := exists_extremal A v
  refine ⟨((resid A v)⁻¹ : ℂ) • g, Submodule.smul_mem _ _ hg, ?_, ?_⟩
  · rw [inner_smul_right, h2, inv_mul_cancel₀]
    exact_mod_cast h.ne'
  · rw [norm_smul, mul_pow, h1, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le]
    field_simp

/-- Variational lower bound with a competitor of value `1`. -/
lemma inv_le_resid {A : Set H} {g v : H} (hg : g ∈ van A) (h1 : ⟪v, g⟫_ℂ = 1) :
    (‖g‖ ^ 2)⁻¹ ≤ resid A v := by
  have h := norm_inner_sq_le_resid hg v
  rw [h1, norm_one, one_pow] at h
  have hpos : 0 < ‖g‖ ^ 2 := by
    rcases (sq_nonneg ‖g‖).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul] at h; linarith
    · exact h0
  rw [inv_le_iff_one_le_mul₀ hpos, mul_comm]; exact h

lemma sSup_eq_resid (A : Set H) (v : H) :
    sSup {r : ℝ | ∃ g ∈ van A, ‖g‖ ^ 2 ≤ 1 ∧ r = ‖⟪v, g⟫_ℂ‖ ^ 2} = resid A v := by
  apply le_antisymm
  · refine csSup_le ⟨0, 0, Submodule.zero_mem _, by simp, by simp⟩ ?_
    rintro r ⟨g, hg, hn, rfl⟩
    refine (norm_inner_sq_le_resid hg v).trans ?_
    nlinarith [resid_nonneg A v]
  · refine le_csSup ⟨resid A v, ?_⟩ ?_
    · rintro r ⟨g, hg, hn, rfl⟩
      refine (norm_inner_sq_le_resid hg v).trans ?_
      nlinarith [resid_nonneg A v]
    · rcases (resid_nonneg A v).eq_or_lt with h0 | h0
      · exact ⟨0, Submodule.zero_mem _, by simp, by simp [← h0]⟩
      · obtain ⟨g, hg, h1, h2⟩ := exists_extremal A v
        refine ⟨((‖g‖⁻¹ : ℝ) : ℂ) • g, Submodule.smul_mem _ _ hg, ?_, ?_⟩
        · have : ‖g‖ ≠ 0 := by
            intro h; rw [h] at h1; simp at h1; linarith
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            inv_mul_cancel₀ this, one_pow]
        · rw [inner_smul_right, h2, norm_mul, Complex.norm_real, Complex.norm_real, mul_pow,
            Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg h0.le, inv_pow, h1]
          field_simp

/-- The residual is at most the squared distance to any element of the span. -/
lemma resid_le_norm_sub_sq {A : Set H} (v : H) {u : H} (hu : u ∈ Submodule.span ℂ A) :
    resid A v ≤ ‖v - u‖ ^ 2 := by
  have h1 : (van A).starProjection u = 0 := by
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
    exact (Submodule.le_orthogonal_orthogonal _) hu
  have h2 : (van A).starProjection v = (van A).starProjection (v - u) := by
    rw [map_sub, h1, sub_zero]
  rw [resid, h2]
  exact pow_le_pow_left₀ (norm_nonneg _) ((van A).norm_starProjection_apply_le _) 2

lemma exists_span_of_resid_lt {A : Set H} {v : H} {t : ℝ} (h : resid A v < t) :
    ∃ u ∈ Submodule.span ℂ A, ‖v - u‖ ^ 2 < t := by
  have ht : 0 < t := (resid_nonneg A v).trans_lt h
  set P := (van A).starProjection v with hP
  have h1 : v - P ∈ (Submodule.span ℂ A).topologicalClosure := by
    have := (van A).sub_starProjection_mem_orthogonal v
    exact (Submodule.orthogonal_orthogonal_eq_closure (Submodule.span ℂ A)) ▸ this
  have h2 : ‖P‖ < √t := by
    rw [← Real.sqrt_sq (norm_nonneg P)]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h
  obtain ⟨u, hu, hd⟩ := Metric.mem_closure_iff.1 h1 (√t - ‖P‖) (by linarith)
  refine ⟨u, hu, ?_⟩
  have h3 : ‖v - u‖ < √t := by
    calc ‖v - u‖ = ‖P + (v - P - u)‖ := by congr 1; abel
      _ ≤ ‖P‖ + ‖v - P - u‖ := norm_add_le _ _
      _ < √t := by rw [dist_eq_norm] at hd; linarith
  calc ‖v - u‖ ^ 2 < √t ^ 2 := pow_lt_pow_left₀ h3 (norm_nonneg _) (by norm_num)
    _ = t := Real.sq_sqrt ht.le

/-- `√resid` is 1-Lipschitz in the vector. -/
lemma abs_sqrt_resid_sub_le (A : Set H) (v w : H) :
    |√(resid A v) - √(resid A w)| ≤ ‖v - w‖ := by
  rw [resid, resid, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub]
  exact (van A).norm_starProjection_apply_le _

lemma continuous_resid (A : Set H) : Continuous (resid A) := by
  unfold resid; fun_prop

/-- For a finite family, the residual is an infimum over coefficient vectors. -/
lemma resid_range_eq_iInf {ι : Type*} [Fintype ι] (v : ι → H) (w : H) :
    resid (range v) w = ⨅ c : ι → ℂ, ‖w - ∑ i, c i • v i‖ ^ 2 := by
  apply le_antisymm
  · refine le_ciInf fun c => resid_le_norm_sub_sq w ?_
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · refine le_of_forall_gt fun t ht => ?_
    obtain ⟨u, hu, hlt⟩ := exists_span_of_resid_lt ht
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hu
    exact (ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; positivity⟩ c).trans_lt hlt

/-- Joint upper semicontinuity for a finite family. -/
lemma upperSemicontinuous_resid_range {ι X : Type*} [Fintype ι] [TopologicalSpace X]
    {v : X → ι → H} {w : X → H} (hv : ∀ i, Continuous fun x => v x i) (hw : Continuous w) :
    UpperSemicontinuous fun x => resid (range (v x)) (w x) := by
  simp_rw [resid_range_eq_iInf]
  refine upperSemicontinuous_ciInf (fun x => ⟨0, by rintro _ ⟨c, rfl⟩; positivity⟩) fun c => ?_
  have : Continuous fun x => ‖w x - ∑ i, c i • v x i‖ ^ 2 := by fun_prop
  exact this.upperSemicontinuous

lemma measurable_resid_range {ι X : Type*} [Fintype ι] [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X]
    {v : X → ι → H} {w : X → H} (hv : ∀ i, Continuous fun x => v x i) (hw : Continuous w) :
    Measurable fun x => resid (range (v x)) (w x) :=
  (upperSemicontinuous_resid_range hv hw).measurable

/-- Along an increasing sequence of sets the residuals converge to that of the union. -/
lemma tendsto_resid_iUnion {A : ℕ → Set H} (hA : Monotone A) (v : H) :
    Tendsto (fun n => resid (A n) v) atTop (𝓝 (resid (⋃ n, A n) v)) := by
  have hanti : Antitone fun n => resid (A n) v := fun m n h => resid_anti (hA h) v
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (resid_anti (subset_iUnion A n) v), fun a ha => ?_⟩
  obtain ⟨u, hu, hlt⟩ := exists_span_of_resid_lt ha
  rw [Submodule.span_iUnion] at hu
  have hdir : Directed (· ≤ ·) fun n => Submodule.span ℂ (A n) :=
    Monotone.directed_le fun m n h => Submodule.span_mono (hA h)
  obtain ⟨n, hn⟩ := (Submodule.mem_iSup_of_directed _ hdir).1 hu
  filter_upwards [eventually_ge_atTop n] with m hm
  exact (hanti hm).trans_lt ((resid_le_norm_sub_sq v hn).trans_lt hlt)

/-- Real quadratic form `u ↦ ‖P (u₀ D₀ + u₁ D₁)‖²` as a matrix. -/
def gradForm (A : Set H) (D : Fin 2 → H) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j => (⟪(van A).starProjection (D i), (van A).starProjection (D j)⟫_ℂ).re

lemma gradForm_apply_quad (A : Set H) (D : Fin 2 → H) (u : Fin 2 → ℝ) :
    ∑ i, ∑ j, u i * gradForm A D i j * u j = resid A (∑ i, (u i : ℂ) • D i) := by
  have h : ∀ z : H, ‖z‖ ^ 2 = (⟪z, z⟫_ℂ).re := fun z => by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [resid, h]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.re_sum, gradForm, Matrix.of_apply, Complex.conj_ofReal, Complex.re_ofReal_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← inner_conj_symm, Complex.conj_re]
  ring

end

end RandomNodeTrigonometricInterpolationHasSecond
