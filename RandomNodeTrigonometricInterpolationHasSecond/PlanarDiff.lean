/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarProb
public import RandomNodeTrigonometricInterpolationHasSecond.PlanarGrad

/-!
# Values and gradients lost by adding few nodes (Section 13)

The difference of the projections to the functions vanishing on a smaller and on a larger set has
rank at most the number of added points, and its mean square on values and on rescaled gradients is
at most a constant times the rank divided by the number of frequencies.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

section hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Difference of the projections for a smaller and a larger set. -/
def del (A' A : Set H) (v : H) : H := (van A').starProjection v - (van A).starProjection v

lemma inner_del {A' A : Set H} {F : H} (hF : F ∈ van A') (v : H) :
    ⟪v, F - (van A).starProjection F⟫_ℂ = ⟪del A' A v, F⟫_ℂ := by
  rw [del, inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.2 hF, Submodule.inner_starProjection_left_eq_right]

lemma norm_del_sq {A' A : Set H} (h : A' ⊆ A) (v : H) :
    ‖del A' A v‖ ^ 2 = resid A' v - resid A v := by
  have h1 : (van A).starProjection v ∈ van A := Submodule.starProjection_apply_mem _ _
  have h2 : ⟪(van A).starProjection v, del A' A v⟫_ℂ = 0 := by
    rw [del, inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
      ← Submodule.inner_starProjection_left_eq_right (van A),
      Submodule.starProjection_eq_self_iff.2 (van_anti h h1),
      Submodule.starProjection_eq_self_iff.2 h1, sub_self]
  have h3 : (van A').starProjection v = (van A).starProjection v + del A' A v := by
    rw [del]; abel
  have h4 : ‖(van A').starProjection v‖ ^ 2 =
      ‖(van A).starProjection v‖ ^ 2 + ‖del A' A v‖ ^ 2 := by
    rw [h3, @norm_add_sq ℂ, h2]; simp
  rw [resid, resid, h4]; ring

/-- The differences lie in a space of small dimension and are computed in an orthonormal basis. -/
lemma norm_del_sq_eq_sum {A' A : Set H} (h : A' ⊆ A) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ ((van A)ᗮ ⊓ van A' : Submodule ℂ H)) (v : H) :
    ‖del A' A v‖ ^ 2 = ∑ i, ‖⟪v, (b i : H)⟫_ℂ‖ ^ 2 := by
  have hmem : del A' A v ∈ (van A)ᗮ ⊓ van A' := by
    refine ⟨?_, ?_⟩
    · refine (Submodule.mem_orthogonal _ _).2 fun u hu => ?_
      rw [del, inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
        ← Submodule.inner_starProjection_left_eq_right (van A),
        Submodule.starProjection_eq_self_iff.2 (van_anti h hu),
        Submodule.starProjection_eq_self_iff.2 hu, sub_self]
    · exact Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _)
        (van_anti h (Submodule.starProjection_apply_mem _ _))
  have h1 := b.sum_sq_norm_inner_right ⟨del A' A v, hmem⟩
  change _ = ‖del A' A v‖ ^ 2 at h1
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 := (b i).2
  have h3 : (van A).starProjection (b i : H) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 h2.1
  have h4 := inner_del (A := A) h2.2 v
  rw [h3, sub_zero] at h4
  rw [Submodule.coe_inner, norm_inner_symm, h4]

end hilbert

variable {d : ℕ} {Q : Finset (Fin d → ℤ)}

/-- Mean over the base point, for vectors `D y` that act on polynomials through an operator of norm
at most `B`. -/
lemma integral_del_le (hQ : Q.Nonempty) (S' : Set (Tor d)) (T : Finset (Tor d)) {B : ℝ}
    {D : Tor d → HQ Q} (hDc : Continuous D)
    (hD : ∀ g : HQ Q, ∃ g' : HQ Q, ‖g'‖ ≤ B * ‖g‖ ∧ ∀ y, ⟪D y, g⟫_ℂ = ev g' y) :
    ∫ y, ‖del (kv Q '' S') (kv Q '' (S' ∪ T)) (D y)‖ ^ 2 ≤ B ^ 2 * (T.card / Q.card) := by
  have hc : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ.card_pos
  have hsub : kv Q '' S' ⊆ kv Q '' (S' ∪ T) := image_mono subset_union_left
  set A' := kv Q '' S'
  set A := kv Q '' (S' ∪ T)
  let b := stdOrthonormalBasis ℂ ((van A)ᗮ ⊓ van A' : Submodule ℂ (HQ Q))
  simp_rw [norm_del_sq_eq_sum hsub b]
  have hone : ∀ i, ∫ y, ‖⟪D y, (b i : HQ Q)⟫_ℂ‖ ^ 2 ≤ B ^ 2 * (Q.card : ℝ)⁻¹ := fun i => by
    obtain ⟨g', h1, h2⟩ := hD (b i)
    simp_rw [h2]
    rw [integral_norm_ev_sq, mul_comm]
    have h3 : ‖(b i : HQ Q)‖ = 1 := b.orthonormal.1 i
    rw [h3, mul_one] at h1
    gcongr
  rw [integral_finsetSum _ fun i _ => ?_]
  · refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 := Submodule.finrank_add_inf_finrank_orthogonal (van_anti hsub)
    have h5 := integral_wT_sub_le hQ S' T
    rw [integral_sub (integrable_wT _ _) (integrable_wT _ _), integral_wT, integral_wT, ← sub_div]
      at h5
    change ((Module.finrank ℂ (van A') : ℝ) - Module.finrank ℂ (van A)) / _ ≤ _ at h5
    have h6 : (Module.finrank ℂ ((van A)ᗮ ⊓ van A' : Submodule ℂ (HQ Q)) : ℝ) =
        (Module.finrank ℂ (van A') : ℝ) - Module.finrank ℂ (van A) := by
      rw [← h4]; push_cast; ring
    rw [h6]
    calc _ = B ^ 2 * (((Module.finrank ℂ (van A') : ℝ) - Module.finrank ℂ (van A)) / Q.card) := by
          ring
      _ ≤ _ := by gcongr
  · have : Continuous fun y => ‖⟪D y, (b i : HQ Q)⟫_ℂ‖ ^ 2 :=
      (hDc.inner continuous_const).norm.pow 2
    exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-! ## Operators for values and gradients -/

lemma kv_op (g : HQ Q) : ∃ g' : HQ Q, ‖g'‖ ≤ 1 * ‖g‖ ∧ ∀ y, ⟪kv Q y, g⟫_ℂ = ev g' y :=
  ⟨g, by rw [one_mul], fun y => inner_kv g y⟩

lemma dv_op {ρ B : ℝ} (hB : 0 ≤ B) {u : Fin d → ℝ}
    (h : ∀ k ∈ Q, |2 * Real.pi * ∑ a, (k a : ℝ) * u a / ρ| ≤ B) (g : HQ Q) :
    ∃ g' : HQ Q, ‖g'‖ ≤ B * ‖g‖ ∧ ∀ y, ⟪dv Q ρ y u, g⟫_ℂ = ev g' y := by
  refine ⟨WithLp.toLp 2 fun k => (2 * Real.pi * Complex.I *
    ((∑ a, (k.1 a : ℝ) * u a / ρ : ℝ) : ℂ)) * g k, ?_, fun y => ?_⟩
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    simp only [norm_mul, mul_pow]
    gcongr
    have h1 := h k k.2
    have h2 : ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ * ‖Complex.I‖ *
        ‖((∑ a, (k.1 a : ℝ) * u a / ρ : ℝ) : ℂ)‖ = |2 * Real.pi * ∑ a, (k.1 a : ℝ) * u a / ρ| := by
      rw [Complex.norm_I, Complex.norm_real, Complex.norm_real, abs_mul, abs_mul]; simp
    rw [← mul_pow, ← mul_pow, ← mul_pow, h2]
    gcongr
  · simp only [PiLp.inner_apply, dv, ev, RCLike.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, Complex.conj_conj, map_inv₀, Complex.conj_ofReal]
    ring

lemma continuous_dv (ρ : ℝ) (u : Fin d → ℝ) : Continuous fun y => dv Q ρ y u := by
  unfold dv
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  exact continuous_const.mul (Complex.continuous_conj.comp (continuous_const.mul (continuous_chr _)))

/-- Bernstein's inequality in the rescaled coordinate. -/
lemma freq_bound {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ ρ' ρ : ℝ, 0 ≤ ρ' → ρ' ≤ ρ → 0 < ρ → ∀ u : Fin 2 → ℝ,
      ∀ k ∈ Qf Ω ρ', |2 * Real.pi * ∑ a, (k a : ℝ) * u a / ρ| ≤ B * ‖u‖ := by
  obtain ⟨r₀, r₁, hr₀, hr, _, hball⟩ :=
    exists_balls_of_body hΩ.compact hΩ.convex hΩ.int hΩ.symm
  have hr1 : 0 < r₁ := hr₀.trans_le hr
  refine ⟨16 * r₁ + 1, by linarith, fun ρ' ρ hρ' hρρ hρ u k hk => ?_⟩
  have hk1 : ∀ a, |(k a : ℝ)| ≤ ρ * r₁ := fun a => by
    obtain ⟨w, hw, h⟩ := (mem_Qf hΩ).1 hk
    have h1 := congrFun h a
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 : |w a| ≤ r₁ := by
      have := mem_closedBall_zero_iff.1 (hball hw)
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm w a).trans this
    rw [← h1, abs_mul, abs_of_nonneg hρ']
    gcongr
  have hu : ∀ a, |u a| ≤ ‖u‖ := fun a => norm_le_pi_norm u a
  have h1 : ∀ a, |(k a : ℝ) * u a / ρ| ≤ r₁ * ‖u‖ := fun a => by
    rw [abs_div, abs_mul, abs_of_pos hρ, div_le_iff₀ hρ]
    calc _ ≤ ρ * r₁ * ‖u‖ := mul_le_mul (hk1 a) (hu a) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [abs_mul, abs_of_pos (by positivity), Fin.sum_univ_two]
  calc _ ≤ 2 * 4 * (r₁ * ‖u‖ + r₁ * ‖u‖) := by
        gcongr
        · exact Real.pi_le_four
        · exact (abs_add_le _ _).trans (add_le_add (h1 0) (h1 1))
    _ ≤ _ := by nlinarith [norm_nonneg u]

lemma norm_dv_le {ρ B : ℝ} (hQ : Q.Nonempty) (hB : 0 ≤ B) {u : Fin d → ℝ}
    (h : ∀ k ∈ Q, |2 * Real.pi * ∑ a, (k a : ℝ) * u a / ρ| ≤ B) (y : Tor d) :
    ‖dv Q ρ y u‖ ≤ B := by
  obtain ⟨g', h1, h2⟩ := dv_op hB h (dv Q ρ y u)
  have h3 : ‖dv Q ρ y u‖ * ‖dv Q ρ y u‖ ≤ B * ‖dv Q ρ y u‖ := by
    have h4 : ‖⟪dv Q ρ y u, dv Q ρ y u⟫_ℂ‖ = ‖dv Q ρ y u‖ * ‖dv Q ρ y u‖ := by
      rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [← h4, h2]
    exact (norm_ev_le hQ _ _).trans h1
  rcases (norm_nonneg (dv Q ρ y u)).eq_or_lt with h0 | h0
  · rw [← h0]; exact hB
  · exact le_of_mul_le_mul_right h3 h0

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
