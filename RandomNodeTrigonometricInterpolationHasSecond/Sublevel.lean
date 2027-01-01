/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import RandomNodeTrigonometricInterpolationHasSecond.SublevelAux

/-!
# Sublevel sets of the residual (Lemmas 4 and 5)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace Sublevel

/-! ## Averages along rays -/

/-- A subset of a ball that meets every segment from the centre in a set of small length has small
volume. Dilations by factors in `[1/2, 1]` replace polar coordinates. -/
lemma volume_le_of_rays {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) {s : ℝ} (hs : 0 ≤ s)
    (hAs : A ⊆ Metric.closedBall 0 s) {β : ℝ≥0∞}
    (h : ∀ v : Fin d → ℝ, ‖v‖ ≤ 2 * s → volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ x • v ∈ A} ≤ β) :
    volume A ≤ 2 * (β * ENNReal.ofReal ((4 * s) ^ d)) := by
  set B : Set (Fin d → ℝ) := Metric.closedBall 0 (2 * s) with hB
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hvB : volume B = ENNReal.ofReal ((4 * s) ^ d) := by
    rw [hB, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin]
    congr 2; ring
  let F : (Fin d → ℝ) → ℝ → ℝ≥0∞ := fun v x => A.indicator (fun _ => 1) (x • v)
  have hF : Measurable (Function.uncurry F) := by
    have h1 : Measurable fun q : (Fin d → ℝ) × ℝ => q.2 • q.1 := by fun_prop
    exact (measurable_const.indicator hA).comp h1
  have hup : ∫⁻ v in B, ∫⁻ x in Icc (0 : ℝ) 1, F v x ≤ β * volume B := by
    rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun v hv => ?_
    refine le_trans (le_of_eq ?_) (h v (by simpa [hB] using hv))
    have h1 : MeasurableSet {x : ℝ | x • v ∈ A} :=
      (by fun_prop : Measurable fun x : ℝ => x • v) hA
    have h2 : (fun x => F v x) = {x : ℝ | x • v ∈ A}.indicator fun _ => 1 := by
      funext x; simp only [F, indicator]; rfl
    rw [h2, lintegral_indicator h1, setLIntegral_const, one_mul, Measure.restrict_apply h1]
    congr 1
    ext x; simp [and_comm]
  have hlow : ∀ x ∈ Icc (1 / 2 : ℝ) 1, volume A ≤ ∫⁻ v in B, F v x := fun x hx => by
    have hx0 : 0 < x := by linarith [hx.1]
    have h1 : MeasurableSet {v : Fin d → ℝ | x • v ∈ A} :=
      (by fun_prop : Measurable fun v : Fin d → ℝ => x • v) hA
    have h2 : (fun v => F v x) = {v : Fin d → ℝ | x • v ∈ A}.indicator fun _ => 1 := by
      funext v; simp only [F, indicator]; rfl
    have h3 : {v : Fin d → ℝ | x • v ∈ A} ⊆ B := fun v hv => by
      have h4 := hAs hv
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hx0.le] at h4
      rw [hB, mem_closedBall_zero_iff]
      nlinarith [hx.1, norm_nonneg v]
    rw [h2, lintegral_indicator h1, setLIntegral_const, one_mul, Measure.restrict_apply h1,
      inter_eq_left.2 h3]
    have h5 := Measure.addHaar_preimage_smul (volume : Measure (Fin d → ℝ)) hx0.ne' A
    change volume {v : Fin d → ℝ | x • v ∈ A} = _ at h5
    rw [h5]
    refine le_mul_of_one_le_left zero_le ?_
    rw [ENNReal.one_le_ofReal, abs_of_pos (by positivity)]
    exact (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hx0.le hx.2)
  have hswap : ∫⁻ v in B, ∫⁻ x in Icc (0 : ℝ) 1, F v x =
      ∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ v in B, F v x :=
    lintegral_lintegral_swap hF.aemeasurable
  have h6 : volume A * ENNReal.ofReal (1 / 2) ≤ β * volume B := by
    calc volume A * ENNReal.ofReal (1 / 2) = ∫⁻ _x in Icc (1 / 2 : ℝ) 1, volume A := by
          rw [setLIntegral_const, Real.volume_Icc]; norm_num
      _ ≤ ∫⁻ x in Icc (1 / 2 : ℝ) 1, ∫⁻ v in B, F v x :=
          setLIntegral_mono' measurableSet_Icc hlow
      _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ v in B, F v x :=
          lintegral_mono_set (Icc_subset_Icc_left (by norm_num))
      _ ≤ _ := by rw [← hswap]; exact hup
  have h7 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  calc volume A = 2 * (volume A * ENNReal.ofReal (1 / 2)) := by
        rw [mul_left_comm, h7, mul_one]
    _ ≤ 2 * (β * volume B) := by gcongr
    _ = _ := by rw [hvB]

/-! ## Lifts to `ℝ^d` -/

/-- The projection `ℝ^d → 𝕋^d`. -/
def coeT (v : Fin d → ℝ) : Tor d := fun a => (v a : UnitAddCircle)

lemma continuous_coeT : Continuous (coeT : (Fin d → ℝ) → Tor d) :=
  continuous_pi fun a => (AddCircle.continuous_mk' 1).comp (continuous_apply a)

/-- The volume of a set in a small ball of the torus is at most that of its lift. -/
lemma volume_le_lift {E : Set (Tor d)} (hE : MeasurableSet E) {s : ℝ} (hs : 0 ≤ s)
    (hEs : ∀ u ∈ E, ‖u‖ ≤ s) :
    volume E ≤ volume {v : Fin d → ℝ | ‖v‖ ≤ s ∧ coeT v ∈ E} := by
  set I : Set ℝ := Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1) with hI
  have h1 : MeasurePreserving (coeT : (Fin d → ℝ) → Tor d)
      (Measure.pi fun _ => (volume : Measure ℝ).restrict I) volume :=
    measurePreserving_pi _ _ fun _ => UnitAddCircle.measurePreserving_mk (-(1 / 2))
  have h2 : (Measure.pi fun _ : Fin d => (volume : Measure ℝ).restrict I) =
      (volume : Measure (Fin d → ℝ)).restrict (univ.pi fun _ => I) :=
    (Measure.restrict_pi_pi (fun _ => (volume : Measure ℝ)) fun _ => I).symm
  rw [← h1.measure_preimage hE.nullMeasurableSet, h2,
    Measure.restrict_apply (continuous_coeT.measurable hE)]
  refine measure_mono ?_
  rintro v ⟨hv, hvI⟩
  refine ⟨?_, hv⟩
  have h3 := hEs _ hv
  rw [pi_norm_le_iff_of_nonneg hs] at h3 ⊢
  intro a
  have h4 : |v a| ≤ 1 / 2 := by
    have := hvI a (mem_univ a)
    rw [hI] at this
    exact abs_le.2 ⟨this.1.le, by linarith [this.2]⟩
  have h5 : ‖((v a : ℝ) : UnitAddCircle)‖ = |v a| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 (by simpa using h4)
  rw [Real.norm_eq_abs, ← h5]
  exact h3 a

/-! ## Restriction to a line -/

/-- `k · v`. -/
def dotR (k : Fin d → ℤ) (v : Fin d → ℝ) : ℝ := ∑ a, (k a : ℝ) * v a

variable {Q : Finset (Fin d → ℤ)}

/-- Entire extension of `x ↦ f(y₀ + x v)`. -/
def lineF (f : HQ Q) (y₀ : Tor d) (v : Fin d → ℝ) (z : ℂ) : ℂ :=
  ((√(Q.card : ℝ))⁻¹ : ℂ) * ∑ k : Q, f k * chr k y₀ *
    Complex.exp (2 * Real.pi * (dotR k v : ℂ) * Complex.I * z)

lemma differentiable_lineF (f : HQ Q) (y₀ : Tor d) (v : Fin d → ℝ) :
    Differentiable ℂ (lineF f y₀ v) := by
  unfold lineF; fun_prop

lemma lineF_ofReal (f : HQ Q) (y₀ : Tor d) (v : Fin d → ℝ) (x : ℝ) :
    lineF f y₀ v x = ev f (y₀ + coeT (x • v)) := by
  rw [lineF, ev]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [chr_add, mul_assoc]
  congr 2
  simp only [chr, coeT, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  simp only [dotR, Pi.smul_apply, smul_eq_mul]
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Growth of the extension. -/
lemma norm_lineF_le (hQ : Q.Nonempty) (f : HQ Q) (y₀ : Tor d) (v : Fin d → ℝ) {D : ℝ}
    (hD : ∀ k ∈ Q, |dotR k v| ≤ D) (z : ℂ) :
    ‖lineF f y₀ v z‖ ≤ Real.exp (2 * Real.pi * D * ‖z‖) * ‖f‖ := by
  have hc : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ.card_pos
  have hs : 0 < √(Q.card : ℝ) := Real.sqrt_pos.2 hc
  have h1 : ∀ k : Q, ‖f k * chr k y₀ *
      Complex.exp (2 * Real.pi * (dotR k v : ℂ) * Complex.I * z)‖ ≤
      ‖f k‖ * Real.exp (2 * Real.pi * D * ‖z‖) := fun k => by
    rw [norm_mul, norm_mul, norm_chr, mul_one, Complex.norm_exp]
    gcongr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le]
    gcongr
    exact hD k k.2
  have h2 : ∑ k : Q, ‖f k‖ ≤ √(Q.card : ℝ) * ‖f‖ := by
    have h3 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Q) (fun _ => (1 : ℝ))
      fun k => ‖f k‖
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      nsmul_eq_mul, mul_one] at h3
    rw [← EuclideanSpace.norm_sq_eq] at h3
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hc.le]; exact h3
  rw [lineF, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hs.le,
    inv_mul_le_iff₀ hs]
  calc _ ≤ ∑ k : Q, ‖f k‖ * Real.exp (2 * Real.pi * D * ‖z‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => h1 k)
    _ ≤ (√(Q.card : ℝ) * ‖f‖) * Real.exp (2 * Real.pi * D * ‖z‖) := by
        rw [← Finset.sum_mul]; gcongr
    _ = _ := by ring

lemma exists_dotR_le (hΩ : IsBody Ω) : ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 ≤ ρ → ∀ k ∈ Qf Ω ρ,
    ∀ v : Fin d → ℝ, |dotR k v| ≤ r * ρ * ‖v‖ := by
  obtain ⟨r₀, r₁, hr₀, hr, _, hball⟩ := exists_balls_of_body hΩ.compact hΩ.convex hΩ.int hΩ.symm
  have hr1 : 0 < r₁ := hr₀.trans_le hr
  refine ⟨d * r₁ + 1, by positivity, fun ρ hρ k hk v => ?_⟩
  obtain ⟨w, hw, hwk⟩ := (mem_Qf hΩ).1 hk
  have hw1 : ‖w‖ ≤ r₁ := mem_closedBall_zero_iff.1 (hball hw)
  have h1 : ∀ a, |(k a : ℝ) * v a| ≤ r₁ * ρ * ‖v‖ := fun a => by
    have h2 : (k a : ℝ) = ρ * w a := (congrFun hwk a).symm
    rw [abs_mul, h2, abs_mul, abs_of_nonneg hρ, mul_comm r₁]
    gcongr
    · exact (norm_le_pi_norm w a).trans hw1
    · exact norm_le_pi_norm v a
  calc |dotR k v| ≤ ∑ a, |(k a : ℝ) * v a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a : Fin d, r₁ * ρ * ‖v‖ := Finset.sum_le_sum fun a _ => h1 a
    _ = d * r₁ * ρ * ‖v‖ := by simp; ring
    _ ≤ _ := by
      have : 0 ≤ ρ * ‖v‖ := by positivity
      nlinarith

/-- Lemma 4 along a line through `y₀`. -/
lemma line_sublevel (hΩ : IsBody Ω) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ρ s : ℝ, 0 < s → 1 ≤ ρ * s →
      ∀ (f : HQ (Qf Ω ρ)) (y₀ : Tor d), ‖f‖ ≤ 1 → ev f y₀ ≠ 0 → ∀ τ ∈ Ioo (0 : ℝ) 1,
      ∀ v : Fin d → ℝ, ‖v‖ ≤ 2 * s →
        volume {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧
          ‖ev f (y₀ + coeT (x • v))‖ ^ 2 < τ * ‖ev f y₀‖ ^ 2} ≤
        ENNReal.ofReal (C * τ ^ (c / (ρ * s + Real.log (1 / ‖ev f y₀‖ ^ 2)))) := by
  obtain ⟨A, hA, hol⟩ := holomorphic_sublevel
  obtain ⟨r, hr, hdot⟩ := exists_dotR_le hΩ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl21 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (two_pos (α := ℝ))]
  set C₂ : ℝ := 1 + 16 * Real.pi * r with hC2
  have hC20 : 0 < C₂ := by have := Real.pi_pos; positivity
  refine ⟨Real.log 2 / (4 * C₂), 2 * A, by positivity, by linarith,
    fun ρ s hs hρs f y₀ hf hf0 τ hτ v hv => ?_⟩
  have hρ : 0 < ρ := by
    by_contra h; push Not at h; nlinarith
  have hQ : (Qf Ω ρ).Nonempty := ⟨0, zero_mem_Qf hΩ ρ⟩
  set W := ‖ev f y₀‖ with hW
  have hW0 : 0 < W := norm_pos_iff.2 hf0
  have hW1 : W ≤ 1 := (norm_ev_le hQ f y₀).trans hf
  set E := Real.exp (16 * Real.pi * r * (ρ * s)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by have := Real.pi_pos; positivity)
  set M₀ := 2 * E / W with hM0
  have hM2 : 2 ≤ M₀ := by
    rw [hM0, le_div_iff₀ hW0]; nlinarith
  have hM0' : 0 < M₀ := by linarith
  have hlogM : 0 < Real.log M₀ := Real.log_pos (by linarith)
  set Λ := Real.log (1 / W ^ 2) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.log_nonneg ((one_le_div (by positivity)).2 (pow_le_one₀ hW0.le hW1))
  have hlogle : Real.log M₀ ≤ C₂ * (ρ * s + Λ) := by
    have h1 : Real.log M₀ = Real.log 2 + 16 * Real.pi * r * (ρ * s) + Λ / 2 := by
      rw [hM0, Real.log_div (by positivity) hW0.ne', Real.log_mul (by norm_num) (by positivity),
        hE, Real.log_exp, hΛ, one_div, Real.log_inv, Real.log_pow]
      push_cast; ring
    have h2 : 0 ≤ 16 * Real.pi * r := by have := Real.pi_pos; positivity
    have h3 : 0 ≤ 16 * Real.pi * r * Λ := mul_nonneg h2 hΛ0
    rw [h1, hC2]
    nlinarith
  let g : ℂ → ℂ := fun z => lineF f y₀ v z / ev f y₀
  have hgd : Differentiable ℂ g := (differentiable_lineF f y₀ v).div_const _
  have hline0 : lineF f y₀ v 0 = ev f y₀ := by
    have h := lineF_ofReal f y₀ v 0
    have h1 : coeT ((0 : ℝ) • v) = 0 := by funext a; simp [coeT]
    rw [h1, add_zero] at h
    simpa using h
  have hg0 : ‖g 0‖ = 1 := by
    simp only [g, hline0]; rw [div_self hf0, norm_one]
  have hgM : ∀ z, ‖z‖ ≤ 4 → ‖g z‖ ≤ M₀ := fun z hz => by
    have h1 := norm_lineF_le hQ f y₀ v (D := r * ρ * (2 * s))
      (fun k hk => (hdot ρ hρ.le k hk v).trans (by gcongr)) z
    simp only [g]
    rw [norm_div, hM0]
    gcongr
    calc ‖lineF f y₀ v z‖ ≤ Real.exp (2 * Real.pi * (r * ρ * (2 * s)) * ‖z‖) * ‖f‖ := h1
      _ ≤ E * 1 := by
          have hπ := Real.pi_pos
          have h2 : 2 * Real.pi * (r * ρ * (2 * s)) * ‖z‖ ≤ 16 * Real.pi * r * (ρ * s) := by
            calc 2 * Real.pi * (r * ρ * (2 * s)) * ‖z‖ ≤ 2 * Real.pi * (r * ρ * (2 * s)) * 4 := by
                  gcongr
              _ = _ := by ring
          exact mul_le_mul (Real.exp_le_exp.2 h2) hf (norm_nonneg _) (Real.exp_pos _).le
      _ ≤ 2 * E := by linarith
  set lam := √τ * M₀ ^ 2 with hlam
  have hsτ : 0 < √τ := Real.sqrt_pos.2 hτ.1
  have hlam0 : 0 < lam := by positivity
  have h := hol g M₀ lam hgd hg0 hM2 hgM hlam0
  have hset : {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ‖ev f (y₀ + coeT (x • v))‖ ^ 2 < τ * W ^ 2} ⊆
      {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ ‖g x‖ < lam * (M₀ ^ 2)⁻¹} := by
    rintro x ⟨hx, hlt⟩
    refine ⟨hx, ?_⟩
    have h1 : lam * (M₀ ^ 2)⁻¹ = √τ := by rw [hlam]; field_simp
    rw [h1]
    simp only [g]
    rw [lineF_ofReal, norm_div, div_lt_iff₀ hW0]
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt hτ.1.le]; exact hlt
  refine (measure_mono hset).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have hA0 : 0 < A := by linarith
  have h1 : lam ^ (Real.log 2 / (2 * Real.log M₀)) =
      2 * τ ^ (Real.log 2 / (4 * Real.log M₀)) := by
    rw [hlam, Real.mul_rpow hsτ.le (by positivity), Real.sqrt_eq_rpow, ← Real.rpow_mul hτ.1.le,
      ← Real.rpow_natCast M₀ 2, ← Real.rpow_mul hM0'.le, mul_comm]
    congr 1
    · have h2 : ((2 : ℕ) : ℝ) * (Real.log 2 / (2 * Real.log M₀)) = Real.log 2 / Real.log M₀ := by
        push_cast; field_simp
      rw [h2, Real.rpow_def_of_pos hM0', mul_div_cancel₀ _ hlogM.ne', Real.exp_log two_pos]
    · congr 1; field_simp; norm_num
  rw [h1]
  have h3 : Real.log 2 / (4 * C₂) / (ρ * s + Λ) ≤ Real.log 2 / (4 * Real.log M₀) := by
    have h5 : 4 * Real.log M₀ ≤ 4 * C₂ * (ρ * s + Λ) := by rw [mul_assoc]; gcongr
    rw [div_div]
    exact div_le_div_of_nonneg_left hl2.le (by positivity) h5
  have h4 := Real.rpow_le_rpow_of_exponent_ge hτ.1 hτ.2.le h3
  calc A * (2 * τ ^ (Real.log 2 / (4 * Real.log M₀)))
      ≤ A * (2 * τ ^ (Real.log 2 / (4 * C₂) / (ρ * s + Λ))) := by gcongr
    _ = _ := by ring

end Sublevel

open Sublevel

/-- **Lemma 5.** On a cube of side `s` (rescaled side `ρ s ≥ 1`) the residual is rarely much smaller
than at a given point of the cube. -/
theorem sublevel (hΩ : IsBody Ω) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ρ s : ℝ, 0 < s → s ≤ 1 → 1 ≤ ρ * s →
      ∀ (T : Set (Tor d)) (b y₀ : Tor d), y₀ ∈ Metric.closedBall b (s / 2) →
        0 < wT (Qf Ω ρ) T y₀ → ∀ τ ∈ Ioo (0 : ℝ) 1,
          volume.real {y | y ∈ Metric.closedBall b (s / 2) ∧
              wT (Qf Ω ρ) T y < τ * wT (Qf Ω ρ) T y₀} ≤
            C * s ^ d * τ ^ (c / (ρ * s + Real.log (1 / wT (Qf Ω ρ) T y₀))) := by
  obtain ⟨c, C, hc, hC, hline⟩ := line_sublevel hΩ
  refine ⟨c, 2 * C * 4 ^ d, hc, by positivity, fun ρ s hs hs1 hρs T b y₀ hy₀ hW τ hτ => ?_⟩
  set Q := Qf Ω ρ with hQdef
  set W := wT Q T y₀ with hWdef
  obtain ⟨f, hf0, hf1, hfy⟩ := exists_extremal_ev Q T y₀
  have hfW : ‖ev f y₀‖ ^ 2 = W := by
    rw [hfy, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hW.le]
  have hfne : ev f y₀ ≠ 0 := by
    intro h; rw [h, norm_zero, zero_pow two_ne_zero] at hfW; exact hW.ne hfW
  set β : ℝ := C * τ ^ (c / (ρ * s + Real.log (1 / W))) with hβ
  have hβ0 : 0 ≤ β := by have := hτ.1; positivity
  let E : Set (Tor d) := {u | ‖u‖ ≤ s ∧ ‖ev f (y₀ + u)‖ ^ 2 < τ * W}
  have hEc : Continuous fun u : Tor d => ‖ev f (y₀ + u)‖ ^ 2 :=
    ((continuous_ev f).comp (continuous_const.add continuous_id)).norm.pow 2
  have hEm : MeasurableSet E :=
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_lt hEc.measurable measurable_const)
  have hEvol : volume E ≤ 2 * (ENNReal.ofReal β * ENNReal.ofReal ((4 * s) ^ d)) := by
    refine (volume_le_lift hEm hs.le fun u hu => hu.1).trans ?_
    refine volume_le_of_rays ?_ hs.le (fun v hv => mem_closedBall_zero_iff.2 hv.1) fun v hv => ?_
    · exact (measurableSet_le continuous_norm.measurable measurable_const).inter
        (continuous_coeT.measurable hEm)
    · have h := hline ρ s hs hρs f y₀ hf1 hfne τ hτ v hv
      rw [hfW] at h
      refine le_trans (measure_mono ?_) h
      rintro x ⟨hx, hx2⟩
      exact ⟨hx, hx2.2.2⟩
  have hsub : {y | y ∈ Metric.closedBall b (s / 2) ∧ wT Q T y < τ * W} ⊆
      (fun u => y₀ + u) '' E := by
    rintro y ⟨hy, hyW⟩
    refine ⟨y - y₀, ⟨?_, ?_⟩, by simp⟩
    · rw [← dist_eq_norm]
      calc dist y y₀ ≤ dist y b + dist y₀ b := dist_triangle_right _ _ _
        _ ≤ s / 2 + s / 2 := add_le_add hy hy₀
        _ = s := by ring
    · have h1 := norm_ev_sq_le hf0 y
      have h2 : ‖f‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hf1
      have h3 := wT_nonneg Q T y
      rw [add_sub_cancel]
      nlinarith
  have himg : volume ((fun u => y₀ + u) '' E) = volume E := by
    rw [image_add_left, measure_preimage_add]
  have hfinal : volume {y | y ∈ Metric.closedBall b (s / 2) ∧ wT Q T y < τ * W} ≤
      ENNReal.ofReal (2 * (β * (4 * s) ^ d)) := by
    refine (measure_mono hsub).trans (himg.trans_le (hEvol.trans_eq ?_))
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul hβ0, ENNReal.ofReal_ofNat]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top hfinal).trans_eq ?_
  rw [ENNReal.toReal_ofReal (by positivity), hβ, mul_pow]
  ring

end

end RandomNodeTrigonometricInterpolationHasSecond
