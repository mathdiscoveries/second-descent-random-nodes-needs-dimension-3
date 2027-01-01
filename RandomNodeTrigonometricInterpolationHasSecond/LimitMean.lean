/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.KernelLimit
public import RandomNodeTrigonometricInterpolationHasSecond.LocalReduction
public import RandomNodeTrigonometricInterpolationHasSecond.LimitMeas

/-!
# The mean of the limiting residual (Section 11)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

/-- The regime of a proportional number of nodes, for a sequence of scales. -/
structure NodeRegime (Ω : Set (Fin d → ℝ)) (γ : ℝ) (ρ : ℕ → ℝ) (n : ℕ → ℕ) : Prop where
  top : Tendsto ρ atTop atTop
  ratio : Tendsto (fun j => (pc Ω (ρ j) : ℝ) / n j) atTop (𝓝 γ)

namespace LimitMean

instance isProb_Tor (d : ℕ) : IsProbabilityMeasure (volume : Measure (Tor d)) :=
  ⟨volume_torus_univ_eq_one d⟩

instance isProb_nodes (d m : ℕ) : IsProbabilityMeasure (volume : Measure (Fin m → Tor d)) :=
  ⟨volume_nodes_univ_eq_one m d⟩

instance isProb_Smp (d m : ℕ) : IsProbabilityMeasure (volume : Measure (Smp d m)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.prod volume volume))

lemma coe_pppIntensity {γ : ℝ} (hγ : 0 < γ) :
    (pppIntensity Ω γ : ℝ) = (volume Ω).toReal / γ :=
  Real.coe_toNNReal _ (by positivity)

lemma tendsto_count_div (hΩ : IsBody Ω) {γ : ℝ} (hγ : 0 < γ) {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (h : NodeRegime Ω γ ρ m) :
    Tendsto (fun j => (m j : ℝ) / ρ j ^ d) atTop (𝓝 (pppIntensity Ω γ : ℝ)) := by
  rw [coe_pppIntensity hγ]
  refine ((KernelLimit.tendsto_pc_div hΩ h.top).div h.ratio hγ.ne').congr fun j => ?_
  have h1 : (pc Ω (ρ j) : ℝ) ≠ 0 := by exact_mod_cast (pc_pos hΩ _).ne'
  rw [Pi.div_apply, div_div_div_cancel_left' _ _ h1]

lemma tendsto_count_pc {γ : ℝ} {ρ : ℕ → ℝ} {m : ℕ → ℕ} (hγ : 0 < γ) (h : NodeRegime Ω γ ρ m) :
    Tendsto (fun j => 1 - (m j : ℝ) / pc Ω (ρ j)) atTop (𝓝 (1 - 1 / γ)) := by
  refine tendsto_const_nhds.sub ?_
  rw [one_div]
  exact (h.ratio.inv₀ hγ.ne').congr fun j => inv_div _ _

/-- Numbers of nodes with a given limiting ratio exist for every sequence of scales. -/
lemma exists_nodeRegime (hΩ : IsBody Ω) {γ : ℝ} (hγ : 0 < γ) {ρ : ℕ → ℝ}
    (hρ : Tendsto ρ atTop atTop) (hd : 1 ≤ d) : ∃ m : ℕ → ℕ, NodeRegime Ω γ ρ m := by
  have hv := KernelLimit.volR_pos hΩ
  refine ⟨fun j => ⌊(volume Ω).toReal / γ * ρ j ^ d⌋₊, hρ, ?_⟩
  have h1 : Tendsto (fun j => ρ j ^ d) atTop atTop :=
    (tendsto_pow_atTop (by omega)).comp hρ
  have h2 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := (volume Ω).toReal / γ)
    (by positivity)).comp h1
  have h3 := (KernelLimit.tendsto_pc_div hΩ hρ).div h2 (by positivity)
  rw [div_div_cancel₀ hv.ne'] at h3
  refine h3.congr' ?_
  filter_upwards [hρ.eventually_gt_atTop 0] with j hj
  simp only [Pi.div_apply, Function.comp_apply]
  rw [div_div_div_cancel_right₀ (by positivity)]

lemma exists_bound {φ : ℝ → ℝ} (hφ : Continuous φ) : ∃ M : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, |φ t| ≤ M :=
  isCompact_Icc.exists_bound_of_continuousOn hφ.continuousOn

lemma wT_mem_Icc (Q : Finset (Fin d → ℤ)) (S : Set (Tor d)) (y : Tor d) :
    wT Q S y ∈ Icc (0 : ℝ) 1 := ⟨wT_nonneg _ _ _, wT_le_one _ _ _⟩

lemma integrable_comp_Icc {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {φ : ℝ → ℝ} (hφ : Continuous φ) {f : X → ℝ} (hf : Measurable f)
    (h : ∀ x, f x ∈ Icc (0 : ℝ) 1) : Integrable (fun x => φ (f x)) μ := by
  obtain ⟨M, hM⟩ := exists_bound hφ
  exact Integrable.of_bound (hφ.measurable.comp hf).aestronglyMeasurable M
    (ae_of_all _ fun x => hM _ (h x))

lemma measurable_wT_Smp (Q : Finset (Fin d → ℤ)) (m : ℕ) (c : Tor d) :
    Measurable fun z : Smp d m => wT Q (range z.1) (z.2 + c) :=
  measurable_wT_range (fun i => (continuous_apply i).comp continuous_fst)
    (continuous_snd.add continuous_const)

/-! ## (11.1) -/

/-- **(11.1)** Convergence in law of the residual of the nodes in a fixed rescaled box. -/
lemma local_limit (hd : 1 ≤ d) (hΩ : IsBody Ω) {lam : ℝ≥0} {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (hρ : Tendsto ρ atTop atTop) (hm : Tendsto (fun j => (m j : ℝ) / ρ j ^ d) atTop (𝓝 (lam : ℝ)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (L : ℕ) (x : Fin d → ℝ) :
    Tendsto (fun j => ∫ z : Smp d (m j), φ (wT (Qf Ω (ρ j)) (selR (ρ j) L (range z.1) z.2)
      (z.2 + fun a => ((x a / ρ j : ℝ) : UnitAddCircle)))) atTop
      (𝓝 (∫ ω, φ (wP Ω (pppPoints ω ∩ boxS d L) x) ∂(pppMeasure d lam))) := by
  obtain ⟨M, hM⟩ := exists_bound hφ
  let pr : ℕ → (Fin d → ℝ) → Tor d := fun j u a => ((u a / ρ j : ℝ) : UnitAddCircle)
  have hpr : ∀ j, Continuous (pr j) := fun j => continuous_pi fun a =>
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_apply a).div_const _)
  let f : ∀ j, Smp d (m j) → ℝ := fun j z =>
    φ (wT (Qf Ω (ρ j)) (selR (ρ j) L (range z.1) z.2) (z.2 + pr j x))
  have hfi : ∀ j, Integrable (f j) := fun j =>
    integrable_comp_Icc hφ (measurable_wT_selR _ _ _ _ _) fun _ => wT_mem_Icc _ _ _
  have hin : ∀ y : Tor d, Tendsto (fun j => ∫ u : Fin (m j) → Tor d, f j (u, y)) atTop
      (𝓝 (∫ ω, φ (wP Ω (pppPoints ω ∩ boxS d L) x) ∂(pppMeasure d lam))) := by
    intro y
    have h := poisson_limit hd L hρ hm
      (Ψ := fun j T => φ (wT (Qf Ω (ρ j)) (pr j '' T) (pr j x)))
      (Ψ' := fun T => φ (wP Ω T x)) (M := M) (fun j T => hM _ (wT_mem_Icc _ _ _))
      (fun j k => ?_) (fun k => hφ.measurable.comp (measurable_wP_range hΩ x k)) (fun k => ?_) y
    · refine h.congr' ?_
      filter_upwards [hρ.eventually_ne_atTop 0] with j hj
      exact integral_congr_ae (ae_of_all _ fun u => congrArg φ (wT_cfg _ hj L (range u) y _))
    · refine hφ.measurable.comp ?_
      simp_rw [← range_comp]
      exact measurable_wT_range (x := fun (u : Fin k → Fin d → ℝ) i => pr j (u i))
        (fun i => (hpr j).comp (continuous_apply i)) continuous_const
    · filter_upwards [ae_injective hd k] with u hu
      simp_rw [← range_comp]
      exact (hφ.tendsto _).comp (tendsto_wT hΩ hu x hρ)
  have hout : Tendsto (fun j => ∫ y : Tor d, ∫ u : Fin (m j) → Tor d, f j (u, y)) atTop
      (𝓝 (∫ _ : Tor d, ∫ ω, φ (wP Ω (pppPoints ω ∩ boxS d L) x) ∂(pppMeasure d lam))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun j => (hfi j).integral_prod_right.aestronglyMeasurable) (integrable_const M)
      (fun j => ae_of_all _ fun y => ?_) (ae_of_all _ hin)
    refine (norm_integral_le_of_norm_le_const (C := M)
      (ae_of_all _ fun u => hM _ (wT_mem_Icc _ _ _))).trans_eq ?_
    simp
  rw [integral_const, probReal_univ, one_smul] at hout
  exact hout.congr fun j => (integral_prod_symm (f j) (hfi j)).symm

lemma local_limit_zero (hd : 1 ≤ d) (hΩ : IsBody Ω) {lam : ℝ≥0} {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (hρ : Tendsto ρ atTop atTop) (hm : Tendsto (fun j => (m j : ℝ) / ρ j ^ d) atTop (𝓝 (lam : ℝ)))
    {φ : ℝ → ℝ} (hφ : Continuous φ) (L : ℕ) :
    Tendsto (fun j => ∫ z : Smp d (m j), φ (wT (Qf Ω (ρ j)) (selR (ρ j) L (range z.1) z.2) z.2))
      atTop (𝓝 (∫ ω, φ (wP Ω (pppPoints ω ∩ boxS d L) 0) ∂(pppMeasure d lam))) := by
  refine (local_limit hd hΩ hρ hm hφ L 0).congr fun j => ?_
  have h : (fun a : Fin d => (((0 : Fin d → ℝ) a / ρ j : ℝ) : UnitAddCircle)) = 0 := by
    ext a; simp
  simp only [h, add_zero]

/-- Dominated convergence as the box grows. -/
lemma tendsto_integral_boxS (hΩ : IsBody Ω) (lam : ℝ≥0) {φ : ℝ → ℝ} (hφ : Continuous φ)
    (x : Fin d → ℝ) :
    Tendsto (fun L => ∫ ω, φ (wP Ω (pppPoints ω ∩ boxS d L) x) ∂(pppMeasure d lam)) atTop
      (𝓝 (∫ ω, φ (wP Ω (pppPoints ω) x) ∂(pppMeasure d lam))) := by
  obtain ⟨M, hM⟩ := exists_bound hφ
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun L => (hφ.measurable.comp
      (measurable_wP_ppp_inter hΩ x (measurableSet_boxS d L))).aestronglyMeasurable)
    (integrable_const M) (fun L => ae_of_all _ fun ω => hM _ (wP_mem_Icc hΩ _ _))
    (ae_of_all _ fun ω => (hφ.tendsto _).comp (tendsto_wP_boxS Ω _ x))

/-! ## The mean for finitely many nodes -/

lemma integral_wT_Smp_ge (hΩ : IsBody Ω) (ρ : ℝ) (m : ℕ) (c : Tor d) :
    1 - (m : ℝ) / pc Ω ρ ≤ ∫ z : Smp d m, wT (Qf Ω ρ) (range z.1) (z.2 + c) := by
  have hi : Integrable fun z : Smp d m => wT (Qf Ω ρ) (range z.1) (z.2 + c) :=
    integrable_comp_Icc continuous_id (measurable_wT_Smp _ _ _) fun _ => wT_mem_Icc _ _ _
  have hQ : (Qf Ω ρ).Nonempty := ⟨0, zero_mem_Qf hΩ ρ⟩
  have hp : (0 : ℝ) < pc Ω ρ := Nat.cast_pos.2 (pc_pos hΩ ρ)
  have h1 : ∀ u : Fin m → Tor d,
      1 - (m : ℝ) / pc Ω ρ ≤ ∫ y, wT (Qf Ω ρ) (range u) (y + c) := fun u => by
    rw [integral_add_right_eq_self (fun y => wT (Qf Ω ρ) (range u) y) c]
    have h2 := one_sub_le_integral_wT hQ (Finset.univ.image u)
    rw [Finset.coe_image, Finset.coe_univ, image_univ] at h2
    refine le_trans ?_ h2
    have h3 : ((Finset.univ.image u).card : ℝ) ≤ m := by
      exact_mod_cast Finset.card_image_le.trans_eq (Finset.card_fin m)
    change _ ≤ 1 - _ / (pc Ω ρ : ℝ)
    gcongr
  calc 1 - (m : ℝ) / pc Ω ρ = ∫ _ : Fin m → Tor d, (1 - (m : ℝ) / pc Ω ρ) := by
        rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ u : Fin m → Tor d, ∫ y, wT (Qf Ω ρ) (range u) (y + c) :=
        integral_mono (integrable_const _) hi.integral_prod_left h1
    _ = _ := (integral_prod _ hi).symm

lemma finrank_span_kv (hΩ : IsBody Ω) (ρ : ℝ) {m : ℕ} (u : Fin m → Tor d)
    (h : (gram Ω ρ u).det ≠ 0) :
    Module.finrank ℂ (Submodule.span ℂ (kv (Qf Ω ρ) '' range u)) = m := by
  have h1 : gram Ω ρ u = (pc Ω ρ : ℂ) • Matrix.gram ℂ fun i => kv (Qf Ω ρ) (u i) := by
    ext i j
    rw [gram_apply_eq hΩ, Matrix.smul_apply, Matrix.gram_apply, smul_eq_mul]
  rw [h1, Matrix.det_smul] at h
  have h2 := Matrix.linearIndependent_of_det_gram_ne_zero (right_ne_zero_of_mul h)
  have h3 := finrank_span_eq_card h2
  rw [Fintype.card_fin] at h3
  rw [← range_comp]
  exact h3

/-- Upper bound from (F2) via almost-sure linear independence of evaluations at `m ≤ p` nodes. -/
lemma integral_wT_Smp_le (hΩ : IsBody Ω) (ρ : ℝ) {m : ℕ} (hm : m ≤ pc Ω ρ) :
    ∫ z : Smp d m, wT (Qf Ω ρ) (range z.1) z.2 ≤ 1 - (m : ℝ) / pc Ω ρ := by
  have hi : Integrable fun z : Smp d m => wT (Qf Ω ρ) (range z.1) z.2 := by
    have h := integrable_comp_Icc (μ := volume) continuous_id
      (measurable_wT_Smp (Qf Ω ρ) m (0 : Tor d)) fun _ => wT_mem_Icc _ _ _
    simpa only [add_zero, id] using h
  have hp : (0 : ℝ) < pc Ω ρ := Nat.cast_pos.2 (pc_pos hΩ ρ)
  have h1 : ∀ᵐ u : Fin m → Tor d,
      ∫ y, wT (Qf Ω ρ) (range u) y = 1 - (m : ℝ) / pc Ω ρ := by
    filter_upwards [ae_gram_det_ne_zero hΩ ρ hm] with u hu
    have h2 := finrank_van_add (Q := Qf Ω ρ) (range u)
    rw [finrank_span_kv hΩ ρ u hu] at h2
    have h3 : (m : ℝ) + Module.finrank ℂ (van (kv (Qf Ω ρ) '' range u)) = pc Ω ρ := by
      exact_mod_cast h2
    rw [integral_wT]
    change _ / (pc Ω ρ : ℝ) = _
    rw [eq_sub_iff_add_eq, ← add_div, add_comm, h3, div_self hp.ne']
  refine ((integral_prod _ hi).trans ((integral_congr_ae h1).trans ?_)).le
  rw [integral_const, probReal_univ, one_smul]

/-! ## The upper bound of Lemma 18 -/

lemma abs_repC (t : UnitAddCircle) : |repC t| = ‖t‖ := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have h : repC t ∈ Ico (-(1 / 2) : ℝ) (-(1 / 2) + 1) :=
    (AddCircle.equivIco (1 : ℝ) (-(1 / 2)) t).2
  have h1 : |repC t| ≤ |(1 : ℝ)| / 2 := by
    rw [abs_one, abs_le]; constructor <;> linarith [h.1, h.2]
  rw [← (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2 h1, coe_repC]

lemma near_subset_selR {ρ δ : ℝ} (hρ : 0 < ρ) {L : ℕ} (h : ρ * δ ≤ L) (S : Set (Tor d))
    (y : Tor d) : {x | x ∈ S ∧ ‖x - y‖ < δ} ⊆ selR ρ L S y := by
  rintro x ⟨hx, hd⟩
  refine ⟨hx, fun a => ?_⟩
  have h1 : |repC ((x - y) a)| < δ := by
    rw [abs_repC]; exact (norm_le_pi_norm (x - y) a).trans_lt hd
  have h2 := abs_lt.1 h1
  have h3 : ρ * repC ((x - y) a) < ρ * δ := mul_lt_mul_of_pos_left h2.2 hρ
  have h4 : ρ * -δ < ρ * repC ((x - y) a) := mul_lt_mul_of_pos_left h2.1 hρ
  exact ⟨by simp only [liftR]; linarith, by simp only [liftR]; linarith⟩

lemma integral_ge_of_bad {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hf0 : ∀ x, 0 ≤ f x)
    (hg1 : ∀ x, g x ≤ 1) {e : ℝ} (he : 0 ≤ e) {B : Set X} (hB : ∀ x, x ∉ B → g x - e ≤ f x)
    (hBe : μ.real B ≤ e) : ∫ x, g x ∂μ - 2 * e ≤ ∫ x, f x ∂μ := by
  let T := toMeasurable μ B
  have hT : MeasurableSet T := measurableSet_toMeasurable μ B
  have hTi : Integrable (T.indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const (1 : ℝ)).indicator hT
  have h1 : ∫ x, (g x - e - T.indicator (fun _ => (1 : ℝ)) x) ∂μ ≤ ∫ x, f x ∂μ := by
    refine integral_mono ((hg.sub (integrable_const e)).sub hTi) hf fun x => ?_
    by_cases hx : x ∈ T
    · simp only [indicator_of_mem hx]
      linarith [hf0 x, hg1 x]
    · simp only [indicator_of_notMem hx, sub_zero]
      exact hB x fun h => hx (subset_toMeasurable μ B h)
  have h2 : ∫ x, T.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real B := by
    rw [integral_indicator hT, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      measure_toMeasurable, Measure.real]
  have h3 := integral_sub (μ := μ) (f := fun x => g x - e) (g := T.indicator fun _ => (1 : ℝ))
    (hg.sub (integrable_const e)) hTi
  have h4 := integral_sub (μ := μ) (f := g) (g := fun _ => e) hg (integrable_const e)
  rw [integral_const, probReal_univ, one_smul] at h4
  rw [h3, h4, h2] at h1
  linarith

/-- The comparison of Lemma 18 for one box: a localisation error `e` costs `2 e`. -/
lemma mean_box_le (hd : 1 ≤ d) (hΩ : IsBody Ω) {γ C ε e : ℝ} (hγ : 1 < γ) (hε : 0 < ε)
    (hε1 : ε < 1) (hC0 : 0 < C) (hCε : C * ε < 1) {L : ℕ} (hL : 1 ≤ L) (he : 0 ≤ e)
    (hloc : ∀ j m : ℕ, (m : ℝ) ≤ pc Ω (L * (j + 1 : ℕ)) / γ →
      volume.real {z : Smp d m | wT (Qf Ω (L * (j + 1 : ℕ))) (range z.1) z.2 <
        (1 - C * ε) * wT (Qf Ω ((1 - ε) * (L * (j + 1 : ℕ))))
          {x | x ∈ range z.1 ∧ ‖x - z.2‖ < 1 / 2 / (j + 1 : ℕ)} z.2 - e} ≤ e) :
    (1 - C * ε) * ∫ ω, wP Ω (pppPoints ω ∩ boxS d L) 0 ∂(pppMeasure d (pppIntensity Ω γ)) -
      2 * e ≤ 1 - (1 - ε) ^ d / γ := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have h1ε : 0 < 1 - ε := by linarith
  let ρ : ℕ → ℝ := fun j => L * (j + 1 : ℕ)
  have hρ0 : ∀ j, 0 < ρ j := fun j => by positivity
  have hρ : Tendsto ρ atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).const_mul_atTop hL0
  have hpow : (1 - ε) ^ d < 1 := pow_lt_one₀ h1ε.le (by linarith) (by omega)
  have hpow0 : 0 < (1 - ε) ^ d := by positivity
  have hγ0 : 0 < γ := by linarith
  have hγ' : γ < γ / (1 - ε) ^ d := by rw [lt_div_iff₀ hpow0]; nlinarith
  have hγ'0 : 0 < γ / (1 - ε) ^ d := by positivity
  obtain ⟨m, hm⟩ := exists_nodeRegime hΩ hγ'0 hρ hd
  have hρ' : Tendsto (fun j => (1 - ε) * ρ j) atTop atTop := hρ.const_mul_atTop h1ε
  have hm' : Tendsto (fun j => (m j : ℝ) / ((1 - ε) * ρ j) ^ d) atTop
      (𝓝 (pppIntensity Ω γ : ℝ)) := by
    have h := (tendsto_count_div hΩ hγ'0 hm).div_const ((1 - ε) ^ d)
    rw [coe_pppIntensity hγ'0] at h
    rw [coe_pppIntensity hγ0]
    refine (h.congr fun j => ?_).trans_eq ?_
    · rw [mul_pow (1 - ε) (ρ j) d, div_div, mul_comm (ρ j ^ d)]
    · congr 1; field_simp
  have hlim1 := ((local_limit_zero hd hΩ hρ' hm' continuous_id L).const_mul (1 - C * ε)).sub_const
    (2 * e)
  have hlim2 := tendsto_count_pc hγ'0 hm
  have h3 : 1 / (γ / (1 - ε) ^ d) = (1 - ε) ^ d / γ := one_div_div _ _
  rw [h3] at hlim2
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [hm.ratio.eventually_const_lt hγ'] with j hj
  have hmpos : (0 : ℝ) < m j := by
    rcases (Nat.cast_nonneg (α := ℝ) (m j)).eq_or_lt with h | h
    · rw [← h, div_zero] at hj; linarith
    · exact h
  have hmle : (m j : ℝ) ≤ pc Ω (ρ j) / γ := by
    rw [lt_div_iff₀ hmpos] at hj
    rw [le_div_iff₀ hγ0]; linarith
  have hmle' : m j ≤ pc Ω (ρ j) := by
    have : (m j : ℝ) ≤ pc Ω (ρ j) := hmle.trans (div_le_self (Nat.cast_nonneg _) hγ.le)
    exact_mod_cast this
  refine le_trans ?_ (integral_wT_Smp_le hΩ (ρ j) hmle')
  have hm1 := measurable_wT_selR (Qf Ω ((1 - ε) * ρ j)) ((1 - ε) * ρ j) L (m j) 0
  have hm2 := measurable_wT_Smp (Qf Ω (ρ j)) (m j) (0 : Tor d)
  simp only [add_zero] at hm1 hm2
  have hi1 := integrable_comp_Icc (μ := volume) continuous_id hm1 fun _ => wT_mem_Icc _ _ _
  have hi2 := integrable_comp_Icc (μ := volume) continuous_id hm2 fun _ => wT_mem_Icc _ _ _
  rw [← integral_const_mul]
  refine integral_ge_of_bad hi2 (hi1.const_mul (1 - C * ε)) (fun z => wT_nonneg _ _ _)
    (fun z => ?_) he (fun z hz => ?_) (hloc j (m j) hmle)
  · have h4 := wT_mem_Icc (Qf Ω ((1 - ε) * ρ j)) (selR ((1 - ε) * ρ j) L (range z.1) z.2) z.2
    simp only [id]
    nlinarith [h4.1, h4.2, mul_pos hC0 hε]
  · rw [mem_ofPred_eq, not_lt] at hz
    refine le_trans ?_ hz
    simp only [id]
    have h6 : (1 - ε) * ρ j * (1 / 2 / (j + 1 : ℕ)) ≤ L := by
      have h7 : (1 - ε) * ρ j * (1 / 2 / (j + 1 : ℕ)) = (1 - ε) * L / 2 := by
        simp only [ρ]; field_simp
      rw [h7]; nlinarith
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left
      (wT_anti (near_subset_selR (mul_pos h1ε (hρ0 j)) h6 _ _) _) (by linarith)) _

end LimitMean

open LimitMean

/-- The residual at a further point `x`, a lower bound for its mean. -/
theorem mean_wP_ge (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) (x : Fin d → ℝ) :
    1 - 1 / γ ≤ ∫ ω, wP Ω (pppPoints ω) x ∂(pppMeasure d (pppIntensity Ω γ)) := by
  have hγ0 : 0 < γ := by linarith
  refine ge_of_tendsto' (tendsto_integral_boxS hΩ _ continuous_id x) fun L => ?_
  have hρ : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨m, hm⟩ := exists_nodeRegime hΩ hγ0 hρ (by omega)
  refine le_of_tendsto_of_tendsto' (tendsto_count_pc hγ0 hm)
    (local_limit (by omega) hΩ hρ (tendsto_count_div hΩ hγ0 hm) continuous_id L x) fun j => ?_
  refine (integral_wT_Smp_ge hΩ _ (m j) _).trans (integral_mono
    (integrable_comp_Icc continuous_id (measurable_wT_Smp _ _ _) fun _ => wT_mem_Icc _ _ _)
    (integrable_comp_Icc continuous_id (measurable_wT_selR _ _ _ _ _) fun _ => wT_mem_Icc _ _ _)
    fun z => wT_anti (fun _ h => h.1) _)

/-- **Lemma 18.** `E w_γ = 1 - 1/γ`. -/
theorem mean_wP (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) :
    ∫ ω, wP Ω (pppPoints ω) 0 ∂(pppMeasure d (pppIntensity Ω γ)) = 1 - 1 / γ := by
  refine le_antisymm ?_ (mean_wP_ge hd hΩ hγ 0)
  set E := ∫ ω, wP Ω (pppPoints ω) 0 ∂(pppMeasure d (pppIntensity Ω γ)) with hE
  obtain ⟨C, ε₁, c₃, hC, hε₁, hε₁', hc₃, hloc⟩ := localise_big hd hΩ hγ
  have key : ∀ ε, 0 < ε → ε ≤ ε₁ → C * ε < 1 → (1 - C * ε) * E ≤ 1 - (1 - ε) ^ d / γ := by
    intro ε hε hε2 hCε
    obtain ⟨ℓ₀, hℓ₀, h⟩ := hloc ε hε hε2
    have hlim : Tendsto (fun L : ℕ => (1 - C * ε) * E - 2 * Real.exp (-(c₃ * ε) * L)) atTop
        (𝓝 ((1 - C * ε) * E - 2 * 0)) := by
      refine tendsto_const_nhds.sub (Tendsto.const_mul 2 (Real.tendsto_exp_atBot.comp ?_))
      exact tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (by nlinarith [mul_pos hc₃ hε])
    rw [mul_zero, sub_zero] at hlim
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop ⌈ℓ₀⌉₊] with L hL
    have hL' : ℓ₀ ≤ L := Nat.ceil_le.1 hL
    have hL1 : 1 ≤ L := by exact_mod_cast hℓ₀.trans hL'
    refine le_trans ?_ (mean_box_le (by omega) hΩ hγ hε (by linarith) hC hCε hL1
      (Real.exp_nonneg (-(c₃ * ε) * L)) fun j m hm => ?_)
    · have h1 : E ≤ ∫ ω, wP Ω (pppPoints ω ∩ boxS d L) 0 ∂(pppMeasure d (pppIntensity Ω γ)) :=
        integral_mono
          (integrable_comp_Icc continuous_id (measurable_wP_ppp hΩ 0) fun _ => wP_mem_Icc hΩ _ _)
          (integrable_comp_Icc continuous_id
            (measurable_wP_ppp_inter hΩ 0 (measurableSet_boxS d L)) fun _ => wP_mem_Icc hΩ _ _)
          fun ω => wP_anti inter_subset_left 0
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hCε.le)
      linarith
    · have h1 := h (j + 1) (L * (j + 1 : ℕ)) (by omega)
        (mul_le_mul_of_nonneg_right hL' (Nat.cast_nonneg _)) m hm
      have h2 : (L * (j + 1 : ℕ) : ℝ) / (j + 1 : ℕ) = L := by field_simp
      rwa [h2] at h1
  have hlimL : Tendsto (fun ε : ℝ => (1 - C * ε) * E) (𝓝[>] 0) (𝓝 E) := by
    have h : Continuous fun ε : ℝ => (1 - C * ε) * E := by fun_prop
    have h1 := h.tendsto 0
    simp only [mul_zero, sub_zero, one_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hlimR : Tendsto (fun ε : ℝ => 1 - (1 - ε) ^ d / γ) (𝓝[>] 0) (𝓝 (1 - 1 / γ)) := by
    have h : Continuous fun ε : ℝ => 1 - (1 - ε) ^ d / γ := by fun_prop
    have h1 := h.tendsto 0
    simp only [sub_zero, one_pow] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hlimL hlimR ?_
  have hpos : 0 < min ε₁ (1 / (2 * C)) := by positivity
  filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
  refine key ε hε.1 (hε.2.le.trans (min_le_left _ _)) ?_
  have h1 : ε < 1 / (2 * C) := hε.2.trans_le (min_le_right _ _)
  rw [lt_div_iff₀ (by positivity)] at h1
  linarith

/-- **(11.2)** Nodes outside a large box have a small effect in the mean. The number of nodes may
be changed by a bounded amount, so it is only asked that `m / ρ^d → |Ω| / γ`. -/
theorem delta_small (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {η : ℝ} (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ (ρ : ℕ → ℝ) (m : ℕ → ℕ), NodeRegime Ω γ ρ m →
      ∀ᶠ j in atTop, ∫ z : Smp d (m j),
        (wT (Qf Ω (ρ j)) {x | x ∈ range z.1 ∧ liftR (ρ j) (x - z.2) ∈ boxS d L} z.2 -
          wT (Qf Ω (ρ j)) (range z.1) z.2) ≤ η := by
  have hγ0 : 0 < γ := by linarith
  have h1 := tendsto_integral_boxS hΩ (pppIntensity Ω γ) continuous_id 0
  simp only [id] at h1
  rw [mean_wP hd hΩ hγ] at h1
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (h1.eventually_lt_const (lt_add_of_pos_right _ hη))
  refine ⟨L₀, fun L hL ρ m h => ?_⟩
  have h2 := (local_limit_zero (by omega) hΩ h.top (tendsto_count_div hΩ hγ0 h) continuous_id
    L).sub (tendsto_count_pc hγ0 h)
  have h3 := hL₀ L hL
  filter_upwards [h2.eventually_lt_const (u := η) (by simp only [id]; linarith)] with j hj
  have hm1 := measurable_wT_selR (Qf Ω (ρ j)) (ρ j) L (m j) 0
  have hm2 := measurable_wT_Smp (Qf Ω (ρ j)) (m j) (0 : Tor d)
  have h4 := integral_wT_Smp_ge hΩ (ρ j) (m j) 0
  simp only [add_zero] at hm1 hm2 h4
  have hi1 := integrable_comp_Icc (μ := volume) continuous_id hm1 fun _ => wT_mem_Icc _ _ _
  have hi2 := integrable_comp_Icc (μ := volume) continuous_id hm2 fun _ => wT_mem_Icc _ _ _
  refine (integral_sub hi1 hi2).trans_le ?_
  simp only [id] at hj ⊢
  linarith

lemma LimitMean.exists_modulus {φ : ℝ → ℝ} (hφ : Continuous φ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, |φ a - φ b| ≤ η + C * |a - b| := by
  obtain ⟨M, hM⟩ := exists_bound hφ
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ.continuousOn) η hη
  refine ⟨2 * M / δ, by positivity, fun a ha b hb => ?_⟩
  by_cases hab : |a - b| < δ
  · have h1 := h a ha b hb hab
    rw [Real.dist_eq] at h1
    have : 0 ≤ 2 * M / δ * |a - b| := by positivity
    linarith
  · have h1 : |φ a - φ b| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM a ha, hM b hb])
    have h2 : 2 * M ≤ 2 * M / δ * |a - b| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left (not_lt.1 hab) (by positivity)
    linarith

/-- Convergence in law of the residual at a node. -/
theorem tendsto_law_wT (hd : 2 ≤ d) (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (h : NodeRegime Ω γ ρ m) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (fun j => ∫ z : Smp d (m j), φ (wT (Qf Ω (ρ j)) (range z.1) z.2)) atTop
      (𝓝 (∫ ω, φ (wP Ω (pppPoints ω) 0) ∂(pppMeasure d (pppIntensity Ω γ)))) := by
  have hγ0 : 0 < γ := by linarith
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  have hη : 0 < ε / 5 := by positivity
  obtain ⟨C, hC, hmod⟩ := exists_modulus hφ hη
  obtain ⟨L₀, hL₀⟩ := delta_small hd hΩ hγ (η := ε / 5 / (C + 1)) (by positivity)
  obtain ⟨L, hL1, hL2⟩ := ((tendsto_integral_boxS hΩ (pppIntensity Ω γ) hφ 0).eventually
    (Metric.ball_mem_nhds _ hη) |>.and (eventually_ge_atTop L₀)).exists
  have h1 := (local_limit_zero (by omega) hΩ h.top (tendsto_count_div hΩ hγ0 h) hφ L).eventually
    (Metric.ball_mem_nhds _ hη)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h1.and (hL₀ L hL2 ρ m h))
  refine ⟨N, fun j hj => ?_⟩
  obtain ⟨h2, h3⟩ := hN j hj.le
  have hm1 := measurable_wT_selR (Qf Ω (ρ j)) (ρ j) L (m j) 0
  have hm2 := measurable_wT_Smp (Qf Ω (ρ j)) (m j) (0 : Tor d)
  simp only [add_zero] at hm1 hm2
  have hi : ∀ {ψ : ℝ → ℝ}, Continuous ψ → Integrable (fun z : Smp d (m j) =>
      ψ (wT (Qf Ω (ρ j)) (selR (ρ j) L (range z.1) z.2) z.2)) ∧
      Integrable fun z : Smp d (m j) => ψ (wT (Qf Ω (ρ j)) (range z.1) z.2) := fun hψ =>
    ⟨integrable_comp_Icc hψ hm1 fun _ => wT_mem_Icc _ _ _,
      integrable_comp_Icc hψ hm2 fun _ => wT_mem_Icc _ _ _⟩
  have hdi : Integrable fun z : Smp d (m j) =>
      wT (Qf Ω (ρ j)) (selR (ρ j) L (range z.1) z.2) z.2 - wT (Qf Ω (ρ j)) (range z.1) z.2 :=
    (hi continuous_id).1.sub (hi continuous_id).2
  have h4 : |(∫ z : Smp d (m j), φ (wT (Qf Ω (ρ j)) (range z.1) z.2)) -
      ∫ z : Smp d (m j), φ (wT (Qf Ω (ρ j)) (selR (ρ j) L (range z.1) z.2) z.2)| ≤
      ε / 5 + C * (ε / 5 / (C + 1)) := by
    rw [← integral_sub (hi hφ).2 (hi hφ).1]
    refine (abs_integral_le_integral_abs).trans ?_
    calc _ ≤ ∫ z : Smp d (m j), (ε / 5 + C *
          (wT (Qf Ω (ρ j)) (selR (ρ j) L (range z.1) z.2) z.2 -
            wT (Qf Ω (ρ j)) (range z.1) z.2)) := by
          refine integral_mono ((hi hφ).2.sub (hi hφ).1).abs
            ((integrable_const _).add (hdi.const_mul C)) fun z => ?_
          refine (hmod _ (wT_mem_Icc _ _ _) _ (wT_mem_Icc _ _ _)).trans_eq ?_
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (wT_anti (fun _ h => h.1) _))]
      _ = ε / 5 + C * ∫ z : Smp d (m j),
          (wT (Qf Ω (ρ j)) (selR (ρ j) L (range z.1) z.2) z.2 -
            wT (Qf Ω (ρ j)) (range z.1) z.2) := by
          rw [integral_add (integrable_const _) (hdi.const_mul C), integral_const_mul,
            integral_const, probReal_univ, one_smul]
      _ ≤ _ := by gcongr; exact h3
  have h5 : C * (ε / 5 / (C + 1)) ≤ ε / 5 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  rw [Real.dist_eq] at hL1 h2
  rw [Real.dist_eq]
  have h6 := abs_lt.1 hL1
  have h7 := abs_lt.1 h2
  have h8 := abs_le.1 h4
  rw [abs_lt]
  constructor <;> linarith [h6.1, h6.2, h7.1, h7.2, h8.1, h8.2]

end

end RandomNodeTrigonometricInterpolationHasSecond
