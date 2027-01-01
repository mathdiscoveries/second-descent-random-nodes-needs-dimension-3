/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.KernelLimit

/-!
# Measurability of the limiting residuals and the exhaustion by boxes

The residual `wP` and the gradient form `gP` of the Poisson configuration are measurable functions
of the sample, and they are the limits of the corresponding quantities for the configuration in the
boxes `[-L, L)^d`. For the nodes on the torus in a rescaled box the
measurability of the residual `wT` is shown.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace LimitMean

/-! ## Random selections from a finite family -/

lemma measurable_selection {X : Type*} [MeasurableSpace X] {M : ℕ} {s : X → Set (Fin M)}
    (hs : ∀ n, MeasurableSet {x | n ∈ s x}) {F : Set (Fin M) → X → ℝ}
    (hF : ∀ I, Measurable (F I)) : Measurable fun x => F (s x) x := by
  intro t ht
  have h1 : (fun x => F (s x) x) ⁻¹' t = ⋃ I, ({x | s x = I} ∩ F I ⁻¹' t) := by
    ext x; simp
  rw [h1]
  refine MeasurableSet.iUnion fun I => MeasurableSet.inter ?_ (hF I ht)
  have h2 : {x | s x = I} = ⋂ n, {x | n ∈ s x ↔ n ∈ I} := by
    ext x; simp [Set.ext_iff]
  rw [h2]
  refine MeasurableSet.iInter fun n => ?_
  by_cases hn : n ∈ I
  · simpa [hn] using hs n
  · have h3 : {x | n ∈ s x ↔ n ∈ I} = {x | n ∈ s x}ᶜ := by ext x; simp [hn]
    rw [h3]
    exact (hs n).compl

lemma measurable_image_selection {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] {M : ℕ}
    {f : Set E → ℝ} (hf : ∀ k, Measurable fun u : Fin k → E => f (range u))
    {p : X → Fin M → E} (hp : ∀ n, Measurable fun x => p x n) {s : X → Set (Fin M)}
    (hs : ∀ n, MeasurableSet {x | n ∈ s x}) : Measurable fun x => f (p x '' s x) := by
  refine measurable_selection (F := fun I x => f (p x '' I)) hs fun I => ?_
  let e : I ≃ Fin (Fintype.card I) := Fintype.equivFin I
  have h1 : ∀ x, p x '' I = range fun i => p x (e.symm i) := fun x => by
    rw [image_eq_range]
    exact (e.symm.surjective.range_comp fun i : I => p x i).symm
  simp_rw [h1]
  exact (hf _).comp (measurable_pi_iff.2 fun i => hp _)

/-! ## Functionals of the Poisson configuration -/

lemma measurable_ppp_inter {f : Set (Fin d → ℝ) → ℝ}
    (hf : ∀ k, Measurable fun u : Fin k → Fin d → ℝ => f (range u))
    (hlim : ∀ A : ℕ → Set (Fin d → ℝ), Monotone A →
      Tendsto (fun n => f (A n)) atTop (𝓝 (f (⋃ n, A n))))
    {B : Set (Fin d → ℝ)} (hB : MeasurableSet B) :
    Measurable fun ω : PPPSpace d => f (pppPoints ω ∩ B) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ((Fin d → ℤ) × ℕ)
  let p : PPPSpace d → ℕ → Fin d → ℝ := fun ω n a => ((e n).1 a : ℝ) + (ω (e n).1).2 (e n).2 a
  have hp : ∀ n, Measurable fun ω => p ω n := fun n => by
    refine measurable_pi_iff.2 fun a => measurable_const.add ?_
    exact (measurable_pi_apply a).comp ((measurable_pi_apply (e n).2).comp
      (measurable_snd.comp (measurable_pi_apply (e n).1)))
  let s : PPPSpace d → Set ℕ := fun ω => {n | (e n).2 < (ω (e n).1).1 ∧ p ω n ∈ B}
  have hs : ∀ n, MeasurableSet {ω | n ∈ s ω} := fun n => by
    refine MeasurableSet.inter ?_ (hp n hB)
    exact (measurable_fst.comp (measurable_pi_apply (e n).1)) (measurableSet_Ioi (a := (e n).2))
  let A : PPPSpace d → ℕ → Set (Fin d → ℝ) := fun ω M => p ω '' {n | n < M ∧ n ∈ s ω}
  have hA : ∀ ω, ⋃ M, A ω M = pppPoints ω ∩ B := fun ω => by
    ext x
    simp only [mem_iUnion, A, mem_image]
    constructor
    · rintro ⟨M, n, ⟨-, h1, h2⟩, rfl⟩
      exact ⟨⟨(e n).1, (e n).2, h1, fun a => rfl⟩, h2⟩
    · rintro ⟨⟨z, i, h1, h2⟩, h3⟩
      obtain ⟨n, hn⟩ := he (z, i)
      have hx : p ω n = x := by
        ext a; simp only [p, hn, h2 a]
      exact ⟨n + 1, n, ⟨Nat.lt_succ_self n, by simpa only [hn] using h1, hx ▸ h3⟩, hx⟩
  have hmono : ∀ ω, Monotone (A ω) := fun ω M M' h =>
    image_mono fun n hn => ⟨hn.1.trans_le h, hn.2⟩
  refine measurable_of_tendsto_metrizable (f := fun M ω => f (A ω M)) (fun M => ?_)
    (tendsto_pi_nhds.2 fun ω => by rw [← hA ω]; exact hlim _ (hmono ω))
  have h1 : ∀ ω, A ω M = (fun n : Fin M => p ω n) '' {n | (n : ℕ) ∈ s ω} := fun ω => by
    ext x
    constructor
    · rintro ⟨n, ⟨h1, h2⟩, rfl⟩
      exact ⟨⟨n, h1⟩, h2, rfl⟩
    · rintro ⟨n, h2, rfl⟩
      exact ⟨n, ⟨n.2, h2⟩, rfl⟩
  simp_rw [h1]
  exact measurable_image_selection hf (fun n => hp n) fun n => hs n

lemma measurable_resid_kP_range (hΩ : IsBody Ω) (v : HP Ω) (k : ℕ) :
    Measurable fun u : Fin k → Fin d → ℝ => resid (kP Ω '' range u) v := by
  simp_rw [← range_comp]
  exact measurable_resid_range (v := fun (u : Fin k → Fin d → ℝ) i => kP Ω (u i))
    (fun i => (KernelLimit.continuous_kP hΩ).comp (continuous_apply i)) continuous_const

lemma measurable_wP_range (hΩ : IsBody Ω) (x : Fin d → ℝ) (k : ℕ) :
    Measurable fun u : Fin k → Fin d → ℝ => wP Ω (range u) x :=
  measurable_resid_kP_range hΩ _ k

lemma tendsto_resid_kP_iUnion (v : HP Ω) {A : ℕ → Set (Fin d → ℝ)} (hA : Monotone A) :
    Tendsto (fun n => resid (kP Ω '' A n) v) atTop (𝓝 (resid (kP Ω '' ⋃ n, A n) v)) := by
  rw [image_iUnion]
  exact tendsto_resid_iUnion (fun _ _ h => image_mono (hA h)) v

lemma gradForm_polar {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : Set H) (D : Fin 2 → H) (i j : Fin 2) :
    gradForm A D i j = (resid A (D i + D j) - resid A (D i) - resid A (D j)) / 2 := by
  have h := norm_add_sq (𝕜 := ℂ) ((van A).starProjection (D i)) ((van A).starProjection (D j))
  simp only [gradForm, Matrix.of_apply, resid, map_add]
  have h2 : RCLike.re ⟪(van A).starProjection (D i), (van A).starProjection (D j)⟫_ℂ =
    (⟪(van A).starProjection (D i), (van A).starProjection (D j)⟫_ℂ).re := rfl
  rw [h2] at h
  linarith

lemma measurable_insert_range {f : Set (Fin d → ℝ) → ℝ}
    (hf : ∀ k, Measurable fun u : Fin k → Fin d → ℝ => f (range u)) (z : Fin d → ℝ) (k : ℕ) :
    Measurable fun u : Fin k → Fin d → ℝ => f (insert z (range u)) := by
  have h1 : ∀ u : Fin k → Fin d → ℝ, insert z (range u) =
      range (Fin.cons z u : Fin (k + 1) → Fin d → ℝ) := fun u => (Fin.range_cons z u).symm
  simp_rw [h1]
  refine (hf (k + 1)).comp (measurable_pi_iff.2 fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp
  · simpa using measurable_pi_apply i

lemma measurable_gP_range {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) (i j : Fin 2) (k : ℕ) :
    Measurable fun u : Fin k → Fin 2 → ℝ => gP Ω (range u) i j := by
  simp only [gP, gradForm_polar]
  have h := fun v => measurable_insert_range (f := fun T => resid (kP Ω '' T) v)
    (measurable_resid_kP_range hΩ v) 0 k
  exact (((h _).sub (h _)).sub (h _)).div_const 2

lemma tendsto_gP_iUnion (Ω : Set (Fin 2 → ℝ)) {A : ℕ → Set (Fin 2 → ℝ)} (hA : Monotone A) :
    Tendsto (fun n => gP Ω (A n)) atTop (𝓝 (gP Ω (⋃ n, A n))) := by
  refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
  simp only [gP, gradForm_polar]
  have h : ∀ v : HP Ω, Tendsto (fun n => resid (kP Ω '' insert 0 (A n)) v) atTop
      (𝓝 (resid (kP Ω '' insert 0 (⋃ n, A n)) v)) := fun v => by
    rw [insert_iUnion]
    exact tendsto_resid_kP_iUnion v fun _ _ h => insert_subset_insert (hA h)
  exact (((h _).sub (h _)).sub (h _)).div_const 2

end LimitMean

open LimitMean

/-- Measurability of the residual of the Poisson configuration in a measurable window. -/
lemma measurable_wP_ppp_inter (hΩ : IsBody Ω) (x : Fin d → ℝ) {B : Set (Fin d → ℝ)}
    (hB : MeasurableSet B) : Measurable fun ω : PPPSpace d => wP Ω (pppPoints ω ∩ B) x :=
  measurable_ppp_inter (f := fun T => wP Ω T x) (measurable_wP_range hΩ x)
    (fun _ hA => tendsto_resid_kP_iUnion _ hA) hB

/-- Measurability of the residual of the Poisson configuration. -/
lemma measurable_wP_ppp (hΩ : IsBody Ω) (x : Fin d → ℝ) :
    Measurable fun ω : PPPSpace d => wP Ω (pppPoints ω) x := by
  simpa only [inter_univ] using measurable_wP_ppp_inter hΩ x MeasurableSet.univ

/-- Measurability of the entries of the gradient form of the Poisson configuration in a measurable
window. -/
lemma measurable_gP_ppp_inter {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) {B : Set (Fin 2 → ℝ)}
    (hB : MeasurableSet B) (i j : Fin 2) :
    Measurable fun ω : PPPSpace 2 => gP Ω (pppPoints ω ∩ B) i j :=
  measurable_ppp_inter (f := fun T => gP Ω T i j) (measurable_gP_range hΩ i j)
    (fun _ hA => tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (tendsto_gP_iUnion Ω hA) i) j) hB

/-- Measurability of the entries of the gradient form of the Poisson configuration. -/
lemma measurable_gP_ppp {Ω : Set (Fin 2 → ℝ)} (hΩ : IsBody Ω) (i j : Fin 2) :
    Measurable fun ω : PPPSpace 2 => gP Ω (pppPoints ω) i j := by
  simpa only [inter_univ] using measurable_gP_ppp_inter hΩ MeasurableSet.univ i j

lemma measurableSet_boxS (d L : ℕ) : MeasurableSet (boxS d L) := by
  have h : boxS d L = Set.pi univ fun _ => Ico (-(L : ℝ)) L := by
    ext x; simp [boxS, Set.mem_pi]
  rw [h]
  exact MeasurableSet.univ_pi fun _ => measurableSet_Ico

lemma boxS_mono (d : ℕ) : Monotone (boxS d) := fun L L' h x hx a => by
  have h1 : (L : ℝ) ≤ L' := by exact_mod_cast h
  exact ⟨by linarith [(hx a).1], by linarith [(hx a).2]⟩

lemma iUnion_boxS (d : ℕ) : ⋃ L, boxS d L = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
  obtain ⟨L, hL⟩ := exists_nat_gt ‖x‖
  refine ⟨L, fun a => ?_⟩
  have h := abs_le.1 ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm x a))
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma iUnion_inter_boxS (Λ : Set (Fin d → ℝ)) : ⋃ L, Λ ∩ boxS d L = Λ := by
  rw [← inter_iUnion, iUnion_boxS, inter_univ]

/-- `wP Ω (Λ ∩ [-L, L)^d) x → wP Ω Λ x` as `L → ∞`. -/
lemma tendsto_wP_boxS (Ω Λ : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    Tendsto (fun L => wP Ω (Λ ∩ boxS d L) x) atTop (𝓝 (wP Ω Λ x)) := by
  have h := tendsto_resid_kP_iUnion (kP Ω x) (A := fun L => Λ ∩ boxS d L)
    fun _ _ h => inter_subset_inter_right _ (boxS_mono d h)
  rwa [iUnion_inter_boxS] at h

/-- `gP Ω (Λ ∩ [-L, L)²) → gP Ω Λ` as `L → ∞`. -/
lemma tendsto_gP_boxS (Ω Λ : Set (Fin 2 → ℝ)) :
    Tendsto (fun L => gP Ω (Λ ∩ boxS 2 L)) atTop (𝓝 (gP Ω Λ)) := by
  have h := tendsto_gP_iUnion Ω (A := fun L => Λ ∩ boxS 2 L)
    fun _ _ h => inter_subset_inter_right _ (boxS_mono 2 h)
  rwa [iUnion_inter_boxS] at h

lemma wP_mem_Icc (hΩ : IsBody Ω) (Λ : Set (Fin d → ℝ)) (x : Fin d → ℝ) :
    wP Ω Λ x ∈ Icc (0 : ℝ) 1 :=
  ⟨resid_nonneg _ _, (resid_le _ _).trans (by rw [KernelLimit.norm_kP hΩ, one_pow])⟩

lemma wP_anti {Λ Λ' : Set (Fin d → ℝ)} (h : Λ ⊆ Λ') (x : Fin d → ℝ) : wP Ω Λ' x ≤ wP Ω Λ x :=
  resid_anti (image_mono h) _

/-! ## The nodes in a rescaled box -/

lemma measurable_repC : Measurable repC := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) (-(1 / 2))).measurable

lemma coe_repC (t : UnitAddCircle) : ((repC t : ℝ) : UnitAddCircle) = t := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  exact AddCircle.coe_equivIco

lemma measurable_liftR (ρ : ℝ) : Measurable (liftR ρ : Tor d → Fin d → ℝ) :=
  measurable_pi_iff.2 fun a => measurable_const.mul (measurable_repC.comp (measurable_pi_apply a))

lemma coe_liftR_div {ρ : ℝ} (hρ : ρ ≠ 0) (t : Tor d) :
    (fun a => ((liftR ρ t a / ρ : ℝ) : UnitAddCircle)) = t := by
  ext a : 1
  rw [liftR, mul_div_cancel_left₀ _ hρ, coe_repC]

/-- The points of `S` whose rescaled lift relative to `y` lies in `[-L, L)^d`. -/
def selR (ρ : ℝ) (L : ℕ) (S : Set (Tor d)) (y : Tor d) : Set (Tor d) :=
  {x | x ∈ S ∧ liftR ρ (x - y) ∈ boxS d L}

lemma measurable_wT_selR (Q : Finset (Fin d → ℤ)) (ρ : ℝ) (L m : ℕ) (c : Tor d) :
    Measurable fun z : Smp d m => wT Q (selR ρ L (range z.1) z.2) (z.2 + c) := by
  have h1 : ∀ z : Smp d m, selR ρ L (range z.1) z.2 =
      z.1 '' {i | liftR ρ (z.1 i - z.2) ∈ boxS d L} := fun z => by
    ext x
    constructor
    · rintro ⟨⟨i, rfl⟩, h⟩
      exact ⟨i, h, rfl⟩
    · rintro ⟨i, h, rfl⟩
      exact ⟨⟨i, rfl⟩, h⟩
  simp_rw [h1]
  refine measurable_selection (s := fun z : Smp d m => {i | liftR ρ (z.1 i - z.2) ∈ boxS d L})
    (F := fun I z => wT Q (z.1 '' I) (z.2 + c)) (fun i => ?_) fun I => ?_
  · have h2 : Measurable fun z : Smp d m => z.1 i - z.2 :=
      ((measurable_pi_apply i).comp measurable_fst).sub measurable_snd
    exact ((measurable_liftR ρ).comp h2) (measurableSet_boxS d L)
  · exact measurable_wT_image (fun i => (continuous_apply i).comp continuous_fst)
      (continuous_snd.add continuous_const) I

/-- The configuration `cfg`, taken back to the torus. -/
lemma wT_cfg (Q : Finset (Fin d → ℤ)) {ρ : ℝ} (hρ : ρ ≠ 0) (L : ℕ) (S : Set (Tor d))
    (y c : Tor d) :
    wT Q ((fun (u : Fin d → ℝ) a => ((u a / ρ : ℝ) : UnitAddCircle)) '' cfg ρ L S y) c =
      wT Q (selR ρ L S y) (y + c) := by
  have h1 : (fun (u : Fin d → ℝ) a => ((u a / ρ : ℝ) : UnitAddCircle)) '' cfg ρ L S y =
      (fun x => x - y) '' selR ρ L S y := by
    ext t
    constructor
    · rintro ⟨_, ⟨⟨x, hx, rfl⟩, h⟩, rfl⟩
      exact ⟨x, ⟨hx, h⟩, (coe_liftR_div hρ (x - y)).symm⟩
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      exact ⟨liftR ρ (x - y), ⟨⟨x, hx, rfl⟩, h⟩, coe_liftR_div hρ (x - y)⟩
  rw [h1, ← wT_sub_right Q (selR ρ L S y) (y + c) y, add_sub_cancel_left]

/-! ## Almost surely the points are different -/

lemma ae_apply_ne (hd : 1 ≤ d) {k : ℕ} {i l : Fin k} (h : i ≠ l) :
    ∀ᵐ u : Fin k → Fin d → ℝ, u i ≠ u l := by
  let V : Submodule ℝ (Fin k → Fin d → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin d → ℝ) i -
      LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin d → ℝ) l)
  have hV : V ≠ ⊤ := fun hV => by
    have h1 : (Pi.single i fun _ => (1 : ℝ) : Fin k → Fin d → ℝ) ∈ V := hV ▸ Submodule.mem_top
    have h2 := congrFun (LinearMap.mem_ker.1 h1) ⟨0, hd⟩
    simp [h.symm] at h2
  have h0 : volume (V : Set (Fin k → Fin d → ℝ)) = 0 := Measure.addHaar_submodule _ V hV
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu h1
  exact hu (LinearMap.mem_ker.2 (by simp [h1]))

lemma ae_injective (hd : 1 ≤ d) (k : ℕ) : ∀ᵐ u : Fin k → Fin d → ℝ, Function.Injective u := by
  have h : ∀ᵐ u : Fin k → Fin d → ℝ, ∀ i l, i ≠ l → u i ≠ u l :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun l => by
      by_cases hil : i = l
      · simp [hil]
      · filter_upwards [ae_apply_ne hd hil] with u hu _ using hu
  filter_upwards [h] with u hu i l hil
  by_contra hne
  exact hu i l hne hil

lemma ae_ne_zero (hd : 1 ≤ d) (k : ℕ) : ∀ᵐ u : Fin k → Fin d → ℝ, ∀ i, u i ≠ 0 := by
  refine ae_all_iff.2 fun i => ?_
  let V : Submodule ℝ (Fin k → Fin d → ℝ) :=
    LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => Fin d → ℝ) i)
  have hV : V ≠ ⊤ := fun hV => by
    have h1 : (Pi.single i fun _ => (1 : ℝ) : Fin k → Fin d → ℝ) ∈ V := hV ▸ Submodule.mem_top
    have h2 := congrFun (LinearMap.mem_ker.1 h1) ⟨0, hd⟩
    simp at h2
  have h0 : volume (V : Set (Fin k → Fin d → ℝ)) = 0 := Measure.addHaar_submodule _ V hV
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with u hu h1
  exact hu (LinearMap.mem_ker.2 h1)

end

end RandomNodeTrigonometricInterpolationHasSecond
