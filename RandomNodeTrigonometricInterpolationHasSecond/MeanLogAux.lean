/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Algebra.Polynomial.Roots

/-!
# Jensen's formula for character determinants (Lemma 2 and the product formula of Lemma 3)

The determinant `det (χ_{w_j}(u_i))` is treated one row at a time: in one row it is a trigonometric
polynomial whose extreme coefficient is, up to sign, the determinant with one row and one column
less.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

namespace MeanLog

variable {d : ℕ}

/-! ## Marginals of a product measure -/

instance isProb_tor : IsProbabilityMeasure (volume : Measure (Tor d)) := ⟨volume_torus_univ_eq_one d⟩

instance isProb_fam {ι α : Type*} [Fintype ι] [MeasureSpace α]
    [IsProbabilityMeasure (volume : Measure α)] :
    IsProbabilityMeasure (volume : Measure (ι → α)) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : ι => (volume : Measure α)))

/-- Selection of coordinates by an injective map preserves a product of one probability measure. -/
lemma measurePreserving_comp {ι κ α : Type*} [Fintype ι] [Fintype κ] [MeasureSpace α]
    [IsProbabilityMeasure (volume : Measure α)] {g : κ → ι} (hg : Function.Injective g) :
    MeasurePreserving (fun u : ι → α => fun k => u (g k)) volume volume := by
  have hm : Measurable (fun u : ι → α => fun k => u (g k)) := by fun_prop
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun u : ι → α => fun k => u (g k)) ⁻¹' (Set.pi univ s) =
      Set.pi univ (Function.extend g s fun _ => univ) := by
    ext u
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies]
    constructor
    · intro h i
      by_cases hi : ∃ k, g k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [hg.extend_apply]; exact h k
      · rw [Function.extend_apply' _ _ _ hi]; exact mem_univ _
    · intro h k
      have := h (g k)
      rwa [hg.extend_apply] at this
  rw [h1, volume_pi_pi]
  refine (Fintype.prod_of_injective g hg _ _ (fun i hi => ?_) fun k => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hi)]; simp
  · rw [hg.extend_apply]

/-- `m` coordinates and one further coordinate of an iid family form a sample. -/
lemma measurePreserving_smp {ι : Type*} [Fintype ι] {m : ℕ} {g : Fin m → ι}
    (hg : Function.Injective g) {i : ι} (hi : ∀ k, g k ≠ i) :
    MeasurePreserving (fun u : ι → Tor d => ((fun k => u (g k), u i) : Smp d m)) volume volume := by
  have h1 : Function.Injective (Fin.cons i g : Fin (m + 1) → ι) :=
    Fin.cons_injective_iff.2 ⟨by rintro ⟨k, hk⟩; exact hi k hk, hg⟩
  have h2 := measurePreserving_comp (α := Tor d) h1
  have h3 := (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Tor d) 0).comp h2
  have h4 : MeasurePreserving (Prod.swap : Tor d × (Fin m → Tor d) → (Fin m → Tor d) × Tor d)
      volume volume := Measure.measurePreserving_swap
  exact h4.comp h3

/-! ## One row -/

/-- `η · k`. -/
def dotZ (η k : Fin d → ℤ) : ℤ := ∑ a, η a * k a

/-- The point `s η` of the torus. -/
def shiftT (η : Fin d → ℤ) (s : ℝ) : Tor d := fun a => ((η a * s : ℝ) : UnitAddCircle)

lemma continuous_shiftT (η : Fin d → ℤ) : Continuous (shiftT η) := by
  refine continuous_pi fun a => ?_
  exact (AddCircle.continuous_mk' 1).comp (by fun_prop)

lemma chr_shiftT (η k : Fin d → ℤ) (s : ℝ) :
    chr k (shiftT η s) = Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) ^ dotZ η k := by
  rw [← Complex.exp_int_mul]
  simp only [chr, shiftT, fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  rw [dotZ]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

/-- Jensen's formula along one direction of the torus. -/
lemma lintegral_line_le {ι : Type*} [Fintype ι] (w : ι → Fin d → ℤ) (c : ι → ℂ)
    (η : Fin d → ℤ) (l : ι) (hl : ∀ j, j ≠ l → dotZ η (w j) < dotZ η (w l)) (hc : c l ≠ 0)
    {B : ℝ} (hB : ∀ t : Tor d, Real.log ‖∑ j, c j * chr (w j) t‖ ≤ Real.log B) (t : Tor d) :
    ∫⁻ s in Ioc (0 : ℝ) 1, ENNReal.ofReal
        (Real.log B - Real.log ‖∑ j, c j * chr (w j) (t + shiftT η s)‖) ≤
      ENNReal.ofReal (Real.log B - Real.log ‖c l‖) := by
  obtain ⟨K, hK⟩ : ∃ K : ℤ, ∀ j, 0 ≤ dotZ η (w j) + K := by
    refine ⟨∑ j, |dotZ η (w j)|, fun j => ?_⟩
    have h1 := Finset.single_le_sum (f := fun j => |dotZ η (w j)|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)
    have h2 := neg_abs_le (dotZ η (w j))
    linarith
  let e : ι → ℕ := fun j => (dotZ η (w j) + K).toNat
  have he : ∀ j, (e j : ℤ) = dotZ η (w j) + K := fun j => Int.toNat_of_nonneg (hK j)
  let p : Polynomial ℂ := ∑ j, Polynomial.monomial (e j) (c j * chr (w j) t)
  have hel : ∀ j, j ≠ l → e j < e l := fun j hj => by
    have := hl j hj; have h1 := he j; have h2 := he l; omega
  have hcoef : p.coeff (e l) = c l * chr (w l) t := by
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _ hj; rw [if_neg (hel j hj).ne]
    · intro h; exact absurd (Finset.mem_univ l) h
  have hcoef0 : p.coeff (e l) ≠ 0 := by
    rw [hcoef, ← norm_ne_zero_iff, norm_mul, norm_chr, mul_one, norm_ne_zero_iff]; exact hc
  have hdeg : p.natDegree = e l := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero hcoef0)
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    by_cases hj : j = l
    · rw [hj]
    · exact (hel j hj).le
  have hlead : ‖p.leadingCoeff‖ = ‖c l‖ := by
    rw [Polynomial.leadingCoeff, hdeg, hcoef, norm_mul, norm_chr, mul_one]
  have hp0 : p ≠ 0 := by rintro h; rw [h] at hcoef0; simp at hcoef0
  have heval : ∀ s : ℝ, ‖p.eval (circleMap 0 1 (2 * Real.pi * s))‖ =
      ‖∑ j, c j * chr (w j) (t + shiftT η s)‖ := fun s => by
    set z := Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) with hz
    have hz1 : circleMap 0 1 (2 * Real.pi * s) = z := by simp [circleMap, hz]
    have hzn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hz0 : z ≠ 0 := by rw [← norm_ne_zero_iff, hzn]; exact one_ne_zero
    have h1 : p.eval z = z ^ K * ∑ j, c j * chr (w j) (t + shiftT η s) := by
      simp only [p, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [chr_add, chr_shiftT, ← hz, ← zpow_natCast, he, zpow_add₀ hz0]
      ring
    rw [hz1, h1, norm_mul, norm_zpow, hzn, one_zpow, one_mul]
  have hint : IntervalIntegrable (fun s : ℝ =>
      Real.log ‖∑ j, c j * chr (w j) (t + shiftT η s)‖) volume 0 1 := by
    have h1 := (p.intervalIntegrable_mahlerMeasure).comp_mul_left (c := 2 * Real.pi)
    rw [zero_div, div_self (by positivity)] at h1
    exact h1.congr (fun s _ => by simp only [heval])
  have hmahler : p.logMahlerMeasure =
      ∫ s in (0 : ℝ)..1, Real.log ‖∑ j, c j * chr (w j) (t + shiftT η s)‖ := by
    rw [Polynomial.logMahlerMeasure_def, Real.circleAverage_def]
    have h1 := intervalIntegral.integral_comp_mul_left
      (f := fun θ : ℝ => Real.log ‖p.eval (circleMap 0 1 θ)‖) (a := (0 : ℝ)) (b := (1 : ℝ))
      (c := 2 * Real.pi) (by positivity)
    rw [mul_zero, mul_one] at h1
    rw [← h1]
    exact intervalIntegral.integral_congr fun s _ => by simp only [heval]
  have hge : Real.log ‖c l‖ ≤ p.logMahlerMeasure := by
    rw [Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, ← hlead]
    exact Real.log_le_log (norm_pos_iff.2 (Polynomial.leadingCoeff_ne_zero.2 hp0))
      p.leadingCoeff_le_mahlerMeasure
  have hint2 : IntegrableOn (fun s : ℝ => Real.log B -
      Real.log ‖∑ j, c j * chr (w j) (t + shiftT η s)‖) (Ioc 0 1) := by
    refine Integrable.sub (integrable_const _) ?_
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hint
  rw [← ofReal_integral_eq_lintegral_ofReal hint2
    (ae_of_all _ fun s => sub_nonneg.2 (hB _))]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub intervalIntegrable_const hint, ← hmahler]
  simp only [intervalIntegral.integral_const, sub_zero, one_smul]
  linarith

/-- **Lemma 2** in the form used below: one row of a determinant. -/
lemma lintegral_row_le {ι : Type*} [Fintype ι] (w : ι → Fin d → ℤ) (c : ι → ℂ)
    (η : Fin d → ℤ) (l : ι) (hl : ∀ j, j ≠ l → dotZ η (w j) < dotZ η (w l)) (hc : c l ≠ 0)
    {B : ℝ} (hB : ∀ t : Tor d, Real.log ‖∑ j, c j * chr (w j) t‖ ≤ Real.log B) :
    ∫⁻ t : Tor d, ENNReal.ofReal (Real.log B - Real.log ‖∑ j, c j * chr (w j) t‖) ≤
      ENNReal.ofReal (Real.log B - Real.log ‖c l‖) := by
  let F : Tor d → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (Real.log B - Real.log ‖∑ j, c j * chr (w j) t‖)
  have hF : Measurable F := by
    have h1 : Continuous fun t : Tor d => ∑ j, c j * chr (w j) t :=
      continuous_finset_sum _ fun j _ => continuous_const.mul (continuous_chr _)
    exact (measurable_const.sub (Real.measurable_log.comp h1.norm.measurable)).ennreal_ofReal
  have hF2 : Measurable fun q : Tor d × ℝ => F (q.1 + shiftT η q.2) :=
    hF.comp (by have := continuous_shiftT η; fun_prop : Continuous fun q : Tor d × ℝ =>
      q.1 + shiftT η q.2).measurable
  calc ∫⁻ t, F t = ∫⁻ s in Ioc (0 : ℝ) 1, ∫⁻ t, F (t + shiftT η s) := by
        simp_rw [lintegral_add_right_eq_self F]
        simp
    _ = ∫⁻ t, ∫⁻ s in Ioc (0 : ℝ) 1, F (t + shiftT η s) :=
        (lintegral_lintegral_swap hF2.aemeasurable).symm
    _ ≤ ∫⁻ _t : Tor d, ENNReal.ofReal (Real.log B - Real.log ‖c l‖) :=
        lintegral_mono fun t => lintegral_line_le w c η l hl hc hB t
    _ = _ := by simp

/-! ## The determinant -/

/-- `det (χ_{w_j}(u_i))`. -/
def cdet {n : ℕ} (w : Fin n → Fin d → ℤ) (u : Fin n → Tor d) : ℂ :=
  (Matrix.of fun i j => chr (w j) (u i)).det

lemma continuous_cdet {n : ℕ} (w : Fin n → Fin d → ℤ) : Continuous (cdet w) := by
  refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
  exact (continuous_chr _).comp (continuous_apply i)

lemma norm_cdet_le {n : ℕ} (w : Fin n → Fin d → ℤ) (u : Fin n → Tor d) :
    ‖cdet w u‖ ≤ n.factorial := by
  have h := Matrix.det_le (A := Matrix.of fun i j => chr (w j) (u i))
    (abv := NormedField.toAbsoluteValue ℂ) (x := 1) (fun i j => (norm_chr _ _).le)
  simpa [cdet] using h

lemma ae_cdet_ne_zero {n : ℕ} {w : Fin n → Fin d → ℤ} (hw : Function.Injective w) :
    ∀ᵐ u : Fin n → Tor d, cdet w u ≠ 0 := by
  have h := volume_square_fourier_det_zero (⟨w, hw⟩ : Fin n ↪ (Fin d → ℤ))
  rw [ae_iff]
  simpa [cdet, chr] using h

lemma log_norm_cdet_le {n : ℕ} (w : Fin n → Fin d → ℤ) (u : Fin n → Tor d) {B : ℝ}
    (hB : (n.factorial : ℝ) ≤ B) : Real.log ‖cdet w u‖ ≤ Real.log B := by
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  rcases (norm_nonneg (cdet w u)).eq_or_lt with h | h
  · rw [← h, Real.log_zero]; exact Real.log_nonneg (h1.trans hB)
  · exact Real.log_le_log h ((norm_cdet_le w u).trans hB)

/-- The mean of `log |det|` is nonnegative. -/
lemma lintegral_cdet_le (η : Fin d → ℤ) (B : ℝ) : ∀ (n : ℕ) (w : Fin n → Fin d → ℤ),
    (Function.Injective fun j => dotZ η (w j)) → (n.factorial : ℝ) ≤ B →
    ∫⁻ u : Fin n → Tor d, ENNReal.ofReal (Real.log B - Real.log ‖cdet w u‖) ≤
      ENNReal.ofReal (Real.log B)
  | 0, w, _, _ => by simp [cdet]
  | n + 1, w, hw, hB => by
    obtain ⟨l, hl⟩ := Finite.exists_max fun j => dotZ η (w j)
    have hl' : ∀ j, j ≠ l → dotZ η (w j) < dotZ η (w l) := fun j hj =>
      lt_of_le_of_ne (hl j) fun h => hj (hw h)
    let w' : Fin n → Fin d → ℤ := fun j => w (l.succAbove j)
    have hw' : Function.Injective fun j => dotZ η (w' j) :=
      hw.comp Fin.succAbove_right_injective
    have hw0 : Function.Injective w' := fun a b h => hw' (by simp only [h])
    have hB' : (n.factorial : ℝ) ≤ B :=
      le_trans (by exact_mod_cast Nat.factorial_le n.le_succ) hB
    have IH := lintegral_cdet_le η B n w' hw' hB'
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Tor d) 0
    have hmp : MeasurePreserving e volume volume :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => Tor d) 0
    let c : (Fin n → Tor d) → Fin (n + 1) → ℂ := fun x j =>
      (-1 : ℂ) ^ (j : ℕ) * (Matrix.of fun i k => chr (w (j.succAbove k)) (x i)).det
    have hcl : ∀ x, ‖c x l‖ = ‖cdet w' x‖ := fun x => by
      simp only [c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]; rfl
    have hdet : ∀ (t : Tor d) (x : Fin n → Tor d),
        cdet w (Fin.cons t x) = ∑ j, c x j * chr (w j) t := fun t x => by
      rw [cdet, Matrix.det_succ_row_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (Matrix.of fun i j => chr (w j) ((Fin.cons t x : Fin (n + 1) → Tor d) i)).submatrix
          Fin.succ j.succAbove = Matrix.of fun i k => chr (w (j.succAbove k)) (x i) := by
        ext i k; simp
      rw [this]
      simp only [Matrix.of_apply, Fin.cons_zero, c]
      ring
    have hsymm : ∀ q : Tor d × (Fin n → Tor d), e.symm q = Fin.cons q.1 q.2 := fun q => by
      simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv]
    have hmeas : Measurable fun q : Tor d × (Fin n → Tor d) =>
        ENNReal.ofReal (Real.log B - Real.log ‖cdet w (e.symm q)‖) :=
      (measurable_const.sub (Real.measurable_log.comp
        ((continuous_cdet w).measurable.comp e.symm.measurable).norm)).ennreal_ofReal
    rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    change ∫⁻ q, _ ∂(volume.prod volume) ≤ _
    rw [lintegral_prod_symm _ hmeas.aemeasurable]
    refine le_trans (lintegral_mono_ae ?_) IH
    filter_upwards [ae_cdet_ne_zero hw0] with x hx
    simp only [hsymm, hdet]
    rw [← hcl]
    refine lintegral_row_le w (c x) η l hl' ?_ fun t => ?_
    · rw [← norm_ne_zero_iff, hcl]; exact norm_ne_zero_iff.2 hx
    · rw [← hdet]; exact log_norm_cdet_le w _ hB

/-- Existence of an integer direction that separates finitely many frequencies. -/
lemma exists_separating (Q : Finset (Fin d → ℤ)) :
    ∃ η : Fin d → ℤ, Set.InjOn (dotZ η) (Q : Set (Fin d → ℤ)) := by
  let q : (Fin d → ℤ) → Polynomial ℤ := fun k => ∑ a : Fin d, Polynomial.monomial (a : ℕ) (k a)
  have hq : ∀ k, k ≠ 0 → q k ≠ 0 := fun k hk h => hk <| by
    ext a
    have h1 : (q k).coeff a = k a := by
      simp only [q, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; rw [if_neg]; exact fun h => hb (Fin.ext h)
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [← h1, h]; simp
  let P : Polynomial ℤ := ∏ z ∈ Q.offDiag, q (z.1 - z.2)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun z hz =>
    hq _ (sub_ne_zero.2 (Finset.mem_offDiag.1 hz).2.2)
  obtain ⟨x, hx⟩ : ∃ x : ℤ, P.eval x ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (Polynomial.funext fun x => by simpa using h x)
  refine ⟨fun a => x ^ (a : ℕ), fun k hk k' hk' h => ?_⟩
  by_contra hne
  refine hx ?_
  simp only [P, Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_offDiag.2 ⟨hk, hk', hne⟩ : (k, k') ∈ Q.offDiag) ?_
  simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_monomial, Pi.sub_apply, sub_mul,
    Finset.sum_sub_distrib]
  simp only [dotZ] at h
  rw [sub_eq_zero]
  simpa only [mul_comm] using h

/-! ## The product formula -/

/-- `|det|² ≤ ∏ dist²` for `p = |Q|` evaluation vectors. -/
lemma cdet_sq_le {Q : Finset (Fin d → ℤ)} {p : ℕ} (hp : p = Q.card) (e : Fin p ≃ Q)
    (u : Fin p → Tor d) :
    ((p : ℝ) ^ p)⁻¹ * ‖cdet (fun j => (e j).1) u‖ ^ 2 ≤ ∏ j, wT Q (u '' Iio j) (u j) := by
  let f : Fin p → HQ Q := fun j => kv Q (u j)
  have hcard : Module.finrank ℂ (HQ Q) = Fintype.card (Fin p) := by
    rw [finrank_euclideanSpace, Fintype.card_coe, Fintype.card_fin, hp]
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hcard f
  let b₀ : OrthonormalBasis (Fin p) ℂ (HQ Q) := (EuclideanSpace.basisFun Q ℂ).reindex e.symm
  have h1 : ‖b.toBasis.det f‖ ^ 2 ≤ ∏ j, wT Q (u '' Iio j) (u j) := by
    rw [InnerProductSpace.gramSchmidtOrthonormalBasis_det, norm_prod, ← Finset.prod_pow]
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun j _ => ?_
    have h2 : b j ∈ van (kv Q '' (u '' Iio j)) := by
      refine mem_van.2 ?_
      rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      rw [← inner_conj_symm]
      have := InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hcard f hi
      change conj ⟪b j, f i⟫_ℂ = 0
      rw [this, map_zero]
    have h3 := norm_inner_sq_le_resid h2 (kv Q (u j))
    rw [b.orthonormal.1 j, one_pow, one_mul, norm_inner_symm] at h3
    exact h3
  have h2 : ‖b₀.toBasis.det f‖ = ‖b.toBasis.det f‖ := by
    have h3 : b₀.toBasis.det f = b₀.toBasis.det b * b.toBasis.det f := by
      have := AlternatingMap.eq_smul_basis_det b.toBasis b₀.toBasis.det
      have h := DFunLike.congr_fun this f
      simpa using h
    rw [h3, norm_mul, b₀.det_to_matrix_orthonormalBasis b, one_mul]
  have h4 : b₀.toBasis.det f = ((√(Q.card : ℝ))⁻¹ : ℂ) ^ p *
      conj (cdet (fun j => (e j).1) u) := by
    rw [Module.Basis.det_apply, cdet, ← Matrix.det_transpose]
    have h5 : (b₀.toBasis.toMatrix f).transpose = ((√(Q.card : ℝ))⁻¹ : ℂ) •
        ((starRingEnd ℂ).mapMatrix (Matrix.of fun i j => chr ((fun j => (e j).1) j) (u i))) := by
      ext i j
      simp [Module.Basis.toMatrix_apply, b₀, f, kv]
    rw [h5, Matrix.det_smul, Fintype.card_fin, RingHom.map_det]
  rw [← h2, h4, norm_mul, mul_pow, RCLike.norm_conj, norm_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), ← pow_mul, mul_comm p 2, pow_mul, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), inv_pow, ← hp] at h1
  exact h1

end MeanLog

end

end RandomNodeTrigonometricInterpolationHasSecond
