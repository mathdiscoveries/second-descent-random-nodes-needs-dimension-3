/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PoissonProcess
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Dimension one: exact cell counts and the second moment method

Independent points are sorted into disjoint cells of equal measure. The probability of prescribed
cell counts is a multinomial term, and Chebyshev's inequality shows that one of many disjoint groups
of cells shows a prescribed pattern of counts.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim1Lower

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal

noncomputable section

variable {E : Type*} [MeasurableSpace E]

/-- Number of the points `x j` in `C`. -/
def countIn {n : ℕ} (C : Set E) (x : Fin n → E) : ℕ := (Finset.univ.filter fun j => x j ∈ C).card

/-- The multinomial term. For `∑ i, c i ≤ n` it is the probability that `n` independent points have
the counts `c` in `k` disjoint cells of probability `w` each. -/
def pat (n k : ℕ) (w : ℝ) (c : Fin k → ℕ) : ℝ :=
  (n.factorial : ℝ) / (((n - ∑ i, c i).factorial : ℝ) * ∏ i, ((c i).factorial : ℝ)) *
    (w ^ (∑ i, c i) * (1 - k * w) ^ (n - ∑ i, c i))

/-- Index of the cell that contains a point. -/
def cls {k : ℕ} (C : Fin k → Set E) (e : E) : Option (Fin k) :=
  if h : ∃ i, e ∈ C i then some h.choose else none

omit [MeasurableSpace E] in
lemma cls_eq_some {k : ℕ} {C : Fin k → Set E} (hd : Pairwise fun i j => Disjoint (C i) (C j))
    {e : E} {i : Fin k} : cls C e = some i ↔ e ∈ C i := by
  constructor
  · intro h
    rw [cls] at h
    split_ifs at h with h1
    · rw [← Option.some_injective _ h]; exact h1.choose_spec
  · intro h
    have h1 : ∃ i, e ∈ C i := ⟨i, h⟩
    rw [cls, dif_pos h1]
    congr 1
    by_contra hne
    exact disjoint_left.1 (hd hne) h1.choose_spec h

omit [MeasurableSpace E] in
lemma cls_eq_none {k : ℕ} {C : Fin k → Set E} {e : E} : cls C e = none ↔ e ∈ (⋃ i, C i)ᶜ := by
  rw [cls]
  split_ifs with h
  · simpa using h
  · simpa using h

lemma countIn_eq_setOf_measurable {n : ℕ} {C : Set E} (hC : MeasurableSet C) (c : ℕ) :
    MeasurableSet {x : Fin n → E | countIn C x = c} := by
  have h : Measurable fun x : Fin n → E => countIn C x := by
    simp_rw [countIn, Finset.card_filter]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact Measurable.ite (measurable_pi_apply j hC) measurable_const measurable_const
  exact h (measurableSet_singleton c)

/-- Exact probability of prescribed cell counts. -/
lemma prob_counts (μ : Measure E) [IsProbabilityMeasure μ] {n k : ℕ} (C : Fin k → Set E)
    (hm : ∀ i, MeasurableSet (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j)) {w : ℝ}
    (hw : ∀ i, μ.real (C i) = w) (c : Fin k → ℕ) (hc : ∑ i, c i ≤ n) :
    (Measure.pi fun _ : Fin n => μ).real {x | ∀ i, countIn (C i) x = c i} = pat n k w c := by
  let C' : Option (Fin k) → Set E := fun o => {e | cls C e = o}
  let g : Option (Fin k) → ℝ := fun o => o.elim (1 - k * w) fun _ => w
  have hU : MeasurableSet (⋃ i, C i) := MeasurableSet.iUnion hm
  have hCs : ∀ i, C' (some i) = C i := fun i => by ext e; exact cls_eq_some hd
  have hCn : C' none = (⋃ i, C i)ᶜ := by ext e; exact cls_eq_none
  have hC'm : ∀ o, MeasurableSet (C' o) := fun o => by
    cases o with
    | none => rw [hCn]; exact hU.compl
    | some i => rw [hCs]; exact hm i
  have hC'g : ∀ o, μ.real (C' o) = g o := fun o => by
    cases o with
    | none =>
      rw [hCn, probReal_compl_eq_one_sub hU, measureReal_iUnion_fintype hd hm]
      simp [hw, g]
    | some i => rw [hCs]; exact hw i
  let Φ : Finset (Fin n → Option (Fin k)) := Finset.univ.filter fun f =>
    ∀ i : Fin k, (Finset.univ.filter fun j : Fin n => f j = some i).card = c i
  have hset : {x : Fin n → E | ∀ i, countIn (C i) x = c i} =
      ⋃ f ∈ Φ, Set.pi univ fun j => C' (f j) := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      refine ⟨fun j => cls C (x j), Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i => ?_⟩,
        fun j _ => rfl⟩
      rw [← h i, countIn]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact cls_eq_some hd
    · rintro ⟨f, hf, hx⟩ i
      rw [← (Finset.mem_filter.1 hf).2 i, countIn]
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← cls_eq_some hd, show cls C (x j) = f j from hx j (mem_univ j)]
  have hdisj : (Φ : Set (Fin n → Option (Fin k))).PairwiseDisjoint
      fun f => Set.pi univ fun j => C' (f j) := by
    intro f₁ _ f₂ _ hne
    change Disjoint _ _
    rw [disjoint_left]
    intro x h1 h2
    exact hne (funext fun j => (h1 j (mem_univ j)).symm.trans (h2 j (mem_univ j)))
  have hterm : ∀ f ∈ Φ, (Measure.pi fun _ : Fin n => μ).real (Set.pi univ fun j => C' (f j)) =
      w ^ (∑ i, c i) * (1 - k * w) ^ (n - ∑ i, c i) := fun f hf => by
    have hfc := (Finset.mem_filter.1 hf).2
    have h1 : (Measure.pi fun _ : Fin n => μ).real (Set.pi univ fun j => C' (f j)) =
        ∏ j, g (f j) := by
      rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
      exact Finset.prod_congr rfl fun j _ => hC'g _
    have htot := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Fintype.sum_option] at htot
    simp_rw [hfc] at htot
    have hnone : (Finset.univ.filter fun j => f j = none).card = n - ∑ i, c i := by omega
    rw [h1, ← Finset.prod_fiberwise' Finset.univ f g, Fintype.prod_option]
    simp only [Finset.prod_const, hfc, hnone, g, Option.elim]
    rw [Finset.prod_pow_eq_pow_sum, mul_comm]
  rw [hset, measureReal_biUnion_finset hdisj fun f _ => MeasurableSet.univ_pi fun j => hC'm _,
    Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_assignments_option_fin k n c hc,
    pat]

/-- Chebyshev's inequality for the number of events that occur. -/
lemma second_moment {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {M : ℕ} (hM : 0 < M) (A : Fin M → Set X) (hA : ∀ a, MeasurableSet (A a)) {p ε : ℝ} (hp : 0 < p)
    (hε : 0 ≤ ε) (h1 : ∀ a, ν.real (A a) = p)
    (h2 : ∀ a b, a ≠ b → ν.real (A a ∩ A b) ≤ (1 + ε) * p ^ 2) :
    ν.real {x | ∀ a, x ∉ A a} ≤ 1 / (M * p) + ε := by
  have hM' : (0 : ℝ) < M := Nat.cast_pos.2 hM
  let f : Fin M → X → ℝ := fun a => (A a).indicator fun _ => 1
  have hfi : ∀ a, Integrable (f a) ν := fun a => (integrable_const 1).indicator (hA a)
  have hfm : ∀ a b x, f a x * f b x = (A a ∩ A b).indicator (fun _ => (1 : ℝ)) x := fun a b x => by
    simp only [f, Set.indicator_apply, Set.mem_inter_iff]
    split_ifs <;> simp_all
  have hint : ∀ a, ∫ x, f a x ∂ν = p := fun a => by
    rw [integral_indicator_const _ (hA a), h1, smul_eq_mul, mul_one]
  have hint2 : ∀ a b, ∫ x, f a x * f b x ∂ν = ν.real (A a ∩ A b) := fun a b => by
    simp_rw [hfm]
    rw [integral_indicator_const _ ((hA a).inter (hA b)), smul_eq_mul, mul_one]
  have hfi2 : ∀ a b, Integrable (fun x => f a x * f b x) ν := fun a b => by
    simp_rw [hfm]; exact (integrable_const 1).indicator ((hA a).inter (hA b))
  have hexp : ∀ a b x, (f a x - p) * (f b x - p) = f a x * f b x - p * f a x - p * f b x + p ^ 2 :=
    fun a b x => by ring
  have hci : ∀ a b, Integrable (fun x => (f a x - p) * (f b x - p)) ν := fun a b => by
    simp_rw [hexp]
    exact (((hfi2 a b).sub ((hfi a).const_mul p)).sub ((hfi b).const_mul p)).add
      (integrable_const _)
  have hcov : ∀ a b, ∫ x, (f a x - p) * (f b x - p) ∂ν = ν.real (A a ∩ A b) - p ^ 2 :=
      fun a b => by
    simp_rw [hexp]
    have i1 : Integrable (fun x => f a x * f b x - p * f a x) ν :=
      (hfi2 a b).sub ((hfi a).const_mul p)
    have i2 : Integrable (fun x => f a x * f b x - p * f a x - p * f b x) ν :=
      i1.sub ((hfi b).const_mul p)
    rw [integral_add i2 (integrable_const _), integral_sub i1
      ((hfi b).const_mul p), integral_sub (hfi2 a b) ((hfi a).const_mul p), integral_const_mul,
      integral_const_mul, hint, hint, hint2, integral_const, probReal_univ, one_smul]
    ring
  have hsq : ∀ x, (∑ a, (f a x - p)) ^ 2 = ∑ a, ∑ b, (f a x - p) * (f b x - p) := fun x => by
    rw [sq, Finset.sum_mul_sum]
  have hvar : ∫ x, (∑ a, (f a x - p)) ^ 2 ∂ν ≤ M * p + M ^ 2 * (ε * p ^ 2) := by
    simp_rw [hsq]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hci a b]
    simp_rw [integral_finsetSum _ fun b _ => hci _ b, hcov]
    have hle : ∀ a b : Fin M, ν.real (A a ∩ A b) - p ^ 2 ≤ (if a = b then p else 0) + ε * p ^ 2 :=
        fun a b => by
      split_ifs with hab
      · rw [← hab, inter_self, h1]; nlinarith [sq_nonneg p, mul_nonneg hε (sq_nonneg p)]
      · linarith [h2 a b hab]
    refine (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hle a b).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmk := mul_meas_ge_le_integral_of_nonneg (μ := ν)
    (f := fun x => (∑ a, (f a x - p)) ^ 2) (ae_of_all _ fun x => sq_nonneg _)
    (by simp_rw [hsq]; exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hci a b)
    ((M * p) ^ 2)
  have hsub : ν.real {x | ∀ a, x ∉ A a} ≤
      ν.real {x | (M * p) ^ 2 ≤ (∑ a, (f a x - p)) ^ 2} := by
    refine measureReal_mono fun x hx => ?_
    have : ∑ a, (f a x - p) = -(M * p) := by
      have h3 : ∀ a, f a x = 0 := fun a => Set.indicator_of_notMem (hx a) _
      simp [h3]
    simp only [Set.mem_ofPred_eq, this, neg_sq, le_refl]
  have hMp : 0 < (M * p) ^ 2 := by positivity
  have h3 := (mul_le_mul_of_nonneg_left hsub hMp.le).trans (hmk.trans hvar)
  rw [← le_div_iff₀' hMp] at h3
  refine h3.trans_eq ?_
  field_simp

/-! ## Two disjoint groups of cells -/

lemma factorial_sq_le {n m : ℕ} (h : 2 * m ≤ n) :
    (n - m).factorial * (n - m).factorial ≤ n.factorial * (n - 2 * m).factorial := by
  have h1 := Nat.factorial_mul_descFactorial (show m ≤ n by omega)
  have h2 := Nat.factorial_mul_descFactorial (show m ≤ n - m by omega)
  rw [show n - m - m = n - 2 * m by omega] at h2
  calc (n - m).factorial * (n - m).factorial
      = (n - m).factorial * ((n - 2 * m).factorial * (n - m).descFactorial m) := by rw [h2]
    _ ≤ (n - m).factorial * ((n - 2 * m).factorial * n.descFactorial m) := by
        gcongr; exact Nat.sub_le n m
    _ = n.factorial * (n - 2 * m).factorial := by rw [← h1]; ring

lemma pat_pos {n k : ℕ} {w : ℝ} (hw : 0 < w) (hk : k * w < 1) (c : Fin k → ℕ) :
    0 < pat n k w c := by
  have h1 : 0 < 1 - k * w := sub_pos.2 hk
  have h2 : (0 : ℝ) < ∏ i, ((c i).factorial : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.2 (Nat.factorial_pos _)
  unfold pat
  positivity

/-- Near independence of two groups of cells: the ratio bound of Section 15 in this special case. -/
lemma pat_append_le {n k : ℕ} {w ε : ℝ} (hw : 0 < w) (hk : 2 * (k * w) < 1) (c : Fin k → ℕ)
    (hc : 2 * ∑ i, c i ≤ n) (hε : 1 ≤ (1 + ε) * (1 - k * w) ^ (2 * ∑ i, c i)) :
    pat n (k + k) w (Fin.append c c) ≤ (1 + ε) * pat n k w c ^ 2 := by
  have hs : ∑ i, Fin.append c c i = 2 * ∑ i, c i := by
    rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, two_mul]
  have hp : ∏ i, ((Fin.append c c i).factorial : ℝ) = (∏ i, ((c i).factorial : ℝ)) ^ 2 := by
    rw [Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right, sq]
  unfold pat
  rw [hs, hp]
  set m := ∑ i, c i
  set P := ∏ i, ((c i).factorial : ℝ) with hPdef
  have hP : 0 < P := Finset.prod_pos fun i _ => Nat.cast_pos.2 (Nat.factorial_pos _)
  set Q := (k : ℝ) * w with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hQ1 : 0 < 1 - Q := by linarith
  have hfac : ((n - m).factorial : ℝ) * (n - m).factorial ≤ n.factorial * (n - 2 * m).factorial := by
    exact_mod_cast factorial_sq_le hc
  have e1 : 1 - ((k + k : ℕ) : ℝ) * w ≤ (1 - Q) ^ 2 := by
    push_cast; nlinarith [sq_nonneg Q]
  have e0 : 0 ≤ 1 - ((k + k : ℕ) : ℝ) * w := by push_cast; linarith
  have h1 : (1 - ((k + k : ℕ) : ℝ) * w) ^ (n - 2 * m) ≤
      (1 + ε) * ((1 - Q) ^ (n - m)) ^ 2 := by
    calc (1 - ((k + k : ℕ) : ℝ) * w) ^ (n - 2 * m) ≤ ((1 - Q) ^ 2) ^ (n - 2 * m) :=
          pow_le_pow_left₀ e0 e1 _
      _ ≤ ((1 - Q) ^ 2) ^ (n - 2 * m) * ((1 + ε) * (1 - Q) ^ (2 * m)) :=
          le_mul_of_one_le_right (by positivity) hε
      _ = (1 + ε) * ((1 - Q) ^ (n - m)) ^ 2 := by
          rw [show n - m = (n - 2 * m) + m by omega, pow_add, mul_pow, ← pow_mul, ← pow_mul,
            ← pow_mul, mul_comm (n - 2 * m) 2, mul_comm m 2]
          ring
  have h2 : (n.factorial : ℝ) / ((n - 2 * m).factorial * P ^ 2) ≤
      (n.factorial / ((n - m).factorial * P)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left hfac (by positivity : 0 ≤ (n.factorial : ℝ) * P ^ 2)
    nlinarith [h3]
  calc (n.factorial : ℝ) / ((n - 2 * m).factorial * P ^ 2) *
        (w ^ (2 * m) * (1 - ((k + k : ℕ) : ℝ) * w) ^ (n - 2 * m))
      ≤ (n.factorial / ((n - m).factorial * P)) ^ 2 *
        (w ^ (2 * m) * ((1 + ε) * ((1 - Q) ^ (n - m)) ^ 2)) := by
        have : 0 ≤ (1 - ((k + k : ℕ) : ℝ) * w) ^ (n - 2 * m) := pow_nonneg e0 _
        gcongr
    _ = (1 + ε) * (n.factorial / ((n - m).factorial * P) * (w ^ m * (1 - Q) ^ (n - m))) ^ 2 := by
        ring

/-- One of `M` disjoint groups of `k` cells shows the counts `c`, except with small probability. -/
theorem prob_no_pattern (μ : Measure E) [IsProbabilityMeasure μ] {n M k : ℕ} (hM : 0 < M)
    (C : Fin M → Fin k → Set E) (hm : ∀ a i, MeasurableSet (C a i))
    (hd : ∀ a i b j, (a, i) ≠ (b, j) → Disjoint (C a i) (C b j)) {w ε : ℝ} (hw0 : 0 < w)
    (hw : ∀ a i, μ.real (C a i) = w) (c : Fin k → ℕ) (hk : 2 * (k * w) < 1)
    (hc : 2 * ∑ i, c i ≤ n) (hε0 : 0 ≤ ε) (hε : 1 ≤ (1 + ε) * (1 - k * w) ^ (2 * ∑ i, c i)) :
    (Measure.pi fun _ : Fin n => μ).real {x | ∀ a, ¬ ∀ i, countIn (C a i) x = c i} ≤
      1 / (M * pat n k w c) + ε := by
  have hkw : 0 ≤ (k : ℝ) * w := by positivity
  refine second_moment (Measure.pi fun _ : Fin n => μ) hM
    (fun a => {x | ∀ i, countIn (C a i) x = c i}) (fun a => ?_)
    (pat_pos hw0 (by linarith) c) hε0 (fun a => ?_) fun a b hab => ?_
  · rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => countIn_eq_setOf_measurable (hm a i) _
  · exact prob_counts μ (C a) (hm a) (fun i j hij => hd a i a j fun h => hij (Prod.ext_iff.1 h).2)
      (hw a) c (by omega)
  · have hs : ∑ i, Fin.append c c i = 2 * ∑ i, c i := by
      rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, two_mul]
    have h1 := prob_counts μ (n := n) (Fin.append (C a) (C b))
      (fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right, hm])
      (fun i j => by
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro hij <;>
        simp only [Fin.append_left, Fin.append_right]
        · exact hd _ _ _ _ fun h => hij (congrArg _ (Prod.ext_iff.1 h).2)
        · exact hd _ _ _ _ fun h => hab (Prod.ext_iff.1 h).1
        · exact hd _ _ _ _ fun h => hab (Prod.ext_iff.1 h).1.symm
        · exact hd _ _ _ _ fun h => hij (congrArg _ (Prod.ext_iff.1 h).2))
      (w := w) (fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
        simp only [Fin.append_left, Fin.append_right, hw])
      (Fin.append c c) (by omega)
    refine (Eq.le ?_).trans (h1.le.trans (pat_append_le hw0 hk c hc hε))
    congr 1
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h2, h3⟩ i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [Fin.append_left, Fin.append_left]; exact h2 i
      · rw [Fin.append_right, Fin.append_right]; exact h3 i
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := h (Fin.castAdd k i); rwa [Fin.append_left, Fin.append_left] at this
      · have := h (Fin.natAdd k i); rwa [Fin.append_right, Fin.append_right] at this

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim1Lower
