/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import RandomNodeTrigonometricInterpolationHasSecond.D1Analytic
public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Blaschke
public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Pattern
public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Riemann

/-!
# Dimension one: the lower bound (Section 16.2)

One node in the central cell of an interval and prescribed numbers of nodes in the `q` cells on each
side make the residual at the central node small (`Dim1Blaschke`). The numbers of `exists_pattern`
(`Dim1Riemann`) balance cost and gain, and `tendsto_no_pattern` (`Dim1Pattern`) shows that some
interval has such nodes.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace Dim1Lower

/-- Number of cells between the cell `i` and the central cell `q`. -/
def dst (q i : ℕ) : ℕ := (i - q) + (q - i)

/-- The central cell among `2 q + 1` cells. -/
def mid (q : ℕ) : Fin (2 * q + 1) := ⟨q, by omega⟩

/-- Lower bound of the gain of one node in a cell at distance `d` from the central cell. -/
def gain (q d : ℕ) : ℝ := ach (((d : ℝ) + 1) / ((q : ℝ) + 1))

lemma sum_dst (q : ℕ) (F : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.erase (mid q), F (dst q i) = 2 * ∑ i ∈ Finset.range q, F (i + 1) := by
  have h1 : ∑ i : Fin (2 * q + 1), F (dst q i) = 2 * ∑ i ∈ Finset.range q, F (i + 1) + F 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (dst q i)), show 2 * q + 1 = q + (q + 1) by ring,
      Finset.sum_range_add, Finset.sum_range_succ']
    have h2 : ∑ i ∈ Finset.range q, F (dst q i) = ∑ i ∈ Finset.range q, F (i + 1) := by
      rw [← Finset.sum_range_reflect (fun i => F (i + 1))]
      refine Finset.sum_congr rfl fun i hi => congrArg F ?_
      have := Finset.mem_range.1 hi
      simp only [dst]; omega
    have h3 : ∑ i ∈ Finset.range q, F (dst q (q + (i + 1))) = ∑ i ∈ Finset.range q, F (i + 1) :=
      Finset.sum_congr rfl fun i _ => congrArg F (by simp only [dst]; omega)
    rw [h2, h3, show dst q (q + 0) = 0 by simp [dst]]
    ring
  have h2 := Finset.add_sum_erase Finset.univ (fun i : Fin (2 * q + 1) => F (dst q i))
    (Finset.mem_univ (mid q))
  have h3 : F (dst q (mid q)) = F 0 := by simp [dst, mid]
  rw [h1, h3] at h2
  linarith

/-- The residual at the node of the central cell of an interval that shows the counts `c`. -/
lemma wT_le_of_pattern {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) {R : ℝ} (hR : 0 ≤ R) {n q L b : ℕ}
    (hL : 0 < L) {x : Fin n → Tor 1} (hx : Function.Injective x) {c : Fin (2 * q + 1) → ℕ}
    (hc : ∀ i : Fin (2 * q + 1), countIn (arc L (b + i)) x = c i) (h1 : 0 < c (mid q)) :
    ∃ j, wT (Qf Ω R) (x '' {j}ᶜ) (x j) ≤
      Real.exp (2 * Real.pi * (volume Ω).toReal * R * (((q : ℝ) + 1) / L) -
        2 * ∑ i ∈ Finset.univ.erase (mid q), (c i : ℝ) * gain q (dst q i)) := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, x j₀ ∈ arc L (b + q) := by
    rw [← hc, countIn, Finset.card_pos] at h1
    obtain ⟨j, hj⟩ := h1
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩
  let t : Fin n → ℝ := fun j => cyc (x j 0)
  let N : Fin (2 * q + 1) → Finset (Fin n) := fun i =>
    Finset.univ.filter fun j => x j ∈ arc L (b + i)
  let P : Finset (Fin n) := (Finset.univ.erase (mid q)).biUnion N
  have hNc : ∀ i, (N i).card = c i := hc
  have ht : Function.Injective t := fun j j' h => hx (by
    ext i
    fin_cases i
    simp only [Fin.zero_eta]
    rw [← coe_cyc (x j 0), ← coe_cyc (x j' 0)]
    exact congrArg _ h)
  have hs : ∀ i ≠ mid q, ∀ j ∈ N i, j ≠ j₀ ∧ |t j - t j₀| < ((dst q i : ℝ) + 1) / L := by
    intro i hi j hj
    have hj' : x j ∈ arc L (b + i) := (Finset.mem_filter.1 hj).2
    have hiq : (i : ℕ) ≠ q := fun h => hi (Fin.ext h)
    refine ⟨?_, ?_⟩
    · rintro rfl
      exact disjoint_left.1 (disjoint_arc (L := L) (show b + (i : ℕ) ≠ b + q by omega)) hj' hj₀
    · obtain ⟨h2, h3⟩ := hj'
      obtain ⟨h4, h5⟩ := hj₀
      change _ < t j at h2
      change t j ≤ _ at h3
      change _ < t j₀ at h4
      change t j₀ ≤ _ at h5
      rw [div_lt_iff₀ hL'] at h2 h4
      rw [le_div_iff₀ hL'] at h3 h5
      push_cast at h2 h3 h4 h5
      have h6 : ((i : ℕ) : ℝ) - q ≤ dst q i ∧ (q : ℝ) - (i : ℕ) ≤ dst q i := by
        have h7 : (i : ℕ) ≤ dst q i + q ∧ q ≤ dst q i + i := by simp only [dst]; omega
        have h8 : ((i : ℕ) : ℝ) ≤ dst q i + q := by exact_mod_cast h7.1
        have h9 : (q : ℝ) ≤ dst q i + (i : ℕ) := by exact_mod_cast h7.2
        constructor <;> linarith
      have h8 : |t j - t j₀| * L = |(t j - t j₀) * L| := by rw [abs_mul, abs_of_pos hL']
      rw [lt_div_iff₀ hL', h8, sub_mul, abs_lt]
      constructor <;> linarith [h6.1, h6.2]
  have hH : (0 : ℝ) < ((q : ℝ) + 1) / L := by positivity
  have hdq : ∀ i : Fin (2 * q + 1), ((dst q i : ℝ) + 1) / L ≤ ((q : ℝ) + 1) / L := fun i => by
    have h2 : dst q i ≤ q := by simp only [dst]; omega
    have h3 : (dst q i : ℝ) ≤ q := by exact_mod_cast h2
    gcongr
  have hP : ∀ j ∈ P, ∃ i, i ≠ mid q ∧ j ∈ N i := fun j hj => by
    obtain ⟨i, hi, h2⟩ := Finset.mem_biUnion.1 hj
    exact ⟨i, Finset.ne_of_mem_erase hi, h2⟩
  have hpos : ∀ j, j ≠ j₀ → 0 < |t j - t j₀| := fun j hj =>
    abs_pos.2 (sub_ne_zero.2 fun h => hj (ht h))
  refine ⟨j₀, (wT_le_exp_arcosh hΩ hR hH (x '' {j₀}ᶜ) (x j₀) (P.image fun j => t j - t j₀)
    fun s hsT => ?_).trans (Real.exp_le_exp.2 (sub_le_sub_left
      (mul_le_mul_of_nonneg_left ?_ two_pos.le) _))⟩
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hsT
    obtain ⟨i, hi, hji⟩ := hP j hj
    obtain ⟨h2, h3⟩ := hs i hi j hji
    refine ⟨hpos j h2, h3.trans_le (hdq i), j, h2, ?_⟩
    ext k
    fin_cases k
    simp only [Fin.zero_eta, Pi.add_apply]
    rw [AddCircle.coe_sub, coe_cyc, coe_cyc, add_sub_cancel]
  · rw [Finset.sum_image fun j _ j' _ h => ht (sub_left_injective h), Finset.sum_biUnion]
    · refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.ne_of_mem_erase hi
      rw [← hNc i, ← nsmul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
      obtain ⟨h2, h3⟩ := hs i hi' j hj
      have h4 := hpos j h2
      refine (Real.arcosh_le_arcosh (by positivity) (div_pos hH h4)).2 ?_
      rw [one_div_div, div_le_div_iff₀ (by positivity) h4, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h3.le (by positivity)
    · intro i _ i' _ hii
      refine Finset.disjoint_left.2 fun j h2 h3 => ?_
      exact disjoint_left.1 (disjoint_arc (L := L) (show b + (i : ℕ) ≠ b + i' from
        fun h => hii (Fin.ext (by omega)))) (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h3).2

/-! ## The scaling regime -/

lemma volume_body_pos {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) : 0 < (volume Ω).toReal :=
  ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior _ hΩ.int).ne' hΩ.compact.measure_lt_top.ne

lemma regime_limits {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {R : ℕ → ℝ}
    {n : ℕ → ℕ} (h : Regime Ω γ R n) :
    Tendsto n atTop atTop ∧
      Tendsto (fun m => (volume Ω).toReal * R m / n m) atTop (𝓝 γ) := by
  obtain ⟨C, hC, hp⟩ := pc_asymptotic hΩ
  have hV := volume_body_pos hΩ
  have hr : Tendsto (fun m => (pc Ω (R m) : ℝ) / n m) atTop (𝓝 γ) := by
    simpa only [pc_eq_ncard hΩ] using h.ratio
  have hp' : ∀ᶠ m in atTop, |(pc Ω (R m) : ℝ) - (volume Ω).toReal * R m| ≤ C := by
    filter_upwards [h.R_top.eventually_ge_atTop 1] with m hm
    simpa using hp (R m) hm
  have hn : Tendsto (fun m => (n m : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun m => ((volume Ω).toReal * R m - C) / (γ + 1)) atTop atTop :=
      (tendsto_atTop_add_const_right _ (-C) (h.R_top.const_mul_atTop hV)).atTop_div_const
        (by linarith)
    refine tendsto_atTop_mono' _ ?_ h1
    filter_upwards [hp', hr.eventually (gt_mem_nhds (by linarith : γ < γ + 1)),
      hr.eventually (lt_mem_nhds (by linarith : 0 < γ))] with m h2 h3 h4
    have h5 : (0 : ℝ) < n m := by
      rcases (Nat.cast_nonneg (α := ℝ) (n m)).eq_or_lt with h6 | h6
      · rw [← h6, div_zero] at h4; exact absurd h4 (lt_irrefl _)
      · exact h6
    rw [div_lt_iff₀ h5] at h3
    rw [div_le_iff₀ (by linarith)]
    linarith [(abs_le.1 h2).1]
  refine ⟨tendsto_natCast_atTop_iff.1 hn, ?_⟩
  have h1 : Tendsto (fun m => ((volume Ω).toReal * R m - pc Ω (R m)) / n m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (hn.const_div_atTop C)
    filter_upwards [hp'] with m h2
    rw [norm_div, Real.norm_eq_abs, abs_sub_comm, Real.norm_natCast]
    gcongr
  have h2 := h1.add hr
  rw [zero_add] at h2
  exact h2.congr fun m => by ring

/-! ## The counts of the pattern -/

/-- Mean count, in units of `log n`, in the cell `i` for the tilted density. -/
def kap (θ ℓ : ℝ) (q : ℕ) (i : Fin (2 * q + 1)) : ℝ :=
  if i = mid q then 0 else ℓ * Real.exp (θ * gain q (dst q i))

/-- The counts: one node in the central cell, `⌈κ_i log n⌉` nodes in the cell `i`. -/
def cnt (θ ℓ : ℝ) (q n : ℕ) (i : Fin (2 * q + 1)) : ℕ :=
  if i = mid q then 1 else ⌈kap θ ℓ q i * Real.log n⌉₊

/-- Exponent of the factor of the cell `i` in the probability of the pattern. -/
def phi (θ ℓ : ℝ) (q : ℕ) (i : Fin (2 * q + 1)) : ℝ :=
  if i = mid q then 0 else kap θ ℓ q i * (1 - θ * gain q (dst q i))

lemma tendsto_cnt {θ ℓ : ℝ} (hℓ : 0 < ℓ) (q : ℕ) (i : Fin (2 * q + 1)) :
    Tendsto (fun n => (cnt θ ℓ q n i : ℝ) / Real.log n) atTop (𝓝 (kap θ ℓ q i)) := by
  unfold cnt
  by_cases hi : i = mid q
  · simp only [if_pos hi, kap]
    exact tendsto_log_nat.const_div_atTop _
  · simp only [if_neg hi]
    have h0 : 0 ≤ kap θ ℓ q i := by rw [kap, if_neg hi]; positivity
    exact (tendsto_nat_ceil_mul_div_atTop h0).comp tendsto_log_nat

lemma tendsto_phi {θ ℓ : ℝ} (hℓ : 0 < ℓ) (q : ℕ) (i : Fin (2 * q + 1)) :
    Tendsto (fun n => ((cnt θ ℓ q n i : ℝ) * Real.log (lam (2 * q + 1) ℓ n) -
      Real.log ((cnt θ ℓ q n i).factorial : ℝ)) / Real.log n) atTop (𝓝 (phi θ ℓ q i)) := by
  have hl := tendsto_lam (J := 2 * q + 1) (by omega) hℓ
  by_cases hi : i = mid q
  · have h1 := tendsto_count_term_one hℓ tendsto_log_nat hl
    simp only [cnt, phi, if_pos hi]
    exact h1
  · have h0 : 0 < kap θ ℓ q i := by rw [kap, if_neg hi]; positivity
    have h1 := tendsto_count_term h0 hℓ tendsto_log_nat hl (tendsto_cnt hℓ q i)
    refine h1.trans_eq (congrArg _ ?_)
    rw [phi, if_neg hi]
    have h2 : Real.log (ℓ / kap θ ℓ q i) = -(θ * gain q (dst q i)) := by
      rw [kap, if_neg hi, Real.log_div hℓ.ne' (by positivity),
        Real.log_mul hℓ.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    rw [h2]; ring

end Dim1Lower

open Dim1Lower

/-- **Section 16.2.** Some node has `1 / W ≥ n^{2/θ(γ) - η}` with probability tending to one. -/
theorem dim1_lower {Ω : Set (Fin 1 → ℝ)} (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {R : ℕ → ℝ}
    {n : ℕ → ℕ} (h : Regime Ω γ R n) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m => volume {x : Fin (n m) → Tor 1 | ∀ j,
      (n m : ℝ) ^ (-(2 / d1Theta γ - η)) < wT (Qf Ω (R m)) (x '' {j}ᶜ) (x j)}) atTop (𝓝 0) := by
  obtain ⟨q, ℓ, hℓ, hcost, hgain⟩ := exists_pattern hγ hη
  set θ := d1Theta γ
  have hg : ∀ i : ℕ, gain q (i + 1) = ach (((i : ℝ) + 2) / ((q : ℝ) + 1)) := fun i => by
    rw [gain]; push_cast; rw [add_assoc, one_add_one_eq_two]
  have hphi : ∑ i, phi θ ℓ q i = 2 * ∑ i ∈ Finset.range q,
      ℓ * Real.exp (θ * gain q (i + 1)) * (1 - θ * gain q (i + 1)) := by
    rw [← sum_dst q fun d => ℓ * Real.exp (θ * gain q d) * (1 - θ * gain q d),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (mid q)), phi, if_pos rfl, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [phi, kap, if_neg (Finset.ne_of_mem_erase hi), if_neg (Finset.ne_of_mem_erase hi)]
  have hcost' : ((2 * q + 1 : ℕ) : ℝ) * ℓ - ∑ i, phi θ ℓ q i < 1 := by
    refine lt_of_eq_of_lt ?_ hcost
    have h1 : (q : ℝ) = ∑ _i ∈ Finset.range q, (1 : ℝ) := by simp
    rw [hphi]
    simp_rw [hg]
    push_cast
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← h1]
    simp_rw [mul_assoc ℓ, mul_sub, mul_one]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  have hnp := tendsto_no_pattern (J := 2 * q + 1) (by omega) hℓ (fun i => tendsto_cnt hℓ q i)
    (fun i => tendsto_phi (θ := θ) hℓ q i) hcost'
  obtain ⟨hn, hr⟩ := regime_limits hΩ hγ h
  have hkap : ∑ i ∈ Finset.univ.erase (mid q), kap θ ℓ q i * gain q (dst q i) =
      2 * ∑ i ∈ Finset.range q, ℓ * Real.exp (θ * gain q (i + 1)) * gain q (i + 1) := by
    rw [← sum_dst q fun d => ℓ * Real.exp (θ * gain q d) * gain q d]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [kap, if_neg (Finset.ne_of_mem_erase hi)]
  have hexp : Tendsto (fun m => 2 * Real.pi * ((volume Ω).toReal * R m / n m) *
      ((lam (2 * q + 1) ℓ (n m) / Real.log (n m)) * ((q : ℝ) + 1)) -
      2 * ∑ i ∈ Finset.univ.erase (mid q),
        (cnt θ ℓ q (n m) i : ℝ) / Real.log (n m) * gain q (dst q i)) atTop
      (𝓝 (2 * Real.pi * γ * (ℓ * ((q : ℝ) + 1)) -
        2 * ∑ i ∈ Finset.univ.erase (mid q), kap θ ℓ q i * gain q (dst q i))) := by
    refine ((hr.const_mul _).mul (((tendsto_lam (by omega) hℓ).comp hn).mul_const _)).sub
      ((tendsto_finsetSum _ fun i _ => ?_).const_mul 2)
    exact ((tendsto_cnt hℓ q i).comp hn).mul_const _
  have hlt : 2 * Real.pi * γ * (ℓ * ((q : ℝ) + 1)) -
      2 * ∑ i ∈ Finset.univ.erase (mid q), kap θ ℓ q i * gain q (dst q i) < -(2 / θ - η) := by
    rw [hkap]
    simp_rw [hg, mul_assoc ℓ]
    rw [← Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.range q, ach (((i : ℝ) + 2) / ((q : ℝ) + 1)) *
        Real.exp (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) =
        ∑ i ∈ Finset.range q, Real.exp (θ * ach (((i : ℝ) + 2) / ((q : ℝ) + 1))) *
          ach (((i : ℝ) + 2) / ((q : ℝ) + 1)) := Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [h1] at hgain
    linarith
  have hnp' := (ENNReal.tendsto_ofReal hnp).comp hn
  rw [ENNReal.ofReal_zero] at hnp'
  haveI := isProbabilityMeasure_tor 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnp'
    (Eventually.of_forall fun m => zero_le) ?_
  filter_upwards [hexp.eventually (gt_mem_nhds hlt), h.R_top.eventually_ge_atTop 0,
    (tendsto_log_nat.comp hn).eventually_gt_atTop 0, hn.eventually_gt_atTop 0] with m h1 h2 h3 h4
  simp only [Function.comp_apply] at h3 ⊢
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  refine measure_mono fun x hx a ha => ?_
  have hn0 : (0 : ℝ) < n m := Nat.cast_pos.2 h4
  have hinj : Function.Injective x := fun i j hij => by
    by_contra hne
    have h5 := hx j
    rw [wT_eq_zero_of_mem (show x j ∈ x '' {j}ᶜ from ⟨i, hne, hij⟩)] at h5
    exact absurd h5 (not_lt.2 (Real.rpow_nonneg hn0.le _))
  have hL : 0 < numI (2 * q + 1) ℓ (n m) * (2 * q + 1) :=
    Nat.mul_pos ((Nat.zero_le _).trans_lt a.2) (by omega)
  obtain ⟨j, hj⟩ := wT_le_of_pattern hΩ h2 hL hinj ha (by simp [cnt])
  refine absurd (hx j) (not_lt.2 (hj.trans ?_))
  rw [Real.rpow_def_of_pos hn0]
  refine Real.exp_le_exp.2 ?_
  have h5 := mul_le_mul_of_nonneg_left h1.le h3.le
  refine le_trans (Eq.le ?_) h5
  rw [mul_sub, mul_left_comm _ 2, Finset.mul_sum (a := Real.log (n m))]
  congr 1
  · rw [lam]; field_simp
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp

end

end RandomNodeTrigonometricInterpolationHasSecond
