/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Tail
public import RandomNodeTrigonometricInterpolationHasSecond.FarPairs

/-!
# Second moment of the sum of the truncated local reciprocals (Section 15, lower bound)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

/-- `min (1 / W) T` at the further point of a sample. -/
def fullX (Ω : Set (Fin 2 → ℝ)) (ρ T : ℝ) {m : ℕ} (z : Smp 2 m) : ℝ :=
  tr T (wT (Qf Ω ρ) (range z.1) z.2)

/-- The same for the nodes in a box. -/
def locY (Ω : Set (Fin 2 → ℝ)) (ρ : ℝ) (L : ℕ) (T : ℝ) {m : ℕ} (z : Smp 2 m) : ℝ :=
  tr T (wT (Qf Ω ρ) (locS ρ L (range z.1) z.2) z.2)

section basic

variable {ρ T : ℝ} {L m : ℕ}

lemma measurable_fullX (hT : 0 < T) : Measurable (fullX Ω ρ T : Smp 2 m → ℝ) :=
  (continuous_tr hT).measurable.comp (measurable_wT_smp _ _)

lemma measurable_locY (hT : 0 < T) : Measurable (locY Ω ρ L T : Smp 2 m → ℝ) :=
  (continuous_tr hT).measurable.comp (measurable_wT_loc _ _ _ _)

lemma locY_nonneg (hT : 0 < T) (z : Smp 2 m) : 0 ≤ locY Ω ρ L T z := (tr_pos hT _).le

lemma locY_le (hT : 0 < T) (z : Smp 2 m) : locY Ω ρ L T z ≤ T := tr_le hT _

lemma integrable_fullX (hT : 0 < T) : Integrable (fullX Ω ρ T : Smp 2 m → ℝ) :=
  integrable_tr (measurable_wT_smp _ _) hT

lemma integrable_locY (hT : 0 < T) : Integrable (locY Ω ρ L T : Smp 2 m → ℝ) :=
  integrable_tr (measurable_wT_loc _ _ _ _) hT

lemma locY_le_fullX {T' : ℝ} (hT : 0 < T) (h : T ≤ T') (z : Smp 2 m) :
    locY Ω ρ L T z ≤ fullX Ω ρ T' z :=
  (tr_mono hT h).trans (tr_anti (hT.trans_le h) (wT_anti (locS_subset _ _ _ _) _))

end basic

/-- Integrals over the nodes of functions of the view from one node. -/
lemma integral_node {d m : ℕ} (i : Fin (m + 1)) {f : Smp d m → ℝ} (hf : Measurable f) :
    ∫ x : Fin (m + 1) → Tor d, f (nodeMap i x) = ∫ z, f z := by
  rw [← (mp_node i).map_eq, integral_map (mp_node i).measurable.aemeasurable
    hf.aestronglyMeasurable]

/-- The local functional as a function of the rescaled configuration. -/
def cfgF (Ω : Set (Fin 2 → ℝ)) (ρ T : ℝ) (S : Set (Fin 2 → ℝ)) : ℝ :=
  tr T (wT (Qf Ω ρ) (toT ρ '' S) 0)

lemma cfgF_cfg {ρ T : ℝ} (hρ : ρ ≠ 0) (L : ℕ) (S : Set (Tor 2)) (y : Tor 2) :
    cfgF Ω ρ T (cfg ρ L S y) = tr T (wT (Qf Ω ρ) (locS ρ L S y) y) := by
  rw [cfgF, wT_cfg hρ]

lemma measurable_cfgF {ρ T : ℝ} (hT : 0 < T) (k : ℕ) :
    Measurable fun u : Fin k → Fin 2 → ℝ => cfgF Ω ρ T (range u) := by
  refine (continuous_tr hT).measurable.comp ?_
  have h : ∀ u : Fin k → Fin 2 → ℝ, toT ρ '' range u = (fun i => toT ρ (u i)) '' univ :=
    fun u => by rw [image_univ, ← range_comp]; rfl
  simp_rw [h]
  exact measurable_wT_image (fun i => (continuous_toT _).comp (continuous_apply i))
    continuous_const _

/-- The mean of the local functional grows with the number of nodes. -/
lemma mean_cfgF_le {ρ T : ℝ} (hρ : ρ ≠ 0) (hT : 0 < T) (L m : ℕ) :
    ∫ x : Fin m → Tor 2, cfgF Ω ρ T (cfg ρ L (range x) 0) ≤
      ∫ z : Smp 2 (m + 1), locY Ω ρ L T z := by
  have hf : ∀ k, Measurable fun x : Fin k → Tor 2 => cfgF Ω ρ T (cfg ρ L (range x) 0) := fun k => by
    have : (fun x : Fin k → Tor 2 => cfgF Ω ρ T (cfg ρ L (range x) 0)) =
        (locY Ω ρ L T : Smp 2 k → ℝ) ∘ fun x => (x, 0) := by
      ext x; simp only [Function.comp, locY, cfgF_cfg hρ]
    rw [this]
    exact (measurable_locY hT).comp (measurable_id.prodMk measurable_const)
  have hb : ∀ k, Integrable fun x : Fin k → Tor 2 => cfgF Ω ρ T (cfg ρ L (range x) 0) := fun k =>
    Integrable.of_bound (hf k).aestronglyMeasurable T (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]; exact abs_tr_le hT _)
  have hd := mp_drop 2 m
  have hc := mp_center 2 (m + 1)
  have e1 : ∫ z : Smp 2 (m + 1), locY Ω ρ L T z =
      ∫ x : Fin (m + 1) → Tor 2, cfgF Ω ρ T (cfg ρ L (range x) 0) := by
    rw [← hc.map_eq, integral_map hc.measurable.aemeasurable (hf _).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [← cfg_center, cfgF_cfg hρ]; rfl
  rw [e1, ← hd.map_eq, integral_map hd.measurable.aemeasurable (hf _).aestronglyMeasurable]
  refine integral_mono (hd.integrable_comp_of_integrable (hb m)) (hb _) fun x => ?_
  refine tr_anti hT (wT_anti (image_mono (inter_subset_inter_left _ (image_mono ?_))) _)
  rintro _ ⟨k, rfl⟩
  exact ⟨_, rfl⟩

lemma cnt_nodeMap {m : ℕ} (r : ℝ) (i : Fin (m + 1)) (x : Fin (m + 1) → Tor 2) :
    cnt r (nodeMap i x) = ∑ k ∈ Finset.univ.erase i, if ‖x i - x k‖ ≤ r then (1 : ℝ) else 0 := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ i),
    Fin.sum_univ_succAbove (fun k => if ‖x i - x k‖ ≤ r then (1 : ℝ) else 0) i, add_sub_cancel_left]
  simp only [cnt, nodeMap, norm_sub_rev]

/-- Weighted count of near nodes: Chernoff's bound. -/
lemma near_weight {ρ T r κ : ℝ} (hT : 0 < T) (hr : 0 ≤ r) (hκ : 0 ≤ κ) (L m : ℕ) :
    ∫ z : Smp 2 m, locY Ω ρ L T z ^ 2 * cnt r z ≤ κ * (T * ∫ z : Smp 2 m, locY Ω ρ L T z) +
      T ^ 2 * Real.exp (-κ) * Real.exp (8 * (m * (2 * r) ^ 2)) := by
  have hE : Integrable fun z : Smp 2 m => Real.exp (2 * cnt r z) :=
    Integrable.of_bound ((measurable_cnt _ _ _).const_mul 2).exp.aestronglyMeasurable
      (Real.exp (2 * (m : ℝ))) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (cnt_le _ _) (by norm_num)))
  have hY := integrable_locY (Ω := Ω) (ρ := ρ) (L := L) (m := m) hT
  calc _ ≤ ∫ z : Smp 2 m, (κ * T * locY Ω ρ L T z +
        T ^ 2 * Real.exp (-κ) * Real.exp (2 * cnt r z)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun z =>
          mul_nonneg (sq_nonneg _) (cnt_nonneg _ _))
          ((hY.const_mul _).add (hE.const_mul _)) (ae_of_all _ fun z => ?_)
        simp only
        set y := locY Ω ρ L T z
        set a := cnt r z
        have hy : 0 ≤ y := locY_nonneg hT z
        have hyT : y ≤ T := locY_le hT z
        have ha : 0 ≤ a := cnt_nonneg _ _
        rcases le_total a κ with h | h
        · have e1 : y ^ 2 * a ≤ (T * y) * κ := by
            rw [sq]; exact mul_le_mul (mul_le_mul_of_nonneg_right hyT hy) h ha (by positivity)
          have e2 : 0 ≤ T ^ 2 * Real.exp (-κ) * Real.exp (2 * a) := by positivity
          linarith
        · have e1 : a ≤ Real.exp (-κ) * Real.exp (2 * a) := by
            rw [← Real.exp_add]
            calc a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
              _ ≤ _ := Real.exp_le_exp.2 (by linarith)
          have e2 : y ^ 2 * a ≤ T ^ 2 * (Real.exp (-κ) * Real.exp (2 * a)) :=
            mul_le_mul (pow_le_pow_left₀ hy hyT 2) e1 ha (by positivity)
          have e3 : 0 ≤ κ * T * y := by positivity
          linarith
    _ ≤ _ := by
        rw [integral_add (hY.const_mul _) (hE.const_mul _), integral_const_mul, integral_const_mul,
          mul_assoc κ]
        gcongr
        exact exp_cnt 2 m hr

/-- **Section 15**, second moment of the sum of the truncated local reciprocals over `m + 2`
nodes. -/
lemma second_moment (Ω : Set (Fin 2 → ℝ)) (L : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ : ℝ) (m : ℕ), 4 * (L + 1) ≤ ρ → 1 ≤ m → a * ρ ^ 2 ≤ m →
      (m : ℝ) ≤ b * ρ ^ 2 → ∀ T κ : ℝ, 1 ≤ T → 0 ≤ κ →
        ∫ x : Fin (m + 2) → Tor 2, (∑ i, locY Ω ρ L T (nodeMap i x)) ^ 2 ≤
          (m + 2 : ℝ) * ((1 + κ) * (T * ∫ z : Smp 2 (m + 1), locY Ω ρ L T z) +
            T ^ 2 * Real.exp (-κ) * Real.exp (8 * (((m + 1 : ℕ) : ℝ) * (2 * (2 * L / ρ)) ^ 2))) +
          (m + 2 : ℝ) ^ 2 * ((1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) *
            (∫ z : Smp 2 (m + 1), locY Ω ρ L T z) ^ 2 + C * T ^ 2 / (m : ℝ) ^ 2) := by
  obtain ⟨C, hC, hF⟩ := far_pairs (d := 2) one_le_two L ha hb
  refine ⟨C, hC, fun ρ m hρ hm hma hmb T κ hT hκ => ?_⟩
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hρ0 : 0 < ρ := by linarith
  have hT0 : 0 < T := by linarith
  set r := 2 * L / ρ with hr
  have hr0 : 0 ≤ r := by positivity
  set e := ∫ z : Smp 2 (m + 1), locY Ω ρ L T z with he
  have he0 : 0 ≤ e := integral_nonneg fun z => locY_nonneg hT0 z
  let Y : Fin (m + 2) → (Fin (m + 2) → Tor 2) → ℝ := fun i x => locY Ω ρ L T (nodeMap i x)
  have hYm : ∀ i, Measurable (Y i) := fun i => (measurable_locY hT0).comp (mp_node i).measurable
  have hY0 : ∀ i x, 0 ≤ Y i x := fun i x => locY_nonneg hT0 _
  have hYT : ∀ i x, Y i x ≤ T := fun i x => locY_le hT0 _
  have hfarm : ∀ i k, Integrable fun x => if r < ‖x i - x k‖ then Y i x * Y k x else 0 :=
    fun i k => Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const
      (by fun_prop : Continuous fun x : Fin (m + 2) → Tor 2 => ‖x i - x k‖).measurable)
      ((hYm i).mul (hYm k)) measurable_const).aestronglyMeasurable (T * T) (ae_of_all _ fun x => by
        split_ifs
        · rw [Real.norm_of_nonneg (mul_nonneg (hY0 _ _) (hY0 _ _))]
          exact mul_le_mul (hYT _ _) (hYT _ _) (hY0 _ _) hT0.le
        · simp; positivity)
  have hsqi : ∀ i, Integrable fun x => Y i x ^ 2 := fun i =>
    Integrable.of_bound ((hYm i).pow_const 2).aestronglyMeasurable (T ^ 2) (ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hY0 _ _) (hYT _ _) 2)
  have hcnti : ∀ i, Integrable fun x => Y i x ^ 2 * cnt r (nodeMap i x) := fun i =>
    Integrable.of_bound (((hYm i).pow_const 2).mul ((measurable_cnt _ _ _).comp
      (mp_node i).measurable)).aestronglyMeasurable (T ^ 2 * ((m + 1 : ℕ) : ℝ))
      (ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (cnt_nonneg _ _))]
        exact mul_le_mul (pow_le_pow_left₀ (hY0 _ _) (hYT _ _) 2) (cnt_le _ _) (cnt_nonneg _ _)
          (by positivity))
  -- pointwise splitting
  have hpt : ∀ x, (∑ i, Y i x) ^ 2 ≤ ∑ i, (Y i x ^ 2 + Y i x ^ 2 * cnt r (nodeMap i x)) +
      ∑ i, ∑ k ∈ Finset.univ.erase i, (if r < ‖x i - x k‖ then Y i x * Y k x else 0) := by
    intro x
    have e1 : (∑ i, Y i x) ^ 2 = ∑ i, Y i x ^ 2 +
        ∑ i, ∑ k ∈ Finset.univ.erase i, Y i x * Y k x := by
      rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    let I : Fin (m + 2) → Fin (m + 2) → ℝ := fun i k => if ‖x i - x k‖ ≤ r then 1 else 0
    have hIs : ∀ i k, I i k = I k i := fun i k => by simp only [I, norm_sub_rev]
    have hI0 : ∀ i k, 0 ≤ I i k := fun i k => by simp only [I]; split_ifs <;> norm_num
    have e2 : ∀ i k, Y i x * Y k x ≤ (Y i x ^ 2 * I i k / 2 + Y k x ^ 2 * I i k / 2) +
        (if r < ‖x i - x k‖ then Y i x * Y k x else 0) := fun i k => by
      by_cases h : ‖x i - x k‖ ≤ r
      · simp only [I, h, if_true, if_neg (not_lt.2 h)]
        nlinarith [sq_nonneg (Y i x - Y k x)]
      · simp only [I, h, if_false, if_pos (not_le.1 h)]
        linarith
    have e3 : ∑ i, ∑ k ∈ Finset.univ.erase i, (Y i x ^ 2 * I i k / 2 + Y k x ^ 2 * I i k / 2) =
        ∑ i, Y i x ^ 2 * cnt r (nodeMap i x) := by
      have e4 : ∑ i, ∑ k ∈ Finset.univ.erase i, Y k x ^ 2 * I i k / 2 =
          ∑ i, ∑ k ∈ Finset.univ.erase i, Y i x ^ 2 * I i k / 2 := by
        rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun k => Finset.univ.erase k)
          (by intro i k; simp [ne_comm, eq_comm])]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by rw [hIs]
      simp_rw [Finset.sum_add_distrib]
      rw [e4, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [cnt_nodeMap, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by simp only [I]; ring
    rw [e1, Finset.sum_add_distrib, add_assoc, ← e3]
    gcongr
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => e2 i k
  -- far pairs
  have hfar : ∀ i k, i ≠ k → ∫ x, (if r < ‖x i - x k‖ then Y i x * Y k x else 0) ≤
      (1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) * e ^ 2 + C * T ^ 2 / (m : ℝ) ^ 2 := fun i k hik => by
    have h := hF ρ m hρ hm hma hmb (cfgF Ω ρ T) T hT
      (fun S => ⟨(tr_pos hT0 _).le, tr_le hT0 _⟩) (measurable_cfgF hT0) i k hik
    simp only [cfgF_cfg hρ0.ne', ← range_nodeMap] at h
    refine h.trans ?_
    have h2 := mean_cfgF_le (Ω := Ω) hρ0.ne' hT0 L m
    have h3 : 0 ≤ ∫ x : Fin m → Tor 2, cfgF Ω ρ T (cfg ρ L (range x) 0) :=
      integral_nonneg fun x => (tr_pos hT0 _).le
    simp only [cfgF_cfg hρ0.ne'] at h2 h3
    gcongr
  have hdiag : ∀ i, ∫ x, (Y i x ^ 2 + Y i x ^ 2 * cnt r (nodeMap i x)) ≤
      (1 + κ) * (T * e) + T ^ 2 * Real.exp (-κ) *
        Real.exp (8 * (((m + 1 : ℕ) : ℝ) * (2 * r) ^ 2)) := fun i => by
    rw [integral_add (hsqi i) (hcnti i)]
    have h1 : ∫ x, Y i x ^ 2 ≤ T * e := by
      rw [integral_node i (f := fun z => locY Ω ρ L T z ^ 2) ((measurable_locY hT0).pow_const 2),
        he, ← integral_const_mul]
      refine integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
        ((integrable_locY hT0).const_mul T) (ae_of_all _ fun z => ?_)
      simp only
      rw [sq]; exact mul_le_mul_of_nonneg_right (locY_le hT0 z) (locY_nonneg hT0 z)
    have h2 : ∫ x, Y i x ^ 2 * cnt r (nodeMap i x) ≤ _ :=
      (integral_node i (f := fun z => locY Ω ρ L T z ^ 2 * cnt r z)
        (((measurable_locY hT0).pow_const 2).mul (measurable_cnt _ _ _))).trans_le
        (near_weight hT0 hr0 hκ L (m + 1))
    rw [← he] at h2
    linarith
  have hdi : ∀ i, Integrable fun x => Y i x ^ 2 + Y i x ^ 2 * cnt r (nodeMap i x) :=
    fun i => (hsqi i).add (hcnti i)
  have hi1 : Integrable fun x => ∑ i, (Y i x ^ 2 + Y i x ^ 2 * cnt r (nodeMap i x)) :=
    integrable_finsetSum _ fun i _ => hdi i
  have hi2 : Integrable fun x => ∑ i, ∑ k ∈ Finset.univ.erase i,
      (if r < ‖x i - x k‖ then Y i x * Y k x else 0) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hfarm i k
  refine (integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hi1.add hi2)
    (ae_of_all _ hpt)).trans ?_
  have hB0 : 0 ≤ (1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) * e ^ 2 + C * T ^ 2 / (m : ℝ) ^ 2 := by
    have : 0 ≤ (m : ℝ) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    positivity
  simp only [Pi.add_apply]
  rw [integral_add hi1 hi2, integral_finsetSum _ fun i _ => hdi i,
    integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hfarm i k]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun i _ => hdiag i).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  · calc _ ≤ ∑ _i : Fin (m + 2), ∑ _k : Fin (m + 2),
          ((1 + C * (m : ℝ) ^ (-(1 / 2) : ℝ)) * e ^ 2 + C * T ^ 2 / (m : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [integral_finsetSum _ fun k _ => hfarm i k]
          refine (Finset.sum_le_sum fun k hk => hfar i k (Finset.ne_of_mem_erase hk).symm).trans ?_
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hB0
      _ = _ := by simp; ring

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
