/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarKernel
public import RandomNodeTrigonometricInterpolationHasSecond.PlanarGrad
public import Mathlib.Data.List.OfFn
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Moments of the products of pair factors (Lemma 20)

The sum over subsets of the near points is replaced by a sum over all finite sequences of distinct
points, which is a geometric series.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

/-! ## Domination of the products by the kernel -/

lemma rpow_neg_add {x : ℝ≥0∞} (hx : x ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    x ^ (-(a + b)) = x ^ (-a) * x ^ (-b) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.rpow_add_of_nonneg _ _ ha hb,
    ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg hb hx))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg ha hx))]

lemma rpow_neg_mono_exp {x : ℝ≥0∞} (hx : x ≤ 1) {a b : ℝ} (h : a ≤ b) : x ^ (-a) ≤ x ^ (-b) :=
  ENNReal.rpow_le_rpow_of_exponent_ge hx (neg_le_neg h)

lemma rpow_neg_anti {x y : ℝ≥0∞} (h : x ≤ y) {a : ℝ} (ha : 0 ≤ a) : y ^ (-a) ≤ x ^ (-a) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h ha)

lemma ofReal_mm_rpow {ℓ : ℝ} (hℓ : 0 < ℓ) (c c' : Tor 2) (p : ℝ) :
    ENNReal.ofReal (mm ℓ c c') ^ (-(2 * p)) = ENNReal.ofReal (ℓ * ‖c‖) ^ (-(2 * p)) *
      (ENNReal.ofReal (sn c c') ^ (-(4 / 5 * p)) * ENNReal.ofReal (ℓ * ‖c'‖) ^ (-(6 / 5 * p))) := by
  have h0 := sn_nonneg c c'
  have h1 : 0 ≤ ℓ * ‖c‖ := by positivity
  have h2 : 0 ≤ ℓ * ‖c'‖ := by positivity
  unfold mm
  generalize ℓ * ‖c‖ = X at *
  generalize ℓ * ‖c'‖ = X' at *
  rw [ENNReal.ofReal_mul h1, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg h0 (by norm_num),
    ← ENNReal.ofReal_rpow_of_nonneg h2 (by norm_num),
    ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)),
    ENNReal.mul_rpow_of_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top),
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  congr 3 <;> ring

lemma ofReal_near {ℓ s₀ : ℝ} (hs₀ : s₀ ≤ 1) {c : Tor 2} (hc : ℓ * ‖c‖ < s₀) :
    ENNReal.ofReal (ℓ * ‖c‖) ≤ 1 := by
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)

/-- One step of the kernel dominates powers of both factors. -/
lemma le_tk {ℓ s₀ : ℝ} (hs₀ : s₀ ≤ 1) (u : Tor 2) {c : Tor 2} (hc : ℓ * ‖c‖ < s₀) {a b : ℝ}
    (ha : a ≤ 255 / 128) (hb : b ≤ 9 / 10) :
    ENNReal.ofReal (ℓ * ‖c‖) ^ (-a) * ENNReal.ofReal (sn u c) ^ (-b) ≤ tk ℓ s₀ u c := by
  rw [tk, if_pos hc]
  have h1 : ENNReal.ofReal (sn u c) ≤ 1 := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (sn_le_one u c)
  exact mul_le_mul' (rpow_neg_mono_exp (ofReal_near hs₀ hc) ha) (rpow_neg_mono_exp h1 hb)

lemma le_tk' {ℓ s₀ : ℝ} (hs₀ : s₀ ≤ 1) (u : Tor 2) {c : Tor 2} (hc : ℓ * ‖c‖ < s₀) {a : ℝ}
    (ha : a ≤ 255 / 128) : ENNReal.ofReal (ℓ * ‖c‖) ^ (-a) ≤ tk ℓ s₀ u c := by
  have := le_tk hs₀ u hc ha (show (0 : ℝ) ≤ 9 / 10 by norm_num)
  simpa using this

/-- Regrouping of the exponents along an ordered list. -/
lemma PA_rpow_le {ℓ s₀ p : ℝ} (hℓ : 0 < ℓ) (hs₀ : s₀ ≤ 1) (hp1 : 1 ≤ p) (hp2 : p ≤ 9 / 8) :
    ∀ (L : List (Tor 2)) (c : Tor 2), (c :: L).Pairwise (fun c c' => ‖c‖ ≤ ‖c'‖) →
      (∀ x ∈ c :: L, ℓ * ‖x‖ < s₀) →
      ENNReal.ofReal (PA ℓ (c :: L)) ^ (-(2 * p)) ≤
        ENNReal.ofReal (ℓ * ‖c‖) ^ (-(2 * p)) * PhiF ℓ s₀ c L
  | [], c, _, _ => by simp [PA, PhiF]
  | c' :: L, c, hL, hn => by
    rw [List.pairwise_cons] at hL
    have hc' : ℓ * ‖c'‖ < s₀ := hn c' (by simp)
    set X' := ENNReal.ofReal (ℓ * ‖c'‖) with hX'
    have hX'1 : X' ≤ 1 := ofReal_near hs₀ hc'
    have hX't : X' ≠ ⊤ := ENNReal.ofReal_ne_top
    -- the remaining list costs a square root of the last distance
    have hrest : ENNReal.ofReal (PA ℓ L) ^ (-(2 * p)) ≤ X' ^ (-(1 / 2) : ℝ) * PhiF ℓ s₀ c' L := by
      cases L with
      | nil => simpa [PA, PhiF] using one_le_rpow_neg hX'1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      | cons d M =>
        have hd : ℓ * ‖d‖ < s₀ := hn d (by simp)
        have hcd : ‖c'‖ ≤ ‖d‖ := (List.pairwise_cons.1 hL.2).1 d (by simp)
        have hXd : X' ≤ ENNReal.ofReal (ℓ * ‖d‖) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcd hℓ.le)
        have ih := PA_rpow_le hℓ hs₀ hp1 hp2 M d (List.pairwise_cons.1 hL.2).2
          (fun x hx => hn x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)))
        refine ih.trans ?_
        have e1 : ENNReal.ofReal (ℓ * ‖d‖) ^ (-(2 * p)) =
            ENNReal.ofReal (ℓ * ‖d‖) ^ (-(1 / 2) : ℝ) *
              ENNReal.ofReal (ℓ * ‖d‖) ^ (-(2 * p - 1 / 2)) := by
          rw [← rpow_neg_add ENNReal.ofReal_ne_top (by norm_num) (by linarith)]
          congr 1; ring
        rw [e1, mul_assoc, PhiF]
        exact mul_le_mul' (rpow_neg_anti hXd (by norm_num))
          (mul_le_mul' (le_tk' hs₀ c' hd (by linarith)) le_rfl)
    have hm := mm_nonneg hℓ.le c c'
    rw [PA, ENNReal.ofReal_mul hm, ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top, ofReal_mm_rpow hℓ, PhiF]
    calc _ ≤ ENNReal.ofReal (ℓ * ‖c‖) ^ (-(2 * p)) * (ENNReal.ofReal (sn c c') ^ (-(4 / 5 * p)) *
          X' ^ (-(6 / 5 * p))) * (X' ^ (-(1 / 2) : ℝ) * PhiF ℓ s₀ c' L) :=
          mul_le_mul' le_rfl hrest
      _ = ENNReal.ofReal (ℓ * ‖c‖) ^ (-(2 * p)) * ((X' ^ (-(6 / 5 * p + 1 / 2)) *
          ENNReal.ofReal (sn c c') ^ (-(4 / 5 * p))) * PhiF ℓ s₀ c' L) := by
          rw [rpow_neg_add hX't (by linarith) (by norm_num)]; ring
      _ ≤ _ := mul_le_mul' le_rfl
          (mul_le_mul' (le_tk hs₀ c hc' (by linarith) (by linarith)) le_rfl)

/-- The product of the first claim of Lemma 19. -/
lemma PA_le_Phi {ℓ s₀ : ℝ} (hℓ : 0 < ℓ) (hs₀ : s₀ ≤ 1) (L : List (Tor 2)) (c : Tor 2)
    (hL : (c :: L).Pairwise fun c c' => ‖c‖ ≤ ‖c'‖) (hn : ∀ x ∈ c :: L, ℓ * ‖x‖ < s₀) :
    ENNReal.ofReal (PA ℓ (c :: L)) ^ (-(2 * (271 / 256)) : ℝ) ≤
      ENNReal.ofReal (ℓ * ‖c‖) ^ (-(1 / 8) : ℝ) * PhiF ℓ s₀ 0 (c :: L) := by
  refine (PA_rpow_le hℓ hs₀ (by norm_num) (by norm_num) L c hL hn).trans ?_
  have e1 : (-(2 * (271 / 256)) : ℝ) = -(1 / 8 + 255 / 128) := by norm_num
  rw [e1, rpow_neg_add ENNReal.ofReal_ne_top (by norm_num) (by norm_num), mul_assoc, PhiF]
  exact mul_le_mul' le_rfl (mul_le_mul' (le_tk' hs₀ 0 (hn c (by simp)) le_rfl) le_rfl)

/-- The product of the second claim of Lemma 19. -/
lemma PB_le_Phi {ℓ s₀ : ℝ} (hℓ : 0 < ℓ) (hs₀ : s₀ ≤ 1) (L : List (Tor 2))
    (hL : L.Pairwise fun c c' => ‖c‖ ≤ ‖c'‖) (hn : ∀ x ∈ L, ℓ * ‖x‖ < s₀) :
    ENNReal.ofReal (PB ℓ L) ^ (-(9 / 8) : ℝ) ≤ PhiF ℓ s₀ 0 L := by
  cases L with
  | nil => simp [PB, PhiF]
  | cons c L =>
    have hc : ℓ * ‖c‖ < s₀ := hn c (by simp)
    have hP := PA_nonneg hℓ.le L
    have hrest : ENNReal.ofReal (PA ℓ L) ^ (-(2 * (9 / 8)) : ℝ) ≤
        ENNReal.ofReal (ℓ * ‖c‖) ^ (-(1 / 2) : ℝ) * PhiF ℓ s₀ c L := by
      cases L with
      | nil =>
        simpa [PA, PhiF] using
          one_le_rpow_neg (ofReal_near hs₀ hc) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      | cons d M =>
        have hd : ℓ * ‖d‖ < s₀ := hn d (by simp)
        have hcd : ‖c‖ ≤ ‖d‖ := (List.pairwise_cons.1 hL).1 d (by simp)
        refine (PA_rpow_le hℓ hs₀ (by norm_num) le_rfl M d (List.pairwise_cons.1 hL).2
          fun x hx => hn x (List.mem_cons_of_mem _ hx)).trans ?_
        have e1 : (-(2 * (9 / 8)) : ℝ) = -(1 / 2 + 7 / 4) := by norm_num
        rw [e1, rpow_neg_add ENNReal.ofReal_ne_top (by norm_num) (by norm_num), mul_assoc, PhiF]
        exact mul_le_mul' (rpow_neg_anti (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left hcd hℓ.le)) (by norm_num))
          (mul_le_mul' (le_tk' hs₀ c hd (by norm_num)) le_rfl)
    have e2 : ENNReal.ofReal (PA ℓ L ^ 2) ^ (-(9 / 8) : ℝ) =
        ENNReal.ofReal (PA ℓ L) ^ (-(2 * (9 / 8)) : ℝ) := by
      rw [ENNReal.ofReal_pow hP, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    rw [PB, ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top, e2, PhiF]
    calc _ ≤ ENNReal.ofReal (ℓ * ‖c‖) ^ (-(9 / 8) : ℝ) *
          (ENNReal.ofReal (ℓ * ‖c‖) ^ (-(1 / 2) : ℝ) * PhiF ℓ s₀ c L) :=
          mul_le_mul' le_rfl hrest
      _ = ENNReal.ofReal (ℓ * ‖c‖) ^ (-(9 / 8 + 1 / 2) : ℝ) * PhiF ℓ s₀ c L := by
          rw [rpow_neg_add ENNReal.ofReal_ne_top (by norm_num) (by norm_num), mul_assoc]
      _ ≤ _ := mul_le_mul' (le_tk' hs₀ 0 hc (by norm_num)) le_rfl

/-! ## Integration one point at a time -/

instance prob_tor (d : ℕ) : IsProbabilityMeasure (volume : Measure (Tor d)) :=
  ⟨volume_torus_univ_eq_one d⟩

instance prob_nodes (m d : ℕ) : IsProbabilityMeasure (volume : Measure (Fin m → Tor d)) :=
  ⟨volume_nodes_univ_eq_one m d⟩

section update
variable {m : ℕ} {E : Type*} [MeasureSpace E] [IsProbabilityMeasure (volume : Measure E)]

lemma measurePreserving_update (i : Fin m) :
    MeasurePreserving (fun p : E × (Fin m → E) => Function.update p.2 i p.1)
      (volume.prod volume) volume := by
  have hm : Measurable fun p : E × (Fin m → E) => Function.update p.2 i p.1 := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases h : j = i
    · subst h; simpa using measurable_fst
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have : (fun p : E × (Fin m → E) => Function.update p.2 i p.1) ⁻¹' (univ.pi s) =
      s i ×ˢ univ.pi (Function.update s i univ) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h1
      · simpa [Function.update_of_ne hj] using h2 j
  rw [this, Measure.prod_prod, volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => volume (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma lintegral_update (i : Fin m) {f : (Fin m → E) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v, f v = ∫⁻ z, ∫⁻ v, f (Function.update v i z) := by
  have hm : Measurable fun p : E × (Fin m → E) => f (Function.update p.2 i p.1) :=
    hf.comp (measurePreserving_update (E := E) i).measurable
  rw [← (measurePreserving_update (E := E) i).lintegral_comp hf, lintegral_prod _ hm.aemeasurable]

end update

lemma measurable_PhiF {X : Type*} [MeasurableSpace X] (ℓ s₀ : ℝ) {m : ℕ} {v : X → Fin m → Tor 2}
    (hv : Measurable v) :
    ∀ (l : List (Fin m)) {u : X → Tor 2}, Measurable u →
      Measurable fun a => PhiF ℓ s₀ (u a) (l.map (v a))
  | [], u, _ => by simp only [List.map_nil, PhiF]; exact measurable_const
  | i :: l, u, hu => by
    simp only [List.map_cons, PhiF]
    have hi : Measurable fun a => v a i := (measurable_pi_apply i).comp hv
    exact ((measurable_tk ℓ s₀).comp (hu.prodMk hi)).mul (measurable_PhiF ℓ s₀ hv l hi)

lemma measurable_PhiF' (ℓ s₀ : ℝ) {m : ℕ} (l : List (Fin m)) (u : Tor 2) :
    Measurable fun v : Fin m → Tor 2 => PhiF ℓ s₀ u (l.map v) :=
  measurable_PhiF ℓ s₀ measurable_id l measurable_const

lemma measurable_tk' (ℓ s₀ : ℝ) (u : Tor 2) : Measurable fun z => tk ℓ s₀ u z := by
  have h1 : Measurable fun v : Tor 2 => ℓ * ‖v‖ := (continuous_const.mul continuous_norm).measurable
  have h2 : Measurable fun v : Tor 2 => sn u v :=
    measurable_sn.comp (measurable_prodMk_left (x := u))
  unfold tk
  refine Measurable.ite (measurableSet_lt h1 measurable_const) ?_ measurable_const
  exact (h1.ennreal_ofReal.pow_const _).mul (h2.ennreal_ofReal.pow_const _)

lemma lintegral_PhiF_le {ℓ s₀ : ℝ} {A : ℝ≥0∞} (hA : ∀ u, ∫⁻ v, tk ℓ s₀ u v ≤ A) {m : ℕ}
    (l : List (Fin m)) (hl : l.Nodup) (u : Tor 2) :
    ∫⁻ v : Fin m → Tor 2, PhiF ℓ s₀ u (l.map v) ≤ A ^ l.length := by
  induction l generalizing u with
  | nil => simp [PhiF]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    have h1 : ∀ (z : Tor 2) (v : Fin m → Tor 2),
        PhiF ℓ s₀ u ((i :: l).map (Function.update v i z)) =
          tk ℓ s₀ u z * PhiF ℓ s₀ z (l.map v) := fun z v => by
      have : l.map (Function.update v i z) = l.map v :=
        List.map_congr_left fun j hj => Function.update_of_ne (by rintro rfl; exact hl.1 hj) _ _
      rw [List.map_cons, PhiF, Function.update_self, this]
    have h2 : ∀ z, ∫⁻ v : Fin m → Tor 2, tk ℓ s₀ u z * PhiF ℓ s₀ z (l.map v) ≤
        tk ℓ s₀ u z * A ^ l.length := fun z => by
      rw [lintegral_const_mul _ (measurable_PhiF' ℓ s₀ l z)]
      exact mul_le_mul' le_rfl (ih hl.2 z)
    rw [lintegral_update i (measurable_PhiF' ℓ s₀ (i :: l) u)]
    calc _ = ∫⁻ z, ∫⁻ v : Fin m → Tor 2, tk ℓ s₀ u z * PhiF ℓ s₀ z (l.map v) :=
          lintegral_congr fun z => lintegral_congr fun v => h1 z v
      _ ≤ ∫⁻ z, tk ℓ s₀ u z * A ^ l.length := lintegral_mono h2
      _ = (∫⁻ z, tk ℓ s₀ u z) * A ^ l.length := lintegral_mul_const _ (measurable_tk' ℓ s₀ u)
      _ ≤ A * A ^ l.length := mul_le_mul' (hA u) le_rfl
      _ = _ := by rw [List.length_cons, pow_succ']

/-- Configurations in which some sequence of distinct points has a large product. -/
def BigPhi (ℓ s₀ : ℝ) {m : ℕ} (I : Finset (Fin m)) (lam : ℝ≥0∞) : Set (Fin m → Tor 2) :=
  {v | ∃ l : List (Fin m), l.Nodup ∧ (∀ i ∈ l, i ∈ I) ∧ lam ≤ PhiF ℓ s₀ 0 (l.map v)}

lemma measurableSet_BigPhi (ℓ s₀ : ℝ) {m : ℕ} (I : Finset (Fin m)) (lam : ℝ≥0∞) :
    MeasurableSet (BigPhi ℓ s₀ I lam) := by
  have : BigPhi ℓ s₀ I lam = ⋃ l : List (Fin m), ⋃ (_ : l.Nodup ∧ ∀ i ∈ l, i ∈ I),
      {v | lam ≤ PhiF ℓ s₀ 0 (l.map v)} := by
    ext v; simp [BigPhi, and_assoc]
  rw [this]
  exact MeasurableSet.iUnion fun l => MeasurableSet.iUnion fun _ =>
    measurableSet_le measurable_const (measurable_PhiF' ℓ s₀ _ _)

/-- Markov's inequality for the sum over all sequences: a geometric series. -/
lemma volume_BigPhi_le {ℓ s₀ : ℝ} {A : ℝ≥0∞} (hA : ∀ u, ∫⁻ v, tk ℓ s₀ u v ≤ A) {m : ℕ}
    (I : Finset (Fin m)) (hI : I.card * A ≤ 2⁻¹) {lam : ℝ≥0∞} (h0 : lam ≠ 0) (h1 : lam ≠ ⊤) :
    volume (BigPhi ℓ s₀ I lam) ≤ 2 / lam := by
  have hsub : BigPhi ℓ s₀ I lam ⊆ ⋃ k : ℕ, ⋃ f : Fin k → I,
      {v | (List.ofFn fun j => (f j : Fin m)).Nodup ∧
        lam ≤ PhiF ℓ s₀ 0 ((List.ofFn fun j => (f j : Fin m)).map v)} := by
    rintro v ⟨l, hl, hlI, h⟩
    refine mem_iUnion.2 ⟨l.length, mem_iUnion.2 ⟨fun j => ⟨l.get j, hlI _ (l.get_mem j)⟩, ?_⟩⟩
    have : (List.ofFn fun j : Fin l.length => l.get j) = l := List.ofFn_get l
    simp only [this]
    exact ⟨hl, h⟩
  have hone : ∀ (k : ℕ) (f : Fin k → I), volume {v : Fin m → Tor 2 |
      (List.ofFn fun j => (f j : Fin m)).Nodup ∧
        lam ≤ PhiF ℓ s₀ 0 ((List.ofFn fun j => (f j : Fin m)).map v)} ≤ A ^ k / lam := by
    intro k f
    by_cases hn : (List.ofFn fun j => (f j : Fin m)).Nodup
    · simp only [hn, true_and]
      refine (meas_ge_le_lintegral_div (measurable_PhiF' ℓ s₀ _ _).aemeasurable h0 h1).trans ?_
      gcongr
      have := lintegral_PhiF_le hA _ hn 0
      rwa [List.length_ofFn] at this
    · simp [hn]
  calc _ ≤ ∑' k : ℕ, ∑ f : Fin k → I, A ^ k / lam := by
        refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
        refine ENNReal.tsum_le_tsum fun k => ?_
        refine (measure_iUnion_le _).trans ?_
        rw [tsum_fintype]
        exact Finset.sum_le_sum fun f _ => hone k f
    _ ≤ ∑' k : ℕ, (2⁻¹ : ℝ≥0∞) ^ k / lam := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, ← mul_div_assoc, ← mul_pow]
        gcongr
    _ = _ := by
        simp_rw [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
