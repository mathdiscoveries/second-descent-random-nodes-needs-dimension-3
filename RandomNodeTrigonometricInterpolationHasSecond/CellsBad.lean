/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Cells

/-!
# Bad cells: geometry and probability

A cell is bad when it holds too many nodes or when one of its nodes has a small residual with
respect to the others, at the scale of the cell. Sections 9 and 10 of the written proof delete the
nodes in bad cells of the grid of all cells whose centres have coordinates in `(4 K)⁻¹ ℤ`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Cells

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal

noncomputable section

variable {d m : ℕ}

/-- The configuration of the nodes with indices in `I` at the magnified positions `w` is bad: more
than `k₀` nodes, or a node whose residual with respect to the others is below `τ`. -/
def BadE (Q : Finset (Fin d → ℤ)) (k₀ τ : ℝ) (I : Finset (Fin m)) (w : Fin m → Tor d) : Prop :=
  k₀ < I.card ∨ ∃ i ∈ I, wT Q (w '' ((I : Set (Fin m)) \ {i})) (w i) < τ

lemma measurableSet_badE (Q : Finset (Fin d → ℤ)) (k₀ τ : ℝ) (I : Finset (Fin m)) :
    MeasurableSet {w : Fin m → Tor d | BadE Q k₀ τ I w} := by
  have h1 : {w : Fin m → Tor d | BadE Q k₀ τ I w} = {_w | k₀ < I.card} ∪
      ⋃ i ∈ I, {w | wT Q (w '' ((I : Set (Fin m)) \ {i})) (w i) < τ} := by
    ext w; simp [BadE]
  rw [h1]
  refine (MeasurableSet.const _).union (Finset.measurableSet_biUnion _ fun i _ => ?_)
  exact measurableSet_lt (measurable_wT_image (fun j => continuous_apply j) (continuous_apply i) _)
    measurable_const

lemma badE_congr {Q : Finset (Fin d → ℤ)} {k₀ τ : ℝ} {I : Finset (Fin m)} {w w' : Fin m → Tor d}
    (h : ∀ i ∈ I, w i = w' i) : BadE Q k₀ τ I w ↔ BadE Q k₀ τ I w' := by
  refine or_congr Iff.rfl (exists_congr fun i => and_congr_right fun hi => ?_)
  have : w '' ((I : Set (Fin m)) \ {i}) = w' '' ((I : Set (Fin m)) \ {i}) :=
    image_congr fun j hj => h j hj.1
  rw [this, h i hi]

lemma badE_sub {Q : Finset (Fin d → ℤ)} {k₀ τ : ℝ} {I : Finset (Fin m)} (w : Fin m → Tor d)
    (z : Tor d) : BadE Q k₀ τ I (fun i => w i - z) ↔ BadE Q k₀ τ I w := by
  refine or_congr Iff.rfl (exists_congr fun i => and_congr_right fun _ => ?_)
  have : (fun i => w i - z) '' ((I : Set (Fin m)) \ {i}) =
      (fun x => x - z) '' (w '' ((I : Set (Fin m)) \ {i})) := by rw [image_image]
  rw [this, wT_sub_right]

/-- The cell about `b` is bad for the nodes `x`. -/
def BadAt (Q : Finset (Fin d → ℤ)) (k₀ τ : ℝ) (K : ℕ) (x : Fin m → Tor d) (b : Tor d) : Prop :=
  BadE Q k₀ τ (nearI K x b) fun i => K • x i

lemma measurableSet_nearI (K : ℕ) (b : Tor d) (I : Finset (Fin m)) :
    MeasurableSet {x : Fin m → Tor d | nearI K x b = I} := by
  have h1 : {x : Fin m → Tor d | nearI K x b = I} =
      ⋂ i, {x | ‖x i - b‖ < 1 / 2 / K ↔ i ∈ I} := by
    ext x
    have : nearI K x b = I ↔ ∀ i, (‖x i - b‖ < 1 / 2 / K ↔ i ∈ I) := by
      rw [Finset.ext_iff]; simp [nearI]
    simpa using this
  rw [h1]
  refine MeasurableSet.iInter fun i => ?_
  have h2 : MeasurableSet {x : Fin m → Tor d | ‖x i - b‖ < 1 / 2 / K} :=
    measurableSet_lt ((measurable_pi_apply i).sub_const _).norm measurable_const
  by_cases h : i ∈ I
  · simpa [h] using h2
  · simp only [h, iff_false]; exact h2.compl

lemma measurableSet_badAt (Q : Finset (Fin d → ℤ)) (k₀ τ : ℝ) (K : ℕ) (b : Tor d) :
    MeasurableSet {x : Fin m → Tor d | BadAt Q k₀ τ K x b} := by
  have hK : Measurable fun (x : Fin m → Tor d) i => K • x i := by
    refine measurable_pi_iff.2 fun i => ?_
    have h := (measurable_nsmul_sub K (0 : Tor d)).comp (measurable_pi_apply (X := fun _ : Fin m => Tor d) i)
    simp only [sub_zero] at h; exact h
  have h1 : {x : Fin m → Tor d | BadAt Q k₀ τ K x b} = ⋃ I : Finset (Fin m),
      {x | nearI K x b = I} ∩ (fun x i => K • x i) ⁻¹' {w | BadE Q k₀ τ I w} := by
    ext x; simp [BadAt]
  rw [h1]
  exact MeasurableSet.iUnion fun I =>
    (measurableSet_nearI K b I).inter (hK (measurableSet_badE Q k₀ τ I))

/-! ### Geometry of the refined grid -/

/-- Offsets of the four grids for each coordinate. -/
def off (K : ℕ) (e : Fin d → Fin 4) : Tor d :=
  fun a => ((((e a : ℕ) : ℝ) / (4 * K) : ℝ) : UnitAddCircle)

lemma abs_sub_round_div {K : ℕ} (hK : 1 ≤ K) (r : ℝ) :
    |r - round (4 * K * r) / (4 * K)| ≤ 1 / (8 * K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : r - round (4 * K * r) / (4 * K) = (4 * K * r - round (4 * K * r)) / (4 * K) := by
    field_simp
  rw [h1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * K), div_le_iff₀ (by positivity)]
  refine (abs_sub_round _).trans_eq ?_
  field_simp; norm_num

lemma norm_coe_le (r : ℝ) : ‖(r : UnitAddCircle)‖ ≤ |r| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le r 0

/-- Each point is close to the centre of some cell of the refined grid. -/
lemma exists_cen {K : ℕ} (hK : 1 ≤ K) (s : Tor d) :
    ∃ (e : Fin d → Fin 4) (κ : Fin d → Fin K), ‖s - (off K e + cen K κ)‖ ≤ 1 / (8 * K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∀ a, ∃ (e : Fin 4) (κ : Fin K),
      ‖s a - ((((e : ℕ) : ℝ) / (4 * K) : ℝ) + (((κ : ℕ) : ℝ) / K : ℝ) : UnitAddCircle)‖ ≤
        1 / (8 * K) := fun a => by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (s a)
    change (r : UnitAddCircle) = s a at hr
    rw [← hr]
    set j : ℤ := round (4 * K * r)
    have hKz : (0 : ℤ) < K := by exact_mod_cast hK
    have hj0 : 0 ≤ j % (4 * K) := Int.emod_nonneg _ (by omega)
    have hj1 : j % (4 * K) < 4 * K := Int.emod_lt_of_pos _ (by omega)
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = j % (4 * K) := ⟨_, Int.toNat_of_nonneg hj0⟩
    have hnK : n < 4 * K := by exact_mod_cast hn ▸ hj1
    refine ⟨⟨n % 4, Nat.mod_lt _ (by norm_num)⟩, ⟨n / 4, by omega⟩, ?_⟩
    have h2 : (((n % 4 : ℕ) : ℝ) / (4 * K) : ℝ) + ((n / 4 : ℕ) : ℝ) / K = (n : ℝ) / (4 * K) := by
      have h3 : ((n % 4 : ℕ) : ℝ) + 4 * ((n / 4 : ℕ) : ℝ) = n := by exact_mod_cast Nat.mod_add_div n 4
      rw [← h3]; field_simp
    have h4 : (j : ℝ) = n + 4 * K * (j / (4 * K) : ℤ) := by
      have : j = (n : ℤ) + 4 * K * (j / (4 * K)) := by rw [hn]; exact (Int.emod_add_mul_ediv _ _).symm
      exact_mod_cast this
    have h5 : (((n : ℝ) / (4 * K) : ℝ) : UnitAddCircle) = ((j / (4 * K) : ℝ) : UnitAddCircle) := by
      have h6 : (j / (4 * K) : ℝ) = (n : ℝ) / (4 * K) + (j / (4 * K) : ℤ) := by
        rw [h4]; field_simp
      rw [h6, AddCircle.coe_add]
      have h7 : (((j / (4 * K) : ℤ) : ℝ) : UnitAddCircle) = 0 := by
        have := AddCircle.coe_zsmul (p := (1 : ℝ)) (n := j / (4 * K)) (x := 1)
        rw [AddCircle.coe_period, smul_zero, zsmul_eq_mul, mul_one] at this
        exact this
      rw [h7, add_zero]
    rw [← AddCircle.coe_add, h2, h5, ← AddCircle.coe_sub]
    exact (norm_coe_le _).trans (abs_sub_round_div hK r)
  choose e κ h using h1
  exact ⟨e, κ, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => h a⟩

/-- A ball of radius `1 / K` is covered by `9 ^ d` balls of radius `1 / (8 K)`. -/
lemma exists_near_shift {K : ℕ} (hK : 1 ≤ K) :
    ∃ p : (Fin d → Fin 9) → Tor d, ∀ s : Tor d, ‖s‖ ≤ 1 / K → ∃ i, ‖s - p i‖ ≤ 1 / (8 * K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨fun i a => ((((i a : ℕ) - 4 : ℝ) / (4 * K) : ℝ) : UnitAddCircle), fun s hs => ?_⟩
  have h1 : ∀ a, ∃ i : Fin 9, ‖s a - ((((i : ℕ) - 4 : ℝ) / (4 * K) : ℝ) : UnitAddCircle)‖ ≤
      1 / (8 * K) := fun a => by
    obtain ⟨r', hr'⟩ := QuotientAddGroup.mk_surjective (s a)
    change (r' : UnitAddCircle) = s a at hr'
    obtain ⟨r, hr, hrn⟩ : ∃ r : ℝ, (r : UnitAddCircle) = s a ∧ |r| ≤ 1 / K := by
      refine ⟨r' - round r', ?_, ?_⟩
      · have := AddCircle.coe_zsmul (p := (1 : ℝ)) (n := round r') (x := 1)
        rw [AddCircle.coe_period, smul_zero, zsmul_eq_mul, mul_one] at this
        rw [AddCircle.coe_sub, this, sub_zero, hr']
      · rw [← UnitAddCircle.norm_eq, hr']; exact (norm_le_pi_norm s a).trans hs
    set j : ℤ := round (4 * K * r) with hj
    have h2 : |4 * K * r| ≤ 4 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * K)]
      calc 4 * K * |r| ≤ 4 * K * (1 / K) := by gcongr
        _ = 4 := by field_simp
    have h3 : |(j : ℝ)| < 5 := by
      have e1 := abs_sub_round (4 * K * r)
      have e2 : (j : ℝ) = 4 * K * r - (4 * K * r - j) := by ring
      rw [e2]
      exact (abs_sub _ _).trans_lt (by linarith)
    have h4 : |j| < 5 := by exact_mod_cast h3
    rw [abs_lt] at h4
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = j + 4 := ⟨_, Int.toNat_of_nonneg (by omega)⟩
    refine ⟨⟨n, by omega⟩, ?_⟩
    have h5 : ((n : ℝ) - 4) = j := by
      have : ((n : ℤ) : ℝ) = j + 4 := by rw [hn]; push_cast; ring
      push_cast at this; linarith
    rw [← hr, h5, ← AddCircle.coe_sub]
    exact (norm_coe_le _).trans (abs_sub_round_div hK r)
  choose i h using h1
  exact ⟨i, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => h a⟩

/-- Indices of the nodes that lie in no bad cell of the refined grid. -/
def goodI (Q : Finset (Fin d → ℤ)) (k₀ τ : ℝ) (K : ℕ) (x : Fin m → Tor d) : Finset (Fin m) :=
  Finset.univ.filter fun i => ∀ (e : Fin d → Fin 4) (κ : Fin d → Fin K),
    i ∈ nearI K x (off K e + cen K κ) → ¬ BadAt Q k₀ τ K x (off K e + cen K κ)

lemma measurableSet_mem_goodI (Q : Finset (Fin d → ℤ)) (k₀ τ : ℝ) (K : ℕ) (i : Fin m) :
    MeasurableSet {x : Fin m → Tor d | i ∈ goodI Q k₀ τ K x} := by
  have h1 : {x : Fin m → Tor d | i ∈ goodI Q k₀ τ K x} =
      ⋂ (e : Fin d → Fin 4), ⋂ (κ : Fin d → Fin K),
        ({x | ‖x i - (off K e + cen K κ)‖ < 1 / 2 / K} ∩
          {x | BadAt Q k₀ τ K x (off K e + cen K κ)})ᶜ := by
    ext x; simp [goodI, nearI]
  rw [h1]
  refine MeasurableSet.iInter fun e => MeasurableSet.iInter fun κ => ?_
  exact ((measurableSet_lt ((measurable_pi_apply i).sub_const _).norm measurable_const).inter
    (measurableSet_badAt Q k₀ τ K _)).compl

/-- Every remaining node has its neighbours in one good cell. -/
lemma exists_good_cell {Q : Finset (Fin d → ℤ)} {k₀ τ : ℝ} {K : ℕ} (hK : 1 ≤ K)
    {x : Fin m → Tor d} {i : Fin m} (hi : i ∈ goodI Q k₀ τ K x) {p : Tor d}
    (hp : ‖x i - p‖ ≤ 1 / (8 * K)) :
    ∃ b, ¬ BadAt Q k₀ τ K x b ∧ i ∈ nearI K x b ∧ ‖p - b‖ ≤ 1 / (8 * K) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨e, κ, h⟩ := exists_cen hK p
  have h1 : i ∈ nearI K x (off K e + cen K κ) := by
    simp only [nearI, Finset.mem_filter, Finset.mem_univ, true_and]
    have h2 : x i - (off K e + cen K κ) = (x i - p) + (p - (off K e + cen K κ)) := by abel
    rw [h2]
    refine (norm_add_le _ _).trans_lt ?_
    have h3 : (1 : ℝ) / (8 * K) + 1 / (8 * K) < 1 / 2 / K := by
      rw [← add_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith
  exact ⟨_, (Finset.mem_filter.1 hi).2 e κ h1, h1, h⟩

lemma good_wT {Q : Finset (Fin d → ℤ)} {k₀ τ : ℝ} {K : ℕ} (hK : 1 ≤ K) (x : Fin m → Tor d) :
    ∀ s ∈ (goodI Q k₀ τ K x).image x,
      τ ≤ wT Q (nearS K (3 / 8) ((((goodI Q k₀ τ K x).image x : Finset (Tor d)) : Set (Tor d)) \
        {s}) s) (K • s) := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hs
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨b, hb, hib, hd⟩ := exists_good_cell hK hi (p := x i)
    (by rw [sub_self, norm_zero]; positivity)
  have h1 : ¬ wT Q ((fun i => K • x i) '' ((nearI K x b : Set (Fin m)) \ {i})) (K • x i) < τ :=
    fun h => hb (Or.inr ⟨i, hib, h⟩)
  refine (not_lt.1 h1).trans (wT_anti ?_ _)
  rintro _ ⟨z, ⟨⟨hz, hzi⟩, hzn⟩, rfl⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
  refine ⟨j, ⟨?_, fun h => hzi (by rw [mem_singleton_iff.1 h]; rfl)⟩, rfl⟩
  simp only [nearI, Finset.coe_filter, Finset.mem_univ, true_and]
  change ‖x j - b‖ < 1 / 2 / K
  have h2 : x j - b = (x j - x i) + (x i - b) := by abel
  rw [h2]
  refine (norm_add_le _ _).trans_lt ?_
  have h3 : (3 : ℝ) / 8 / K + 1 / (8 * K) = 1 / 2 / K := by field_simp; norm_num
  linarith

lemma good_countBd {Q : Finset (Fin d → ℤ)} {k₀ τ : ℝ} {K : ℕ} (hK : 1 ≤ K) (hk₀ : 0 ≤ k₀)
    (x : Fin m → Tor d) : CountBd ((goodI Q k₀ τ K x).image x) K ((9 : ℝ) ^ d * k₀) := by
  intro b'
  obtain ⟨p, hp⟩ := exists_near_shift (d := d) hK
  set S := (goodI Q k₀ τ K x).image x with hS
  let B : (Fin d → Fin 9) → Finset (Fin m) := fun j =>
    (goodI Q k₀ τ K x).filter fun i => ‖x i - (b' + p j)‖ ≤ 1 / (8 * K)
  have h1 : S.filter (fun z => ‖z - b'‖ ≤ 1 / K) ⊆ Finset.univ.biUnion fun j => (B j).image x := by
    intro z hz
    obtain ⟨hz, hzn⟩ := Finset.mem_filter.1 hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨j, hj⟩ := hp _ hzn
    rw [sub_sub] at hj
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hi, hj⟩)⟩
  have h2 : ∀ j, ((B j).card : ℝ) ≤ k₀ := fun j => by
    rcases (B j).eq_empty_or_nonempty with h0 | ⟨i, hi⟩
    · rw [h0]; simpa using hk₀
    · obtain ⟨hi, hin⟩ := Finset.mem_filter.1 hi
      obtain ⟨b, hb, _, hd⟩ := exists_good_cell hK hi hin
      have h3 : ((nearI K x b).card : ℝ) ≤ k₀ := not_lt.1 fun h => hb (Or.inl h)
      refine le_trans ?_ h3
      have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
      exact_mod_cast Finset.card_le_card fun l hl => by
        have hl' := (Finset.mem_filter.1 hl).2
        simp only [nearI, Finset.mem_filter, Finset.mem_univ, true_and]
        have h4 : x l - b = (x l - (b' + p j)) + (b' + p j - b) := by abel
        rw [h4]
        refine (norm_add_le _ _).trans_lt ?_
        have h3 : (1 : ℝ) / (8 * K) + 1 / (8 * K) < 1 / 2 / K := by
          rw [← add_div, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
  calc ((S.filter fun z => ‖z - b'‖ ≤ 1 / K).card : ℝ)
      ≤ ((Finset.univ.biUnion fun j => (B j).image x).card : ℝ) := by
        exact_mod_cast Finset.card_le_card h1
    _ ≤ ∑ j : Fin d → Fin 9, ((B j).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le.trans
          (Finset.sum_le_sum fun j _ => Finset.card_image_le)
    _ ≤ ∑ _j : Fin d → Fin 9, k₀ := Finset.sum_le_sum fun j _ => h2 j
    _ = _ := by simp

/-! ### Probability of a bad cell -/

/-- Probability that some of `k` independent uniform points has a small residual. -/
def pbad (Q : Finset (Fin d → ℤ)) (τ : ℝ) (k : ℕ) : ℝ :=
  volume.real {x : Fin k → Tor d | ∃ i, wT Q (x '' {i}ᶜ) (x i) < τ}

/-- The second alternative of a bad cell only sees the nodes of the cell. -/
lemma volume_badE_le {Q : Finset (Fin d → ℤ)} {k₀ τ : ℝ} {I : Finset (Fin m)}
    (hI : (I.card : ℝ) ≤ k₀) :
    volume {w : Fin m → Tor d | BadE Q k₀ τ I w} = ENNReal.ofReal (pbad Q τ I.card) := by
  let e : Fin I.card → Fin m := fun j => (I.equivFin.symm j : Fin m)
  have he : Function.Injective e := Subtype.val_injective.comp I.equivFin.symm.injective
  have hr : ∀ i, i ∈ I ↔ ∃ j, e j = i := fun i =>
    ⟨fun h => ⟨I.equivFin ⟨i, h⟩, by simp [e]⟩, by rintro ⟨j, rfl⟩; exact (I.equivFin.symm j).2⟩
  have hmp := measurePreserving_comp_inj he (volume : Measure (Tor d))
  rw [pbad, ofReal_measureReal]
  have hms : MeasurableSet {x : Fin I.card → Tor d | ∃ i, wT Q (x '' {i}ᶜ) (x i) < τ} := by
    have : {x : Fin I.card → Tor d | ∃ i, wT Q (x '' {i}ᶜ) (x i) < τ} =
        ⋃ i, {x | wT Q (x '' {i}ᶜ) (x i) < τ} := by ext x; simp
    rw [this]
    exact MeasurableSet.iUnion fun i => measurableSet_lt
      (measurable_wT_image (fun j => continuous_apply j) (continuous_apply i) _) measurable_const
  have h1 := hmp.measure_preimage hms.nullMeasurableSet
  refine Eq.trans (congrArg _ ?_) h1
  ext w
  have hset : ∀ j, w '' ((I : Set (Fin m)) \ {e j}) = (w ∘ e) '' {j}ᶜ := fun j => by
    ext z
    constructor
    · rintro ⟨i, ⟨hi, hij⟩, rfl⟩
      obtain ⟨l, rfl⟩ := (hr i).1 hi
      exact ⟨l, fun h => hij (by rw [mem_singleton_iff.1 h]; rfl), rfl⟩
    · rintro ⟨l, hl, rfl⟩
      exact ⟨e l, ⟨(hr _).2 ⟨l, rfl⟩, fun h => hl (he h)⟩, rfl⟩
  constructor
  · rintro (h | ⟨i, hi, h⟩)
    · exact absurd h (not_lt.2 hI)
    · obtain ⟨j, rfl⟩ := (hr i).1 hi
      rw [hset] at h
      exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    refine Or.inr ⟨e j, (hr _).2 ⟨j, rfl⟩, ?_⟩
    rw [hset]; exact h

end

end RandomNodeTrigonometricInterpolationHasSecond.Cells
