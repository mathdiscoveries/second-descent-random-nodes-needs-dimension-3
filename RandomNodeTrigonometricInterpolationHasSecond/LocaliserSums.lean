/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Localiser
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.Ring.Pow

/-!
# Sums and integrals of localisers

Sums of a localiser over a finite set with few points in every ball of radius `1 / K`, and the
integral of a localiser against a function of `K • x`, for which the `K ^ d` translations by the
points `j / K` are averaged.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Localiser

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ}

/-- Real representative of smallest absolute value. -/
lemma exists_lift (t : UnitAddCircle) : ∃ y : ℝ, (y : UnitAddCircle) = t ∧ |y| = ‖t‖ := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    refine ⟨x - round x, ?_, (UnitAddCircle.norm_eq (x := x)).symm⟩
    change ((x - round x : ℝ) : UnitAddCircle) = ((x : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_sub, (AddCircle.coe_eq_zero_iff (x := (round x : ℝ)) 1).2 ⟨round x, by simp⟩, sub_zero]

lemma norm_coe_le (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rw [UnitAddCircle.norm_eq]; simpa using round_le x 0

lemma norm_tor_le_half (x : Tor d) : ‖x‖ ≤ 1 / 2 :=
  (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun a => by
    simpa using AddCircle.norm_le_half_period (x := x a) (1 : ℝ) one_ne_zero

/-! ## Counting points in larger balls -/

lemma exists_centre {K : ℕ} (hK : 1 ≤ K) (M : ℕ) {t : UnitAddCircle} (ht : ‖t‖ ≤ M / K) :
    ∃ i ∈ Finset.range (M + 1), ‖t - (((2 * i + 1 - M) / K : ℝ) : UnitAddCircle)‖ ≤ 1 / K := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨y, rfl, hy⟩ := exists_lift t
  rw [← hy, le_div_iff₀ hK0] at ht
  have h1 : |y * K| ≤ M := by rwa [abs_mul, abs_of_pos hK0]
  obtain ⟨h2, h3⟩ := abs_le.1 h1
  have h0 : 0 ≤ (y * K + M) / 2 := by linarith
  have h4 := Nat.floor_le h0
  have h5 := Nat.lt_floor_add_one ((y * K + M) / 2)
  refine ⟨⌊(y * K + M) / 2⌋₊, Finset.mem_range.2 (Nat.lt_succ_of_le ?_), ?_⟩
  · exact Nat.floor_le_of_le (by linarith)
  · rw [← AddCircle.coe_sub]
    refine (norm_coe_le _).trans ?_
    rw [le_div_iff₀ hK0, ← abs_of_pos hK0, ← abs_mul, abs_of_pos hK0, sub_mul,
      div_mul_cancel₀ _ hK0.ne', abs_le]
    constructor <;> linarith

lemma CountBd_nonneg {S : Finset (Tor d)} {K : ℕ} {B : ℝ} (h : CountBd S K B) : 0 ≤ B :=
  (Nat.cast_nonneg _).trans (h 0)

/-- A ball of radius `M / K` is covered by `(M + 1) ^ d` balls of radius `1 / K`. -/
lemma card_ball_le {S : Finset (Tor d)} {K : ℕ} {B : ℝ} (hK : 1 ≤ K) (h : CountBd S K B)
    (b : Tor d) (M : ℕ) :
    ((S.filter fun x => ‖x - b‖ ≤ M / K).card : ℝ) ≤ ((M : ℝ) + 1) ^ d * B := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  let c : (Fin d → ℕ) → Tor d := fun i a => b a + (((2 * i a + 1 - M) / K : ℝ) : UnitAddCircle)
  have h1 : (S.filter fun x => ‖x - b‖ ≤ M / K) ⊆
      (Fintype.piFinset fun _ : Fin d => Finset.range (M + 1)).biUnion
        fun i => S.filter fun x => ‖x - c i‖ ≤ 1 / K := by
    intro x hx
    obtain ⟨hxS, hx⟩ := Finset.mem_filter.1 hx
    choose i hi hi' using fun a => exists_centre hK M ((norm_le_pi_norm (x - b) a).trans hx)
    refine Finset.mem_biUnion.2 ⟨i, Fintype.mem_piFinset.2 hi, Finset.mem_filter.2 ⟨hxS, ?_⟩⟩
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
    have := hi' a
    simp only [Pi.sub_apply, c] at this ⊢
    rwa [← sub_sub]
  calc ((S.filter fun x => ‖x - b‖ ≤ M / K).card : ℝ)
      ≤ ∑ i ∈ Fintype.piFinset fun _ : Fin d => Finset.range (M + 1),
          ((S.filter fun x => ‖x - c i‖ ≤ 1 / K).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card h1).trans Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ Fintype.piFinset fun _ : Fin d => Finset.range (M + 1), B :=
        Finset.sum_le_sum fun i _ => h (c i)
    _ = _ := by simp [Fintype.card_piFinset]

lemma sum_inv_sq_le (n : ℕ) : ∑ j ∈ Finset.range n, 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range (n + 1), 1 / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h1 : 1 / (((n + 1 : ℕ) : ℝ) + 1) ^ 2 ≤ 1 / ((n : ℝ) + 1) - 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith
  cases n with
  | zero => simp
  | succ n => exact (h n).trans (by have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
                                    linarith)

/-- The constant in `sum_decay`. -/
def Cd (d : ℕ) : ℝ := 2 ^ (2 * d + 3)

lemma Cd_pos (d : ℕ) : 0 < Cd d := by unfold Cd; positivity

/-- Summation over shells in the proof of Lemma 10. -/
lemma sum_decay {S : Finset (Tor d)} {K : ℕ} {B a : ℝ} (hK : 1 ≤ K) (h : CountBd S K B)
    (ha : 0 < a) (haK : a ≤ 1 / K) {N : ℕ} (hN : d + 2 ≤ N) (b : Tor d) :
    ∑ s ∈ S.filter (fun s => a ≤ ‖s - b‖), (a / ‖s - b‖) ^ N ≤ Cd d * B := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hB := CountBd_nonneg h
  let j : Tor d → ℕ := fun s => ⌊K * ‖s - b‖⌋₊
  have hj : ∀ s, (j s : ℝ) ≤ K * ‖s - b‖ := fun s => Nat.floor_le (by positivity)
  have hj' : ∀ s, K * ‖s - b‖ < j s + 1 := fun s => Nat.lt_floor_add_one _
  have h1 : ∀ s ∈ S.filter (fun s => a ≤ ‖s - b‖),
      (a / ‖s - b‖) ^ N ≤ (2 / ((j s : ℝ) + 1)) ^ (d + 2) := by
    intro s hs
    have hr := (Finset.mem_filter.1 hs).2
    have hr0 : 0 < ‖s - b‖ := ha.trans_le hr
    refine (pow_le_pow_of_le_one (by positivity) ((div_le_one hr0).2 hr) hN).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ _
    rw [div_le_div_iff₀ hr0 (by positivity)]
    rw [le_div_iff₀ hK0] at haK
    have h2 : a * (j s : ℝ) ≤ ‖s - b‖ := by
      calc a * (j s : ℝ) ≤ a * (K * ‖s - b‖) := by gcongr; exact hj s
        _ = a * K * ‖s - b‖ := by ring
        _ ≤ 1 * ‖s - b‖ := by gcongr
        _ = _ := one_mul _
    linarith
  have hmaps : ∀ s ∈ S.filter (fun s => a ≤ ‖s - b‖), j s ∈ Finset.range (K + 1) := fun s _ => by
    refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_of_le ?_))
    have := norm_tor_le_half (s - b)
    nlinarith
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h3 : ∀ i ∈ Finset.range (K + 1),
      ∑ s ∈ (S.filter (fun s => a ≤ ‖s - b‖)).filter (fun s => j s = i),
        (2 / ((j s : ℝ) + 1)) ^ (d + 2) ≤ 2 ^ (2 * d + 2) * B * (1 / ((i : ℝ) + 1) ^ 2) := by
    intro i _
    have h4 : ((S.filter (fun s => a ≤ ‖s - b‖)).filter (fun s => j s = i)) ⊆
        S.filter fun x => ‖x - b‖ ≤ ((i + 1 : ℕ) : ℝ) / K := by
      intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hs1).1, ?_⟩
      rw [le_div_iff₀ hK0]
      have := (hj' s).le
      rw [hs2] at this
      push_cast; linarith
    have h5 : (((S.filter (fun s => a ≤ ‖s - b‖)).filter (fun s => j s = i)).card : ℝ) ≤
        (2 * ((i : ℝ) + 1)) ^ d * B := by
      refine (Nat.cast_le.2 (Finset.card_le_card h4)).trans ((card_ball_le hK h b (i + 1)).trans ?_)
      push_cast
      gcongr
      linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    rw [Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_filter.1 hs).2], Finset.sum_const,
      nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans_eq ?_
    have hi : (i : ℝ) + 1 ≠ 0 := by positivity
    rw [mul_pow, div_pow, pow_add ((i : ℝ) + 1) d 2]
    field_simp
    ring
  refine (Finset.sum_le_sum h3).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_inv_sq_le _) (by positivity)).trans_eq ?_
  rw [Cd, show 2 * d + 3 = 2 * d + 2 + 1 by ring, pow_succ (2 : ℝ) (2 * d + 2)]
  ring

/-! ## Sums of a localiser -/

/-- The size bounds (7.1) of a localiser with radius `a` and exponent `N`. -/
structure LocBd (g : Tor d → ℂ) (N : ℕ) (a : ℝ) : Prop where
  one : ∀ x, ‖g x‖ ≤ 1
  far : ∀ x, a ≤ ‖x‖ → ‖g x‖ ≤ Real.exp (-N) * (a / ‖x‖) ^ N

variable {g : Tor d → ℂ} {N K : ℕ} {a B : ℝ}

lemma LocBd.sum_far (hg : LocBd g N a) (hK : 1 ≤ K) (ha : 0 < a) (haK : a ≤ 1 / K)
    (hN : d + 2 ≤ N) {Z : Finset (Tor d)} (h : CountBd Z K B) (y : Tor d) :
    ∑ z ∈ Z.filter (fun z => a ≤ ‖z - y‖), ‖g (z - y)‖ ≤ Real.exp (-N) * (Cd d * B) := by
  refine (Finset.sum_le_sum fun z hz => hg.far _ (Finset.mem_filter.1 hz).2).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_decay hK h ha haK hN y) (Real.exp_pos _).le

/-- The near points count with weight at most `1`. -/
lemma LocBd.sum_le (hg : LocBd g N a) (hK : 1 ≤ K) (ha : 0 < a) (haK : a ≤ 1 / K)
    (hN : d + 2 ≤ N) {Z : Finset (Tor d)} (h : CountBd Z K B) (y : Tor d) :
    ∑ z ∈ Z, ‖g (z - y)‖ ≤
      ((Z.filter fun z => ‖z - y‖ < a).card : ℝ) + Real.exp (-N) * (Cd d * B) := by
  rw [← Finset.sum_filter_add_sum_filter_not Z fun z => ‖z - y‖ < a]
  refine add_le_add ?_ ?_
  · refine (Finset.sum_le_sum fun z _ => hg.one _).trans ?_
    simp
  · simp only [not_lt]
    exact hg.sum_far hK ha haK hN h y

lemma LocBd.sum_le' (hg : LocBd g N a) (hK : 1 ≤ K) (ha : 0 < a) (haK : a ≤ 1 / K)
    (hN : d + 2 ≤ N) {Z : Finset (Tor d)} (h : CountBd Z K B) (y : Tor d) :
    ∑ z ∈ Z, ‖g (z - y)‖ ≤ (1 + Cd d) * B := by
  have hB := CountBd_nonneg h
  refine (hg.sum_le hK ha haK hN h y).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add ((Nat.cast_le.2 (Finset.card_le_card ?_)).trans (h y)) ?_
  · exact Finset.monotone_filter_right _ fun z _ hz => hz.le.trans haK
  · refine mul_le_of_le_one_left (mul_nonneg (Cd_pos d).le hB) ?_
    exact Real.exp_le_one_iff.2 (by simp)

/-! ## The points `j / K` -/

/-- The point `j / K` of the torus. -/
def lam (K : ℕ) (j : Fin d → Fin K) : Tor d := fun a => ((((j a : ℕ) : ℝ) / K : ℝ) : UnitAddCircle)

lemma coe_eq_zero_iff_int {x : ℝ} : (x : UnitAddCircle) = 0 ↔ ∃ n : ℤ, (n : ℝ) = x := by
  rw [AddCircle.coe_eq_zero_iff]; simp

lemma nsmul_lam (hK : 1 ≤ K) (j : Fin d → Fin K) : K • lam K j = 0 := by
  have hK0 : (K : ℝ) ≠ 0 := by positivity
  ext a
  simp only [lam, Pi.smul_apply, Pi.zero_apply]
  rw [← AddCircle.coe_nsmul]
  exact coe_eq_zero_iff_int.2 ⟨(j a : ℕ), by rw [nsmul_eq_mul]; push_cast; field_simp⟩

lemma lam_injective (hK : 1 ≤ K) : Function.Injective (lam K : (Fin d → Fin K) → Tor d) := by
  intro i j h
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  ext a
  have h1 := congrFun h a
  simp only [lam] at h1
  rw [← sub_eq_zero, ← AddCircle.coe_sub, coe_eq_zero_iff_int] at h1
  obtain ⟨n, hn⟩ := h1
  rw [← sub_div, eq_div_iff hK0.ne'] at hn
  have hn' : n * (K : ℤ) = ((i a : ℕ) : ℤ) - ((j a : ℕ) : ℤ) := by exact_mod_cast hn
  have h2 := (i a).2
  have h3 := (j a).2
  have h4 : n = 0 := by
    have h5 : |n * (K : ℤ)| < K := by rw [hn', abs_lt]; constructor <;> omega
    rw [abs_mul, Nat.abs_cast] at h5
    have : |n| < 1 := by
      by_contra! h6
      nlinarith [(Nat.cast_nonneg K : (0 : ℤ) ≤ K)]
    exact Int.abs_lt_one_iff.1 this
  rw [h4, zero_mul] at hn'
  omega

/-- A set on which `K • z` is constant has at most `3 ^ d` points in each ball of radius `1 / K`. -/
lemma countBd_of_nsmul_eq (hK : 1 ≤ K) {Z : Finset (Tor d)}
    (h : ∀ z ∈ Z, ∀ z' ∈ Z, K • z = K • z') : CountBd Z K (3 ^ d) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  intro b
  choose l hl hl' using exists_lift
  let φ : Tor d → Fin d → ℤ := fun z a => ⌊K * l ((z - b) a)⌋
  have h1 : (Z.filter fun x => ‖x - b‖ ≤ 1 / K).card ≤
      (Fintype.piFinset fun _ : Fin d => Finset.Icc (-1 : ℤ) 1).card := by
    refine Finset.card_le_card_of_injOn φ (fun z hz => ?_) fun z hz z' hz' hzz => ?_
    · refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun a => ?_)
      have h2 := (norm_le_pi_norm (z - b) a).trans (Finset.mem_filter.1 hz).2
      rw [← hl', le_div_iff₀ hK0] at h2
      obtain ⟨h3, h4⟩ := abs_le.1 (show |K * l ((z - b) a)| ≤ 1 by
        rwa [abs_mul, abs_of_pos hK0, mul_comm])
      refine Finset.mem_Icc.2 ⟨Int.le_floor.2 (by simpa using h3), ?_⟩
      have : ⌊K * l ((z - b) a)⌋ ≤ ⌊(1 : ℝ)⌋ := Int.floor_mono h4
      rw [Int.floor_one] at this
      exact this
    · have h2 := h z (Finset.mem_filter.1 hz).1 z' (Finset.mem_filter.1 hz').1
      ext a
      have h3 : ((K * l ((z - b) a) - K * l ((z' - b) a) : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, ← nsmul_eq_mul, ← nsmul_eq_mul, AddCircle.coe_nsmul,
          AddCircle.coe_nsmul, hl, hl]
        have := congrFun h2 a
        simp only [Pi.smul_apply] at this
        simp [smul_sub, this]
      obtain ⟨n, hn⟩ := coe_eq_zero_iff_int.1 h3
      have h4 : ⌊K * l ((z - b) a)⌋ = ⌊K * l ((z' - b) a)⌋ := congrFun hzz a
      have h5 : K * l ((z - b) a) = K * l ((z' - b) a) := by
        have h6 : |K * l ((z - b) a) - K * l ((z' - b) a)| < 1 := Int.abs_sub_lt_one_of_floor_eq_floor h4
        rw [← hn] at h6
        have : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
        rw [this, Int.cast_zero] at hn
        linarith
      have h7 : l ((z - b) a) = l ((z' - b) a) := mul_left_cancel₀ hK0.ne' h5
      have h8 : (z - b) a = (z' - b) a := by rw [← hl ((z - b) a), h7, hl]
      simpa using h8
  calc (((Z.filter fun x => ‖x - b‖ ≤ 1 / K).card : ℕ) : ℝ)
      ≤ ((Fintype.piFinset fun _ : Fin d => Finset.Icc (-1 : ℤ) 1).card : ℕ) := Nat.cast_le.2 h1
    _ = 3 ^ d := by simp [Fintype.card_piFinset]

/-- Two points with the same dilation at distance below `1 / K` are equal. -/
lemma eq_of_nsmul_eq (hK : 1 ≤ K) {z z' : Tor d} (h : K • z = K • z') (hn : ‖z - z'‖ < 1 / K) :
    z = z' := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  ext a
  obtain ⟨y, hy, hy'⟩ := exists_lift ((z - z') a)
  have h1 := (norm_le_pi_norm (z - z') a).trans_lt hn
  rw [← hy', lt_div_iff₀ hK0] at h1
  have h2 : ((K * y : ℝ) : UnitAddCircle) = 0 := by
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul, hy]
    have := congrFun h a
    simp only [Pi.smul_apply] at this
    simp [smul_sub, this]
  obtain ⟨n, hn⟩ := coe_eq_zero_iff_int.1 h2
  have h3 : |(n : ℝ)| < 1 := by rwa [hn, abs_mul, abs_of_pos hK0, mul_comm]
  have h4 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
  rw [h4] at hn
  have h5 : y = 0 := by simpa [hK0.ne'] using hn.symm
  rw [h5] at hy
  have h6 : z a - z' a = 0 := by simpa using hy.symm
  exact sub_eq_zero.1 h6

/-- The translates `x + j / K` as a finite set. -/
def lat (K : ℕ) (x : Tor d) : Finset (Tor d) := Finset.univ.image fun j => x + lam K j

lemma nsmul_of_mem_lat (hK : 1 ≤ K) {x z : Tor d} (hz : z ∈ lat K x) : K • z = K • x := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
  rw [smul_add, nsmul_lam hK, add_zero]

lemma countBd_lat (hK : 1 ≤ K) (x : Tor d) : CountBd (lat K x) K (3 ^ d) :=
  countBd_of_nsmul_eq hK fun _ hz _ hz' => by rw [nsmul_of_mem_lat hK hz, nsmul_of_mem_lat hK hz']

lemma sum_lat (hK : 1 ≤ K) (x : Tor d) (G : Tor d → ℝ) :
    ∑ z ∈ lat K x, G z = ∑ j, G (x + lam K j) :=
  Finset.sum_image fun _ _ _ _ h => lam_injective hK (add_left_cancel h)

lemma card_near_lat_le_one (hK : 1 ≤ K) (haK : a ≤ 1 / (2 * K)) (x y : Tor d) :
    (((lat K x).filter fun z => ‖z - y‖ < a).card : ℝ) ≤ 1 := by
  refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun z hz z' hz' => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hz
  obtain ⟨h3, h4⟩ := Finset.mem_filter.1 hz'
  refine eq_of_nsmul_eq hK (by rw [nsmul_of_mem_lat hK h1, nsmul_of_mem_lat hK h3]) ?_
  calc ‖z - z'‖ = ‖(z - y) - (z' - y)‖ := by rw [sub_sub_sub_cancel_right]
    _ ≤ ‖z - y‖ + ‖z' - y‖ := norm_sub_le _ _
    _ < 1 / (2 * K) + 1 / (2 * K) := by linarith
    _ = 1 / K := by ring

/-- Averaging over the translations by `j / K`, which do not change `K • x`. -/
lemma integral_nsmul_mul_le (hK : 1 ≤ K) {φ G : Tor d → ℝ} (hφ : Continuous φ)
    (hG : Continuous G) (hφ0 : ∀ x, 0 ≤ φ x) {M : ℝ} (hM : ∀ x, ∑ z ∈ lat K x, G z ≤ M) :
    ∫ x : Tor d, φ (K • x) * G x ≤ M / K ^ d * ∫ x, φ x := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hsc : Continuous fun x : Tor d => φ (K • x) := hφ.comp (continuous_const_smul K)
  have hint : ∀ F : Tor d → ℝ, Continuous F → Integrable F := fun F hF =>
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hGj : ∀ j : Fin d → Fin K, Continuous fun x => G (x + lam K j) := fun j =>
    hG.comp (by fun_prop)
  have h1 : ∀ j : Fin d → Fin K,
      ∫ x : Tor d, φ (K • x) * G (x + lam K j) = ∫ x : Tor d, φ (K • x) * G x := by
    intro j
    rw [← integral_add_right_eq_self (fun x : Tor d => φ (K • x) * G x) (lam K j)]
    simp only [smul_add, nsmul_lam hK, add_zero]
  have h2 : (K : ℝ) ^ d * ∫ x : Tor d, φ (K • x) * G x =
      ∫ x : Tor d, φ (K • x) * ∑ z ∈ lat K x, G z := by
    simp_rw [sum_lat hK, Finset.mul_sum]
    rw [integral_finsetSum _ fun j _ =>
      hint (fun x => φ (K • x) * G (x + lam K j)) (hsc.mul (hGj j))]
    simp [h1]
  have h3 : ∫ x : Tor d, φ (K • x) * ∑ z ∈ lat K x, G z ≤ ∫ x : Tor d, φ (K • x) * M := by
    refine integral_mono (hint _ ?_) (hint _ (hsc.mul continuous_const))
      fun x => mul_le_mul_of_nonneg_left (hM x) (hφ0 _)
    simp_rw [sum_lat hK]
    exact hsc.mul (continuous_finsetSum _ fun j _ => hGj j)
  rw [integral_mul_const, integral_comp_nsmul hK hφ, ← h2] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-! ## Growth and frequency counts -/

/-- Exponentials beat powers. -/
lemma exists_growth {κ : ℝ} (hκ : 0 < κ) (M : ℝ) (n : ℕ) :
    ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ ℓ : ℝ, ℓ₀ ≤ ℓ → M * ℓ ^ n ≤ Real.exp (κ * ℓ) := by
  have h := (isLittleO_pow_exp_pos_mul_atTop (k := n) hκ).def (c := (|M| + 1)⁻¹) (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.1 h
  refine ⟨max L 1, le_max_right _ _, fun ℓ hℓ => ?_⟩
  have h1 := hL ℓ ((le_max_left _ _).trans hℓ)
  have hℓ0 : 0 < ℓ := one_pos.trans_le ((le_max_right _ _).trans hℓ)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le,
    ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at h1
  have h2 : M * ℓ ^ n ≤ (|M| + 1) * ℓ ^ n := by
    gcongr
    linarith [le_abs_self M]
  linarith

variable {Ω : Set (Fin d → ℝ)}

lemma exists_pc_le (hΩ : IsBody Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 1 ≤ ρ → (pc Ω ρ : ℝ) ≤ C * ρ ^ d := by
  obtain ⟨C, hC, h⟩ := pc_asymptotic hΩ
  refine ⟨(volume Ω).toReal + C, by positivity, fun ρ hρ => ?_⟩
  have h1 := (abs_le.1 (h ρ hρ)).2
  have h2 : ρ ^ (d - 1) ≤ ρ ^ d := pow_le_pow_right₀ hρ (Nat.sub_le _ _)
  nlinarith

/-- Ratio of the frequency counts at the scales `ρ` and `(1 - δ) ρ / K`. -/
lemma exists_pc_ratio (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ C ℓ₁ : ℝ, 0 < C ∧ 1 ≤ ℓ₁ ∧ ∀ (δ : ℝ) (K : ℕ) (ρ : ℝ), 0 < δ → δ ≤ 1 / 2 → 1 ≤ K →
      ℓ₁ * K ≤ ρ →
      (pc Ω ρ : ℝ) ≤ (1 + C * (δ + K / ρ)) * (K ^ d * pc Ω ((1 - δ) * (ρ / K))) := by
  obtain ⟨C₁, hC₁, h⟩ := pc_asymptotic hΩ
  set V := (volume Ω).toReal with hV
  have hV0 : 0 < V := volume_body_toReal_pos hΩ.compact hΩ.int
  refine ⟨2 ^ (d + 1) * (3 * C₁ + d * V) / V, max 2 (4 * C₁ / V), by positivity,
    (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _), fun δ K ρ hδ hδ2 hK hρ => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set ℓ := ρ / K with hℓ
  have hℓm : max 2 (4 * C₁ / V) ≤ ℓ := by rwa [hℓ, le_div_iff₀ hK0]
  have hℓ2 : 2 ≤ ℓ := (le_max_left _ _).trans hℓm
  have hℓV : 4 * C₁ ≤ ℓ * V := by
    have := (le_max_right _ _).trans hℓm
    rwa [div_le_iff₀ hV0] at this
  have hℓ0 : 0 < ℓ := by linarith
  have hρe : ρ = K * ℓ := by rw [hℓ]; field_simp
  have hρ1 : 1 ≤ ρ := by rw [hρe]; nlinarith
  have ht : (K : ℝ) / ρ = ℓ⁻¹ := by rw [hℓ, inv_div]
  set t := ℓ⁻¹ with htdef
  have ht0 : 0 < t := by positivity
  have htℓ : t * ℓ = 1 := inv_mul_cancel₀ hℓ0.ne'
  have htV : 4 * C₁ * t ≤ V := by nlinarith
  set σ := (1 - δ) * ℓ with hσ
  have hσ1 : 1 ≤ σ := by nlinarith
  have hσ0 : 0 < σ := by linarith
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have h1 := (abs_le.1 (h ρ hρ1)).2
  have h2 := (abs_le.1 (h σ hσ1)).1
  simp only [Nat.add_sub_cancel] at h1 h2
  have h3 : (pc Ω ρ : ℝ) ≤ ρ ^ (e + 1) * (V + C₁ * t) := by
    have h4 : ρ ^ e ≤ ρ ^ (e + 1) * t := by
      rw [pow_succ, mul_assoc]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [hρe, mul_assoc, mul_comm ℓ, htℓ, mul_one]; exact hK1
    nlinarith
  have h5 : σ ^ (e + 1) * (V - 2 * C₁ * t) ≤ pc Ω σ := by
    have h4 : σ ^ e ≤ σ ^ (e + 1) * (2 * t) := by
      rw [pow_succ, mul_assoc]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [hσ, show (1 - δ) * ℓ * (2 * t) = 2 * (1 - δ) * (t * ℓ) by ring, htℓ]; linarith
    nlinarith
  set q := (1 - δ) ^ (e + 1) with hq
  have hq1 : 1 - ((e + 1 : ℕ) : ℝ) * δ ≤ q := by
    have := one_add_mul_le_pow (a := -δ) (by linarith) (e + 1)
    rw [← sub_eq_add_neg] at this
    linarith
  have hq2 : (1 / 2 : ℝ) ^ (e + 1) ≤ q := pow_le_pow_left₀ (by norm_num) (by linarith) _
  have hq0 : 0 ≤ q := (by positivity : (0 : ℝ) ≤ (1 / 2) ^ (e + 1)).trans hq2
  have h6 : (K : ℝ) ^ (e + 1) * σ ^ (e + 1) = ρ ^ (e + 1) * q := by
    rw [← mul_pow, hq, ← mul_pow, hσ, hρe]; congr 1; ring
  rw [ht]
  set D := 2 ^ (e + 1 + 1) * (3 * C₁ + ((e + 1 : ℕ) : ℝ) * V) / V with hD
  have hD0 : 0 < D := by positivity
  have hV2 : V / 2 ≤ V - 2 * C₁ * t := by linarith
  have h7 : V + C₁ * t ≤ (1 + D * (δ + t)) * (q * (V - 2 * C₁ * t)) := by
    have h8 : (1 - ((e + 1 : ℕ) : ℝ) * δ) * (V - 2 * C₁ * t) ≤ q * (V - 2 * C₁ * t) :=
      mul_le_mul_of_nonneg_right hq1 (by linarith)
    have h9 : D * (δ + t) * ((1 / 2 : ℝ) ^ (e + 1) * (V / 2)) ≤
        D * (δ + t) * (q * (V - 2 * C₁ * t)) := by gcongr
    have h10 : D * (δ + t) * ((1 / 2 : ℝ) ^ (e + 1) * (V / 2)) =
        (3 * C₁ + ((e + 1 : ℕ) : ℝ) * V) * (δ + t) := by
      rw [hD, one_div, inv_pow, pow_succ (2 : ℝ) (e + 1)]
      field_simp
    have h11 : 0 ≤ ((e + 1 : ℕ) : ℝ) * δ * (2 * C₁ * t) := by positivity
    have h12 : 0 ≤ ((e + 1 : ℕ) : ℝ) * V * t := by positivity
    have h13 : 0 ≤ 3 * C₁ * δ := by positivity
    nlinarith
  calc (pc Ω ρ : ℝ) ≤ ρ ^ (e + 1) * (V + C₁ * t) := h3
    _ ≤ ρ ^ (e + 1) * ((1 + D * (δ + t)) * (q * (V - 2 * C₁ * t))) := by gcongr
    _ = (1 + D * (δ + t)) * (K ^ (e + 1) * (σ ^ (e + 1) * (V - 2 * C₁ * t))) := by
        rw [← mul_assoc ((K : ℝ) ^ (e + 1)), h6]; ring
    _ ≤ _ := by gcongr

end

end RandomNodeTrigonometricInterpolationHasSecond.Localiser
