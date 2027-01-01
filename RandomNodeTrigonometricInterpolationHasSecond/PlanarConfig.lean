/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarGrad
public import RandomNodeTrigonometricInterpolationHasSecond.PutBack
public import Mathlib.Data.List.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Putting back few points of a local configuration (Lemma 19 with explicit constants)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

/-! ## Numbers of frequencies -/

lemma tendsto_pc (hΩ : IsBody Ω) :
    ∃ V : ℝ, 0 < V ∧ Tendsto (fun ρ => (pc Ω ρ : ℝ) / ρ ^ 2) atTop (𝓝 V) := by
  obtain ⟨C, hC, h⟩ := pc_asymptotic hΩ
  refine ⟨(volume Ω).toReal, volume_body_toReal_pos hΩ.compact hΩ.int, ?_⟩
  have h0 : Tendsto (fun ρ : ℝ => C / ρ) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
  have hρ0 : 0 < ρ := by linarith
  have h1 := h ρ hρ
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h1
  rw [Real.dist_eq]
  have : (pc Ω ρ : ℝ) / ρ ^ 2 - (volume Ω).toReal =
      ((pc Ω ρ : ℝ) - (volume Ω).toReal * ρ ^ 2) / ρ ^ 2 := by field_simp
  rw [this, abs_div, abs_of_pos (by positivity : 0 < ρ ^ 2), div_le_div_iff₀ (by positivity) hρ0]
  nlinarith

lemma pc_le (hΩ : IsBody Ω) : ∃ C : ℝ, 1 ≤ C ∧ ∀ ρ : ℝ, 1 ≤ ρ → (pc Ω ρ : ℝ) ≤ C * ρ ^ 2 := by
  obtain ⟨C, hC, h⟩ := pc_asymptotic hΩ
  have hV : 0 ≤ (volume Ω).toReal := ENNReal.toReal_nonneg
  refine ⟨(volume Ω).toReal + C + 1, by linarith, fun ρ hρ => ?_⟩
  have h1 := (abs_le.1 (h ρ hρ)).2
  rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h1
  have h2 : C * ρ ≤ C * ρ ^ 2 := by gcongr; nlinarith
  nlinarith [sq_nonneg ρ]

lemma le_pc (hΩ : IsBody Ω) : ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 1 ≤ ρ → c * ρ ^ 2 ≤ (pc Ω ρ : ℝ) := by
  obtain ⟨V, hV, h⟩ := tendsto_pc hΩ
  obtain ⟨A, hA⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (half_lt_self hV)))
  have hA1 : 1 ≤ max A 1 := le_max_right _ _
  refine ⟨min (V / 2) (1 / (max A 1) ^ 2), by positivity, fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith
  rcases le_total (max A 1) ρ with h1 | h1
  · have h2 := hA ρ ((le_max_left _ _).trans h1)
    rw [lt_div_iff₀ (by positivity)] at h2
    exact le_trans (by gcongr; exact min_le_left _ _) h2.le
  · have h2 : (1 : ℝ) ≤ pc Ω ρ := by exact_mod_cast pc_pos hΩ ρ
    refine le_trans ?_ h2
    calc _ ≤ 1 / (max A 1) ^ 2 * (max A 1) ^ 2 := by gcongr; exact min_le_right _ _
      _ = 1 := by field_simp

/-- Passing to a slightly smaller band keeps the number of points below the critical one. -/
lemma pc_ratio (hΩ : IsBody Ω) {θ g g' : ℝ} (hθ : 0 < θ) (hg : 0 < g) (h : g < θ ^ 2 * g') :
    ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ ℓ, ℓ₀ ≤ ℓ → (pc Ω ℓ : ℝ) / g' ≤ pc Ω (θ * ℓ) / g := by
  obtain ⟨V, hV, hl⟩ := tendsto_pc hΩ
  have hg' : 0 < g' := by by_contra hn; nlinarith [sq_nonneg θ]
  have h1 : Tendsto (fun ℓ : ℝ => (pc Ω (θ * ℓ) : ℝ) / (θ * ℓ) ^ 2 * (θ ^ 2 / g) -
      (pc Ω ℓ : ℝ) / ℓ ^ 2 * (1 / g')) atTop (𝓝 (V * (θ ^ 2 / g) - V * (1 / g'))) :=
    ((hl.comp (tendsto_id.const_mul_atTop hθ)).mul_const _).sub (hl.mul_const _)
  have h2 : 0 < V * (θ ^ 2 / g) - V * (1 / g') := by
    rw [← mul_sub]
    refine mul_pos hV (sub_pos.2 ?_)
    rw [div_lt_div_iff₀ hg' hg]; linarith
  obtain ⟨A, hA⟩ := eventually_atTop.1 (h1.eventually (lt_mem_nhds h2))
  refine ⟨max A 1, le_max_right _ _, fun ℓ hℓ => ?_⟩
  have hℓ0 : 0 < ℓ := by linarith [le_max_right A 1]
  have h3 := hA ℓ ((le_max_left _ _).trans hℓ)
  have e : (pc Ω (θ * ℓ) : ℝ) / (θ * ℓ) ^ 2 * (θ ^ 2 / g) - (pc Ω ℓ : ℝ) / ℓ ^ 2 * (1 / g') =
      (pc Ω (θ * ℓ) / g - pc Ω ℓ / g') / ℓ ^ 2 := by field_simp
  rw [e] at h3
  have := (div_pos_iff_of_pos_right (by positivity : 0 < ℓ ^ 2)).1 h3
  linarith

/-! ## Choice of the frequency -/

lemma fq_mem {r₀ b : ℝ} (hΩ : IsBody Ω) (h0 : Metric.closedBall 0 r₀ ⊆ Ω) (hb : 0 < b) {n : ℕ}
    (hn : (n : ℝ) ≤ b * r₀) (i : Fin 2) : fq n i ∈ Qf Ω b := by
  rw [mem_Qf hΩ]
  have hr0 : 0 ≤ r₀ := by
    by_contra h
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  refine ⟨b⁻¹ • fun a => ((fq n i a : ℤ) : ℝ), h0 ?_, ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr0]
    intro a
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hb]
    by_cases h : a = i
    · subst h; simpa [fq] using hn
    · simpa [fq, h] using by positivity
  · ext a; simp [hb.ne']

lemma freq_choice (hΩ : IsBody Ω) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (M : ℕ) (ℓ : ℝ), 1 ≤ M → (M : ℝ) ≤ c * ℓ →
      ∃ (n : ℕ) (b : ℝ), 0 ≤ b ∧ (∀ i, fq n i ∈ Qf Ω b) ∧
        (M + 2) * b ≤ ε * ((1 - ε) * ℓ) ∧ c / M ≤ 2 * Real.pi * n / ℓ ∧
        2 * Real.pi * n / ℓ ≤ 1 / 7 := by
  obtain ⟨r, _, hr, _, hball, _⟩ := exists_balls_of_body hΩ.compact hΩ.convex hΩ.int hΩ.symm
  obtain ⟨r₀, hr₀, hr₀', hr₀r⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ ≤ 1 / 64 ∧ r₀ ≤ r :=
    ⟨min (1 / 64) r, by positivity, min_le_left _ _, min_le_right _ _⟩
  have hball' : Metric.closedBall 0 r₀ ⊆ Ω := (Metric.closedBall_subset_closedBall hr₀r).trans hball
  refine ⟨r₀ * ε / 8, by positivity, by nlinarith, fun M ℓ hM hMℓ => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hℓ : 0 < ℓ := by
    by_contra h
    have : r₀ * ε / 8 * ℓ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.1 h)
    linarith
  set b := ε * ((1 - ε) * ℓ) / (M + 2) with hb
  have h1ε : 7 / 8 ≤ 1 - ε := by linarith
  have hb0 : 0 < b := by positivity
  have hbl : ε * ℓ * (7 / 24) / M ≤ b := by
    rw [hb, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ε * ℓ * (7 / 24) * (M + 2) ≤ ε * ℓ * (7 / 24) * (3 * M) := by gcongr; linarith
      _ = ε * (7 / 8 * ℓ) * M := by ring
      _ ≤ _ := by gcongr
  have hbu : b ≤ ℓ / 24 := by
    rw [hb, div_le_iff₀ (by positivity)]
    calc ε * ((1 - ε) * ℓ) ≤ 1 / 8 * (1 * ℓ) := by gcongr; linarith
      _ ≤ ℓ / 24 * (M + 2) := by nlinarith
  have hbr : 1 ≤ b * r₀ := by
    calc (1 : ℝ) = M / M := by field_simp
      _ ≤ (r₀ * ε / 8 * ℓ) / M := by gcongr
      _ ≤ ε * ℓ * (7 / 24) / M * r₀ := by
          have e0 : 0 < r₀ * ε * ℓ / M := by positivity
          have e1 : r₀ * ε / 8 * ℓ / M = r₀ * ε * ℓ / M / 8 := by ring
          have e2 : ε * ℓ * (7 / 24) / M * r₀ = r₀ * ε * ℓ / M * (7 / 24) := by ring
          rw [e1, e2]; linarith
      _ ≤ _ := by gcongr
  refine ⟨⌊b * r₀⌋₊, b, hb0.le, fq_mem hΩ hball' hb0 (Nat.floor_le (by positivity)), ?_, ?_, ?_⟩
  · rw [hb, mul_div_cancel₀ _ (by positivity)]
  · have h2 : b * r₀ / 2 ≤ (⌊b * r₀⌋₊ : ℝ) := by
      have h3 := Nat.lt_floor_add_one (b * r₀)
      have h4 : (1 : ℝ) ≤ (⌊b * r₀⌋₊ : ℝ) := by exact_mod_cast Nat.one_le_floor_iff _ |>.2 hbr
      linarith
    rw [le_div_iff₀ hℓ]
    calc r₀ * ε / 8 / M * ℓ ≤ 2 * 3 * ((ε * ℓ * (7 / 24) / M) * r₀ / 2) := by
          have : 0 < r₀ * ε * ℓ / M := by positivity
          have e1 : r₀ * ε / 8 / M * ℓ = r₀ * ε * ℓ / M / 8 := by ring
          have e2 : 2 * 3 * ((ε * ℓ * (7 / 24) / M) * r₀ / 2) = r₀ * ε * ℓ / M * (7 / 8) := by ring
          rw [e1, e2]; linarith
      _ ≤ 2 * 3 * (b * r₀ / 2) := by gcongr
      _ ≤ 2 * Real.pi * _ := by gcongr; exact Real.pi_gt_three.le
  · rw [div_le_iff₀ hℓ]
    have h2 : (⌊b * r₀⌋₊ : ℝ) ≤ b * r₀ := Nat.floor_le (by positivity)
    calc 2 * Real.pi * (⌊b * r₀⌋₊ : ℝ) ≤ 2 * 4 * (b * r₀) := by
          gcongr; exact Real.pi_le_four
      _ ≤ 2 * 4 * (ℓ / 24 * (1 / 64)) := by gcongr
      _ ≤ _ := by linarith

/-! ## The cost of few points -/

lemma cost_small {c₀ ϑ : ℝ} (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) (hϑ : 0 < ϑ) :
    ∃ κ a₀ : ℝ, 0 < κ ∧ 1 ≤ a₀ ∧ ∀ a, a₀ ≤ a → ∀ M : ℕ, 1 ≤ M →
      (M : ℝ) ≤ κ * a / Real.log a + 1 →
        (M : ℝ) ≤ c₀ * a ∧ Real.exp (-ϑ * a) ≤ (c₀ / M) ^ (8 * M + 8) := by
  obtain ⟨κ, hκ, hκ1, hκ2⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ κ ≤ ϑ / 64 :=
    ⟨min (1 / 2) (ϑ / 64), by positivity, min_le_left _ _, min_le_right _ _⟩
  have hl : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have h1 : ∀ᶠ a : ℝ in atTop, Real.log a ≤ κ * a := by
    have := Real.isLittleO_log_id_atTop.bound hκ
    filter_upwards [this, eventually_ge_atTop 1] with a h2 h3
    rw [Real.norm_of_nonneg (Real.log_nonneg h3), id, Real.norm_of_nonneg (by linarith)] at h2
    exact h2
  obtain ⟨a₀, ha₀⟩ := eventually_atTop.1 (h1.and ((hl.eventually_ge_atTop 1).and
    ((hl.eventually_ge_atTop (1 / c₀)).and ((hl.eventually_ge_atTop (Real.log (1 / c₀))))))) 
  refine ⟨κ, max a₀ 1, hκ, le_max_right _ _, fun a ha M hM hMa => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := ha₀ a ((le_max_left _ _).trans ha)
  have ha1 : 1 ≤ a := (le_max_right _ _).trans ha
  have ha0 : 0 < a := by linarith
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hlog : 0 < Real.log a := by linarith
  have h5 : 1 ≤ κ * a / Real.log a := by rwa [le_div_iff₀ hlog, one_mul]
  have h6 : (M : ℝ) ≤ 2 * κ * a / Real.log a := by
    calc (M : ℝ) ≤ κ * a / Real.log a + κ * a / Real.log a := by linarith
      _ = _ := by ring
  have h7 : (M : ℝ) * Real.log a ≤ 2 * κ * a := by rwa [le_div_iff₀ hlog] at h6
  have hMa' : (M : ℝ) ≤ a := by nlinarith
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ hc₀] at h3
    calc (M : ℝ) ≤ M * (Real.log a * c₀) := le_mul_of_one_le_right (by linarith) h3
      _ = c₀ * (M * Real.log a) := by ring
      _ ≤ c₀ * (2 * κ * a) := by gcongr
      _ ≤ c₀ * (1 * a) := by gcongr; linarith
      _ = _ := by ring
  · have hx : 0 < c₀ / M := by positivity
    rw [← Real.exp_log hx, ← Real.exp_nat_mul, Real.exp_le_exp, Real.log_div hc₀.ne' (by positivity)]
    rw [one_div, Real.log_inv] at h4
    have h8 : Real.log M ≤ Real.log a := Real.log_le_log (by linarith) hMa'
    have h9 : -(2 * Real.log a) ≤ Real.log c₀ - Real.log M := by linarith
    push_cast
    calc -ϑ * a ≤ (16 * M) * -(2 * Real.log a) := by nlinarith
      _ ≤ (8 * M + 8) * -(2 * Real.log a) := by nlinarith
      _ ≤ _ := by gcongr

/-! ## Putting back a small set of points -/

lemma exists_sorted_list {m : ℕ} (v : Fin m → Tor 2) (J : Finset (Fin m)) :
    ∃ l : List (Fin m), l.Nodup ∧ (∀ i, i ∈ l ↔ i ∈ J) ∧ l.length = J.card ∧
      (l.map v).Pairwise fun c c' => ‖c‖ ≤ ‖c'‖ := by
  let R : Fin m → Fin m → Prop := fun i j => ‖v i‖ ≤ ‖v j‖
  haveI : Std.Total R := ⟨fun i j => le_total _ _⟩
  haveI : IsTrans (Fin m) R := ⟨fun i j k h1 h2 => le_trans h1 h2⟩
  refine ⟨J.toList.insertionSort R, ?_, fun i => ?_, ?_, ?_⟩
  · exact (List.perm_insertionSort R _).nodup_iff.2 J.nodup_toList
  · rw [List.mem_insertionSort, Finset.mem_toList]
  · rw [List.length_insertionSort, Finset.length_toList]
  · exact List.pairwise_map.2 (List.pairwise_insertionSort R _)

/-- Arithmetic of the constants. -/
lemma const_arith {x C r c₀ W3 P T U : ℝ} {M k : ℕ} (hx : 0 < x) (hx1 : x ≤ c₀) (hc₀ : c₀ ≤ 1)
    (hr : 0 < r) (hC : 0 < C) (hc : c₀ ≤ C⁻¹ / r) (hW : 0 ≤ W3) (hk : k ≤ M)
    (hP : 0 ≤ P) (hU : C⁻¹ * x ^ (4 * M) * W3 ≤ U) (hT : x ^ (4 * k + 3) * P ≤ T) :
    x ^ (8 * M + 8) * W3 * P ≤ U * T / r := by
  have hx1' : x ≤ 1 := hx1.trans hc₀
  have h1 : x ^ (4 * M + 3) ≤ x ^ (4 * k + 3) :=
    pow_le_pow_of_le_one hx.le hx1' (by omega)
  have h2 : x ^ (8 * M + 8) ≤ x * (x ^ (4 * M) * x ^ (4 * M + 3)) := by
    rw [← pow_add, ← pow_succ']
    exact pow_le_pow_of_le_one hx.le hx1' (by omega)
  have h3 : x ≤ C⁻¹ / r := hx1.trans hc
  have hU0 : 0 ≤ U := le_trans (by positivity) hU
  calc x ^ (8 * M + 8) * W3 * P ≤ x * (x ^ (4 * M) * x ^ (4 * M + 3)) * W3 * P := by gcongr
    _ ≤ C⁻¹ / r * (x ^ (4 * M) * x ^ (4 * k + 3)) * W3 * P := by gcongr
    _ = (C⁻¹ * x ^ (4 * M) * W3) * (x ^ (4 * k + 3) * P) / r := by ring
    _ ≤ _ := by gcongr

lemma pow_card_le {ι : Type*} (F : Finset ι) (g : ι → ℝ) {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ j ∈ F, x ≤ g j) : x ^ F.card ≤ ∏ j ∈ F, g j := by
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
    exact mul_le_mul (h a (by simp)) (ih fun j hj => h j (by simp [hj])) (by positivity)
      (hx.trans (h a (by simp)))

/-- The points of `J` at distance at least `s₀` are put back by Lemma 6. -/
lemma put_back_far (hΩ : IsBody Ω) {ε s₀ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8) :
    ∃ c' C : ℝ, 0 < c' ∧ 0 < C ∧ ∀ (x ℓ a2 : ℝ) (M : ℕ), 1 ≤ M → 0 < x → x ≤ 1 → x ≤ s₀ / 2 →
      x ≤ c' / M → 2 ≤ ℓ → ℓ / 2 ≤ a2 → (M : ℝ) ≤ c' * ℓ →
      ∀ {m : ℕ} (I J : Finset (Fin m)) (v : Fin m → Tor 2) (y : Tor 2), J ⊆ I → J.card ≤ M →
        (∀ i ∈ I, v i ≠ 0) →
        C⁻¹ * x ^ (4 * M) *
            wT (Qf Ω ((1 - ε) * a2)) (v '' ((I \ J : Finset _) : Set _)) 0 ≤
          wT (Qf Ω a2) ((fun i => y + v i) ''
            ((I \ J.filter fun i => ℓ * ‖v i‖ < s₀ : Finset _) : Set (Fin m))) y := by
  obtain ⟨c, C, hc, hC, hpb⟩ := put_back (d := 2) (by norm_num) hΩ
  refine ⟨c * ε / 2, C, by positivity, hC, fun x ℓ a2 M hM hx0 hx1 hxs hxc hℓ ha2l hMℓ m I J v y
    hJI hJM hv => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hℓ0 : 0 < ℓ := by linarith
  set W3 := wT (Qf Ω ((1 - ε) * a2)) (v '' ((I \ J : Finset _) : Set _)) 0 with hW3
  have hW30 : 0 ≤ W3 := wT_nonneg _ _ _
  let Jn := J.filter fun i => ℓ * ‖v i‖ < s₀
  let Jf := J.filter fun i => ¬ ℓ * ‖v i‖ < s₀
  let S₀ : Set (Tor 2) := (fun i => y + v i) '' ((I \ Jn : Finset _) : Set (Fin m))
  let F : Finset (Tor 2) := Jf.image fun i => y + v i
  have hF : (F : Set (Tor 2)) ⊆ S₀ := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hs)
    have hi' := Finset.mem_filter.1 hi
    exact ⟨i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hJI hi'.1, fun h =>
      hi'.2 (Finset.mem_filter.1 h).2⟩), rfl⟩
  have hFc : F.card ≤ M := (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hJM
  have hyS : y ∉ S₀ := by
    rintro ⟨i, hi, h⟩
    refine hv i (Finset.mem_sdiff.1 (Finset.mem_coe.1 hi)).1 ?_
    simpa using h
  refine le_trans ?_ (hpb a2 ε (by linarith) hε hε' M hM ?_ S₀ F y hF hFc hyS)
  · have e1 : W3 ≤ wT (Qf Ω ((1 - ε) * a2)) (S₀ \ F) y := by
      have e2 := wT_sub_right (Qf Ω ((1 - ε) * a2))
        ((fun i => y + v i) '' ((I \ J : Finset _) : Set (Fin m))) y y
      rw [image_image, sub_self] at e2
      simp only [add_sub_cancel_left] at e2
      rw [hW3, e2]
      refine wT_anti ?_ y
      rintro _ ⟨⟨i, hi, rfl⟩, hiF⟩
      have hi1 := Finset.mem_sdiff.1 (Finset.mem_coe.1 hi)
      refine ⟨i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hi1.1, fun hJ => ?_⟩), rfl⟩
      by_cases hn : ℓ * ‖v i‖ < s₀
      · exact hi1.2 (Finset.mem_filter.2 ⟨hJ, hn⟩)
      · exact hiF (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hJ, hn⟩)))
    have e3 : x ^ M ≤ ∏ j ∈ F, min 1 (a2 * ‖y - j‖) := by
      have e4 : ∀ j ∈ F, x ≤ min 1 (a2 * ‖y - j‖) := by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hj
        have hi' := not_lt.1 (Finset.mem_filter.1 hi).2
        rw [show y - (y + v i) = -v i by abel, norm_neg]
        refine le_min (by linarith) ?_
        calc x ≤ s₀ / 2 := by linarith
          _ ≤ ℓ * ‖v i‖ / 2 := by linarith
          _ = ℓ / 2 * ‖v i‖ := by ring
          _ ≤ _ := by gcongr
      calc x ^ M ≤ x ^ F.card := pow_le_pow_of_le_one hx0.le (by linarith) hFc
        _ ≤ _ := pow_card_le F _ hx0.le e4
    have e6 : c * ε / 2 ≤ c * ε := half_le_self (by positivity)
    have e5 : x ≤ c * ε / M := hxc.trans (by gcongr)
    calc C⁻¹ * x ^ (4 * M) * W3 = C⁻¹ * x ^ (2 * M) * (x ^ M) ^ 2 * W3 := by
          rw [← pow_mul]; ring
      _ ≤ _ := by gcongr
  · calc (M : ℝ) ≤ c * ε / 2 * ℓ := hMℓ
      _ = c * ε * (ℓ / 2) := by ring
      _ ≤ _ := by gcongr

lemma put_back_near (hΩ : IsBody Ω) {ε s₀ : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8) (hs₀ : 0 < s₀)
    (hs₀' : s₀ ≤ 1) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ ∀ (ℓ : ℝ) (M : ℕ), 1 ≤ M → (M : ℝ) ≤ c₀ * ℓ →
      ∀ {m : ℕ} (I J : Finset (Fin m)) (v : Fin m → Tor 2) (y : Tor 2), J ⊆ I → J.card ≤ M →
        (∀ i ∈ I, v i ≠ 0) →
        ∃ l : List (Fin m), l.Nodup ∧ (∀ i ∈ l, i ∈ I) ∧
          ((l.map v).Pairwise fun c c' => ‖c‖ ≤ ‖c'‖) ∧ (∀ c ∈ l.map v, ℓ * ‖c‖ < s₀) ∧
          (c₀ / M) ^ (8 * M + 8) *
              wT (Qf Ω ((1 - ε) * ((1 - ε) * ((1 - ε) * ℓ)))) (v '' ((I \ J : Finset _) : Set _)) 0 *
              PA ℓ (l.map v) ^ 2 ≤
            wT (Qf Ω ((1 - ε) * ℓ)) ((fun i => y + v i) '' (I : Set (Fin m))) y ∧
          ((c₀ / M) ^ (8 * M + 8) *
              wT (Qf Ω ((1 - ε) * ((1 - ε) * ((1 - ε) * ℓ)))) (v '' ((I \ J : Finset _) : Set _)) 0 *
              PB ℓ (l.map v)) ^ 2 ≤
            (gT stdE (Qf Ω ((1 - ε) * ℓ)) ℓ ((fun i => y + v i) '' (I : Set (Fin m))) y).det := by
  obtain ⟨c, C, hc, hC, hpb⟩ := put_back_far (s₀ := s₀) hΩ hε hε'
  obtain ⟨cf, hcf, hcf1, hfr⟩ := freq_choice hΩ hε hε'
  obtain ⟨C₁, hC₁, hpc1⟩ := pc_le hΩ
  obtain ⟨c₁, hc₁, hpc2⟩ := le_pc hΩ
  set r : ℝ := 2 * C₁ / c₁ with hr
  have hr0 : 0 < r := by positivity
  obtain ⟨c₀, hc₀, h1, h2, h3, h4, h5⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧ c₀ ≤ c ∧
      c₀ ≤ s₀ / 2 ∧ c₀ ≤ cf / 2 ∧ c₀ ≤ C⁻¹ / r :=
    ⟨min (1 / 2) (min (c) (min (s₀ / 2) (min (cf / 2) (C⁻¹ / r)))), by positivity,
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩
  refine ⟨c₀, hc₀, by linarith, fun ℓ M hM hMℓ m I J v y hJI hJM hv => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hℓ : 2 ≤ ℓ := by
    by_contra h
    have : c₀ * ℓ < 1 := by
      rcases le_total ℓ 0 with h0 | h0
      · nlinarith
      · nlinarith
    linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hε1 : 7 / 8 ≤ 1 - ε := by linarith
  set a1 := (1 - ε) * ℓ with ha1
  set a2 := (1 - ε) * a1 with ha2
  have ha1l : 7 / 8 * ℓ ≤ a1 := by rw [ha1]; gcongr
  have ha2l : ℓ / 2 ≤ a2 := by
    calc ℓ / 2 ≤ 7 / 8 * (7 / 8 * ℓ) := by linarith
      _ ≤ _ := by rw [ha2]; gcongr
  have ha12 : a2 ≤ a1 := by rw [ha2]; exact mul_le_of_le_one_left (by linarith) (by linarith)
  set W3 := wT (Qf Ω ((1 - ε) * a2)) (v '' ((I \ J : Finset _) : Set _)) 0 with hW3
  have hW30 : 0 ≤ W3 := wT_nonneg _ _ _
  set x := c₀ / M with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ c₀ := div_le_self hc₀.le hM1
  let Jn := J.filter fun i => ℓ * ‖v i‖ < s₀
  let S₀ : Set (Tor 2) := (fun i => y + v i) '' ((I \ Jn : Finset _) : Set (Fin m))
  have hW2 : C⁻¹ * x ^ (4 * M) * W3 ≤ wT (Qf Ω a2) S₀ y :=
    hpb x ℓ a2 M hM hx0 (by linarith) (by linarith) (by rw [hx]; gcongr) hℓ ha2l
      (hMℓ.trans (by gcongr)) I J v y hJI hJM hv
  obtain ⟨l, hl1, hl2, hl3, hl4⟩ := exists_sorted_list v Jn
  have hlM : l.length ≤ M := hl3.trans_le ((Finset.card_filter_le _ _).trans hJM)
  have hnear : ∀ c ∈ l.map v, ℓ * ‖c‖ < s₀ := by
    intro c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
    exact (Finset.mem_filter.1 ((hl2 i).1 hi)).2
  obtain ⟨n, b, hb, hn, hMb, hϖl, hϖu⟩ := hfr M ℓ hM (hMℓ.trans (by gcongr; linarith))
  have hrat : (pc Ω a1 : ℝ) / pc Ω a2 ≤ r := by
    have e1 := hpc1 a1 (by linarith)
    have e2 := hpc2 a2 (by linarith)
    have e3 : (0 : ℝ) < pc Ω a2 := by exact_mod_cast pc_pos hΩ a2
    rw [div_le_iff₀ e3]
    calc (pc Ω a1 : ℝ) ≤ C₁ * a1 ^ 2 := e1
      _ ≤ C₁ * (2 * (7 / 8 * a1) ^ 2) := by gcongr; nlinarith [sq_nonneg a1]
      _ ≤ C₁ * (2 * a2 ^ 2) := by rw [ha2]; gcongr
      _ = r * (c₁ * a2 ^ 2) := by rw [hr]; field_simp
      _ ≤ _ := by gcongr
  have hab : a2 + (l.length + 2) * b ≤ a1 := by
    have : ((l.length : ℝ) + 2) * b ≤ (M + 2) * b := by gcongr
    have e : a2 = a1 - ε * a1 := by rw [ha2]; ring
    linarith
  have hS : ∀ s ∈ (fun i => y + v i) '' (I : Set (Fin m)), s ∈ S₀ ∨ ∃ c ∈ l.map v, s = y + c := by
    rintro _ ⟨i, hi, rfl⟩
    by_cases h : i ∈ Jn
    · exact Or.inr ⟨v i, List.mem_map_of_mem ((hl2 i).2 h), rfl⟩
    · exact Or.inl ⟨i, Finset.mem_coe.2 (Finset.mem_sdiff.2 ⟨hi, h⟩), rfl⟩
  have hL1 : ∀ c ∈ l.map v, ℓ * ‖c‖ ≤ 1 := fun c hc => (hnear c hc).le.trans hs₀'
  have hf1 := factor_value hΩ (by linarith : 0 ≤ a2) hb hn hℓ0 hϖu y (l.map v) hl4 hL1
    (a' := a1) (by rw [List.length_map]; linarith) hrat _ S₀ hS
  have hf2 := factor_det hΩ (by linarith : 0 ≤ a2) hb hn hℓ0 hϖu y (l.map v) hl4 hL1
    (a' := a1) (by rw [List.length_map]; exact hab) hr0 hrat _ S₀ hS
  rw [List.length_map] at hf1 hf2
  set ϖ := 2 * Real.pi * n / ℓ with hϖ
  have hxϖ : 2 * x ≤ ϖ := by
    refine le_trans ?_ hϖl
    rw [hx, ← mul_div_assoc]; gcongr; linarith
  have hq : x ^ 2 ≤ ϖ ^ 2 / 4 := by
    have : (2 * x) ^ 2 ≤ ϖ ^ 2 := pow_le_pow_left₀ (by positivity) hxϖ 2
    linarith [mul_pow 2 x 2]
  have hq' : x ^ (4 * l.length) ≤ ((ϖ ^ 2 / 4) ^ l.length) ^ 2 := by
    calc x ^ (4 * l.length) = ((x ^ 2) ^ l.length) ^ 2 := by
          rw [← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ _ := by gcongr
  have hPA := PA_nonneg hℓ0.le (l.map v)
  have hPB : 0 ≤ PB ℓ (l.map v) := by
    cases l.map v with
    | nil => exact zero_le_one
    | cons c L => unfold PB; positivity
  refine ⟨l, hl1, fun i hi => hJI (Finset.mem_filter.1 ((hl2 i).1 hi)).1, hl4, hnear, ?_, ?_⟩
  · refine (const_arith hx0 hx1 (by linarith) hr0 hC h5 hW30 hlM (sq_nonneg _) hW2 (T :=
      ((ϖ ^ 2 / 4) ^ l.length * PA ℓ (l.map v)) ^ 2) ?_).trans ?_
    · rw [mul_pow]
      gcongr
      refine le_trans (pow_le_pow_of_le_one hx0.le (by linarith) (by omega)) hq'
    · rw [div_le_iff₀ hr0]; linarith
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hf2
    refine (const_arith hx0 hx1 (by linarith) hr0 hC h5 hW30 hlM hPB hW2 (T :=
      ϖ ^ 3 / 4 * ((ϖ ^ 2 / 4) ^ l.length) ^ 2 * PB ℓ (l.map v) / 2) ?_).trans (le_of_eq ?_)
    · have e1 : 2 * x ^ 3 ≤ ϖ ^ 3 / 4 := by
        have h6 : (2 * x) ^ 3 ≤ ϖ ^ 3 := pow_le_pow_left₀ (by positivity) hxϖ 3
        have h7 : (2 * x) ^ 3 = 8 * x ^ 3 := by ring
        linarith
      calc x ^ (4 * l.length + 3) * PB ℓ (l.map v) =
            2 * x ^ 3 * x ^ (4 * l.length) * PB ℓ (l.map v) / 2 := by ring
        _ ≤ _ := by gcongr
    · ring

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
