/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Setup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Putting back a few points (Lemma 6)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace PutBack

/-! ## Size of the frequency sets -/

lemma pc_le (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 1 ≤ ρ → (pc Ω ρ : ℝ) ≤ C * ρ ^ d := by
  obtain ⟨C, hC, h⟩ := pc_asymptotic hΩ
  refine ⟨(volume Ω).toReal + C, by positivity, fun ρ hρ => ?_⟩
  have h1 := (abs_le.1 (h ρ hρ)).2
  have h2 : ρ ^ (d - 1) ≤ ρ ^ d := pow_le_pow_right₀ hρ (Nat.sub_le _ _)
  nlinarith

lemma le_pc (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ c : ℝ, 0 < c ∧ ∀ ρ : ℝ, 0 ≤ ρ → c * ρ ^ d ≤ pc Ω ρ := by
  obtain ⟨C, hC, h⟩ := pc_asymptotic hΩ
  have hV : 0 < (volume Ω).toReal := volume_body_toReal_pos hΩ.compact hΩ.int
  set V := (volume Ω).toReal
  set R₁ : ℝ := max 1 (2 * C / V) with hR
  have hR1 : 1 ≤ R₁ := le_max_left _ _
  refine ⟨min (V / 2) (R₁ ^ d)⁻¹, by positivity, fun ρ hρ => ?_⟩
  rcases le_total R₁ ρ with h1 | h1
  · have hρ1 := hR1.trans h1
    have h2 := (abs_le.1 (h ρ hρ1)).1
    have h3 : 2 * C ≤ ρ * V := (div_le_iff₀ hV).1 ((le_max_right _ _).trans h1)
    have h4 : ρ ^ d = ρ * ρ ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd]
    have h5 : 0 ≤ ρ ^ (d - 1) := by positivity
    calc min (V / 2) (R₁ ^ d)⁻¹ * ρ ^ d ≤ V / 2 * ρ ^ d := by gcongr; exact min_le_left _ _
      _ ≤ V * ρ ^ d - C * ρ ^ (d - 1) := by rw [h4]; nlinarith
      _ ≤ _ := by linarith
  · have h2 : (1 : ℝ) ≤ pc Ω ρ := by exact_mod_cast pc_pos hΩ ρ
    calc min (V / 2) (R₁ ^ d)⁻¹ * ρ ^ d ≤ (R₁ ^ d)⁻¹ * R₁ ^ d := by
          gcongr; exact min_le_right _ _
      _ = 1 := inv_mul_cancel₀ (by positivity)
      _ ≤ _ := h2

lemma pc_ratio (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ ε : ℝ, 1 ≤ ρ → ε ≤ 1 / 8 →
      (pc Ω ρ : ℝ) ≤ C * pc Ω ((1 - ε) * ρ) := by
  obtain ⟨C, hC, h1⟩ := pc_le hd hΩ
  obtain ⟨c, hc, h2⟩ := le_pc hd hΩ
  refine ⟨C * (2 ^ d / c), by positivity, fun ρ ε hρ hε => ?_⟩
  have h3 := h2 ((1 - ε) * ρ) (by nlinarith)
  have h4 : ρ ^ d ≤ 2 ^ d * ((1 - ε) * ρ) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by nlinarith) d
  calc (pc Ω ρ : ℝ) ≤ C * ρ ^ d := h1 ρ hρ
    _ ≤ C * (2 ^ d * ((1 - ε) * ρ) ^ d) := by gcongr
    _ = C * (2 ^ d / c) * (c * ((1 - ε) * ρ) ^ d) := by field_simp
    _ ≤ _ := by gcongr

/-! ## Trigonometric polynomials with frequencies in a set -/

/-- `F` is a trigonometric polynomial with frequencies in `Q`. -/
def InB (Q : Finset (Fin d → ℤ)) (F : Tor d → ℂ) : Prop :=
  ∃ a : (Fin d → ℤ) → ℂ, ∀ x, F x = ∑ k ∈ Q, a k * chr k x

variable {Q Q' : Finset (Fin d → ℤ)} {F G : Tor d → ℂ}

lemma InB.of_chr {k : Fin d → ℤ} (hk : k ∈ Q) (c : ℂ) : InB Q fun x => c * chr k x :=
  ⟨fun l => if l = k then c else 0, fun x => by simp [ite_mul, hk]⟩

lemma InB.sum {ι : Type*} (s : Finset ι) {F : ι → Tor d → ℂ} (h : ∀ i ∈ s, InB Q (F i)) :
    InB Q fun x => ∑ i ∈ s, F i x := by
  choose! a ha using h
  refine ⟨fun k => ∑ i ∈ s, a i k, fun x => ?_⟩
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => ha i hi x

lemma InB.sub (hF : InB Q F) (hG : InB Q G) : InB Q fun x => F x - G x := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  exact ⟨fun k => a k - b k, fun x => by
    simp only [ha, hb, sub_mul, Finset.sum_sub_distrib]⟩

lemma InB.mono (hF : InB Q F) (h : Q ⊆ Q') : InB Q' F := by
  obtain ⟨a, ha⟩ := hF
  have h1 : F = fun x => ∑ k ∈ Q, a k * chr k x := funext ha
  rw [h1]
  exact InB.sum Q fun k hk => InB.of_chr (h hk) _

lemma InB.mul_chr (hF : InB Q F) {l : Fin d → ℤ} (h : ∀ k ∈ Q, k + l ∈ Q') (c : ℂ) :
    InB Q' fun x => F x * (chr l x * c) := by
  obtain ⟨a, ha⟩ := hF
  have h1 : (fun x => F x * (chr l x * c)) = fun x => ∑ k ∈ Q, (a k * c) * chr (k + l) x := by
    funext x
    rw [ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [chr_add_freq]; ring
  rw [h1]
  exact InB.sum Q fun k hk => InB.of_chr (h k hk) _

lemma InB.of_ev (g : HQ Q) : InB Q (ev g) := by
  refine ⟨fun k => if h : k ∈ Q then ((√(Q.card : ℝ))⁻¹ : ℂ) * g ⟨k, h⟩ else 0, fun x => ?_⟩
  rw [ev, Finset.mul_sum, ← Finset.sum_coe_sort Q]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [mul_assoc]

lemma InB.exists_ev (hQ : Q.Nonempty) (hF : InB Q F) :
    ∃ g : HQ Q, (∀ x, ev g x = F x) ∧ ‖g‖ ^ 2 = Q.card * ∫ x, ‖F x‖ ^ 2 := by
  obtain ⟨a, ha⟩ := hF
  have hc : (0 : ℝ) < Q.card := Nat.cast_pos.2 hQ.card_pos
  have hs : (√(Q.card : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hc).ne'
  let g : HQ Q := WithLp.toLp 2 fun k => (√(Q.card : ℝ) : ℂ) * a k
  have hg : ∀ x, ev g x = F x := fun x => by
    rw [ha, ev, Finset.mul_sum, ← Finset.sum_coe_sort Q]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [g]
    rw [mul_assoc, inv_mul_cancel_left₀ hs]
  refine ⟨g, hg, ?_⟩
  have h := integral_norm_ev_sq g
  simp only [hg] at h
  rw [h, mul_inv_cancel_left₀ hc.ne']

/-! ## The factors -/

/-- The integer `a` in the proof of Lemma 6. -/
lemma exists_mult {X δ : ℝ} (hX : 1 ≤ X) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) :
    ∃ m : ℕ, (m : ℝ) ≤ X ∧ m * δ ≤ 1 / 2 ∧ min (2 * X * δ) 1 ≤ 4 * m * δ := by
  have h1 : 1 ≤ 1 / (2 * δ) := (one_le_div (by positivity)).2 (by linarith)
  set v := min X (1 / (2 * δ)) with hv
  have hv1 : 1 ≤ v := le_min hX h1
  have hf := Nat.floor_le (zero_le_one.trans hv1)
  have hf1 : (1 : ℝ) ≤ ⌊v⌋₊ := by exact_mod_cast Nat.le_floor (by simpa using hv1)
  have hf2 := Nat.lt_floor_add_one v
  refine ⟨⌊v⌋₊, hf.trans (min_le_left _ _), ?_, ?_⟩
  · have := (le_div_iff₀ (by positivity)).1 (hf.trans (min_le_right _ _))
    linarith
  · have h2 : min (2 * X * δ) 1 = v * (2 * δ) := by
      rw [hv, min_mul_of_nonneg _ _ (by positivity), div_mul_cancel₀ _ (by positivity)]
      congr 1; ring
    rw [h2]; nlinarith

/-- `|e(mz) - 1| ≥ 4 m |z|` as long as `m |z| ≤ 1 / 2`. -/
lemma four_mul_le_norm_fourier (z : UnitAddCircle) (m : ℕ) (h : m * ‖z‖ ≤ 1 / 2) :
    4 * m * ‖z‖ ≤ ‖(fourier (m : ℤ) z : ℂ) - 1‖ := by
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective z
  change (m : ℝ) * ‖((r₀ : ℝ) : UnitAddCircle)‖ ≤ 1 / 2 at h
  change 4 * (m : ℝ) * ‖((r₀ : ℝ) : UnitAddCircle)‖ ≤
    ‖(fourier (m : ℤ) ((r₀ : ℝ) : UnitAddCircle) : ℂ) - 1‖
  have hr : ((r₀ - round r₀ : ℝ) : UnitAddCircle) = ((r₀ : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, sub_eq_self]
    exact (AddCircle.coe_eq_zero_iff 1).2 ⟨round r₀, by simp⟩
  rw [UnitAddCircle.norm_eq] at h ⊢
  rw [← hr, fourier_coe_apply]
  set r := r₀ - round r₀
  have h1 : (2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (r : ℂ) / ((1 : ℝ) : ℂ)) =
      Complex.I * ((2 * Real.pi * m * r : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_of_nonneg zero_le_two,
    Real.norm_eq_abs, show 2 * Real.pi * m * r / 2 = Real.pi * (m * r) by ring]
  have h2 : |Real.pi * (m * r)| = Real.pi * (m * |r|) := by
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, Nat.abs_cast]
  have h3 : |Real.pi * (m * r)| ≤ Real.pi / 2 := by rw [h2]; nlinarith [Real.pi_pos]
  have h4 := Real.mul_abs_le_abs_sin h3
  rw [h2] at h4
  have h5 : 2 / Real.pi * (Real.pi * (m * |r|)) = 2 * (m * |r|) := by
    field_simp
  linarith

/-- The frequency attached to one deleted point. -/
lemma exists_factor (hd : 1 ≤ d) {r₀ : ℝ} (hr₀ : 0 < r₀) (hball : Metric.closedBall 0 r₀ ⊆ Ω)
    (hΩ : IsBody Ω) {β ρ c : ℝ} (hc : 0 ≤ c) (hcr : c * ρ ≤ β * r₀) (hc1 : 2 * c ≤ 1)
    (hβ : 1 ≤ β * r₀) {z : Tor d} (hz : z ≠ 0) :
    ∃ k ∈ Qf Ω β, 2 * c * min 1 (ρ * ‖z‖) ≤ ‖chr k z - 1‖ := by
  have hβ0 : 0 < β := by
    by_contra h; push Not at h; nlinarith
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, ‖z a₀‖ = ‖z‖ := by
    obtain ⟨a₀, h⟩ := Finite.exists_max fun a => ‖z a‖
    exact ⟨a₀, le_antisymm (norm_le_pi_norm z a₀) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h)⟩
  have hδ : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hδ' : ‖z‖ ≤ 1 / 2 := by
    rw [← ha₀]; simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := z a₀) one_ne_zero
  obtain ⟨m, hm1, hm2, hm3⟩ := exists_mult hβ hδ hδ'
  refine ⟨Pi.single a₀ (m : ℤ), (mem_Qf hΩ).2 ⟨fun a => ((Pi.single a₀ (m : ℤ) : Fin d → ℤ) a : ℝ)
    / β, hball ?_, ?_⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr₀.le]
    intro a
    by_cases ha : a = a₀
    · subst ha
      rw [Pi.single_eq_same, Real.norm_of_nonneg (by positivity), div_le_iff₀ hβ0]
      push_cast; linarith
    · rw [Pi.single_eq_of_ne ha]; simp [hr₀.le]
  · ext a
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  · have h1 : chr (Pi.single a₀ (m : ℤ)) z = fourier (m : ℤ) (z a₀) := by
      rw [chr, Finset.prod_eq_single a₀]
      · rw [Pi.single_eq_same]
      · intro a _ ha; rw [Pi.single_eq_of_ne ha]; simp
      · intro h; exact absurd (Finset.mem_univ a₀) h
    rw [h1]
    refine le_trans ?_ (four_mul_le_norm_fourier (z a₀) m (by rw [ha₀]; exact hm2))
    rw [ha₀]
    refine le_trans (le_min ?_ ?_) hm3
    · calc 2 * c * min 1 (ρ * ‖z‖) ≤ 2 * c * (ρ * ‖z‖) := by gcongr; exact min_le_right _ _
        _ = 2 * (c * ρ) * ‖z‖ := by ring
        _ ≤ 2 * (β * r₀) * ‖z‖ := by gcongr
    · calc 2 * c * min 1 (ρ * ‖z‖) ≤ 2 * c * 1 := by gcongr; exact min_le_left _ _
        _ ≤ 1 := by linarith

/-- Multiplication by the factors stays in the sum of the bands. -/
lemma inB_mul_prod (hΩ : IsBody Ω) {b β : ℝ} (hb : 0 ≤ b) (hβ : 0 ≤ β) (hF : InB (Qf Ω b) F)
    (k : Tor d → Fin d → ℤ) (J : Finset (Tor d)) (hk : ∀ j ∈ J, k j ∈ Qf Ω β) :
    InB (Qf Ω (b + J.card * β)) fun x => F x * ∏ j ∈ J, (chr (k j) (x - j) - 1) := by
  induction J using Finset.induction_on with
  | empty => simpa using hF
  | insert j₀ J hj ih =>
    have h1 := ih fun j hj' => hk j (Finset.mem_insert_of_mem hj')
    have hk0 := hk j₀ (Finset.mem_insert_self _ _)
    have hbJ : 0 ≤ b + J.card * β := by positivity
    have hcard : b + ((insert j₀ J).card : ℝ) * β = (b + J.card * β) + β := by
      rw [Finset.card_insert_of_notMem hj]; push_cast; ring
    rw [hcard]
    have h2 := (h1.mul_chr (l := k j₀) (Q' := Qf Ω ((b + J.card * β) + β))
      (fun l hl => add_mem_Qf hΩ hbJ hβ hl hk0) (conj (chr (k j₀) j₀))).sub
      (h1.mono (Qf_mono hΩ hbJ (le_add_of_nonneg_right hβ)))
    convert h2 using 2 with x
    rw [Finset.prod_insert hj, chr_sub]
    ring

end PutBack

open PutBack

/-- **Lemma 6.** At most `M` deleted points are put back at the cost of explicit factors and of a
slightly larger band. -/
theorem put_back (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ρ ε : ℝ, 1 ≤ ρ → 0 < ε → ε ≤ 1 / 8 →
      ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ c * ε * ρ →
        ∀ (S : Set (Tor d)) (J : Finset (Tor d)) (y : Tor d), (J : Set (Tor d)) ⊆ S →
          J.card ≤ M → y ∉ S →
          C⁻¹ * (c * ε / M) ^ (2 * M) * (∏ j ∈ J, min 1 (ρ * ‖y - j‖)) ^ 2 *
              wT (Qf Ω ((1 - ε) * ρ)) (S \ J) y ≤ wT (Qf Ω ρ) S y := by
  obtain ⟨r₀, _, hr₀, _, hball, _⟩ := exists_balls_of_body hΩ.compact hΩ.convex hΩ.int hΩ.symm
  obtain ⟨C, hC, hratio⟩ := pc_ratio hd hΩ
  refine ⟨min r₀ (1 / 2), C, by positivity, hC, fun ρ ε hρ hε hε8 M hM hMc S J y hJS hJM hy => ?_⟩
  set c := min r₀ (1 / 2) with hcdef
  have hc : 0 < c := by positivity
  have hcr : c ≤ r₀ := min_le_left _ _
  have hc2 : c ≤ 1 / 2 := min_le_right _ _
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set β := ε * ρ / M with hβ
  have hβ0 : 0 < β := by positivity
  have hcM1 : c * ε / M ≤ 1 / 2 := by
    rw [div_le_iff₀ hM0]; nlinarith
  have hfac : ∀ j ∈ J, ∃ k ∈ Qf Ω β, 2 * (c * ε / M) * min 1 (ρ * ‖y - j‖) ≤
      ‖chr k (y - j) - 1‖ := fun j hj => by
    refine exists_factor hd hr₀ hball hΩ (by positivity) ?_ (by linarith) ?_
      (sub_ne_zero.2 fun h => hy (h ▸ hJS hj))
    · rw [hβ, div_mul_eq_mul_div, div_mul_eq_mul_div]
      gcongr ?_ / _
      have : 0 < ε * ρ := by positivity
      nlinarith
    · rw [hβ, div_mul_eq_mul_div, le_div_iff₀ hM0]
      have : 0 < ε * ρ := by positivity
      nlinarith
  choose! k hk hkl using hfac
  obtain ⟨f, hf0, hf1, hfy⟩ := exists_extremal_ev (Qf Ω ((1 - ε) * ρ)) (S \ J) y
  set W := wT (Qf Ω ((1 - ε) * ρ)) (S \ J) y with hW
  have hρ' : 0 ≤ (1 - ε) * ρ := by nlinarith
  set G : Tor d → ℂ := fun x => ev f x * ∏ j ∈ J, (chr (k j) (x - j) - 1) with hG
  have hband : (1 - ε) * ρ + J.card * β ≤ ρ := by
    have h1 : (J.card : ℝ) * β ≤ M * β := by gcongr
    have h2 : (M : ℝ) * β = ε * ρ := by rw [hβ]; field_simp
    linarith
  have hGin : InB (Qf Ω ρ) G :=
    (inB_mul_prod hΩ hρ' hβ0.le (InB.of_ev f) k J hk).mono (Qf_mono hΩ (add_nonneg hρ' (by positivity)) hband)
  obtain ⟨g, hg, hgn⟩ := hGin.exists_ev ⟨0, zero_mem_Qf hΩ ρ⟩
  have hfac2 : ∀ x, ‖∏ j ∈ J, (chr (k j) (x - j) - 1)‖ ≤ 2 ^ J.card := fun x => by
    rw [norm_prod, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
    refine (norm_sub_le _ _).trans ?_
    rw [norm_chr, norm_one]; norm_num
  have hpc' : (0 : ℝ) < pc Ω ((1 - ε) * ρ) := by exact_mod_cast pc_pos hΩ _
  have hgn2 : ‖g‖ ^ 2 ≤ C * 4 ^ J.card := by
    have h1 : ∫ x, ‖G x‖ ^ 2 ≤ ∫ x, 4 ^ J.card * ‖ev f x‖ ^ 2 := by
      refine integral_mono_of_nonneg (ae_of_all _ fun x => by positivity) ?_ (ae_of_all _ fun x => ?_)
      · refine Integrable.const_mul (Integrable.of_bound (C := ‖f‖ ^ 2)
          ((continuous_ev f).norm.pow 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)) _
        change ‖‖ev f x‖ ^ 2‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_ev_le ⟨0, zero_mem_Qf hΩ _⟩ _ _) 2
      · simp only [hG, norm_mul, mul_pow]
        rw [mul_comm]
        gcongr
        calc _ ≤ ((2 : ℝ) ^ J.card) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hfac2 x) 2
          _ = 4 ^ J.card := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [integral_const_mul, integral_norm_ev_sq] at h1
    rw [hgn]
    change (pc Ω ρ : ℝ) * _ ≤ _
    change _ ≤ 4 ^ J.card * ((pc Ω ((1 - ε) * ρ) : ℝ)⁻¹ * ‖f‖ ^ 2) at h1
    have h2 : ‖f‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hf1
    calc (pc Ω ρ : ℝ) * ∫ x, ‖G x‖ ^ 2
        ≤ (C * pc Ω ((1 - ε) * ρ)) * (4 ^ J.card * ((pc Ω ((1 - ε) * ρ) : ℝ)⁻¹ * 1)) := by
          refine mul_le_mul (hratio ρ ε hρ hε8) (h1.trans (by gcongr))
            (integral_nonneg fun x => by positivity) (by positivity)
      _ = C * 4 ^ J.card := by field_simp
  have hg0 : ∀ s ∈ S, ev g s = 0 := fun s hs => by
    rw [hg]
    by_cases hsJ : s ∈ J
    · simp only [hG]
      rw [Finset.prod_eq_zero hsJ (by rw [sub_self, chr_zero, sub_self]), mul_zero]
    · simp only [hG]; rw [hf0 s ⟨hs, hsJ⟩, zero_mul]
  have hW0 : 0 ≤ W := wT_nonneg _ _ _
  have hlow : W * (4 ^ J.card * (c * ε / M) ^ (2 * J.card) *
      (∏ j ∈ J, min 1 (ρ * ‖y - j‖)) ^ 2) ≤ ‖ev g y‖ ^ 2 := by
    rw [hg]
    simp only [hG, norm_mul, mul_pow]
    rw [hfy, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hW0]
    refine mul_le_mul_of_nonneg_left ?_ hW0
    have h1 : (4 : ℝ) ^ J.card * (c * ε / M) ^ (2 * J.card) *
        (∏ j ∈ J, min 1 (ρ * ‖y - j‖)) ^ 2 =
        (∏ j ∈ J, 2 * (c * ε / M) * min 1 (ρ * ‖y - j‖)) ^ 2 := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, mul_pow, mul_pow, mul_pow, ← pow_mul,
        ← pow_mul, mul_comm J.card 2, pow_mul 2 2]
      norm_num
    rw [h1, norm_prod]
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => by positivity) ?_ 2
    exact Finset.prod_le_prod₀ (fun j _ => by positivity) hkl
  have hup := norm_ev_sq_le hg0 y
  set w := wT (Qf Ω ρ) S y with hw
  have hw0 : 0 ≤ w := wT_nonneg _ _ _
  set Pr := (∏ j ∈ J, min 1 (ρ * ‖y - j‖)) ^ 2 with hPr
  have hPr0 : 0 ≤ Pr := sq_nonneg _
  have h4 : (0 : ℝ) < 4 ^ J.card := by positivity
  have h5 : W * ((c * ε / M) ^ (2 * J.card) * Pr) ≤ C * w := by
    have h6 : 4 ^ J.card * (W * ((c * ε / M) ^ (2 * J.card) * Pr)) ≤ 4 ^ J.card * (C * w) := by
      calc _ = W * (4 ^ J.card * (c * ε / M) ^ (2 * J.card) * Pr) := by ring
        _ ≤ ‖g‖ ^ 2 * w := hlow.trans hup
        _ ≤ C * 4 ^ J.card * w := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_left h6 h4
  have h7 : (c * ε / M) ^ (2 * M) ≤ (c * ε / M) ^ (2 * J.card) :=
    pow_le_pow_of_le_one (by positivity) (by linarith) (by omega)
  calc C⁻¹ * (c * ε / M) ^ (2 * M) * Pr * W ≤ C⁻¹ * (c * ε / M) ^ (2 * J.card) * Pr * W := by gcongr
    _ = C⁻¹ * (W * ((c * ε / M) ^ (2 * J.card) * Pr)) := by ring
    _ ≤ C⁻¹ * (C * w) := by gcongr
    _ = w := inv_mul_cancel_left₀ hC.ne' _

end

end RandomNodeTrigonometricInterpolationHasSecond
