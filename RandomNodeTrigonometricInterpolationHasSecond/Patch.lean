/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.LocaliserSums

/-!
# Patching local interpolants (Lemma 10)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {d : ℕ} {Ω : Set (Fin d → ℝ)}

namespace Patch

open Localiser

/-- Cauchy-Schwarz with weights `‖m s‖`, the step behind Schur's test. -/
lemma norm_sum_mul_sq_le {ι : Type*} (S : Finset ι) (m b : ι → ℂ) :
    ‖∑ s ∈ S, m s * b s‖ ^ 2 ≤ (∑ s ∈ S, ‖m s‖) * ∑ s ∈ S, ‖m s‖ * ‖b s‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul S (fun _ _ => norm_nonneg _)
    (fun _ _ => by positivity) fun s _ => ?_
  rw [norm_mul]; ring

/-- Schur's test: a matrix whose difference to the identity has row and column sums at most `1 / 2`
is invertible, with inverse of norm at most `2`. -/
lemma exists_solution {ι : Type*} [Fintype ι] (E : ι → ι → ℂ)
    (hrow : ∀ t, ∑ s, ‖E t s‖ ≤ 1 / 2) (hcol : ∀ s, ∑ t, ‖E t s‖ ≤ 1 / 2) (a : ι → ℂ) :
    ∃ b : ι → ℂ, (∀ t, b t + ∑ s, E t s * b s = a t) ∧ ∑ s, ‖b s‖ ^ 2 ≤ 4 * ∑ s, ‖a s‖ ^ 2 := by
  have hE : ∀ b : ι → ℂ, ∑ t, ‖∑ s, E t s * b s‖ ^ 2 ≤ 1 / 4 * ∑ s, ‖b s‖ ^ 2 := by
    intro b
    calc ∑ t, ‖∑ s, E t s * b s‖ ^ 2 ≤ ∑ t, 1 / 2 * ∑ s, ‖E t s‖ * ‖b s‖ ^ 2 := by
          refine Finset.sum_le_sum fun t _ => (norm_sum_mul_sq_le _ _ _).trans ?_
          exact mul_le_mul_of_nonneg_right (hrow t) (by positivity)
      _ = 1 / 2 * ∑ s, (∑ t, ‖E t s‖) * ‖b s‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ ≤ 1 / 2 * ∑ s, 1 / 2 * ‖b s‖ ^ 2 := by
          gcongr with s _
          exact hcol s
      _ = _ := by rw [← Finset.mul_sum]; ring
  have hbd : ∀ a b : ι → ℂ, (∀ t, b t + ∑ s, E t s * b s = a t) →
      ∑ s, ‖b s‖ ^ 2 ≤ 4 * ∑ s, ‖a s‖ ^ 2 := by
    intro a b h
    have h1 : ∑ t, ‖b t‖ ^ 2 ≤ ∑ t, (2 * ‖a t‖ ^ 2 + 2 * ‖∑ s, E t s * b s‖ ^ 2) := by
      refine Finset.sum_le_sum fun t _ => ?_
      have h2 : ‖b t‖ ≤ ‖a t‖ + ‖∑ s, E t s * b s‖ := by
        rw [← h t]
        calc ‖b t‖ = ‖(b t + ∑ s, E t s * b s) - ∑ s, E t s * b s‖ := by rw [add_sub_cancel_right]
          _ ≤ _ := norm_sub_le _ _
      calc ‖b t‖ ^ 2 ≤ (‖a t‖ + ‖∑ s, E t s * b s‖) ^ 2 := by gcongr
        _ ≤ _ := by nlinarith [sq_nonneg (‖a t‖ - ‖∑ s, E t s * b s‖)]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have h3 := hE b
    linarith
  let T : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun b t => b t + ∑ s, E t s * b s
      map_add' := fun b b' => by
        ext t; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun c b => by
        ext t
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun s _ => by ring }
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun b hb => ?_
    have h1 := hbd 0 b fun t => congrFun hb t
    simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero, mul_zero] at h1
    ext t
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg ‖b s‖).1
      (le_antisymm h1 (by positivity)) t (Finset.mem_univ t)
    simpa using h2
  obtain ⟨b, hb⟩ := LinearMap.injective_iff_surjective.1 hinj a
  exact ⟨b, fun t => congrFun hb t, hbd a b fun t => congrFun hb t⟩

/-- The norm bound for `∑ b_s F_s` in the proof of Lemma 10. -/
lemma norm_sum_sq_le (hΩ : IsBody Ω) {ρ a B L : ℝ} {K N : ℕ} {g : Tor d → ℂ} (hK : 1 ≤ K)
    (ha : 0 < a) (haK : a ≤ 1 / K) (hN : d + 2 ≤ N) (hg : LocBd g N a) (hgc : Continuous g)
    (hL : 0 ≤ L) {S : Finset (Tor d)} (hS : CountBd S K B) (hev : ∀ x, g (-x) = g x)
    {F : S → HQ (Qf Ω ρ)} (hF : ∀ s x, ‖ev (F s) x‖ ≤ L * ‖g (x - s)‖) (b : S → ℂ) :
    ‖∑ s, b s • F s‖ ^ 2 ≤ pc Ω ρ * (L ^ 2 * ((1 + Cd d) * B) *
      ((1 + Cd d) * 3 ^ d / K ^ d) * ∑ s, ‖b s‖ ^ 2) := by
  have hB := CountBd_nonneg hS
  have hCd := Cd_pos d
  have hint : ∀ F : Tor d → ℝ, Continuous F → Integrable F := fun F hF =>
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hgs : ∀ s : S, Continuous fun x : Tor d => ‖g (x - s)‖ := fun s =>
    (hgc.comp (continuous_id.sub continuous_const)).norm
  have hsum : ∀ x, ∑ s : S, ‖ev (F s) x‖ ≤ L * ((1 + Cd d) * B) := by
    intro x
    refine (Finset.sum_le_sum fun s _ => hF s x).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hL
    refine le_trans (le_of_eq ?_) (hg.sum_le' hK ha haK hN hS x)
    rw [← Finset.sum_coe_sort S]
    exact Finset.sum_congr rfl fun s _ => by rw [← hev, neg_sub]
  have hI : ∀ s : S, ∫ x : Tor d, ‖g (x - s)‖ ≤ (1 + Cd d) * 3 ^ d / K ^ d := by
    intro s
    have h := integral_nsmul_mul_le hK (φ := fun _ : Tor d => (1 : ℝ)) continuous_const (hgs s)
      (fun _ => zero_le_one) fun x => hg.sum_le' hK ha haK hN (countBd_lat hK x) s
    have hv : (volume : Measure (Tor d)).real univ = 1 := by
      rw [Measure.real, volume_torus_univ_eq_one, ENNReal.toReal_one]
    simpa [hv] using h
  rw [norm_sq_eq_integral (Qf_nonempty hΩ ρ)]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hpt : ∀ x : Tor d, ‖ev (∑ s, b s • F s) x‖ ^ 2 ≤
      ∑ s, L ^ 2 * ((1 + Cd d) * B) * ‖b s‖ ^ 2 * ‖g (x - s)‖ := by
    intro x
    have h1 : ev (∑ s, b s • F s) x = ∑ s, ev (F s) x * b s := by
      rw [ev_sum]; exact Finset.sum_congr rfl fun s _ => by rw [ev_smul, mul_comm]
    rw [h1]
    refine (norm_sum_mul_sq_le _ _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (hsum x) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    calc L * ((1 + Cd d) * B) * (‖ev (F s) x‖ * ‖b s‖ ^ 2)
        ≤ L * ((1 + Cd d) * B) * (L * ‖g (x - s)‖ * ‖b s‖ ^ 2) := by gcongr; exact hF s x
      _ = _ := by ring
  have hi : ∀ s ∈ (Finset.univ : Finset S), Integrable fun x : Tor d =>
      L ^ 2 * ((1 + Cd d) * B) * ‖b s‖ ^ 2 * ‖g (x - s)‖ := fun s _ =>
    hint _ (continuous_const.mul (hgs s))
  refine (integral_mono (hint _ ((continuous_ev _).norm.pow 2)) (integrable_finsetSum _ hi)
    hpt).trans ?_
  rw [integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  rw [integral_const_mul]
  calc L ^ 2 * ((1 + Cd d) * B) * ‖b s‖ ^ 2 * ∫ x : Tor d, ‖g (x - s)‖
      ≤ L ^ 2 * ((1 + Cd d) * B) * ‖b s‖ ^ 2 * ((1 + Cd d) * 3 ^ d / K ^ d) := by
        gcongr; exact hI s
    _ = _ := by ring

/-- The local functions `F_s` of the proof of Lemma 10. -/
lemma exists_local (hΩ : IsBody Ω) {δ ξ ρ a : ℝ} {K N : ℕ} {g : Tor d → ℂ} (hK : 1 ≤ K)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (hρ : 0 < ρ) (ha : a = 3 / 8 / K) (hg : LocBd g N a)
    (hgT : g ∈ TP (Qf Ω (δ * ρ))) (hg0 : g 0 = 1) {S : Finset (Tor d)} {s : Tor d}
    (hW : Real.exp (-ξ * (ρ / K)) ≤
      wT (Qf Ω ((1 - δ) * (ρ / K))) (nearS K (3 / 8) ((S : Set (Tor d)) \ {s}) s) (K • s)) :
    ∃ F : HQ (Qf Ω ρ), ev F s = 1 ∧ (∀ t ∈ S, t ≠ s → ‖t - s‖ < a → ev F t = 0) ∧
      ∀ x, ‖ev F x‖ ≤ Real.exp (ξ * (ρ / K) / 2) * ‖g (x - s)‖ := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  obtain ⟨f, hf0, hf1, hfn⟩ := exists_normalized_ev ((Real.exp_pos _).trans_le hW)
  have hfL : ‖f‖ ≤ Real.exp (ξ * (ρ / K) / 2) := by
    refine abs_le_of_sq_le_sq' ?_ (Real.exp_pos _).le |>.2
    rw [hfn, ← Real.exp_nat_mul]
    refine (inv_anti₀ (Real.exp_pos _) hW).trans_eq ?_
    rw [← Real.exp_neg]; congr 1; push_cast; ring
  have hband := TP_comp_nsmul_Qf hΩ K (ev_mem_TP f)
  rw [show (K : ℝ) * ((1 - δ) * (ρ / K)) = (1 - δ) * ρ by field_simp] at hband
  obtain ⟨F, hF⟩ := exists_product hΩ hδ hδ1 hρ hband hgT s
  refine ⟨F, by rw [hF, hf1, sub_self, hg0, one_mul], fun t ht hts htn => ?_, fun x => ?_⟩
  · rw [hF, hf0 _ ⟨t, ⟨⟨ht, hts⟩, ha ▸ htn⟩, rfl⟩, zero_mul]
  · rw [hF, norm_mul]
    exact mul_le_mul_of_nonneg_right ((norm_ev_le (Qf_nonempty hΩ _) f _).trans hfL)
      (norm_nonneg _)

end Patch

open Localiser Patch

/-- **Lemma 10.** If every node has a local interpolant at scale `ℓ = ρ / K` in a smaller band, the
whole set is well conditioned. -/
theorem patch (hd : 1 ≤ d) (hΩ : IsBody Ω) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ δ ξ A : ℝ, 0 < δ → δ ≤ 1 / 2 → 0 < ξ → ξ ≤ c₁ * δ → 1 ≤ A →
      ∃ ℓ₀ : ℝ, 1 ≤ ℓ₀ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₀ * K ≤ ρ → ∀ S : Finset (Tor d),
        CountBd S K (A * (ρ / K) ^ d) →
        (∀ s ∈ S, Real.exp (-ξ * (ρ / K)) ≤
          wT (Qf Ω ((1 - δ) * (ρ / K))) (nearS K (3 / 8) ((S : Set (Tor d)) \ {s}) s) (K • s)) →
        WellCond (Qf Ω ρ) S (Real.exp (2 * ξ * (ρ / K))) := by
  obtain ⟨c, hc, -, hloc⟩ := exists_localiser hΩ
  obtain ⟨Cp, hCp, hpc⟩ := exists_pc_le hΩ
  have hCd := Cd_pos d
  refine ⟨c * (3 / 8), by positivity, fun δ ξ A hδ hδ1 hξ hξc hA => ?_⟩
  have hκ : 0 < c * δ * (3 / 8) := by positivity
  obtain ⟨L₁, hL₁, hg₁⟩ := exists_growth (half_pos hκ) (2 * Real.exp 1 * (Cd d * A)) d
  obtain ⟨L₂, hL₂, hg₂⟩ := exists_growth hξ
    (Cp * ((1 + Cd d) * A * ((1 + Cd d) * 3 ^ d) * 4)) (2 * d)
  refine ⟨max (max L₁ L₂) ((d + 3) / (c * δ * (3 / 8))),
    hL₁.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K ρ hK hρ S hS hW => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hℓ := (le_div_iff₀ hK0).2 hρ
  have hρe : ρ = K * (ρ / K) := by field_simp
  have hℓ1 := hg₁ _ (((le_max_left _ _).trans (le_max_left _ _)).trans hℓ)
  have hℓ2 := hg₂ _ (((le_max_right _ _).trans (le_max_left _ _)).trans hℓ)
  have hℓ3 := (div_le_iff₀ hκ).1 ((le_max_right _ _).trans hℓ)
  have hℓ1' : 1 ≤ ρ / K := (hL₁.trans ((le_max_left _ _).trans (le_max_left _ _))).trans hℓ
  have hρ1 : 1 ≤ ρ := by rw [hρe]; nlinarith
  have hρ0 : 0 < ρ := by linarith
  have ha : (0 : ℝ) < 3 / 8 / K := by positivity
  have ha1 : (3 / 8 / K : ℝ) ≤ 1 / 2 := (div_le_self (by norm_num) hK1).trans (by norm_num)
  have haK : (3 / 8 / K : ℝ) ≤ 1 / K := by gcongr; norm_num
  obtain ⟨N, g, hN, hgT, hg0, hgev, hg1, hgfar⟩ := hloc δ (3 / 8 / K) ρ hδ ha ha1 hρ0
  have hN' : c * δ * (3 / 8) * (ρ / K) - 1 ≤ N := by
    refine le_trans (le_of_eq ?_) hN
    ring
  have hNd : d + 2 ≤ N := by
    have : ((d + 2 : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  have hbd : LocBd g N (3 / 8 / K) := ⟨hg1, hgfar⟩
  choose! F hF1 hF0 hFn using fun s (hs : s ∈ S) =>
    exists_local hΩ hK hδ hδ1 hρ0 rfl hbd hgT hg0 (hW s hs)
  set ℓ := ρ / K with hℓd
  set L := Real.exp (ξ * ℓ / 2) with hL
  have hL0 : 0 < L := Real.exp_pos _
  have hsmall : L * (Real.exp (-N) * (Cd d * (A * ℓ ^ d))) ≤ 1 / 2 := by
    have h1 : L ≤ Real.exp (c * δ * (3 / 8) / 2 * ℓ) := by
      refine Real.exp_le_exp.2 ?_
      have : ξ * ℓ ≤ c * δ * (3 / 8) * ℓ := by gcongr; linarith
      linarith
    have h2 : Real.exp (-N) ≤ Real.exp 1 * Real.exp (-(c * δ * (3 / 8) * ℓ)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (c * δ * (3 / 8) / 2 * ℓ) * Real.exp (c * δ * (3 / 8) / 2 * ℓ) *
        Real.exp (-(c * δ * (3 / 8) * ℓ)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
    have h4 : 0 ≤ Cd d * (A * ℓ ^ d) := by positivity
    calc L * (Real.exp (-N) * (Cd d * (A * ℓ ^ d)))
        ≤ Real.exp (c * δ * (3 / 8) / 2 * ℓ) *
          ((Real.exp 1 * Real.exp (-(c * δ * (3 / 8) * ℓ))) * (Cd d * (A * ℓ ^ d))) := by gcongr
      _ = Real.exp (c * δ * (3 / 8) / 2 * ℓ) * Real.exp (-(c * δ * (3 / 8) * ℓ)) *
          (2 * Real.exp 1 * (Cd d * A) * ℓ ^ d) / 2 := by ring
      _ ≤ Real.exp (c * δ * (3 / 8) / 2 * ℓ) * Real.exp (-(c * δ * (3 / 8) * ℓ)) *
          Real.exp (c * δ * (3 / 8) / 2 * ℓ) / 2 := by gcongr
      _ = (Real.exp (c * δ * (3 / 8) / 2 * ℓ) * Real.exp (c * δ * (3 / 8) / 2 * ℓ) *
          Real.exp (-(c * δ * (3 / 8) * ℓ))) / 2 := by ring
      _ = 1 / 2 := by rw [h3]
  let E : S → S → ℂ := fun t s => ev (F s) t - if t = s then 1 else 0
  have hEb : ∀ t s : S, ‖E t s‖ ≤ if 3 / 8 / (K : ℝ) ≤ ‖(t : Tor d) - s‖ then
      L * ‖g (t - s)‖ else 0 := by
    intro t s
    by_cases hts : t = s
    · subst hts
      have h1 : E t t = 0 := by simp [E, hF1 t t.2]
      rw [h1, norm_zero]
      split_ifs <;> positivity
    · have h1 : E t s = ev (F s) t := by simp [E, hts]
      rw [h1]
      split_ifs with hfar
      · exact hFn s s.2 t
      · rw [hF0 s s.2 t t.2 (fun h => hts (Subtype.ext h)) (not_le.1 hfar), norm_zero]
  have hfarsum : ∀ y : Tor d, ∑ z : S, (if 3 / 8 / (K : ℝ) ≤ ‖(z : Tor d) - y‖ then
      L * ‖g (z - y)‖ else 0) ≤ 1 / 2 := by
    intro y
    rw [Finset.sum_coe_sort S fun z => if 3 / 8 / (K : ℝ) ≤ ‖z - y‖ then L * ‖g (z - y)‖ else 0,
      ← Finset.sum_filter, ← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (hbd.sum_far hK ha haK hNd hS y) hL0.le).trans hsmall
  have hcol : ∀ s, ∑ t, ‖E t s‖ ≤ 1 / 2 := fun s =>
    (Finset.sum_le_sum fun t _ => hEb t s).trans (hfarsum s)
  have hrow : ∀ t, ∑ s, ‖E t s‖ ≤ 1 / 2 := fun t => by
    refine (Finset.sum_le_sum fun s _ => hEb t s).trans (le_trans (le_of_eq ?_) (hfarsum t))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [norm_sub_rev, ← hgev, neg_sub]
  intro α
  obtain ⟨b, hb, hbn⟩ := exists_solution E hrow hcol fun s => α s
  refine ⟨∑ s : S, b s • F s, fun t ht => ?_, ?_⟩
  · rw [ev_sum, ← hb ⟨t, ht⟩]
    simp only [ev_smul, E, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, add_sub_cancel]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  · refine (norm_sum_sq_le hΩ hK ha haK hNd hbd (continuous_of_mem_TP hgT) hL0.le hS hgev
      (F := fun s : S => F s) (fun s x => hFn s s.2 x) b).trans ?_
    rw [Finset.sum_coe_sort S fun s => ‖α s‖ ^ 2] at hbn
    set σ := ∑ s ∈ S, ‖α s‖ ^ 2 with hσ
    have hσ0 : 0 ≤ σ := by positivity
    have hLL : L ^ 2 = Real.exp (ξ * ℓ) := by
      rw [hL, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hdiv : ρ ^ d = K ^ d * ℓ ^ d := by rw [← mul_pow, ← hρe]
    have h2 : Real.exp (2 * ξ * ℓ) = Real.exp (ξ * ℓ) * Real.exp (ξ * ℓ) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (pc Ω ρ : ℝ) * (L ^ 2 * ((1 + Cd d) * (A * ℓ ^ d)) * ((1 + Cd d) * 3 ^ d / K ^ d) *
          ∑ s, ‖b s‖ ^ 2)
        ≤ (Cp * ρ ^ d) * (L ^ 2 * ((1 + Cd d) * (A * ℓ ^ d)) * ((1 + Cd d) * 3 ^ d / K ^ d) *
          (4 * σ)) := by
          gcongr
          exact hpc ρ hρ1
      _ = L ^ 2 * (Cp * ((1 + Cd d) * A * ((1 + Cd d) * 3 ^ d) * 4) * ℓ ^ (2 * d)) * σ := by
          rw [hdiv, two_mul, pow_add]; field_simp
      _ ≤ L ^ 2 * Real.exp (ξ * ℓ) * σ := by gcongr
      _ = Real.exp (2 * ξ * ℓ) * σ := by rw [hLL, h2]

end

end RandomNodeTrigonometricInterpolationHasSecond
