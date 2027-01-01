/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim2Conc

/-!
# The logarithmic law in dimension two (Section 15)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Dim2

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

/-- Variance of the normalised local sum, in terms of the number `n` of nodes, `l = log n` and the
mean `e` of one summand. -/
lemma var_bound {n l M T C B e E ω : ℝ} (hn : 3 ≤ n) (hnM : n = M + 2) (hl : 1 ≤ l)
    (hle : Real.exp (-(2 * l)) = (n ^ 2)⁻¹) (hC : 0 < C) (hB : 0 < B) (he : 0 ≤ e)
    (heE : e / l ≤ E) (hT0 : 0 ≤ T) (hTω : T = n * n ^ (-ω)) (hω : 0 < ω) :
    (n * ((1 + 2 * l) * (T * e) + T ^ 2 * Real.exp (-(2 * l)) * B) +
        n ^ 2 * ((1 + C * M ^ (-(1 / 2) : ℝ)) * e ^ 2 + C * T ^ 2 / M ^ 2)) / (n * l) ^ 2 -
        (e / l) ^ 2 ≤
      3 * E * n ^ (-ω) + B * n ^ (-1 : ℝ) + C * E ^ 2 * M ^ (-(1 / 2) : ℝ) + 9 * C * (l ^ 2)⁻¹ := by
  have hn0 : 0 < n := by linarith
  have hl0 : 0 < l := by linarith
  have hM : 1 ≤ M := by linarith
  have hM0 : 0 < M := by linarith
  have hnω : 0 ≤ n ^ (-ω) := Real.rpow_nonneg hn0.le _
  have hTn : T ≤ n := by
    rw [hTω]
    exact mul_le_of_le_one_right hn0.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hel : 0 ≤ e / l := by positivity
  have hP : 0 ≤ M ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hM0.le _
  have key : (n * ((1 + 2 * l) * (T * e) + T ^ 2 * Real.exp (-(2 * l)) * B) +
        n ^ 2 * ((1 + C * M ^ (-(1 / 2) : ℝ)) * e ^ 2 + C * T ^ 2 / M ^ 2)) / (n * l) ^ 2 -
        (e / l) ^ 2 =
      ((1 + 2 * l) / l) * (e / l) * n ^ (-ω) + (T / n) ^ 2 * B * n⁻¹ * (l ^ 2)⁻¹ +
        C * (e / l) ^ 2 * M ^ (-(1 / 2) : ℝ) + C * (T / M) ^ 2 * (l ^ 2)⁻¹ := by
    rw [hle]
    have h1 : n * ((1 + 2 * l) * (T * e)) / (n * l) ^ 2 =
        ((1 + 2 * l) / l) * (e / l) * n ^ (-ω) := by rw [hTω]; field_simp
    have h2 : n * (T ^ 2 * (n ^ 2)⁻¹ * B) / (n * l) ^ 2 =
        (T / n) ^ 2 * B * n⁻¹ * (l ^ 2)⁻¹ := by field_simp
    have h3 : n ^ 2 * ((1 + C * M ^ (-(1 / 2) : ℝ)) * e ^ 2) / (n * l) ^ 2 =
        (e / l) ^ 2 + C * (e / l) ^ 2 * M ^ (-(1 / 2) : ℝ) := by field_simp
    have h4 : n ^ 2 * (C * T ^ 2 / M ^ 2) / (n * l) ^ 2 = C * (T / M) ^ 2 * (l ^ 2)⁻¹ := by
      field_simp
    rw [mul_add, mul_add, add_div, add_div, add_div, h1, h2, h3, h4]
    ring
  rw [key]
  have a1 : (1 + 2 * l) / l ≤ 3 := by rw [div_le_iff₀ hl0]; linarith
  have a2 : (T / n) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) ((div_le_one hn0).2 hTn)
  have a3 : (T / M) ^ 2 ≤ 9 := by
    have : T / M ≤ 3 := by rw [div_le_iff₀ hM0]; linarith
    calc (T / M) ^ 2 ≤ 3 ^ 2 := pow_le_pow_left₀ (by positivity) this 2
      _ = 9 := by norm_num
  have a4 : (l ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hl)
  have a5 : 0 ≤ E := hel.trans heE
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · gcongr
  · rw [Real.rpow_neg_one]
    calc _ ≤ 1 * B * n⁻¹ * 1 := by gcongr
      _ = _ := by ring
  · gcongr
  · calc _ ≤ C * 9 * (l ^ 2)⁻¹ := by gcongr
      _ = _ := by ring

lemma final_arith {K η ω ζ u x x' : ℝ} (hx' : x' ≤ (K + η) * (1 + ω) + u)
    (hx : (K - η) * (1 - ω) - u ≤ x) (hxx : x ≤ x') (hω : 3 * K * ω ≤ ζ) (hη : η = ζ / 4)
    (hη0 : 0 < η) (hω0 : 0 < ω) (hω2 : ω ≤ 1 / 2) (hK : 0 ≤ K) (hu : u ≤ ζ / 3) (hu0 : 0 ≤ u) :
    (x' - x) + |x - K| ≤ 3 * ζ := by
  have e1 : (K + η) * (1 + ω) = K + K * ω + η + η * ω := by ring
  have e2 : (K - η) * (1 - ω) = K - K * ω - η + η * ω := by ring
  have e3 : 0 ≤ η * ω := by positivity
  have e4 : η * ω ≤ η := mul_le_of_le_one_right hη0.le (by linarith)
  have e5 : 0 ≤ K * ω := by positivity
  rw [e1] at hx'
  rw [e2] at hx
  have h1 : |x - K| ≤ K * ω + 2 * η + u := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- First moments of the truncated reciprocals. -/
lemma mean_bounds {ρ K η ω n t₁ : ℝ} {L M : ℕ} (hK : 0 ≤ K) (hη : 0 < η) (hω : 0 < ω)
    (hω2 : ω ≤ 1 / 2) (hn : 3 ≤ n) (ht₁ : 1 ≤ t₁) (hT₁ : t₁ ≤ n ^ (1 - ω)) (hl : 0 < Real.log n)
    (h1 : ∀ t, t₁ ≤ t → t ≤ n ^ 2 →
      volume.real {z : Smp 2 M | wT (Qf Ω ρ) (range z.1) z.2 < 1 / t} ≤ (K + η) / t)
    (h2 : ∀ t, t₁ ≤ t → (K - η) / t ≤
      volume.real {z : Smp 2 M | wT (Qf Ω ρ) (locS ρ L (range z.1) z.2) z.2 < 1 / t}) :
    (∫ z : Smp 2 M, fullX Ω ρ (n ^ (1 + ω)) z) / Real.log n ≤
      (K + η) * (1 + ω) + (t₁ + |K - η| * Real.log t₁) / Real.log n ∧
    (K - η) * (1 - ω) - (t₁ + |K - η| * Real.log t₁) / Real.log n ≤
      (∫ z : Smp 2 M, locY Ω ρ L (n ^ (1 - ω)) z) / Real.log n := by
  have hn0 : 0 < n := by linarith
  have ht₁0 : 0 < t₁ := by linarith
  have hlogt : 0 ≤ Real.log t₁ := Real.log_nonneg ht₁
  have hTt : t₁ ≤ n ^ (1 + ω) :=
    hT₁.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hT'n : n ^ (1 + ω) ≤ n ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have hT0 : 0 < n ^ (1 - ω) := Real.rpow_pos_of_pos hn0 _
  have hT'0 : 0 < n ^ (1 + ω) := Real.rpow_pos_of_pos hn0 _
  have hab : 0 ≤ |K - η| * Real.log t₁ := by positivity
  constructor
  · have h := integral_tr_le (μ := (volume : Measure (Smp 2 M)))
      (measurable_wT_smp (Qf Ω ρ) M) ht₁0 hTt (K := K + η) fun t ht ht' => h1 t ht (ht'.trans hT'n)
    have h12 : Real.log (n ^ (1 + ω) / t₁) ≤ (1 + ω) * Real.log n := by
      rw [Real.log_div hT'0.ne' ht₁0.ne', Real.log_rpow hn0]; linarith
    have h13 := mul_le_mul_of_nonneg_left h12 (by linarith : 0 ≤ K + η)
    rw [div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne']
    refine h.trans ?_
    linarith
  · have h := le_integral_tr (μ := (volume : Measure (Smp 2 M)))
      (measurable_wT_loc (Qf Ω ρ) ρ L M) ht₁0 hT₁ (K := K - η) fun t ht _ => h2 t ht
    rw [Real.log_div hT0.ne' ht₁0.ne', Real.log_rpow hn0, mul_sub] at h
    have h14 := mul_le_mul_of_nonneg_right (le_abs_self (K - η)) hlogt
    rw [le_div_iff₀ hl, sub_mul, div_mul_cancel₀ _ hl.ne']
    refine le_trans ?_ h
    linarith

/-- **Section 15**: the normalised sum of the reciprocal residuals converges in probability. -/
lemma sumX_tendsto (hΩ : IsBody Ω) {γ : ℝ} (hγ : 1 < γ) {ρ : ℕ → ℝ} {m : ℕ → ℕ}
    (hr : Reg Ω γ ρ m) {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) : ∀ᶠ j in atTop,
      volume.real {x : Fin (m j + 1) → Tor 2 |
        ε ≤ |sumX Ω (ρ j) (Real.log ((m j : ℝ) + 1)) x - KK Ω γ|} ≤ θ := by
  have hγ0 : 0 < γ := by linarith
  set K := KK Ω γ with hK
  have hK0 : 0 ≤ K := KK_nonneg Ω hγ0
  set lam := (volume Ω).toReal / γ with hlam
  have hlam0 : 0 < lam := div_pos (vol_pos hΩ) hγ0
  set ζ := ε * θ / 8 with hζ
  have hζ0 : 0 < ζ := by positivity
  set ω := min (1 / 2) (ζ / (3 * K + 1)) with hω
  have hω0 : 0 < ω := by positivity
  have hω2 : ω ≤ 1 / 2 := min_le_left _ _
  have hωK : 3 * K * ω ≤ ζ := by
    have h1 : ω ≤ ζ / (3 * K + 1) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * K + 1)
    rw [mul_div_cancel₀ _ (by positivity)] at h2
    linarith
  set η := ζ / 4 with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨tu, htu, hU⟩ := tail_upper hΩ hγ hη0
  obtain ⟨L, tl, htl, hLo⟩ := tail_lower hΩ hγ hη0
  set t₁ := max tu tl with ht₁
  have ht₁1 : 1 ≤ t₁ := htu.trans (le_max_left _ _)
  have ht₁0 : 0 < t₁ := by linarith
  have hlogt : 0 ≤ Real.log t₁ := Real.log_nonneg ht₁1
  obtain ⟨C, hC, hSM⟩ := second_moment Ω L (a := lam / 2) (b := 2 * lam) (by positivity)
    (by positivity)
  set B := Real.exp (128 * (L : ℝ) ^ 2 * (2 * lam)) with hB
  set o := t₁ + |K - η| * Real.log t₁ with ho
  have ho0 : 0 ≤ o := by positivity
  set E := (K + η) * (1 + ω) + ζ with hE
  have hmt := hr.m_top hΩ hγ0
  have hpred : ∀ᶠ j in atTop, m j = (m j - 1) + 1 := by
    filter_upwards [hmt.eventually_ge_atTop 1] with j hj; omega
  have hr' := hr.pred hpred
  have hnt : Tendsto (fun j => (m j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.comp hmt)
  have hMt : Tendsto (fun j => ((m j - 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (hr'.m_top hΩ hγ0)
  have hlt : Tendsto (fun j => Real.log ((m j : ℝ) + 1)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnt
  have hsmall : Tendsto (fun j => 3 * E * ((m j : ℝ) + 1) ^ (-ω) +
      B * ((m j : ℝ) + 1) ^ (-1 : ℝ) + C * E ^ 2 * ((m j - 1 : ℕ) : ℝ) ^ (-(1 / 2) : ℝ) +
      9 * C * (Real.log ((m j : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop hω0).comp hnt).const_mul (3 * E)
    have h2 := ((tendsto_rpow_neg_atTop one_pos).comp hnt).const_mul B
    have h3 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp hMt).const_mul
      (C * E ^ 2)
    have h4 := (tendsto_inv_sq hlt).const_mul (9 * C)
    simpa using ((h1.add h2).add h3).add h4
  have hT₁ : ∀ᶠ j in atTop, t₁ ≤ ((m j : ℝ) + 1) ^ (1 - ω) :=
    ((tendsto_rpow_atTop (show 0 < 1 - ω by linarith)).comp hnt).eventually_ge_atTop t₁
  filter_upwards [hU ρ m hr, hLo ρ m hr, hpred, hr.dens_le hΩ hγ0, hr'.dens_le hΩ hγ0,
    hr.top.eventually_ge_atTop (4 * (L + 1 : ℝ)), hmt.eventually_ge_atTop 2, hT₁,
    hsmall.eventually_le_const (show 0 < ζ ^ 2 by positivity),
    hlt.eventually_ge_atTop (max 1 (3 * o / ζ)),
    (hnt.eventually (rpow_small (K + η) hω0 (show 0 < θ / 2 by positivity)))]
    with j h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨M, hM⟩ : ∃ M, M = m j - 1 := ⟨_, rfl⟩
  rw [← hM] at h3 h5 h9
  rw [h3] at h1 h2 h4 h8 h9 h10 h11 ⊢
  have hM1 : 1 ≤ M := by omega
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hρ : 0 < ρ j := by linarith
  set n : ℝ := ((M + 1 : ℕ) : ℝ) + 1 with hn
  have hnM : n = (M : ℝ) + 2 := by rw [hn]; push_cast; ring
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hn3 : 3 ≤ n := by linarith
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  set l := Real.log n with hl
  have hl1 : 1 ≤ l := (le_max_left _ _).trans h10
  have hl0 : 0 < l := by linarith
  have hol : o / l ≤ ζ / 3 := by
    have := (le_max_right _ _).trans h10
    rw [div_le_iff₀ hζ0] at this
    rw [div_le_iff₀ hl0]; linarith
  set T := n ^ (1 - ω) with hT
  set T' := n ^ (1 + ω) with hT'
  have hT1 : 1 ≤ T := ht₁1.trans h8
  have hT0 : 0 < T := by linarith
  have hTT : T ≤ T' := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hT'n : T' ≤ n ^ 2 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; linarith)
  have hTt : t₁ ≤ T' := h8.trans hTT
  have hT'0 : 0 < T' := by linarith
  set e := ∫ z : Smp 2 (M + 1), locY Ω (ρ j) L T z with he
  set e' := ∫ z : Smp 2 (M + 1), fullX Ω (ρ j) T' z with he'
  obtain ⟨he'le, hele⟩ := mean_bounds (Ω := Ω) (ρ := ρ j) (L := L) (M := M + 1) hK0 hη0 hω0 hω2 hn3
    ht₁1 h8 hl0 (fun t ht ht' => h1 t ((le_max_left _ _).trans ht) ht')
    (fun t ht => h2 t ((le_max_right _ _).trans ht))
  change e' / l ≤ (K + η) * (1 + ω) + o / l at he'le
  change (K - η) * (1 - ω) - o / l ≤ e / l at hele
  have hee : e / l ≤ e' / l := by
    refine div_le_div_of_nonneg_right ?_ hl0.le
    exact integral_mono (integrable_locY hT0) (integrable_fullX hT'0)
      fun z => locY_le_fullX hT0 hTT z
  have he0 : 0 ≤ e := integral_nonneg fun z => locY_nonneg hT0 z
  have heE : e / l ≤ E := by
    rw [hE]; linarith [hee.trans he'le]
  have hSM' := hSM (ρ j) M h6 hM1
    ((le_div_iff₀ (pow_pos hρ 2)).1 h5.2) ((div_le_iff₀ (pow_pos hρ 2)).1 h5.1) T (2 * l) hT1
    (by positivity)
  have hBle : Real.exp (8 * (((M + 1 : ℕ) : ℝ) * (2 * (2 * L / ρ j)) ^ 2)) ≤ B := by
    refine Real.exp_le_exp.2 ?_
    have e1 : 8 * (((M + 1 : ℕ) : ℝ) * (2 * (2 * L / ρ j)) ^ 2) =
        128 * (L : ℝ) ^ 2 * (((M + 1 : ℕ) : ℝ) / ρ j ^ 2) := by ring
    rw [e1]
    exact mul_le_mul_of_nonneg_left h4.1 (by positivity)
  have hV : ∫ x : Fin (M + 1 + 1) → Tor 2, (∑ i, locY Ω (ρ j) L T (nodeMap i x)) ^ 2 ≤
      n * ((1 + 2 * l) * (T * e) + T ^ 2 * Real.exp (-(2 * l)) * B) +
        n ^ 2 * ((1 + C * (M : ℝ) ^ (-(1 / 2) : ℝ)) * e ^ 2 + C * T ^ 2 / (M : ℝ) ^ 2) := by
    rw [hnM]
    refine hSM'.trans ?_
    gcongr
  have hconc := sumX_conc (Ω := Ω) (K := K) (ε := ε) hT0 hTT hl0 hε hV
  refine hconc.trans ?_
  have hexp : Real.exp (-(2 * l)) = (n ^ 2)⁻¹ := by
    rw [Real.exp_neg, two_mul, Real.exp_add, hl, Real.exp_log hn0, sq]
  have hTω : T = n * n ^ (-ω) := by
    rw [hT, sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one]
  have hvar := var_bound hn3 hnM hl1 hexp hC (Real.exp_pos _ : 0 < B) he0 heE hT0.le hTω hω0
  have hsqrt : √((n * ((1 + 2 * l) * (T * e) + T ^ 2 * Real.exp (-(2 * l)) * B) +
        n ^ 2 * ((1 + C * (M : ℝ) ^ (-(1 / 2) : ℝ)) * e ^ 2 + C * T ^ 2 / (M : ℝ) ^ 2)) /
        (n * l) ^ 2 - (e / l) ^ 2) ≤ ζ :=
    Real.sqrt_le_iff.2 ⟨hζ0.le, hvar.trans h9⟩
  have hfirst : n * volume.real {z : Smp 2 (M + 1) |
      wT (Qf Ω (ρ j)) (range z.1) z.2 < 1 / T'} ≤ θ / 2 := by
    refine le_trans ?_ h11
    calc _ ≤ n * ((K + η) / T') := by
          gcongr
          exact h1 T' ((le_max_left _ _).trans hTt) hT'n
      _ = (K + η) * n ^ (-ω) := by
          rw [hT', Real.rpow_add hn0, Real.rpow_one, Real.rpow_neg hn0.le]
          field_simp
  have hmid := final_arith he'le hele hee hωK hη hη0 hω0 hω2 hK0 hol (by positivity)
  rw [← sub_div] at hmid
  refine (add_le_add hfirst (mul_le_mul_of_nonneg_left (add_le_add hmid hsqrt)
    (inv_pos.2 hε).le)).trans_eq ?_
  rw [hζ]; field_simp; norm_num

end

end RandomNodeTrigonometricInterpolationHasSecond.Dim2
