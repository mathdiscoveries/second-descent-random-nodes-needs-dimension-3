/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.PlanarConfig
public import RandomNodeTrigonometricInterpolationHasSecond.PlanarProb

/-!
# Lower bounds at the local scale outside a rare event (Section 13)
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond.Planar

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

variable {Ω : Set (Fin 2 → ℝ)}

lemma le_of_rpow_neg_le {x lam p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hl : 0 < lam)
    (h : ENNReal.ofReal x ^ (-p) ≤ ENNReal.ofReal lam) : lam ^ (-(1 / p)) ≤ x := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith), top_le_iff] at h
    exact absurd h ENNReal.ofReal_ne_top
  · rw [ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_le_ofReal_iff hl.le] at h
    have h1 : lam ^ (-(1 / p)) ≤ (x ^ (-p)) ^ (-(1 / p)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h (by rw [neg_nonpos]; positivity)
    rwa [← Real.rpow_mul hx.le, neg_mul_neg, mul_one_div_cancel hp.ne', Real.rpow_one] at h1

/-- The two conclusions of the local analysis for the points `S` about `y` at scale `ℓ`: `a` is any
lower bound for the rescaled distances. -/
def LocGood (Ω : Set (Fin 2 → ℝ)) (ε ϑ lam ℓ : ℝ) (S : Set (Tor 2)) (y : Tor 2) (D : ℝ → Prop) :
    Prop :=
  (Real.exp (-ϑ * ℓ) * lam ^ (-(8 / 9) : ℝ)) ^ 2 ≤
      (gT stdE (Qf Ω ((1 - ε) * ℓ)) ℓ S y).det ∧
    ∀ a, 0 < a → a ≤ 1 → D a →
      Real.exp (-ϑ * ℓ) * (a ^ (-(1 / 8) : ℝ) * lam) ^ (-(256 / 271) : ℝ) ≤
        wT (Qf Ω ((1 - ε) * ℓ)) S y

/-- From the factors of Lemma 19 to powers of the bound of the product. -/
lemma good_of_lists {ε ϑ lam ℓ s₀ u : ℝ} (hℓ : 0 < ℓ) (hs₀ : s₀ ≤ 1) (hlam : 1 ≤ lam)
    {S : Set (Tor 2)} {y : Tor 2} {L : List (Tor 2)}
    (hL : L.Pairwise fun c c' => ‖c‖ ≤ ‖c'‖) (hn : ∀ x ∈ L, ℓ * ‖x‖ < s₀)
    (hPhi : PhiF ℓ s₀ 0 L ≤ ENNReal.ofReal lam) (hu : Real.exp (-ϑ * ℓ) ≤ u)
    (h1 : u * PA ℓ L ^ 2 ≤ wT (Qf Ω ((1 - ε) * ℓ)) S y)
    (h2 : (u * PB ℓ L) ^ 2 ≤ (gT stdE (Qf Ω ((1 - ε) * ℓ)) ℓ S y).det) {D : ℝ → Prop}
    (hD : ∀ a, D a → ∀ c ∈ L, a ≤ ℓ * ‖c‖) : LocGood Ω ε ϑ lam ℓ S y D := by
  have hu0 : 0 < u := (Real.exp_pos _).trans_le hu
  have hl0 : 0 < lam := by linarith
  refine ⟨?_, fun a ha ha1 hDa => ?_⟩
  · refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) h2
    have hPB : 0 ≤ PB ℓ L := by
      cases L with
      | nil => exact zero_le_one
      | cons c L => unfold PB; positivity
    have h3 := le_of_rpow_neg_le hPB (by norm_num) hl0 ((PB_le_Phi hℓ hs₀ L hL hn).trans hPhi)
    norm_num at h3
    exact mul_le_mul hu h3 (by positivity) hu0.le
  · refine le_trans ?_ h1
    have ha8 : 1 ≤ a ^ (-(1 / 8) : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha ha1 (by norm_num)
    have hal : 1 ≤ a ^ (-(1 / 8) : ℝ) * lam := one_le_mul_of_one_le_of_one_le ha8 hlam
    refine mul_le_mul hu ?_ (by positivity) hu0.le
    cases L with
    | nil =>
      rw [PA, one_pow]
      exact Real.rpow_le_one_of_one_le_of_nonpos hal (by norm_num)
    | cons c L =>
      have hP := PA_nonneg hℓ.le (c :: L)
      have hac : a ≤ ℓ * ‖c‖ := hD a hDa c (by simp)
      have h3 : ENNReal.ofReal (PA ℓ (c :: L)) ^ (-(2 * (271 / 256)) : ℝ) ≤
          ENNReal.ofReal (a ^ (-(1 / 8) : ℝ) * lam) := by
        refine (PA_le_Phi hℓ hs₀ L c hL hn).trans ?_
        rw [ENNReal.ofReal_mul (p := a ^ (-(1 / 8) : ℝ)) (by positivity),
          ← ENNReal.ofReal_rpow_of_pos ha]
        exact mul_le_mul' (rpow_neg_anti (ENNReal.ofReal_le_ofReal hac) (by norm_num)) hPhi
      have h4 := le_of_rpow_neg_le hP (by norm_num) (by linarith) h3
      calc _ = ((a ^ (-(1 / 8) : ℝ) * lam) ^ (-(1 / (2 * (271 / 256))) : ℝ)) ^ 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
        _ ≤ _ := by gcongr

/-- For a given set `I` of near points: outside a rare event both lower bounds hold. -/
lemma local_good (hΩ : IsBody Ω) {γ' ε ϑ B : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 8)
    (h : 1 < ((1 - ε) ^ 3) ^ 2 * γ') (hϑ : 0 < ϑ) (hB : 0 < B) :
    ∃ ℓ₁ : ℝ, 1 ≤ ℓ₁ ∧ ∀ ℓ, ℓ₁ ≤ ℓ → ∀ (m : ℕ) (I : Finset (Fin m)),
      (I.card : ℝ) + 1 ≤ pc Ω ℓ / γ' → ∀ lam : ℝ, 1 ≤ lam →
        ∃ Bad : Set (Fin m → Tor 2), MeasurableSet Bad ∧
          volume Bad ≤ ENNReal.ofReal (Real.exp (-B * ℓ) + 2 / lam) ∧
          ∀ v, v ∉ Bad → ∀ y : Tor 2,
            LocGood Ω ε ϑ lam ℓ ((fun i => y + v i) '' (I : Set (Fin m))) y
              fun a => ∀ i ∈ I, a ≤ ℓ * ‖v i‖ := by
  have hε1 : 7 / 8 ≤ 1 - ε := by linarith
  have hγ' : 0 < γ' := by by_contra hn; nlinarith [sq_nonneg ((1 - ε) ^ 3)]
  obtain ⟨C₁, hC₁, hpc1⟩ := pc_le hΩ
  obtain ⟨s₀, hs₀, hs₀', hker⟩ := exists_kernel_small (η := γ' / (2 * C₁)) (by positivity)
  obtain ⟨c₀, hc₀, hc₀', hput⟩ := put_back_near hΩ hε hε' hs₀ hs₀'
  obtain ⟨κ, a₀, hκ, ha₀, hcost⟩ := cost_small hc₀ hc₀' (half_pos hϑ)
  obtain ⟨g, hg1, hg2⟩ := exists_between h
  obtain ⟨R₀, hR₀⟩ := tail_J (d := 2) le_rfl hΩ (γ := g) (ζ := ϑ / 2) (κ := κ) (B := 2 * B) hg1
    (half_pos hϑ) hκ (by linarith)
  obtain ⟨ℓ₂, hℓ₂, hrat⟩ := pc_ratio hΩ (θ := (1 - ε) ^ 3) (by positivity) (by linarith) hg2
  refine ⟨max ℓ₂ (2 * max a₀ R₀), le_max_of_le_left hℓ₂, fun ℓ hℓ m I hI lam hlam => ?_⟩
  have hℓ1 : 1 ≤ ℓ := hℓ₂.trans ((le_max_left _ _).trans hℓ)
  have hℓ0 : 0 < ℓ := by linarith
  set a3 := (1 - ε) * ((1 - ε) * ((1 - ε) * ℓ)) with ha3
  have ha3' : a3 = (1 - ε) ^ 3 * ℓ := by rw [ha3]; ring
  have ha3l : ℓ / 2 ≤ a3 := by
    rw [ha3']
    calc ℓ / 2 ≤ (7 / 8) ^ 3 * ℓ := by nlinarith
      _ ≤ _ := by gcongr
  have ha3u : a3 ≤ ℓ := by
    rw [ha3']; exact mul_le_of_le_one_left hℓ0.le (pow_le_one₀ (by linarith) (by linarith))
  have hm3 : max a₀ R₀ ≤ a3 := by
    have := (le_max_right _ _).trans hℓ; linarith
  have ha3a : a₀ ≤ a3 := (le_max_left _ _).trans hm3
  have ha31 : 1 ≤ a3 := ha₀.trans ha3a
  set k := κ * a3 / Real.log a3 with hk
  have hk0 : 0 ≤ k := div_nonneg (by positivity) (Real.log_nonneg ha31)
  let BT := TailJ (Qf Ω a3) k (Real.exp (-(ϑ / 2) * a3)) I
  let BP := BigPhi ℓ s₀ I (ENNReal.ofReal lam)
  refine ⟨BT ∪ BP, (measurableSet_TailJ _ _ _ I).union (measurableSet_BigPhi _ _ _ _), ?_, ?_⟩
  · refine (measure_union_le _ _).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    refine add_le_add ?_ ?_
    · refine volume_TailJ_le I ?_
      refine (hR₀ a3 ((le_max_right _ _).trans hm3) I.card ?_).trans ?_
      · rw [ha3']; exact hI.trans (hrat ℓ ((le_max_left _ _).trans hℓ))
      · rw [Real.exp_le_exp]; nlinarith
    · have h1 := volume_BigPhi_le (ℓ := ℓ) (s₀ := s₀) (hker ℓ hℓ1) I ?_ (lam := ENNReal.ofReal lam)
        (by rw [Ne, ENNReal.ofReal_eq_zero]; linarith) ENNReal.ofReal_ne_top
      · rwa [ENNReal.ofReal_div_of_pos (by linarith), ENNReal.ofReal_ofNat]
      · have h2 : (I.card : ℝ) ≤ C₁ * ℓ ^ 2 / γ' := by
          have h3 : (pc Ω ℓ : ℝ) / γ' ≤ C₁ * ℓ ^ 2 / γ' := by gcongr; exact hpc1 ℓ hℓ1
          linarith
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        have e : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
        rw [e]
        refine ENNReal.ofReal_le_ofReal ?_
        calc (I.card : ℝ) * (γ' / (2 * C₁) / ℓ ^ 2) ≤
              C₁ * ℓ ^ 2 / γ' * (γ' / (2 * C₁) / ℓ ^ 2) := by gcongr
          _ = 1 / 2 := by field_simp
  · intro v hv y
    simp only [mem_union, not_or] at hv
    have hPhi : ∀ l : List (Fin m), l.Nodup → (∀ i ∈ l, i ∈ I) →
        PhiF ℓ s₀ 0 (l.map v) < ENNReal.ofReal lam := fun l h1 h2 => by
      by_contra hn
      exact hv.2 ⟨l, h1, h2, not_lt.1 hn⟩
    have hv0 : ∀ i ∈ I, v i ≠ 0 := fun i hi h0 => by
      have h1 := hPhi [i] (by simp) (by simpa using hi)
      simp only [List.map_cons, List.map_nil, PhiF, h0, tk, norm_zero, mul_zero, if_pos hs₀, sn,
        if_true, ENNReal.ofReal_zero, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one] at h1
      rw [ENNReal.zero_rpow_of_neg (by norm_num)] at h1
      exact not_top_lt h1
    have hJ : ∃ J : Finset (Fin m), J ⊆ I ∧ (J.card : ℝ) ≤ k ∧
        Real.exp (-(ϑ / 2) * a3) < wT (Qf Ω a3) (v '' ((I \ J : Finset _) : Set (Fin m))) 0 := by
      have h1 := hv.1
      simp only [BT, TailJ, mem_setOf_eq, not_forall, not_le] at h1
      obtain ⟨J, h2, h3, h4⟩ := h1
      exact ⟨J, h2, h3, h4⟩
    obtain ⟨J, hJI, hJk, hJW⟩ := hJ
    have hM1 : 1 ≤ ⌊k⌋₊ + 1 := by omega
    have hMk : ((⌊k⌋₊ + 1 : ℕ) : ℝ) ≤ k + 1 := by
      push_cast; linarith [Nat.floor_le hk0]
    obtain ⟨hMc, hexp⟩ := hcost a3 ha3a (⌊k⌋₊ + 1) hM1 hMk
    have hJM : J.card ≤ ⌊k⌋₊ + 1 := (Nat.le_floor hJk).trans (Nat.le_succ _)
    obtain ⟨l, hl1, hl2, hl3, hl4, hl5, hl6⟩ := hput ℓ (⌊k⌋₊ + 1) hM1
      (hMc.trans (by gcongr)) I J v y hJI hJM hv0
    refine good_of_lists hℓ0 hs₀' hlam hl3 hl4 (hPhi l hl1 hl2).le ?_ hl5 hl6 ?_
    · calc Real.exp (-ϑ * ℓ) ≤ Real.exp (-ϑ * a3) := by
            rw [Real.exp_le_exp]; nlinarith
        _ = Real.exp (-(ϑ / 2) * a3) * Real.exp (-(ϑ / 2) * a3) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := by gcongr
    · intro a ha c hc
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hc
      exact ha i (hl2 i hi)

/-- The local lower bounds for the magnified near nodes, outside a rare event. -/
theorem local_event (hΩ : IsBody Ω) {γ γ' ε ϑ B : ℝ} (hγ' : 1 < γ') (hγ : γ' < γ) (hε : 0 < ε)
    (hε' : ε ≤ 1 / 8) (h : 1 < ((1 - ε) ^ 3) ^ 2 * γ') (hϑ : 0 < ϑ) (hB : 0 < B) :
    ∃ ℓ₁ : ℝ, 1 ≤ ℓ₁ ∧ ∀ (K : ℕ) (ρ : ℝ), 1 ≤ K → ℓ₁ * K ≤ ρ → ∀ m : ℕ,
      (m : ℝ) ≤ pc Ω ρ / γ → ∀ lam : ℝ, 1 ≤ lam →
        volume.real {z : Smp 2 m | ¬ LocGood Ω ε ϑ lam (ρ / K)
          (nearS K (1 / 2) (range z.1) z.2) (K • z.2) fun a => ∀ i, a ≤ ρ * ‖z.1 i - z.2‖} ≤
          2 * Real.exp (-B * (ρ / K)) + 2 / lam := by
  obtain ⟨ℓ₁, hℓ₁, hloc⟩ := local_good hΩ hε hε' h hϑ hB
  obtain ⟨c, ℓ₂, hc, hℓ₂, hcount⟩ := near_count (d := 2) (by norm_num) hΩ hγ' hγ
  refine ⟨max ℓ₁ (max ℓ₂ (B / c)), le_max_of_le_left hℓ₁, fun K ρ hK hρ m hm lam hlam => ?_⟩
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set ℓ := ρ / K with hℓ
  have hℓm : max ℓ₁ (max ℓ₂ (B / c)) ≤ ℓ := by rwa [hℓ, le_div_iff₀ hK0]
  have h1 : ℓ₁ ≤ ℓ := (le_max_left _ _).trans hℓm
  have h2 : ℓ₂ ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓm
  have h3 : B / c ≤ ℓ := ((le_max_right _ _).trans (le_max_right _ _)).trans hℓm
  have hℓ0 : 0 < ℓ := by linarith
  have hρK : ρ = ℓ * K := by rw [hℓ]; field_simp
  have hex : ∀ I : Finset (Fin m), ∃ Bad : Set (Fin m → Tor 2), MeasurableSet Bad ∧
      ((I.card : ℝ) + 1 ≤ pc Ω ℓ / γ' →
        volume Bad ≤ ENNReal.ofReal (Real.exp (-B * ℓ) + 2 / lam)) ∧
      ((I.card : ℝ) + 1 ≤ pc Ω ℓ / γ' → ∀ v, v ∉ Bad → ∀ y : Tor 2,
        LocGood Ω ε ϑ lam ℓ ((fun i => y + v i) '' (I : Set (Fin m))) y
          fun a => ∀ i ∈ I, a ≤ ℓ * ‖v i‖) := fun I => by
    by_cases hI : (I.card : ℝ) + 1 ≤ pc Ω ℓ / γ'
    · obtain ⟨Bad, b1, b2, b3⟩ := hloc ℓ h1 m I hI lam hlam
      exact ⟨Bad, b1, fun _ => b2, fun _ => b3⟩
    · exact ⟨∅, MeasurableSet.empty, fun h => absurd h hI, fun h => absurd h hI⟩
  choose Bad hB1 hB2 hB3 using hex
  let E : Finset (Fin m) → Set (Fin m → Tor 2) := fun I =>
    if (I.card : ℝ) + 1 ≤ pc Ω ℓ / γ' then Bad I else univ
  have hE : ∀ I, MeasurableSet (E I) := fun I => by
    simp only [E]; split_ifs; exacts [hB1 I, MeasurableSet.univ]
  have key := near_transfer hK (NN := pc Ω ℓ / γ') (β := Real.exp (-B * ℓ) + 2 / lam)
    (δ := Real.exp (-B * ℓ)) (by positivity) (by positivity) E hE
    (fun I hI => by simp only [E, if_pos hI]; exact hB2 I hI) (fun y => by
      refine (hcount K ρ hK (by rw [hρK]; gcongr) m hm y).trans ?_
      rw [Real.exp_le_exp, ← hℓ]
      rw [div_le_iff₀ hc] at h3
      nlinarith)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (key.trans (by linarith))
  intro z hz
  by_contra hn
  refine hz ?_
  simp only [E, mem_setOf_eq] at hn
  split_ifs at hn with hI
  · have h4 := hB3 _ hI _ hn (K • z.2)
    have h5 : (fun i => K • z.2 + K • (z.1 i - z.2)) = fun i => K • z.1 i := by
      funext i; rw [← smul_add]; congr 1; abel
    rw [h5, ← nearS_range] at h4
    refine ⟨h4.1, fun a ha ha1 hD => h4.2 a ha ha1 fun i hi => ?_⟩
    have hi' : ‖z.1 i - z.2‖ < 1 / 2 / K := (Finset.mem_filter.1 hi).2
    rw [norm_nsmul_of_near hK hi', ← mul_assoc, ← hρK]
    exact hD i
  · exact absurd trivial hn

/-! ## Choice of the scale -/

/-- Some integer `K` has `T ≤ ρ / K ≤ 2 T`. -/
lemma scale_choice {ρ T : ℝ} (hT : 0 < T) (hρ : T ≤ ρ) :
    ∃ K : ℕ, 1 ≤ K ∧ T ≤ ρ / K ∧ ρ / K ≤ 2 * T := by
  have h1 : 1 ≤ ρ / T := by rwa [le_div_iff₀ hT, one_mul]
  have hK : 1 ≤ ⌊ρ / T⌋₊ := (Nat.one_le_floor_iff _).2 h1
  have hK0 : (0 : ℝ) < ⌊ρ / T⌋₊ := by exact_mod_cast hK
  refine ⟨⌊ρ / T⌋₊, hK, ?_, ?_⟩
  · have h2 := Nat.floor_le (by linarith : 0 ≤ ρ / T)
    rw [le_div_iff₀ hT] at h2
    rw [le_div_iff₀ hK0]; linarith
  · have h2 := Nat.lt_floor_add_one (ρ / T)
    have h3 : (1 : ℝ) ≤ ⌊ρ / T⌋₊ := by exact_mod_cast hK
    rw [div_lt_iff₀ hT] at h2
    rw [div_le_iff₀ hK0]
    nlinarith

end

end RandomNodeTrigonometricInterpolationHasSecond.Planar
