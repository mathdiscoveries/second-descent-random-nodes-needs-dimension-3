/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.MeanLog
public import RandomNodeTrigonometricInterpolationHasSecond.Sublevel
public import RandomNodeTrigonometricInterpolationHasSecond.PutBack

/-!
# Chains of bad points

Tools for Proposition 7: the choice of the next bad point, the probability of a chain, and the
volume of the bad set of a configuration without dead cubes.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise InnerProductSpace ComplexConjugate

noncomputable section

namespace Chain

variable {d : ℕ} {Ω : Set (Fin d → ℝ)} {Q : Finset (Fin d → ℤ)}

/-! ## Choice of the next point -/

/-- Inequality (5.1). -/
lemma exists_next (hQ : Q.Nonempty) {ι : Type*} (x : ι → Tor d) (y : Tor d) (I : Finset ι)
    {t n : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 8) (hn : (I.card : ℝ) ≤ n)
    (h : wT Q (x '' (I : Set ι)) y ≤ t) :
    ∃ j ∈ I, wT Q (insert y (x '' ((I.erase j : Finset ι) : Set ι))) (x j) ≤ 8 * n ^ 2 * t := by
  obtain ⟨u, hu, hlt⟩ := exists_span_of_resid_lt (h.trans_lt (by linarith : t < 2 * t))
  rw [image_image] at hu
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℂ).1 hu
  have hd : ‖kv Q y - u‖ < 1 / 2 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) (hlt.trans_le ?_)
    linarith
  have hun : 1 / 2 < ‖u‖ := by
    have h1 := norm_sub_norm_le (kv Q y) u
    rw [norm_kv hQ] at h1; linarith
  have hsum : ‖u‖ ≤ ∑ i ∈ I, ‖c i‖ := by
    rw [← hc]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, norm_kv hQ, mul_one]
  have hne : I.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl; rw [Finset.sum_empty] at hsum; linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by exact_mod_cast hne.card_pos) hn
  obtain ⟨j, hj, hcj⟩ : ∃ j ∈ I, 1 / (2 * n) ≤ ‖c j‖ := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ i ∈ I, ‖c i‖ ≤ I.card * (1 / (2 * n)) := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hcon i hi).le
    have h2 : (I.card : ℝ) * (1 / (2 * n)) ≤ n * (1 / (2 * n)) := by gcongr
    have h3 : n * (1 / (2 * n)) = 1 / 2 := by field_simp
    linarith
  refine ⟨j, hj, ?_⟩
  have hcj0 : 0 < ‖c j‖ := lt_of_lt_of_le (by positivity) hcj
  have hcne : c j ≠ 0 := norm_pos_iff.1 hcj0
  set w : HQ Q := (c j)⁻¹ • (kv Q y - ∑ i ∈ I.erase j, c i • kv Q (x i)) with hw
  have hwmem : w ∈ Submodule.span ℂ
      (kv Q '' insert y (x '' ((I.erase j : Finset ι) : Set ι))) := by
    refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span
      ⟨y, mem_insert _ _, rfl⟩) (Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨x i, mem_insert_of_mem _ ⟨i, Finset.mem_coe.2 hi, rfl⟩, rfl⟩)))
  have hdiff : kv Q (x j) - w = (c j)⁻¹ • (u - kv Q y) := by
    have h1 : u = c j • kv Q (x j) + ∑ i ∈ I.erase j, c i • kv Q (x i) := by
      rw [← hc]; exact (Finset.add_sum_erase _ _ hj).symm
    rw [hw, h1, ← sub_eq_zero]
    simp only [smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hcne, one_smul]
    abel
  refine (resid_le_norm_sub_sq _ hwmem).trans ?_
  rw [hdiff, norm_smul, norm_inv, mul_pow, norm_sub_rev u]
  have h4 : ‖c j‖⁻¹ ≤ 2 * n := by
    rw [inv_le_comm₀ hcj0 (by positivity), ← one_div]; exact hcj
  calc ‖c j‖⁻¹ ^ 2 * ‖kv Q y - u‖ ^ 2 ≤ (2 * n) ^ 2 * (2 * t) := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) h4 2) hlt.le (by positivity)
          (by positivity)
    _ = _ := by ring

/-! ## Probability of a chain -/

variable {ι : Type*} [Fintype ι]

/-- Resampling of one coordinate. -/
lemma measurePreserving_update {α : Type*} [MeasureSpace α]
    [IsProbabilityMeasure (volume : Measure α)] (j : ι) :
    MeasurePreserving (fun q : (ι → α) × α => Function.update q.1 j q.2) volume volume := by
  have hm : Measurable (fun q : (ι → α) × α => Function.update q.1 j q.2) := by
    refine measurable_pi_iff.2 fun i => ?_
    by_cases hi : i = j
    · subst hi; simpa using measurable_snd
    · simp only [Function.update_of_ne hi]
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have h1 : (fun q : (ι → α) × α => Function.update q.1 j q.2) ⁻¹' (univ.pi s) =
      (univ.pi (Function.update s j univ)) ×ˢ s j := by
    ext q
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, by simpa using h j⟩
      by_cases hi : i = j
      · subst hi; simp
      · simpa [Function.update_of_ne hi] using h i
    · rintro ⟨h, h'⟩ i
      by_cases hi : i = j
      · subst hi; simpa using h'
      · simpa [Function.update_of_ne hi] using h i
  rw [h1]
  change ((volume : Measure (ι → α)).prod volume) _ = _
  rw [Measure.prod_prod, volume_pi_pi, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => volume (s i)) (Finset.mem_univ j)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Configurations whose set of points with residual at most `τ` has volume at most `δ`, with
`x_j` in that set. The condition on the volume replaces the absence of dead cubes. -/
def badAt (Q : Finset (Fin d → ℤ)) (τ : ℝ) (δ : ℝ≥0∞) (I : Finset ι) (j : ι) :
    Set (ι → Tor d) :=
  {x | volume {u : Tor d | wT Q (x '' (I : Set ι)) u ≤ τ} ≤ δ ∧ wT Q (x '' (I : Set ι)) (x j) ≤ τ}

/-- Chains of `k` successive bad points in the configuration indexed by `I`. -/
def badChain (Q : Finset (Fin d → ℤ)) (τ : ℝ) (δ : ℝ≥0∞) : ℕ → Finset ι → Set (ι → Tor d)
  | 0, _ => univ
  | k + 1, I => ⋃ j ∈ I, badAt Q τ δ (I.erase j) j ∩ badChain Q τ δ k (I.erase j)

lemma measurableSet_badAt (τ : ℝ) (δ : ℝ≥0∞) (I : Finset ι) (j : ι) :
    MeasurableSet (badAt Q τ δ I j) := by
  haveI : Countable ι := Finite.to_countable
  haveI : SecondCountableTopology (Tor d) := inferInstance
  haveI : BorelSpace (Tor d) := inferInstance
  haveI : BorelSpace (ι → Tor d) := Pi.borelSpace
  haveI : OpensMeasurableSpace ((ι → Tor d) × Tor d) := inferInstance
  have h1 : Measurable fun q : (ι → Tor d) × Tor d => wT Q (q.1 '' (I : Set ι)) q.2 :=
    measurable_wT_image (fun i => (continuous_apply i).comp continuous_fst) continuous_snd _
  have h2 : MeasurableSet {q : (ι → Tor d) × Tor d | wT Q (q.1 '' (I : Set ι)) q.2 ≤ τ} :=
    measurableSet_le h1 measurable_const
  have h3 : Measurable fun x : ι → Tor d =>
      volume {u : Tor d | wT Q (x '' (I : Set ι)) u ≤ τ} := measurable_measure_prodMk_left h2
  exact (measurableSet_le h3 measurable_const).inter (measurableSet_le
    (measurable_wT_image (fun i => continuous_apply i) (continuous_apply j) _) measurable_const)

lemma measurableSet_badChain (τ : ℝ) (δ : ℝ≥0∞) : ∀ (k : ℕ) (I : Finset ι),
    MeasurableSet (badChain Q τ δ k I)
  | 0, _ => MeasurableSet.univ
  | k + 1, I => Finset.measurableSet_biUnion _ fun j _ =>
      (measurableSet_badAt τ δ _ j).inter (measurableSet_badChain τ δ k _)

omit [Fintype ι] in
lemma image_congr_on {x x' : ι → Tor d} {I : Finset ι} (h : ∀ i ∈ I, x i = x' i) :
    x '' (I : Set ι) = x' '' (I : Set ι) := image_congr fun i hi => h i hi

omit [Fintype ι] in
lemma badChain_congr (τ : ℝ) (δ : ℝ≥0∞) {x x' : ι → Tor d} : ∀ (k : ℕ) (I : Finset ι),
    (∀ i ∈ I, x i = x' i) → (x ∈ badChain Q τ δ k I ↔ x' ∈ badChain Q τ δ k I)
  | 0, _, _ => Iff.rfl
  | k + 1, I, h => by
    simp only [badChain, mem_iUnion, mem_inter_iff, exists_prop]
    refine exists_congr fun j => and_congr_right fun hj => ?_
    have h1 : ∀ i ∈ I.erase j, x i = x' i := fun i hi => h i (Finset.mem_of_mem_erase hi)
    refine and_congr ?_ (badChain_congr τ δ k _ h1)
    change _ ∧ _ ↔ _ ∧ _
    rw [image_congr_on h1, h j hj]

/-- The points of a chain are revealed one after another. -/
lemma volume_badChain_le (τ : ℝ) (δ : ℝ≥0∞) {n : ℝ≥0∞} : ∀ (k : ℕ) (I : Finset ι),
    (I.card : ℝ≥0∞) ≤ n → volume (badChain Q τ δ k I) ≤ (n * δ) ^ k
  | 0, _, _ => by simp [badChain]
  | k + 1, I, hI => by
    have hstep : ∀ j ∈ I, volume (badAt Q τ δ (I.erase j) j ∩ badChain Q τ δ k (I.erase j)) ≤
        δ * (n * δ) ^ k := fun j hj => by
      set I' := I.erase j with hI'
      have hjI : j ∉ I' := Finset.notMem_erase _ _
      have hm := (measurableSet_badAt (Q := Q) τ δ I' j).inter (measurableSet_badChain (Q := Q) τ δ k I')
      rw [← (measurePreserving_update (α := Tor d) j).measure_preimage hm.nullMeasurableSet]
      change ((volume : Measure (ι → Tor d)).prod volume) _ ≤ _
      rw [Measure.prod_apply ((measurePreserving_update (α := Tor d) j).measurable hm)]
      have hc : ∀ (x : ι → Tor d) (u : Tor d), ∀ i ∈ I', Function.update x j u i = x i :=
        fun x u i hi => Function.update_of_ne (by rintro rfl; exact hjI hi) _ _
      calc _ ≤ ∫⁻ x : ι → Tor d, (badChain Q τ δ k I').indicator (fun _ => δ) x := by
            refine lintegral_mono fun x => ?_
            by_cases hx : x ∈ badChain Q τ δ k I' ∧
                volume {u : Tor d | wT Q (x '' (I' : Set ι)) u ≤ τ} ≤ δ
            · rw [indicator_of_mem hx.1]
              refine le_trans (measure_mono ?_) hx.2
              rintro u ⟨⟨_, hu⟩, _⟩
              have hu' : wT Q (Function.update x j u '' (I' : Set ι)) (Function.update x j u j) ≤ τ :=
                hu
              rw [image_congr_on (hc x u), Function.update_self] at hu'
              exact hu'
            · refine le_of_eq_of_le ?_ (zero_le)
              refine measure_mono_null (t := ∅) ?_ measure_empty
              rintro u ⟨⟨hu1, _⟩, hu2⟩
              refine hx ⟨(badChain_congr τ δ k I' (hc x u)).1 hu2, ?_⟩
              rwa [image_congr_on (hc x u)] at hu1
        _ = δ * volume (badChain Q τ δ k I') := by
            rw [lintegral_indicator (measurableSet_badChain τ δ k I'), setLIntegral_const]
        _ ≤ _ := by
            gcongr
            refine volume_badChain_le τ δ k I' (le_trans ?_ hI)
            exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)
    calc volume (badChain Q τ δ (k + 1) I)
        ≤ ∑ j ∈ I, volume (badAt Q τ δ (I.erase j) j ∩ badChain Q τ δ k (I.erase j)) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ I, δ * (n * δ) ^ k := Finset.sum_le_sum hstep
      _ = I.card * (δ * (n * δ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ n * (δ * (n * δ) ^ k) := by gcongr
      _ = _ := by rw [pow_succ]; ring

omit [Fintype ι] in
/-- If the residual at `x_o` stays small after every deletion of at most `M` other points, then
`M` points are bad one after another. -/
lemma mem_badChain (hQ : Q.Nonempty) {t n τ : ℝ} (ht0 : 0 < t) (ht : t ≤ 1 / 8)
    (hτ : 8 * n ^ 2 * t ≤ τ) (δ : ℝ≥0∞) (x : ι → Tor d) (o : ι) :
    ∀ (M : ℕ) (I : Finset ι), o ∈ I → (I.card : ℝ) ≤ n →
      (∀ I' ⊆ I, volume {u : Tor d | wT Q (x '' (I' : Set ι)) u ≤ τ} ≤ δ) →
      (∀ J ⊆ I.erase o, J.card ≤ M →
        wT Q (x '' (((I.erase o) \ J : Finset ι) : Set ι)) (x o) ≤ t) →
      x ∈ badChain Q τ δ M I
  | 0, _, _, _, _, _ => mem_univ _
  | M + 1, I, ho, hn, hvol, hJ => by
    have h0 := hJ ∅ (Finset.empty_subset _) (Nat.zero_le _)
    rw [Finset.sdiff_empty] at h0
    have hle : ∀ j, ((I.erase j).card : ℝ) ≤ n := fun j =>
      le_trans (by exact_mod_cast Finset.card_le_card (Finset.erase_subset _ _)) hn
    obtain ⟨j, hj, hjW⟩ := exists_next hQ x (x o) (I.erase o) ht0 ht (hle o) h0
    have hjo : j ≠ o := Finset.ne_of_mem_erase hj
    have hjI : j ∈ I := Finset.mem_of_mem_erase hj
    have hset : insert (x o) (x '' (((I.erase o).erase j : Finset ι) : Set ι)) =
        x '' ((I.erase j : Finset ι) : Set ι) := by
      rw [← image_insert_eq, ← Finset.coe_insert]
      congr 2
      rw [Finset.erase_right_comm, Finset.insert_erase (Finset.mem_erase.2 ⟨hjo.symm, ho⟩)]
    rw [hset] at hjW
    simp only [badChain, mem_iUnion, exists_prop]
    refine ⟨j, hjI, ⟨hvol _ (Finset.erase_subset _ _), hjW.trans hτ⟩, ?_⟩
    refine mem_badChain hQ ht0 ht hτ δ x o M _ (Finset.mem_erase.2 ⟨hjo.symm, ho⟩) (hle j)
      (fun I' hI' => hvol I' (hI'.trans (Finset.erase_subset _ _))) fun J hJs hJc => ?_
    have h1 : (I.erase j).erase o \ J = I.erase o \ insert j J := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
    rw [h1]
    refine hJ _ ?_ ((Finset.card_insert_le _ _).trans (by omega))
    refine Finset.insert_subset hj (hJs.trans ?_)
    rw [Finset.erase_right_comm]; exact Finset.erase_subset _ _

/-! ## Configurations without dead cubes -/

/-- The torus is covered by `N^d` closed cubes of side `1 / N`. -/
lemma exists_cover (d : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ c : (Fin d → Fin N) → Tor d, ∀ y : Tor d, ∃ i, y ∈ Metric.closedBall (c i) (1 / N / 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun i a => (((i a : ℝ) + 1 / 2) / N : ℝ), fun y => ?_⟩
  have h1 : ∀ a, ∃ i : Fin N, dist (y a) (((i : ℝ) + 1 / 2) / N : ℝ) ≤ 1 / N / 2 := fun a => by
    obtain ⟨r, hr⟩ := QuotientAddGroup.mk_surjective (y a)
    have hf0 := Int.fract_nonneg r
    have hf1 := Int.fract_lt_one r
    have hfl : ⌊Int.fract r * N⌋₊ < N := (Nat.floor_lt (by positivity)).2 (by nlinarith)
    refine ⟨⟨⌊Int.fract r * N⌋₊, hfl⟩, ?_⟩
    have h2 : y a = ((Int.fract r : ℝ) : UnitAddCircle) := by
      rw [← hr, Int.fract]
      change ((r : ℝ) : UnitAddCircle) = _
      rw [AddCircle.coe_sub, eq_comm, sub_eq_self]
      exact (AddCircle.coe_eq_zero_iff 1).2 ⟨⌊r⌋, by simp⟩
    rw [h2, dist_eq_norm, ← AddCircle.coe_sub]
    refine (UnitAddCircle.norm_eq.trans_le ?_).trans (?_ : |Int.fract r -
      ((⌊Int.fract r * N⌋₊ : ℝ) + 1 / 2) / N| ≤ _)
    · simpa using round_le (Int.fract r - ((⌊Int.fract r * N⌋₊ : ℝ) + 1 / 2) / N) 0
    · have h3 := Nat.floor_le (mul_nonneg hf0 hN0.le)
      have h4 := Nat.lt_floor_add_one (Int.fract r * N)
      have h5 : Int.fract r - ((⌊Int.fract r * N⌋₊ : ℝ) + 1 / 2) / N =
          (Int.fract r * N - ((⌊Int.fract r * N⌋₊ : ℝ) + 1 / 2)) / N := by field_simp
      rw [h5, abs_div, abs_of_pos hN0, div_right_comm]
      gcongr
      exact abs_le.2 ⟨by linarith, by linarith⟩
  choose i hi using h1
  exact ⟨i, Metric.mem_closedBall.2 ((dist_pi_le_iff (by positivity)).2 hi)⟩

/-- The bound for `|Z(T)|` in the proof of Proposition 7. -/
lemma volume_low_le (hΩ : IsBody Ω) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (ρ : ℝ) (N : ℕ), 1 ≤ N → (N : ℝ) ≤ ρ → ∀ T : Set (Tor d),
      ¬ Dead (Qf Ω ρ) N (ρ / N) T → ∀ σ ∈ Ioo (0 : ℝ) 1, ∀ τ : ℝ, τ < σ * Real.exp (-(ρ / N)) →
        volume {u : Tor d | wT (Qf Ω ρ) T u ≤ τ} ≤ ENNReal.ofReal (C * σ ^ (c * (N / ρ))) := by
  obtain ⟨c, C, hc, hC, hsub⟩ := sublevel hΩ
  refine ⟨c / 2, C, by positivity, hC, fun ρ N hN hNρ T hT σ hσ τ hτ => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hρ : 0 < ρ := hN0.trans_le hNρ
  obtain ⟨b, hb⟩ := exists_cover d hN
  unfold Dead at hT
  push Not at hT
  have hr1 : 1 ≤ ρ * (1 / N) := by rw [mul_one_div]; exact (one_le_div hN0).2 hNρ
  have hball : ∀ i, volume {y | y ∈ Metric.closedBall (b i) (1 / N / 2) ∧
      wT (Qf Ω ρ) T y ≤ τ} ≤ ENNReal.ofReal (C * (1 / N) ^ d * σ ^ (c / 2 * (N / ρ))) := fun i => by
    obtain ⟨y₀, hy₀, hW⟩ := hT (b i)
    rw [show (1 : ℝ) / (2 * N) = 1 / N / 2 by field_simp] at hy₀
    set W := wT (Qf Ω ρ) T y₀ with hWdef
    have hW0 : 0 < W := (Real.exp_pos _).trans_le hW
    have h1 := hsub ρ (1 / N) (by positivity) ((div_le_one hN0).2 hN1) hr1 T (b i) y₀ hy₀ hW0 σ hσ
    have hL0 : 0 ≤ Real.log (1 / W) := Real.log_nonneg ((one_le_div hW0).2 (wT_le_one _ _ _))
    have hL1 : Real.log (1 / W) ≤ ρ * (1 / N) := by
      rw [one_div, Real.log_inv, mul_one_div, neg_le]
      exact (Real.le_log_iff_exp_le hW0).2 hW
    have hexp : c / 2 * (N / ρ) ≤ c / (ρ * (1 / N) + Real.log (1 / W)) := by
      calc c / 2 * (N / ρ) = c / (ρ * (1 / N) + ρ * (1 / N)) := by field_simp; ring
        _ ≤ _ := by gcongr
    have h2 := Real.rpow_le_rpow_of_exponent_ge hσ.1 hσ.2.le hexp
    have h3 : volume.real {y | y ∈ Metric.closedBall (b i) (1 / N / 2) ∧
        wT (Qf Ω ρ) T y ≤ τ} ≤ C * (1 / N) ^ d * σ ^ (c / 2 * (N / ρ)) := by
      refine (measureReal_mono ?_).trans (h1.trans (by gcongr))
      rintro y ⟨hy, hyτ⟩
      refine ⟨hy, hyτ.trans_lt (hτ.trans_le ?_)⟩
      exact mul_le_mul_of_nonneg_left hW hσ.1.le
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by
      have := hσ.1; positivity)).2 h3
  calc volume {u : Tor d | wT (Qf Ω ρ) T u ≤ τ}
      ≤ volume (⋃ i, {y | y ∈ Metric.closedBall (b i) (1 / N / 2) ∧ wT (Qf Ω ρ) T y ≤ τ}) := by
        refine measure_mono fun u hu => ?_
        obtain ⟨i, hi⟩ := hb u
        exact mem_iUnion.2 ⟨i, hi, hu⟩
    _ ≤ ∑ i, volume {y | y ∈ Metric.closedBall (b i) (1 / N / 2) ∧ wT (Qf Ω ρ) T y ≤ τ} :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin d → Fin N,
          ENNReal.ofReal (C * (1 / N) ^ d * σ ^ (c / 2 * (N / ρ))) :=
        Finset.sum_le_sum fun i _ => hball i
    _ = ENNReal.ofReal (C * σ ^ (c / 2 * (N / ρ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, ← ENNReal.ofReal_nsmul, nsmul_eq_mul]
        congr 1
        push_cast
        have h1 : (N : ℝ) ^ d * (1 / N) ^ d = 1 := by
          rw [← mul_pow, mul_one_div_cancel hN0.ne', one_pow]
        linear_combination (C * σ ^ (c / 2 * (N / ρ))) * h1

end Chain

end

end RandomNodeTrigonometricInterpolationHasSecond
