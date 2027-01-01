/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Upper
public import RandomNodeTrigonometricInterpolationHasSecond.Dim1Lower
public import RandomNodeTrigonometricInterpolationHasSecond.Regimes

/-!
# Dimension one: the exponent of `V` and of the smallest eigenvalue (Section 16.7)

Combines the upper bound for `V` with the node of small residual. For a compact convex symmetric
body in dimension one with nonempty interior and a regime of ratio `γ > 1`, both `V` and `1 / λ_n`
lie between `n^{τ(γ) - η}` and `n^{τ(γ) + η}` with probability tending to one, for every `η > 0`.
-/

@[expose] public section

namespace RandomNodeTrigonometricInterpolationHasSecond

open MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal Pointwise

noncomputable section

variable {Ω : Set (Fin 1 → ℝ)} {γ : ℝ} {R : ℕ → ℝ} {n : ℕ → ℕ}

/-- The event that `V` and `1 / λ_n` have nearly the exponent `τ(γ)`. -/
def dim1Good (Ω : Set (Fin 1 → ℝ)) (γ R η : ℝ) (n : ℕ) : Set (Fin n → Fin 1 → UnitAddCircle) :=
  {x | 0 < gramMinEig Ω R x ∧ (n : ℝ) ^ (d1Tau γ - η) ≤ (gramMinEig Ω R x)⁻¹ ∧
    (gramMinEig Ω R x)⁻¹ ≤ noiseV Ω R x ∧ noiseV Ω R x ≤ (n : ℝ) ^ (d1Tau γ + η)}

lemma tendsto_dim1Good (hΩ : IsBody Ω) (hγ : 1 < γ) (h : Regime Ω γ R n) {η : ℝ} (hη : 0 < η) :
    Tendsto (fun m => volume (dim1Good Ω γ (R m) η (n m))ᶜ) atTop (𝓝 0) := by
  have hn := h.tendsto_n le_rfl hΩ hγ
  have hη2 : 0 < η / 2 := half_pos hη
  refine tendsto_volume_mono (tendsto_volume_union (tendsto_volume_union
    (h.tendsto_det_zero hΩ hγ) (dim1_upper hΩ hγ h hη)) (dim1_lower hΩ hγ h hη2)) ?_
  have hpow : Tendsto (fun m => (n m : ℝ) ^ (η / 2)) atTop atTop :=
    (tendsto_rpow_atTop hη2).comp hn
  filter_upwards [h.eventually_one_le hγ, h.eventually_pc_le hΩ hγ,
    hpow.eventually_ge_atTop (2 * γ)] with m hn1 hp hbig x hx
  by_contra hcon
  simp only [mem_union, not_or] at hcon
  obtain ⟨⟨hdet, hup⟩, hlo⟩ := hcon
  have hdet' : (gram Ω (R m) x).det ≠ 0 := hdet
  have hup' : noiseV Ω (R m) x ≤ (n m : ℝ) ^ (d1Tau γ + η) := not_lt.1 hup
  have hlo' : ∃ j, wT (Qf Ω (R m)) (x '' {j}ᶜ) (x j) ≤
      (n m : ℝ) ^ (-(2 / d1Theta γ - η / 2)) := by
    by_contra hno
    exact hlo fun j => not_le.1 fun hj => hno ⟨j, hj⟩
  obtain ⟨j, hj⟩ := hlo'
  obtain ⟨h1, h2, h3⟩ := gramMinEig_bounds hΩ (R m) hn1 x hdet'
  refine hx ⟨h1, ?_, h3, hup'⟩
  refine le_trans ?_ (h2 j)
  have hn0 : (0 : ℝ) < n m := by exact_mod_cast hn1
  have hW := (gram_inv_diag hΩ (R m) x hdet' j).1
  have hp0 : (0 : ℝ) < pc Ω (R m) := by exact_mod_cast pc_pos hΩ (R m)
  have h4 : (n m : ℝ) ^ (2 / d1Theta γ - η / 2) ≤ (wT (Qf Ω (R m)) (x '' {j}ᶜ) (x j))⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hW, ← Real.rpow_neg hn0.le]; exact hj
  have h5 : (pc Ω (R m) : ℝ) ≤ (n m : ℝ) ^ (1 + η / 2) := by
    rw [Real.rpow_add hn0, Real.rpow_one]
    calc (pc Ω (R m) : ℝ) ≤ 2 * γ * n m := hp
      _ ≤ (n m : ℝ) ^ (η / 2) * n m := by gcongr
      _ = _ := mul_comm _ _
  calc (n m : ℝ) ^ (d1Tau γ - η) =
        ((n m : ℝ) ^ (1 + η / 2))⁻¹ * (n m : ℝ) ^ (2 / d1Theta γ - η / 2) := by
        rw [← Real.rpow_neg hn0.le, ← Real.rpow_add hn0]
        congr 1; unfold d1Tau; ring
    _ ≤ (pc Ω (R m) : ℝ)⁻¹ * (wT (Qf Ω (R m)) (x '' {j}ᶜ) (x j))⁻¹ := by gcongr

/-- Logarithm of a quantity between two powers of `n`. -/
lemma log_div_log_mem {N y a b : ℝ} (hN : 1 < N) (h1 : N ^ a ≤ y) (h2 : y ≤ N ^ b) :
    a ≤ Real.log y / Real.log N ∧ Real.log y / Real.log N ≤ b := by
  have hN0 : 0 < N := zero_lt_one.trans hN
  have hl : 0 < Real.log N := Real.log_pos hN
  have hy : 0 < y := (Real.rpow_pos_of_pos hN0 a).trans_le h1
  constructor
  · rw [le_div_iff₀ hl, ← Real.log_rpow hN0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hN0 a) h1
  · rw [div_le_iff₀ hl, ← Real.log_rpow hN0]
    exact Real.log_le_log hy h2

theorem dim1_main (hΩ : IsBody Ω) (hγ : 1 < γ) (h : Regime Ω γ R n) :
    ProbTendsto n (fun m x => Real.log (noiseV Ω (R m) x) / Real.log (n m)) (d1Tau γ) ∧
    ProbTendstoAtTop n (fun m x => noiseV Ω (R m) x / (n m : ℝ)) ∧
    ProbBounded n (fun m x => Real.log (noiseV Ω (R m) x) / Real.log (n m)) ∧
    ProbTendsto n (fun m x => Real.log (gramMinEig Ω (R m) x) / Real.log (n m))
      (-(d1Tau γ)) := by
  have hn := h.tendsto_n le_rfl hΩ hγ
  have hV : ProbTendsto n
      (fun m x => Real.log (noiseV Ω (R m) x) / Real.log (n m)) (d1Tau γ) := by
    intro ε hε
    refine tendsto_volume_mono (tendsto_dim1Good hΩ hγ h (half_pos hε)) ?_
    filter_upwards [hn.eventually_gt_atTop 1] with m hm x hx hg
    obtain ⟨_, h2, h3, h4⟩ := hg
    obtain ⟨h5, h6⟩ := log_div_log_mem hm (h2.trans h3) h4
    have h7 : ε ≤ |Real.log (noiseV Ω (R m) x) / Real.log (n m) - d1Tau γ| := hx
    have h8 : |Real.log (noiseV Ω (R m) x) / Real.log (n m) - d1Tau γ| ≤ ε / 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    linarith
  refine ⟨hV, ?_, hV.probBounded, ?_⟩
  · intro M
    have hτ := d1Tau_gt_one hγ
    set η := (d1Tau γ - 1) / 2 with hη
    have hη0 : 0 < η := by rw [hη]; linarith
    refine tendsto_volume_mono (tendsto_dim1Good hΩ hγ h hη0) ?_
    have hpow : Tendsto (fun m => (n m : ℝ) ^ η) atTop atTop := (tendsto_rpow_atTop hη0).comp hn
    filter_upwards [hpow.eventually_gt_atTop M, hn.eventually_gt_atTop 1] with m hm h1 x hx hg
    obtain ⟨_, h2, h3, _⟩ := hg
    have hn0 : (0 : ℝ) < n m := zero_lt_one.trans h1
    have h4 : noiseV Ω (R m) x / (n m : ℝ) ≤ M := hx
    have h5 : (n m : ℝ) ^ η ≤ noiseV Ω (R m) x / (n m : ℝ) := by
      rw [le_div_iff₀ hn0]
      calc (n m : ℝ) ^ η * n m = (n m : ℝ) ^ (d1Tau γ - η) := by
            rw [← Real.rpow_add_one hn0.ne']; congr 1; rw [hη]; ring
        _ ≤ _ := h2.trans h3
    linarith
  · intro ε hε
    refine tendsto_volume_mono (tendsto_dim1Good hΩ hγ h (half_pos hε)) ?_
    filter_upwards [hn.eventually_gt_atTop 1] with m hm x hx hg
    obtain ⟨h1, h2, h3, h4⟩ := hg
    obtain ⟨h5, h6⟩ := log_div_log_mem hm h2 (h3.trans h4)
    rw [Real.log_inv, neg_div] at h5 h6
    have h7 : ε ≤ |Real.log (gramMinEig Ω (R m) x) / Real.log (n m) - -(d1Tau γ)| := hx
    have h8 : |Real.log (gramMinEig Ω (R m) x) / Real.log (n m) - -(d1Tau γ)| ≤ ε / 2 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    linarith

/-- **C2 (Part (a): full `d = 1` exponent law, properties of `τ(γ)`, and smallest eigenvalue).**
The integral equation `I(θ) = π γ / 2` has a unique solution `θ(γ) ∈ (0, 1)` for every `γ > 1`,
defining `τ(γ) = 2 / θ(γ) - 1 > 1` independently of `Ω`. On `(1, ∞)`, `τ` is continuous and
strictly decreasing, satisfies `(γ - 1) τ(γ) → 8 G / π` as `γ → 1+` (with `G` Catalan's constant)
and `γ (τ(γ) - 1) → 8 / π` as `γ → ∞`. For every admissible body `Ω ⊆ ℝ^1`, every `γ > 1`, and
every `Regime Ω γ R n`:
- `log V / log n → τ(γ)` in probability,
- `V / n → ∞` in probability,
- `log V / log n` is bounded in probability, and
- `log λ_n / log n → -τ(γ)` in probability for the smallest eigenvalue `λ_n` of `Φ Φ*`. -/
theorem part_a_dim1_exponent_and_eigenvalue :
    (∀ γ > 1, (∃! θ : ℝ, θ ∈ Set.Ioo (0 : ℝ) 1 ∧ d1Integral θ = Real.pi * γ / 2) ∧
      1 < d1Tau γ) ∧
    ContinuousOn d1Tau (Set.Ioi 1) ∧
    StrictAntiOn d1Tau (Set.Ioi 1) ∧
    Tendsto (fun γ => (γ - 1) * d1Tau γ) (𝓝[>] 1) (𝓝 (8 * catalanConstant / Real.pi)) ∧
    Tendsto (fun γ => γ * (d1Tau γ - 1)) atTop (𝓝 (8 / Real.pi)) ∧
    ∀ (Ω : Set (Fin 1 → ℝ)), IsCompact Ω → Convex ℝ Ω → (interior Ω).Nonempty →
      (∀ w ∈ Ω, -w ∈ Ω) →
      ∀ γ > 1, ∀ R n, Regime Ω γ R n →
        ProbTendsto n (fun m x => Real.log (noiseV Ω (R m) x) / Real.log (n m)) (d1Tau γ) ∧
        ProbTendstoAtTop n (fun m x => noiseV Ω (R m) x / (n m : ℝ)) ∧
        ProbBounded n (fun m x => Real.log (noiseV Ω (R m) x) / Real.log (n m)) ∧
        ProbTendsto n (fun m x => Real.log (gramMinEig Ω (R m) x) / Real.log (n m))
          (-(d1Tau γ)) :=
  ⟨fun _ hγ => ⟨existsUnique_d1Theta hγ, d1Tau_gt_one hγ⟩, d1Tau_continuousOn,
    d1Tau_strictAntiOn, tendsto_sub_one_mul_d1Tau, tendsto_mul_d1Tau_sub_one,
    fun _ hc hv hi hs _ hγ _ _ h => dim1_main ⟨hc, hv, hi, hs⟩ hγ h⟩

end

end RandomNodeTrigonometricInterpolationHasSecond
