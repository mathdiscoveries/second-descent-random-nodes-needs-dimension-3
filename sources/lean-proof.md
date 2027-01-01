# The Lean proof beside the written proof

The section, lemma and formula numbers are those of `proof.md`. All names are in the namespace
`RandomNodeTrigonometricInterpolationHasSecond`, and the files are in the folder of the same name. No theorem
is taken from the literature as a hypothesis. In the tables, "replaced" marks a step for which Lean proves another
statement or uses another argument, and the row says which.

## Setting

* **One torus and one band parameter.** The written proof uses the torus of side `R` and a band `theta`. Lean
  stays on the unit torus `Tor d` and has one real parameter `ρ`, which stands for `theta R`. The space
  `H_{R,theta}` is `HQ (Qf Ω ρ)`, its evaluation vectors are `kv`, and `W_S(y)` is `wT (Qf Ω ρ) S y`. In place of the
  Euclidean distance `|u - v|` of the written proof Lean uses `ρ ‖x - y‖`, where `‖x - y‖` is the maximum distance on
  the unit torus. It is comparable to `theta |u - v|`: at most that, and at least that divided by `√d`. The torus of side `ℓ = ρ / K`, with `K` a
  positive integer, is the unit torus seen through `x ↦ K • x`.
* **One notion of residual.** `resid A v` in `Residual.lean` is the squared distance of a vector `v` to the closed
  span of `A` in any complex Hilbert space. The quantities `W_S`, `w_γ`, `q_{S,y}` and `q_γ` are all of this form or are matrices
  built from it (`gradForm`).
* **Smallest eigenvalues** enter as `WellCond Q S A`: every data vector on `S` is interpolated with squared norm
  at most `A` times that of the data. This is the form (F4) in which they are used.
* **Several scales.** The number of cells `N` for dead cubes is `⌈ρ^(1/(16 d))⌉` in place of `⌈(log R)²⌉`. A dead cube
  is a closed cube of side `1 / N` with any centre, not only a cube of one partition (`DeadB`).

## Main differences

1. **The localiser** is a power of a product of Dirichlet kernels (`exists_localiser`). It is a trigonometric
   polynomial on the torus from the start, so there is no periodisation and no Fourier transform on `ℝ^d`.
2. **Goodness belongs to nodes.** Lemma 10 asks for a local interpolant at every node, with the neighbours in a
   cube about the node, and not for good cubes of a grid.
3. **No Poisson process for finite systems.** Lean splits each uniform point into its cell and its position in the
   cell (`grid_lintegral`). Given the node-to-cell assignments, the positions in distinct grid cells are independent. Proposition 13 uses the exponential moment
   of the number of nodes in bad cells.
4. **Dimension one, upper bound.** Section 16.3 is not used. Lemma 26 and Step 2 of section 16.6 already give
   local interpolants at all nodes, and Lemma 10 then gives the conditioning that Step 1 needs.
5. **Lemma 25 is proved in the unit disc** with the maximum principle and means over circles. There is no
   half plane and no Phragmén–Lindelöf principle.
6. **Dimension one, lower bound.** Cramér's theorem, the Mecke formula and the Poisson process are replaced by one
   explicit pattern of counts, its exact multinomial probability and Chebyshev's inequality.
7. **Distant nodes.** The ratio bound of section 15 for two distant boxes (`far_pairs`) is also used for
   section 12, where the written proof uses convergence to two independent Poisson processes.

## The definitions

| Written object | Lean |
|---|---|
| `Q_R`, `Φ Φ*`, `V` | `freq`, `gram`, `noiseV`. The value of `noiseV` at a singular matrix is not `∞`, but for `n ≤ p(R)` singular matrices have probability zero (`ae_gram_det_ne_zero`). `noiseVTop` has the value `∞` there. |
| Poisson process | `pppMeasure`, `pppPoints`: independent Poisson counts and uniform points in the unit cubes. `pppMeasure_is_homogeneous_ppp` proves independent Poisson counts on disjoint sets of finite volume. |
| `w_γ`, `q_γ` | `pwValSup`, `pwGradSup`, `pwGradMatrix`, defined by the suprema of `target.md`. `pwValSup_eq`, `pwGradSup_eq` and `pwGradMatrix_eq` identify them with residuals in `L²(Ω)`. |
| `w_γ` in `[0, 1]`, which is the norm bound at the origin; `q_γ` a quadratic form | `pwValSup_mem_Icc` and `pwGradMatrix_posSemidef_and_represents` in `KernelLimit.lean`. `target.md` also remarks that `\|g(x)\| ≤ ‖g‖` at every `x` and that the functions in `H` are smooth. No theorem states these two remarks, and the proof does not need them. The norm of `target.md` on functions of `ℝ^d` is that of `L²(Ω)` up to the factor `√\|Ω\|` by Plancherel's identity (`integral_norm_sq_pwFun`). |
| `M` positive definite | `secondMomentMatrix_posDef` in `PaleyWiener.lean`, for every `d`. With the range of `w_γ` it is compared as `limit_objects_every_dimension` in `Main.lean`. |

## Section 1

| Written proof | Lean |
|---|---|
| (F1) | `wT_anti` and `resid_anti` for the residuals. The part on `λ_min` is `WellCond.subset`, in the form `WellCond`. |
| (F2) | `integral_wT`, `one_sub_le_integral_wT`, `integral_wT_sub_le` in `TorusSpace.lean`. Equality for a nonsingular matrix is not a theorem of its own. `finrank_van_add` counts the dimensions, and `integral_wT_Smp_le` in `LimitMean.lean` uses it for the mean over random nodes. |
| (F3) | `gram_inv_diag`, for a nonsingular Gram matrix. The bound of `λ_min` is `wellCond_of_wT` for `WellCond` and `gramMinEig_bounds` for the eigenvalue itself. |
| (F4) | Replaced by the trace bound `wellCond_of_wT`, which is sufficient: if the residual of every point of `S` with respect to the others is positive, the squared norm is at most the sum of the inverse residuals times `\|a\|²`. This sum takes the place of the factor `1/λ_min(S)`. |
| (1.1) | `noiseV_eq`, for a nonsingular Gram matrix. |
| `p(ρ) ~ \|Ω\| ρ^d` | `pc_asymptotic`, for `ρ ≥ 1` and with an error of order `ρ^(d-1)`. |
| The rank of `Φ` is `n` almost surely, for `n ≤ p(R)` | `volume_gram_det_zero` in `LinearAlgebra.lean`. |

## Sections 2 to 6

| Written proof | Lean |
|---|---|
| Lemma 2 | Replaced by `lintegral_row_le` in `MeanLogAux.lean`, which is the lemma for one row of a determinant. It is applied to one row at a time. |
| Lemma 3 | `mean_log`. The point `y` is a further uniform point of the unit torus. The Gram determinant formula is replaced by an inequality for the residuals along the sequence of points (`sum_neg_log_stepW_le`). In Lean `log 0 = 0`, but for fewer than `p` random points the residual is zero only with probability zero (`ae_gram_det_ne_zero` and `gram_inv_diag`). |
| Lemma 4 | Replaced by `holomorphic_sublevel` in `SublevelAux.lean`. It is for entire functions, not for functions holomorphic only near the disc, on the unit segment, and with an unspecified constant in place of `5a`. That is enough: `line_sublevel` in `Sublevel.lean` applies it to a trigonometric polynomial along a complex line, which is entire. The zeros are split off one at a time, and the theorem of Borel and Carathéodory replaces Harnack's inequality. |
| Lemma 5 | `sublevel`. The bound is relative to the residual at any given point of the cube, which gives the supremum. Averaging over dilations replaces polar coordinates (`volume_le_of_rays`). |
| Lemma 6 | `put_back`, with the additional constant factor `C⁻¹` in front and the smaller band `(1-ε)ρ`. |
| Dead cubes | `DeadB` in `Setup.lean`. |
| Inequality (5.1) | `exists_next`, for `0 < t ≤ 1/8` and with the constant `8 n²` in place of `4m²`, where `n` is any upper bound for the number of points. |
| Proposition 7 | `chain_J`. It bounds the probability of the event outside the dead cubes, which is what the written proof shows. The points of a chain are revealed one after another in `volume_badChain_le`. |
| Corollary 8 | `chain_tail`, with one exponent `ϑ` in place of `ζ + 3κ`. The constant `C` may depend on all fixed parameters, also on `ε`, `ϑ`, `B` and the bound `A` for the density of points, where the written constant depends only on `q`, `d` and `Ω`. |
| (6.1) | `dead_mean`, only the last bound `½ ρ^(-1/2)`. |
| Proposition 9 | `first_eig`. It bounds the probability that some node has a small residual with respect to the others, which by (F3) is the form used later. |

## Sections 7 and 8

| Written proof | Lean |
|---|---|
| The localiser and (7.1) | Replaced by `exists_localiser` in `Localiser.lean`, see difference 1. |
| Periodisation and (7.2) | Not needed. Products of trigonometric polynomials stay trigonometric polynomials (`exists_product`). |
| Good cubes | Replaced by the condition on every node in `patch`. |
| Lemma 10 | `patch`, with the condition on every node and a bound for the number of nodes in small cubes as hypotheses, and with the conclusion in the form `WellCond`. Schur's test with an inverse of norm at most two is `exists_solution`. |
| Lemma 11 | Replaced by two cases: `transfer_big` for functions of the large torus and `transfer_loc` for functions of the torus of side `ℓ`, both from `core` in `Transfer.lean`. They bound `‖F‖` by a constant, near `1` for functions of the large torus and for `β = 1/2`, in place of the integral of `\|f g\|²`. |
| Lemma 11 for a function of the limit space | Not needed, see Lemma 18. |
| Corollary 12 | `transfer_wT`, with the error `exp(-2ξℓ)` in place of `exp(-4ξℓ)`. Both parts allow every set that contains the nodes at distance less than `βℓ` from `y`. |

## Sections 9 and 10

| Written proof | Lean |
|---|---|
| Proposition 13 | `dead_rare`, with the bound `exp(-ρ^(9/8))` in place of `exp(-R^1.2)`. A dead cube forces many nodes in bad cells (`dead_subset`), and `card_not_good_tail` in `CellsMoment.lean` bounds the probability of that. |
| Corollary 14 | `tail_J` for (i) and `tail_crude` for (ii), with one exponent `ϑ` in place of `ζ + 3κ` and a constant that may depend on all fixed parameters. |
| Proposition 15 | `good_subset`. The set `S'` is given by the indices of the kept nodes. |
| Corollary 16 | `localise` for the torus of side `ℓ`, with an unspecified exponent `c₃ ε` in place of `ξ/20`. `localise_big` is the same comparison with the local problem posed on the large torus. |
| Proposition 17 | `W_tail`. |

## Section 11

| Written proof | Lean |
|---|---|
| Decreasing subspaces, `w^(r) → w_γ` | `tendsto_wP_boxS`, with boxes in place of balls. That the values decrease is `resid_anti`. |
| (11.1), convergence of the point configuration | Replaced by `poisson_limit` in `PoissonLimit.lean`. In place of convergence in total variation it states that the means of uniformly bounded functions of the points in a box converge, if the functions converge at almost every finite configuration. The laws of the number of points in the box converge, and given the number the points are uniform. |
| (11.1), convergence of the kernels | Replaced. Inner products of the evaluation and derivative vectors converge as Riemann sums (`tendsto_mean_Qf`), which gives `tendsto_wT` for fixed distinct points and `tendsto_gT` for fixed distinct points that are also different from the base point `0`. |
| (11.1) | `local_limit` in `LimitMean.lean`, as convergence of the means of continuous functions of the residual. |
| Lemma 18 | `mean_wP`. For the upper bound the Lean proof keeps the body `Ω` and compares two finite systems by `localise_big`. The band `(1-ε)ρ` is taken as a new scale, so no function of the limit space is moved to the torus and no scaling of the Poisson process is needed. |
| (11.2) | Replaced by `delta_small`. For all large boxes the mean difference is at most any given `η`, eventually along the sequence. The value of the limit for a fixed box is not stated. |

## Section 12

| Written proof | Lean |
|---|---|
| Truncation | `integral_cut_sub_le` and `tail_bounds`, from `W_tail` with the exponent `5/4`. |
| Bounded part | `avg_sq_small`. The mean of the truncated average comes from `tendsto_law_wT`, and the pairs of nodes from `second_moment_local`, whose hypothesis on distant pairs is supplied by `far_pairs`. |
| Limit | `tendsto_noiseV` in `Dim3.lean`, which has the convergence of the truncated means as a hypothesis. That convergence and the finiteness of `E[1/w_γ]` are `recip_facts`. |
| Thinning | `ppp_coupling` in `PoissonLimit.lean` couples the processes of two intensities. |
| Properties of `v` | `dim3_main`. Jensen's inequality is replaced by the tangent bound `1/w ≥ 2a - a² w` (`recip_ge`). |
| Part (c) | `part_c_dim3_finite_limit` in `Main.lean`. |

## Section 13

| Written proof | Lean |
|---|---|
| The form `q_{T,y}` | `gT` in `Setup.lean`, with the quadratic form in `gT_quad` (`PlanarGrad.lean`). |
| Lemma 19 | Replaced by three statements. `put_back_far` in `PlanarConfig.lean` puts back the points at rescaled distance at least a small constant `s₀` by Lemma 6. For the remaining points, ordered by distance, `factor_value` takes the place of the first claim and `factor_det` that of the second. The factors are real sines and not the complex functions `Ψ`. In place of `max(\|sin φ\|, \|z_j\|)` they contain a product of powers of a normalised cross product and of the distance. |
| Lemma 20 | Replaced. `PA_le_Phi` and `PB_le_Phi` in `PlanarMoments.lean` bound the products of the two claims by a chain of one kernel. The integral of this kernel over one point is small, uniformly in the point before it (`exists_kernel_small`), and `volume_BigPhi_le` bounds the probability that some sequence of distinct points has a large value of the chain, by a geometric series over the sequences. |
| Proposition 21 (i) | `planar_tail_far`, with the same exponent. |
| Proposition 21 (ii) | `planar_tail_det`, with the same exponent. The functions `ψ_i` are replaced by the difference of two projections, whose mean square is bounded by a constant times the number of deleted nodes divided by the number of frequencies (`integral_del_le`). The comparison of the two determinants is `det_transfer`. |
| Lemma 22, convergence in law | Replaced. `law_box` in `Dim2Pois.lean` is the convergence in law of the determinant of the form for the nodes in a fixed box. `trace_small` in `Dim2Regime.lean` says that the nodes outside a large box change the trace little in the mean. Its proof averages Taylor's formula over a small square and uses no Schwartz function. |
| Lemma 22, means | Replaced by `limI_ne_top`, `upper_mean` and `lower_mean` in `Dim2Law.lean`: the limiting mean is finite. For each `η > 0` the means truncated at `H` are at most the limiting mean plus `η`, eventually and for all `0 < H ≤ exp(c ρ)`. For the lower estimate, again up to `η`, the nodes in one large box suffice. |

## Sections 14 and 15

| Written proof | Lean |
|---|---|
| The constant `K_*` | `KK` in `Dim2Tail.lean`, and `d2LimitC_eq_KK` for `c = K_* / γ`. |
| Proposition 23 (i), (ii) | `tail_upper`, one statement for both, with the constant `K_* + η` for any `η > 0`. |
| Proposition 23 (iii) | `tail_lower`, for the nodes in a large box and with the constant `K_* - η` for any `η > 0`, so the constants `K_r` do not appear. In place of `E N - E N(N-1)` for the number `N` of close nodes it uses `bonferroni` in `Dim2Palm.lean`. |
| Section 15, covariances | `second_moment` in `Dim2Moment.lean`. Pairs of close nodes are counted by an exponential moment, and distant pairs use `far_pairs`. |
| Section 15, both bounds | `mean_bounds` and `sumX_tendsto` in `Dim2Sum.lean`, then `noise_tendsto` in `Dim2.lean`. |
| `q_γ ≤ 4π² M` and the lower bound for `c` | `pwGradSup_le_four_pi_sq_secondMoment` for the form, and `infI_le` in `Dim2Const.lean` for the constant. |
| Strict monotonicity of `c` | `limI_anti` (weak monotonicity of `E[(det q_γ)^(-1/2)]`, via `ppp_coupling`) combined with positivity and the strict decrease of `π \|Ω\| / γ²` in `dim2_main`. |
| The limit `γ → ∞` | `tendsto_limI`. The strong convergence of the projections is replaced by the bound `mean_loss` for the mean loss of the form, from `mean_wP_ge` and difference quotients. |
| Part (b) | `dim2_main` in `Dim2.lean` and `part_b_dim2_log_law` in `Main.lean`. |

## Section 16

| Written proof | Lean |
|---|---|
| 16.1, the root `θ(γ)` and the properties of `τ` | `D1Analytic.lean`: `existsUnique_d1Theta`, `d1Theta_spec`, `d1Tau_gt_one`, `d1Tau_continuousOn`, `d1Tau_strictAntiOn`, `tendsto_sub_one_mul_d1Tau`, `tendsto_mul_d1Tau_sub_one`. |
| (16.1), second identity | `d1_arcosh_mgf_identity`. |
| (16.1), first identity | Not stated in Lean and not needed. The large deviation step uses only the second identity. |
| Lemma 24 | `wT_le_exp_arcosh` in `Dim1Blaschke.lean`. The zeros are divided out one at a time in the unit disc by the Schwarz lemma, which replaces the subharmonic function `v`. |
| The large deviation | Replaced. `exists_pattern` in `Dim1Riemann.lean` chooses finitely many cells and a count for each, tilted directly at `θ(γ)`. There is no second ratio `gamma_1`. That the cost and the gain compare correctly is `lt_integral_mul_exp_ach`, which plays the part of `α > 0`. |
| Conclusion of 16.2 | `dim1_lower`: with probability tending to one, some node has `W ≤ n^(-(2/θ(γ) - η))`. Exact counts have a multinomial probability (`prob_counts`), and Chebyshev's inequality gives one interval with the pattern (`tendsto_no_pattern`). |
| 16.3, inequality (16.3) | Not needed, see difference 4. |
| (16.4) | Replaced by `norm_one_sub_ce_le` in `Dim1Potential.lean`, the inequality for the smoothed kernel `δ + log \|1 - (1-δ) e^(2πiv)\|`. |
| Lemma 25 | Replaced by `lintegral_exp_Gz_le` in `Dim1Strip.lean`, which is for finitely supported `σ` and for the kernel `1 - z w` with `\|w\| < 1`. Lemma 26 is restricted to such `σ`. The two bounds of the harmonic function in the strip, (16.5) and the bound by the slope, integrated from `0` to `t`, are `integral_bt_bounds` in `Dim1Kernel.lean`. |
| Lemma 26 | Replaced by `exists_dual` in `Dim1Dual.lean`. It gives finitely many functions with the moment bound of Lemma 25 and, for at most `M` points, a polynomial of degree at most `M` that vanishes there, has the value `1` at the base point and is bounded on the circle. The lower bound for `W` follows in `local_lower` (`Dim1Good.lean`). Both players of the game are restricted to finite grids, so the minimax theorem is that of a finite matrix (`exists_mixed`). |
| 16.6, choice of the constants | `exists_ratios`, `exists_exponent_const`, `exists_exponent`, `exists_L`. |
| 16.6, Step 1 | Replaced by `noiseV_le_of_good` in `Dim1Good.lean`. It is a statement without probability and has the conclusions of `patch` and `transfer_wT` as hypotheses. It bounds `V` if every window has at most `M` other nodes and a sum of exponentials over the nodes is at most one. |
| 16.6, Step 2 | Replaced. `lintegral_exp_st_le` bounds the exponential moment at one node. The tail bound (16.7) is not stated. |
| 16.6, Step 3 | Replaced by `prob_bad_le`. One use of Markov's inequality for the sum over all nodes takes the place of (16.7) and of the integral over the tail. The number of nodes in a window is still treated by a union bound. |
| 16.6 | `dim1_upper`. |
| 16.7 | For a nonsingular Gram matrix `gramMinEig_bounds` compares the smallest eigenvalue with `V` and with one node. The conclusion is `dim1_main` and `part_a_dim1_exponent_and_eigenvalue` in `Dim1.lean`. |

## Section 17

| Written proof | Lean |
|---|---|
| `Risk = B + σ² V` with `0 ≤ B ≤ ∫ f²` | `condRisk_decomposition_and_bias_bounds` in `LinearAlgebra.lean`. The interpolant and its smallest norm are `minNormInterpolant_interpolates` and `minNormCoeff_minimal`. |
| Divergence for `d ≤ 2` and the window for `d ≥ 3` | `part_d_risk_dichotomy` in `Risk.lean`. |
| Bounded in probability only for `d ≥ 3` | The same theorem. For `d ≤ 2` it uses a regime of ratio `2` for the given body (`exists_regime_two`) with independent random signs as noise (`radNoise_isUnitNoise`). |
| Infinite means | `infinite_mean_dim_le_two` and `part_e_nonsingular_and_infinite_mean` in `LinearAlgebra.lean`. |
| The remark on one node, and the numerical values in 16.7 | Not formalized. They are not used. |
