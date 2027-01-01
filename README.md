# Second descent for random nodes needs dimension 3

> Generated and checked by AI systems. No human mathematician has yet refereed the proof.

Take `n` independent uniform nodes on the `d`-dimensional torus. The frequencies are the `p`
integer points of `R Ω`, where `Ω` is a fixed compact convex set with interior points and
`Ω = -Ω`. Fit `n` noisy values `y_j = f(x_j) + σ ξ_j`—where `f` is a real trigonometric
polynomial, `σ > 0`, and `ξ_1, …, ξ_n` are independent mean-zero unit-variance real noise
variables independent of the nodes—exactly by the trigonometric polynomial with these frequencies
and the smallest coefficient norm. When `R > 0`, all frequencies of `f` lie in `R Ω`, and the Gram
matrix `Φ Φ*` is nonsingular (which holds almost surely for `1 ≤ n ≤ p`), the expected squared
`L²` error given the nodes is `B + σ² V`, where `B` is the integrated squared bias,
with `0 ≤ B ≤ ∫ f²`, and `V` depends only on the nodes. The scale `R` tends to
infinity with `p/n → γ > 1`, and all limits below are in probability over the nodes.

## Results

* **Dimension at least three.** `V` tends to a finite constant `v(Ω, γ)`. It is strictly
  decreasing in `γ`, at least `1/(γ - 1)`, and `γ v(Ω, γ) → 1` as `γ → ∞`. The constant is
  `(1/γ) E[1/w]`, where `w` is the largest value of `|g(0)|²` over the functions `g` of norm
  `√|Ω| ‖g‖₂` at most one with Fourier transform supported in `Ω` that vanish on a Poisson process of intensity
  `|Ω|/γ`.
* **Dimension two.** `V / log n` tends to a finite positive constant `c(Ω, γ)`, given by the
  gradients at `0` of such functions that also vanish at `0`. It is strictly decreasing in
  `γ`. The explicit lower bound `|Ω| / (4π γ² √det M)` is asymptotically exact as `γ → ∞`, where `M` is the second moment
  matrix of `Ω`.
* **Dimension one.** `log V / log n` tends to `τ(γ) = 2/θ - 1 > 1`, where `θ` in `(0, 1)` is the
  only solution of `∫₀^∞ e^(θu) / cosh u du = π γ / 2`. The exponent does not depend on `Ω`. The
  smallest eigenvalue `λ` of the Gram matrix has `log λ / log n → -τ(γ)`.
* **The risk.** For every real trigonometric polynomial `f` and noise level `σ > 0`, the risk
  tends to infinity in dimensions one and two. In dimension at least three it lies, for every
  `η > 0` and with probability tending to one, between `σ² v(Ω, γ) - η` and
  `∫ f² + σ² v(Ω, γ) + η`. So it is bounded in probability at every fixed `γ > 1` exactly in
  dimension at least three.
* **Infinite means.** In dimensions one and two the mean of `V` is infinite for `2 ≤ n ≤ p`,
  which is why the results are limits in probability.

The eight compared theorems are proved in the namespace
`RandomNodeTrigonometricInterpolationHasSecond`:

| Theorem | Content | File |
|---|---|---|
| `noise_part_law` | The law of `V` in every dimension | `Main.lean` |
| `part_a_dim1_exponent_and_eigenvalue` | Dimension one | `Dim1.lean` |
| `part_b_dim2_log_law` | Dimension two | `Main.lean` |
| `part_c_dim3_finite_limit` | Dimension at least three | `Main.lean` |
| `part_d_risk_dichotomy` | The interpolant and its risk | `Risk.lean` |
| `part_e_nonsingular_and_infinite_mean` | Nonsingular Gram matrix, infinite means | `LinearAlgebra.lean` |
| `pppMeasure_is_homogeneous_ppp` | The random set in the constants is a Poisson process | `PoissonProcess.lean` |
| `limit_objects_every_dimension` | In every dimension `M` is positive definite and `w` lies in `[0, 1]` | `Main.lean` |

The [statement](sources/target.md) and the [written proof](sources/proof.md) are included. The
[proof guide](sources/lean-proof.md) relates the written proof to the Lean one and says where
they differ.

## Build and inspect

Use Lean 4 and Mathlib v4.35.0. From the package directory run

```sh
lake build
lake build RandomNodeTrigonometricInterpolationHasSecond.Verify
```

`Challenge.lean` is the stand-alone specification with placeholder proofs, and `Solution.lean`
imports the proved library. The library uses only the axioms `propext`, `Classical.choice` and
`Quot.sound` and no cited theorem as a hypothesis. `Verify.lean` prints the axioms of the
declarations listed there. `Sanity.lean` contains examples that satisfy the hypotheses of the
compared theorems, and a positive and a negative test for every definition in
`Challenge.lean`. The source is licensed under Apache 2.0.

## Prior Work and Antecedents

- **Hang Xu and Yi Shen**, *"Non-asymptotic Analysis of Expected Reconstruction Risk for Trigonometric Polynomial Models"* (`arXiv:2609.29286`) — Theorem 6 proves, on the circle with consecutive frequencies and independent uniform nodes, that the inverse square of the smallest nonzero singular value has infinite mean. For 2 ≤ n ≤ p this gives the infinite mean of V in dimension one. The compared theorem part_e_nonsingular_and_infinite_mean proves it for every admissible body in dimensions one and two. The Lean proof uses the distance of one fixed pair of nodes, where theirs uses the smallest gap. The paper also proves that the matrix has full rank almost surely for independent nodes with a density, which contains the one-dimensional case of the nonsingularity in the same compared theorem. The proof of its Theorem 1 computes the mean error of the smallest-norm fit given the nodes, for Gaussian noise and random coefficients x with E[x x*] = I. For n ≤ p and Φ Φ* nonsingular the noise part there is the variance of one noise value times V. This is the term σ² V of part_d_risk_dichotomy in dimension one with consecutive frequencies. There the polynomial is fixed and the noise need not be Gaussian, and Lean proves the formula separately.
- **Gabriel H. Tucci and Philip A. Whiting**, *"Asymptotic Behavior of the Maximum and Minimum Singular Value of Random Vandermonde Matrices"* (`arXiv:1202.3184`) — For square random Vandermonde matrices of order N ≥ 2, Theorem 3 proves that the matrix is almost surely invertible and that the mean normalized trace of its inverse Gram matrix is infinite. For odd N = p ≥ 3 this is the one-dimensional case n = p of part_e_nonsingular_and_infinite_mean, where p is always odd because Ω = -Ω. The Lean proof does not use their formula for the inverse matrix. Their Theorem 7 on the smallest eigenvalue also concerns square matrices, while part (a) here has p/n → γ > 1.
- **Gabriel H. Tucci and Philip A. Whiting**, *"Asymptotic results on generalized Vandermonde matrices and their extreme eigenvalues"* (`https://doi.org/10.1109/Allerton.2011.6120389`) — Bounds the smallest eigenvalue of the square matrix from above by exp(−√N W) up to constants, with a positive random variable W, and gives further results for the inverse Gram matrix. By entry C20 of sources/litsearch.md its results on negative moments of the square matrix cover the infinite mean of V for n = p in dimension one. That is the case d = 1, n = p ≥ 3 of part_e_nonsingular_and_infinite_mean, where p is always odd because Ω = -Ω. The Lean proof uses the distance of one fixed pair of nodes. The same authors also prove the square case in arXiv:1202.3184. The limits here have p/n → γ > 1, which the square case does not cover. For this note only the abstract could be opened, and it does not state the infinite mean, so no theorem number is given.
- **Gabriel H. Tucci and Philip A. Whiting**, *"Behavior of the minimum singular value of a random Vandermonde matrix"* (`https://doi.org/10.1109/ISIT.2012.6283953`) — Bounds the smallest singular value of the square N × N matrix by N exp(−C√N) with high probability. Compared from its abstract only.
- **Gabriel H. Tucci and Philip A. Whiting**, *"Eigenvalue Results for Large Scale Random Vandermonde Matrices with Unit Complex Entries"* (`arXiv:1010.0624`) — Studies the limiting eigenvalue distribution and the maximum eigenvalue of random Vandermonde matrices.
- **Trevor Hastie, Andrea Montanari, Saharon Rosset, and Ryan J. Tibshirani**, *"Surprises in High-Dimensional Ridgeless Least Squares Interpolation"* (`arXiv:1903.08560`) — Section 2 defines the interpolator of smallest ℓ² norm and, in Lemma 1, recalls the standard split of its risk given the features into a bias and a variance term. The deterministic clause of part_d_risk_dichotomy adapts this finite-sample calculation to the waves on the torus with frequencies in R Ω. For R > 0, a real trigonometric polynomial f with all its frequencies in R Ω, and nodes with Φ Φ* nonsingular, the coefficients Φ*(Φ Φ*)⁻¹ y interpolate the data y with the smallest norm, and, for independent real noise variables of mean zero and variance σ² > 0, the risk given the nodes is B + σ² V with 0 ≤ B ≤ ∫ f². A separate benchmark is Theorem 1 on other features. It gives the limit σ²/(γ − 1) of the variance when p/n → γ > 1, for features with iid entries of mean zero, variance one and a finite moment of order above four, and for independent noise of variance σ². In part_c_dim3_finite_limit the same expression, without σ², is a lower bound for the limit v(Ω, γ).
- **Karlheinz Gröchenig, Benedikt M. Pötscher, and Holger Rauhut**, *"Learning Trigonometric Polynomials from Random Samples and Exponential Inequalities for Eigenvalues of Random Matrices"* (`arXiv:math/0701781`) — Source of a quotation, and a conditioning result for the opposite regime. Section 2 quotes from Bass and Gröchenig, Random sampling of multivariate trigonometric polynomials, that for n ≥ D independent nodes with a common density the D × D Gram matrix is invertible almost surely. Their theorem has its own entry. The paper's own Theorem 4.1 shows, for every fixed set of D frequencies, that the normalized Gram matrix is well conditioned with high probability if the number of independent uniform nodes is at least a large enough constant times D log D. There the nodes outnumber the frequencies. Here p/n → γ > 1, and no compared theorem proves or uses Theorem 4.1.
- **Richard F. Bass and Karlheinz Gröchenig**, *"Random Sampling of Multivariate Trigonometric Polynomials"* (`https://doi.org/10.1137/S0036141003432316`) — As quoted in Gröchenig, Pötscher and Rauhut, Section 2 (arXiv:math/0701781), this paper proves that for D frequencies and n ≥ D independent nodes with a common density the D × D Gram matrix is invertible almost surely. Applied to uniform nodes and the frequencies in R Ω with n = D = p, this contains the case n = p of the nonsingularity in part_e_nonsingular_and_infinite_mean, in every dimension d ≥ 1. Lean proves that case independently, by induction on the number of nodes. The original was not read, because no open copy was found, so its statement is taken from that quotation and no theorem number is given.
- **David Holzmüller**, *"On the Universality of the Double Descent Peak in Ridgeless Regression"* (`arXiv:2010.01851`) — Theorem 3 gives, for p ≥ n and under its moment and rank assumptions, the lower bound n/(p + 1 − n) for the mean of the variance factor. The bound 1/(γ − 1) ≤ v(Ω, γ) in part_c_dim3_finite_limit has the same form but concerns the limit in probability in dimension at least three, which a bound on means does not give. For noise of constant variance σ², Theorem 3 also writes the mean noise error as σ² times the mean of a trace. For n ≤ p and orthonormal real sines and cosines with frequencies in R Ω this trace is almost surely V. part_d_risk_dichotomy proves that the noise part of the risk given the nodes is σ² V, for R > 0, a real trigonometric polynomial with all frequencies in R Ω and a nonsingular Gram matrix. The paper also characterizes the full rank condition for analytic feature maps of inputs with a density. Applied to the real sines and cosines with frequencies in R Ω, this contains the almost sure nonsingularity in part_e_nonsingular_and_infinite_mean. Lean proves it by expanding a determinant along one row and by induction on the number of nodes.
- **Yuege Xie, Hung-Hsu Chou, Holger Rauhut, and Rachel Ward**, *"Overparameterization and generalization error: weighted trigonometric interpolation"* (`arXiv:2006.08495`) — Analyzes weighted trigonometric interpolation at equispaced nodes, where the errors come from deterministic aliasing.
- **Hang Xu, Yi Shen, and Yuzhong Zhao**, *"Double Descent for Random Fourier Series Models"* (`arXiv:2609.30338`) — Studies double descent for a finite discrete Fourier matrix whose rows and columns are both selected at random.
- **Mikhail Belkin, Daniel Hsu, and Ji Xu**, *"Two models of double descent for weak features"* (`arXiv:1903.07571`) — Its Fourier model selects random rows and random columns of a discrete Fourier matrix, a different design from continuous nodes with a fixed frequency body.
- **Weilin Li**, *"Generalization error of minimum weighted norm and kernel interpolation"* (`arXiv:2008.03365`) — Studies minimum weighted norm interpolation of data on a fixed set of nodes as the approximation space grows.
- **Daniel Beaglehole, Mikhail Belkin, and Parthe Pandit**, *"On the Inconsistency of Kernel Ridgeless Regression in Fixed Dimensions"* (`arXiv:2205.13525`) — Proves inconsistency of interpolation with translation-invariant kernels on evenly spaced grids in fixed dimension, under the assumptions of its theorems on the kernel, the bandwidth and the target.
- **S. Chandrasekaran, K. R. Jayaraman, and H. N. Mhaskar**, *"Minimum Sobolev norm interpolation with trigonometric polynomials on the torus"* (`https://doi.org/10.1016/j.jcp.2013.03.041`) — Deterministic interpolation of smooth function values by trigonometric polynomials of smallest Sobolev norm.
- **Weilin Li**, *"Multiscale estimates for the condition number of non-harmonic Fourier matrices"* (`arXiv:2308.00617`) — Deterministic bounds for the smallest singular value of Fourier matrices in terms of the positions of the nodes.
- **Weilin Li**, *"Nonharmonic multivariate Fourier transforms and matrices: condition numbers and hyperplane geometry"* (`arXiv:2407.10313`) — Deterministic bounds for multivariate Fourier matrices under separation or hyperplane conditions on the nodes.
- **Stefan Kunis and Dominik Nagel**, *"On the smallest singular value of multivariate Vandermonde matrices with clustered nodes"* (`arXiv:1907.07119`) — Lower bounds for the smallest singular value when the nodes form separated clusters.
- **Stefan Kunis and Dominik Nagel**, *"On the condition number of Vandermonde matrices with pairs of nearly-colliding nodes"* (`arXiv:1812.08645`) — Condition numbers for nodes that form well separated pairs.
- **Dmitry Batenkov, Benedikt Diederichs, Gil Goldman, and Yosef Yomdin**, *"The spectral properties of Vandermonde matrices with clustered nodes"* (`arXiv:1909.01927`) — Compares the singular values of a clustered Vandermonde matrix with those of its cluster blocks.
- **Øyvind Ryan and Merouane Debbah**, *"Asymptotic Behaviour of Random Vandermonde Matrices with Entries on the Unit Circle"* (`arXiv:0802.3570`) — Computes limits of moments of random Vandermonde matrices. Convergence of nonnegative moments does not control the inverse trace V.
- **Øyvind Ryan and Merouane Debbah**, *"Random Vandermonde Matrices-Part II: Applications"* (`arXiv:0802.3572`) — Applies the moment results to linear filters and sampling. Version 1 has the text, which was later merged into arXiv:0802.3570.
- **March Boedihardjo and Ken Dykema**, *"Asymptotic *-moments of some random Vandermonde matrices"* (`arXiv:1602.02815`) — Determines limits of *-moments of square random Vandermonde matrices.
- **Alessandro Nordio, Carla-Fabiana Chiasserini, and Emanuele Viterbo**, *"Reconstruction of Multidimensional Signals from Irregular Noisy Samples"* (`arXiv:0804.3255`) — Studies the error of regularized linear reconstruction from random samples of multidimensional signals.
- **Alessandro Nordio, Giuseppa Alfano, Carla-Fabiana Chiasserini, and Antonia M. Tulino**, *"Asymptotics of Multifold Vandermonde Matrices With Random Entries"* (`https://doi.org/10.1109/TSP.2011.2113177`) — Studies limiting eigenvalue distributions of multifold Vandermonde matrices and applies them to regularized linear reconstruction.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
