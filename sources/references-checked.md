# Places read in earlier works

The table lists places in earlier works that `formalization.yaml` and `README.md` name and that were read for the source notes on January 1, 2027, in the arXiv versions linked here. The paper of Bass and Gröchenig was not read.

| Key | Citation | URL / Access | Read depth | Supported claim |
|---|---|---|---|---|
| `hastie` | Trevor Hastie, Andrea Montanari, Saharon Rosset and Ryan J. Tibshirani, "Surprises in High-Dimensional Ridgeless Least Squares Interpolation", *Annals of Statistics* **50** (2022), 949–986. `arXiv:1903.08560`. | https://arxiv.org/abs/1903.08560v5 | full text, Sections 2.1 to 2.3 and Theorem 1 read. | Section 2 (pp. 8–9) defines the minimum-norm least-squares estimator and its risk given the features, splits the risk into bias and variance, and notes that the estimator interpolates the data if the feature matrix has rank `n`. Lemma 1 (p. 9) computes the bias and the variance. Theorem 1 (p. 10): for features with iid entries of mean zero, variance one and a finite moment of order above four, and `p/n` tending to `γ > 1`, the variance tends almost surely to `σ²/(γ − 1)`. |
| `gpr` | Karlheinz Gröchenig, Benedikt M. Pötscher and Holger Rauhut, "Learning Trigonometric Polynomials from Random Samples and Exponential Inequalities for Eigenvalues of Random Matrices", `arXiv:math/0701781`. | https://arxiv.org/abs/math/0701781v2 | full text, Section 2 and the statement of Theorem 4.1 read. | Section 2 (p. 4) quotes the theorem of Richard F. Bass and Karlheinz Gröchenig, "Random Sampling of Multivariate Trigonometric Polynomials", *SIAM Journal on Mathematical Analysis* **36** (2005), 773–795, DOI `10.1137/S0036141003432316`: for independent nodes whose common distribution has a density on the unit cube, `U*U` is invertible almost surely if the number `n` of nodes is at least the number `D` of frequencies. Theorem 4.1 (p. 16): for any `D` frequencies and independent uniform nodes, a number of nodes of order `D log D` is enough for the normalized Gram matrix to be close to the identity with high probability. |
| `xushen` | Hang Xu and Yi Shen, "Non-asymptotic Analysis of Expected Reconstruction Risk for Trigonometric Polynomial Models", `arXiv:2609.29286`. | https://arxiv.org/abs/2609.29286v1 | full text, Section 1.1, Theorem 1 and its proof, Proposition 2, and Theorem 6 and its proof with Lemma 2 read. | Theorem 1 (p. 7): the mean squared error of the minimum-norm least-squares solution, averaged over random coefficients, Gaussian noise and the nodes, is a noise part with the inverse squares of the nonzero singular values plus the mean number of missing dimensions. Proposition 2 (p. 7): for independent nodes with a density the matrix has full rank almost surely. Theorem 6 (p. 10): for independent uniform nodes the inverse square of the smallest nonzero singular value has infinite mean. |
| `tucci` | Gabriel H. Tucci and Philip A. Whiting, "Asymptotic Behavior of the Maximum and Minimum Singular Value of Random Vandermonde Matrices", `arXiv:1202.3184`. | https://arxiv.org/abs/1202.3184v2 | full text, statements of Theorems 3 and 7 read. | Theorem 3 (p. 9): for every `N ≥ 2` the square matrix is almost surely invertible, and the mean normalized trace of its inverse Gram matrix is infinite. Theorem 7 (p. 25) bounds the smallest eigenvalue of the square matrix from above. |
| `holz` | David Holzmüller, "On the Universality of the Double Descent Peak in Ridgeless Regression", `arXiv:2010.01851`. | https://arxiv.org/abs/2010.01851v8 | full text, statement of Theorem 3 read. | Theorem 3 (p. 5): for `p ≥ n`, under its moment and rank assumptions, the mean noise error is at least `σ² n/(p + 1 − n)`. It also gives this error as `σ²` times the mean of a trace if the noise has constant variance `σ²`. |

```json
{"standard": "cited-places v1", "places": [
  {"key": "hastie", "place": "Section 2",
   "opened": "https://arxiv.org/abs/1903.08560v5",
   "edition": "arXiv v5, p. 8",
   "words": "2 Preliminaries We describe our setup and gather a number of important preliminary results."},
  {"key": "hastie", "place": "Lemma 1",
   "opened": "https://arxiv.org/abs/1903.08560v5",
   "edition": "arXiv v5, p. 9",
   "words": "Lemma 1. Under the model (1), (2), the min-norm least squares estimator (4) has bias and variance"},
  {"key": "gpr", "place": "Section 2",
   "opened": "https://arxiv.org/abs/math/0701781v2",
   "edition": "arXiv v2, pp. 3-4",
   "words": "2 Random Sampling of Trigonometric Polynomials [...] the xt are i.i.d. with a distribution that is absolutely continuous with respect to the Lebesgue-measure on [0, 1]d , then U ∗ U is invertible almost surely provided n ≥ D."},
  {"key": "xushen", "place": "Theorem 1",
   "opened": "https://arxiv.org/abs/2609.29286v1",
   "edition": "arXiv v1, p. 7",
   "words": "Theorem 1 Assume that {tl } are selected from the model (a) or model (b), with m and N fixed."},
  {"key": "hastie", "place": "Theorem 1",
   "opened": "https://arxiv.org/abs/1903.08560v5",
   "edition": "arXiv v5, p. 10",
   "words": "Theorem 1. Assume the model (1), (2), where x ∼ Px has i.i.d. entries with zero mean, unit variance,"},
  {"key": "gpr", "place": "Theorem 4.1",
   "opened": "https://arxiv.org/abs/math/0701781v2",
   "edition": "arXiv v2, p. 16",
   "words": "Theorem 4.1. Let Γ ⊂ Zd of size |Γ| = D and let x1 , . . . , xn be i.i.d. random"},
  {"key": "xushen", "place": "Proposition 2",
   "opened": "https://arxiv.org/abs/2609.29286v1",
   "edition": "arXiv v1, p. 7",
   "words": "Proposition 2 Assume that t1 , . . . , tm are independent random variables with a distribution absolutely continuous with respect to the Lebesgue measure on [0, 1)."},
  {"key": "xushen", "place": "Theorem 6",
   "opened": "https://arxiv.org/abs/2609.29286v1",
   "edition": "arXiv v1, p. 10",
   "words": "Theorem 6 The t1 , . . . , tm are i.i.d. random variables, each of which is uniformly distributed over [0, 1)."},
  {"key": "tucci", "place": "Theorem 3",
   "opened": "https://arxiv.org/abs/1202.3184v2",
   "edition": "arXiv v2, p. 9",
   "words": "Theorem 3 Let V be a square N × N random Vandermonde matrix. Then for every N ≥ 2, the matrix V∗ V is invertible with probability 1"},
  {"key": "tucci", "place": "Theorem 7",
   "opened": "https://arxiv.org/abs/1202.3184v2",
   "edition": "arXiv v2, p. 25",
   "words": "Theorem 7 Let λ1 (N ) be the minimum eigenvalue of the square N × N matrix V∗ V."},
  {"key": "holz", "place": "Theorem 3",
   "opened": "https://arxiv.org/abs/2010.01851v8",
   "edition": "arXiv v8, p. 5",
   "words": "Theorem 3 (Main result). Let n, p ≥ 1. Assume that P and ϕ satisfy"}]}
```
