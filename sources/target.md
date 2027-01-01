# Target statement

## Setting and definitions

- d >= 1 is an integer. |x| is the Euclidean norm on R^d, |A| is the Lebesgue measure of a set A in R^d, |Q| is the number of elements of a finite set Q. log is the natural logarithm.
- Omega in R^d is a compact convex set with nonempty interior and Omega = -Omega.
- For real R > 0: Q_R = (R Omega) intersect Z^d and p = p(R) = |Q_R|. For k in Z^d, e_k(x) = exp(2 pi i k.x) on the torus T^d = (R/Z)^d, which carries the uniform probability measure mu.
- For an integer n with 1 <= n <= p, the nodes x_1, ..., x_n are independent and uniform on T^d, and Phi = (e_k(x_j)) is the n x p matrix with rows j = 1, ..., n and columns k in Q_R.
- V = trace((Phi Phi*)^(-1)) if Phi has rank n, and V = infinity otherwise.
- *Statistical meaning.* Data are y_j = f(x_j) + sigma xi_j, where f is a fixed real trigonometric polynomial on T^d (f = 0 is allowed), sigma > 0 is real, and the xi_j are independent of each other and of the nodes, with mean 0 and variance 1. Only R so large that all frequencies of f lie in Q_R are considered. The estimator is the interpolant of the data with frequencies in Q_R and smallest coefficient norm. Given the nodes, its expected squared L^2(mu) error (the *risk*) is Risk = B + sigma^2 V, where 0 <= B <= integral of f^2 dmu.
- *Limits.* gamma > 1 is a fixed real number. (Then n -> infinity, so log n > 0 for all large R. The event that Phi has rank below n has probability 0.) "In probability" refers to the nodes, along an arbitrary sequence of reals R -> infinity with integers n = n(R), 1 <= n <= p(R), and p(R)/n -> gamma. d, Omega, gamma, f and sigma do not change along the sequence.
- M = (1/|Omega|) (integral over Omega of w w^T dw), a positive definite d x d matrix.

**The limit objects.** Let H be the Hilbert space of the functions g(x) = (integral over Omega of G(w) exp(2 pi i w.x) dw), x in R^d, with G in L^2(Omega), and norm ||g||^2 = |Omega| (integral over R^d of |g|^2). (Functions in H are smooth, and |g(x)| <= ||g||.) Let Lambda = Lambda_gamma be a Poisson point process on R^d with intensity |Omega|/gamma, and let E denote its expectation.

- w_gamma = sup{ |g(0)|^2 : g in H, ||g|| <= 1, g = 0 on Lambda }, a random number in [0,1]. Put 1/w_gamma = infinity if w_gamma = 0.
- For d = 2, q_gamma is the random real symmetric positive semidefinite 2 x 2 matrix with u^T q_gamma u = sup{ |u.grad g(0)|^2 : g in H, ||g|| <= 1, g(0) = 0, g = 0 on Lambda } for all u in R^2. (The right side is a quadratic form in u.) Put (det q_gamma)^(-1/2) = infinity if det q_gamma = 0.

## Theorem

Let Omega be as above and let gamma > 1 be real.

**(a) d = 1.** log V / log n -> tau(gamma) in probability, where

tau(gamma) = 2/theta(gamma) - 1 > 1,

and theta(gamma) is the unique real number theta in (0,1) with (integral from 0 to infinity of exp(theta u)/cosh(u) du) = pi gamma/2. The exponent tau(gamma) does not depend on Omega. As a function of gamma on (1, infinity) it is continuous and strictly decreasing, (gamma - 1) tau(gamma) -> 8G/pi as gamma -> 1+, where G = (sum over integers k >= 0 of (-1)^k/(2k+1)^2) is Catalan's constant, and gamma (tau(gamma) - 1) -> 8/pi as gamma -> infinity. In particular V/n -> infinity in probability, and log V / log n is bounded in probability. Moreover, if lambda_n denotes the smallest eigenvalue of Phi Phi*, then log lambda_n / log n -> -tau(gamma) in probability.

**(b) d = 2.** V/log n -> c(Omega,gamma) in probability, where

c(Omega,gamma) = (pi |Omega| / gamma^2) E[(det q_gamma)^(-1/2)], and 0 < c(Omega,gamma) < infinity.

Moreover c(Omega,gamma) >= |Omega| / (4 pi gamma^2 sqrt(det M)), and the ratio of the two sides tends to 1 as gamma -> infinity. As a function of gamma on (1, infinity), c(Omega,gamma) is strictly decreasing.

**(c) d >= 3.** V -> v(Omega,gamma) in probability, where

v(Omega,gamma) = (1/gamma) E[1/w_gamma], and 0 < v(Omega,gamma) < infinity.

As a function of gamma on (1, infinity), v(Omega,gamma) is strictly decreasing. It satisfies v(Omega,gamma) >= 1/(gamma - 1), so it tends to infinity as gamma -> 1+, and gamma v(Omega,gamma) -> 1 as gamma -> infinity.

**(d) Consequence for the risk.** If d = 1 or d = 2, then for every gamma > 1, every sigma > 0 and every f, Risk -> infinity in probability. If d >= 3, then for every gamma > 1, every sigma > 0, every f and every real eta > 0, the probability of

sigma^2 v(Omega,gamma) - eta <= Risk <= (integral of f^2 dmu) + sigma^2 v(Omega,gamma) + eta

tends to 1. So at fixed ratios p/n -> gamma > 1 the risk comes down again after the interpolation peak (it is bounded in probability at every gamma > 1, although its lower bound sigma^2 v(Omega,gamma) tends to infinity as gamma -> 1+) if and only if d >= 3.

If d = 1 or d = 2, then moreover the mean of V over the nodes is infinite for all real R > 0 and all integers n with 2 <= n <= p(R).
