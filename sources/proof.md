# Proof

Notation is that of `target.md`. No earlier finding is used. Only textbook facts are used (Jensen's formula, Harnack's inequality, the maximum and Phragmén-Lindelöf principles, Chernoff bounds, Cramér's theorem, the minimax theorem, Poisson approximation, the Mecke/exchangeability principle).

**Idea.** V is n/p times the mean of 1/W over the n nodes, where W is the squared distance of the evaluation at one node to the span of the evaluations at the others. The mean of W is known exactly by counting dimensions; the work is to bound the probability that W is tiny. (1) A determinant identity bounds the mean of log(1/W) by C log p. (2) If W is tiny at a node and stays tiny when any few other nodes are deleted, then many nodes must be bad one after another; this has negligible probability unless a whole cube is "dead". (3) If W is not tiny after deleting a few nodes, these can be put back by explicit factors, whose cost is a product of distances. (4) Dead cubes are excluded by a trace count, once most smaller cubes are known to be well conditioned. (5) A localisation argument makes the bounds uniform in the size of the system. (6) For d = 1 the exact power of n is found (section 16): the lower bound comes from Jensen's formula in a slit plane and Cramér's theorem; the upper bound from a duality between the zeros of a trigonometric polynomial and its maximum, and a sharp inequality for exponential moments of logarithmic potentials.

## 0. Conventions

**Rescaling.** Put u_j = R x_j. The nodes u_1,...,u_n are independent and uniform on the torus 𝕋_R = R^d/(R Z^d). For real R > 0 and theta in [1/4,1] let Omega_{R,theta} = (theta Omega) ∩ R^{-1}Z^d and p_R(theta) = |Omega_{R,theta}|; so p = p_R(1). Then

p_R(theta) = theta^d |Omega| R^d + O(R^{d-1}) uniformly in theta in [1/4,1].

Fix 0 < r_0 <= r_1 with B(0,r_0) ⊂ Omega ⊂ B(0,r_1). By convexity a Omega + b Omega = (a+b) Omega for a, b >= 0.

**Spaces.** H_{R,theta} is the space of f(u) = Σ_w f_w exp(2 pi i w.u), w in Omega_{R,theta}, with norm ||f||² = p_R(theta) Σ|f_w|² = (p_R(theta)/R^d) ∫_{𝕋_R}|f|². Its reproducing kernel is k(u-v), k(u) = p_R(theta)^{-1} Σ_w exp(2 pi i w.u), and k(0) = 1. Write k_v = k(.-v). So |f(u)| <= ||f||. The kernel is real, because Omega = -Omega. By Cauchy-Schwarz, for x, y in R^d, |f(x+iy)| <= e^{2 pi r_1|y|} ||f||. All derivatives satisfy |∂^α f(u)| <= C_α||f||.

For a finite S ⊂ 𝕋_R let V_S = {f in H_{R,theta} : f = 0 on S}, A_S = (k(s-s'))_{s,s' in S}, and λ_min(S) the smallest eigenvalue of A_S if S ≠ ∅. For the empty set put λ_min(∅) = +∞ and 1/λ_min(∅) = 0, and count the empty matrix A_∅ as nonsingular; so every lower bound for λ_min holds for S = ∅, and (F1)-(F4) below hold for S = ∅ too. For S the set of nodes and theta = 1, A_S = Phi Phi*/p, hence V = p^{-1} trace(A_S^{-1}).

W_S(y) = sup{|f(y)|² : f in V_S, ||f|| <= 1} = dist²(k_y, span{k_s : s in S}) in [0,1].

We write W^{R,theta}_S, λ_min^{R,theta} when R, theta matter. If (φ_i) is an orthonormal basis of V_S, then W_S = Σ|φ_i|². W_∅ = 1.

A point set given by i.i.d. uniform points is called an *iid set*. An iid set with m <= p_R(theta) points has A_S nonsingular almost surely (a determinant of m different characters at m points is a trigonometric polynomial that is not identically 0). Null events are ignored. If a set S and a point y are mentioned together, "S_+ = S ∪ {y} is iid" means that S and y together are i.i.d. uniform.

**Constants.** c, C > 0 depend only on d and Omega, unless more is said, and may change from line to line. If the constants in a proposition may depend on further fixed numbers, so may the constants in its proof. In section 12, in Lemma 22 and in sections 14 and 15 gamma is fixed and gamma_* = (1+gamma)/2; there c, C and t_0 may depend on gamma as well, and in section 12 also on the fixed exponent q', but they do not depend on n, R, t, h, T or on the number ω of section 15, and a dependence on r or A is shown by an index. gamma_* > 1 is a fixed real number; "R >= R_0(...)" may depend on d, Omega and on what is listed. Cubes are half open with sides parallel to the axes; Q(a,ℓ) = a + [-ℓ/2, ℓ/2)^d. |.|_∞ is the maximum norm. Distances on a torus are the smallest distances between lifts. d is arbitrary up to section 8 and d >= 2 from section 9 to section 15.

## 1. Elementary facts

(F1) S ⊂ S' implies W_S >= W_{S'}, λ_min(S) >= λ_min(S').

(F2) R^{-d} ∫ W_S = dim V_S/p_R(theta) >= 1 - |S|/p_R(theta), with equality if A_S is nonsingular. For S' ⊂ S, R^{-d} ∫ (W_{S'} - W_S) = (dim V_{S'} - dim V_S)/p_R(theta) <= |S\S'|/p_R(theta).

(F3) If A_S is nonsingular, (A_S^{-1})_{ss} = 1/W_{S\{s}}(s). So 1/λ_min(S) <= Σ_s 1/W_{S\{s}}(s).

(F4) If λ_min(S) > 0, every a in C^S is the restriction to S of some f in H_{R,theta} with ||f||² = a* A_S^{-1} a (up to conjugation) <= |a|²/λ_min(S).

(F2): ∫|φ_i|² = R^d/p_R(theta). (F3) is the Schur complement formula, (F4) is minimal norm interpolation.

By (F3), with p = p_R(1) and S = {u_1,...,u_n},

**(1.1)** V = p^{-1} Σ_j X_j, X_j = 1/W^{R,1}_{S\{u_j}}(u_j).

## 2. The mean logarithm

**Lemma 2.** Let P = Σ_k c_k e_k be a trigonometric polynomial on (R/Z)^N and suppose that for some v in Z^N the maximum of v.k over {k : c_k ≠ 0} is attained only at k_0. Then ∫ log|P| >= log|c_{k_0}|.

*Proof.* ∫ log|P(x)| dx = ∫∫_0^1 log|P(x+tv)| dt dx, and t -> P(x+tv) is, up to a unimodular factor, a polynomial in e^{2 pi i t} with leading coefficient of modulus |c_{k_0}|. Use Jensen's formula. ∎

**Lemma 3.** Let S_+ be iid with m points, m < p = p_R(theta). Then E[R^{-d}∫ log(1/W_{S_+}(y)) dy] <= (p/(p-m)) log p.

*Proof.* Let u_1,...,u_p be iid, S_j = {u_1,...,u_j}. By the Gram determinant formula log det A_{S_p} = Σ_{j=1}^{p} log W_{S_{j-1}}(u_j). Here A_{S_p} = p^{-1}ΦΦ* with the p x p matrix Φ = (e^{2 pi i w.u_j}), so det A_{S_p} = p^{-p}|det Φ|². The function det Φ is a trigonometric polynomial in (u_1,...,u_p) (after rescaling to (R/Z)^{pd}) with coefficients ±1 at the exponents (w_{σ(1)},...,w_{σ(p)}), σ a permutation. Choose an integer vector η for which the numbers η.w are different for the different frequencies w. For v = (1η, 2η, ..., pη) the value Σ_j j η.w_{σ(j)} is maximal only for the σ that sorts the η.w increasingly. By Lemma 2, E log|det Φ| >= 0, so Σ_j E log W_{S_{j-1}}(u_j) >= -p log p. All terms are <= 0, and E log W_{S_{j-1}}(u_j) = E R^{-d}∫ log W_{S_{j-1}} is nonincreasing in j by (F1). So (p-m) E R^{-d}∫ log W_{S_m} >= Σ_{j>m} E log W_{S_{j-1}}(u_j) >= -p log p. ∎

## 3. Sublevel sets

**Lemma 4.** Let a > 0, let g be holomorphic in a neighbourhood of |z| <= 4a, |g(0)| = 1, |g| <= M_0 there with M_0 >= 2, and K = log M_0/log 2 >= 1. Then for λ in (0,1), |{x in [0,a] : |g(x)| < λ M_0^{-2}}| <= 5a λ^{1/(2K)}.

*Proof.* Changing a slightly we may assume that g has no zero on |z| = 2a. Let z_1,...,z_k be the zeros in |z| < 2a. By Jensen's formula k log 2 <= log M_0, so k <= K. Let b_i(z) = 2a(z-z_i)/(4a² - conj(z_i) z), of modulus 1 on |z| = 2a, and h = g/Π b_i. Then |h| <= M_0 in |z| <= 2a, h has no zeros there and |h(0)| >= 1. log(M_0/|h|) >= 0 is harmonic, so Harnack's inequality gives log(M_0/|h(x)|) <= 3 log M_0 for |x| <= a, that is |h(x)| >= M_0^{-2}. Moreover |b_i(x)| >= |x-z_i|/(3a) and |x-z_i| <= 3a for x in [0,a]. So the set is contained in {Π |x-z_i|/(3a) < λ}. By Hölder's inequality and k <= K, ∫_0^a Π (|x-z_i|/(3a))^{-1/(2K)} dx <= max_i ∫_0^a (|x - Re z_i|/(3a))^{-1/2} dx <= 2 sqrt(6) a <= 5a (if k = 0 the set is empty). Markov's inequality gives the claim. ∎

**Lemma 5.** Let 1 <= r <= R, theta in [1/4,1], Q ⊂ 𝕋_R a cube of side r, T finite, and w = sup_Q W_T > 0. For all τ in (0,1), |{y in Q : W_T(y) < τ w}| <= C |Q| τ^{c/(r + log(1/w))}.

*Proof.* Lift Q to R^d. Take y_0 in the closure of Q with W_T(y_0) = w and f in V_T with ||f|| = 1, |f(y_0)|² = w. Since W_T >= |f|² it suffices to bound the measure of {|f|² < τ|f(y_0)|²}. Let ω be a unit vector, a = sqrt(d) r, g(z) = f(y_0+zω)/f(y_0). On |z| <= 4a we have |g| <= M_0 := 2 e^{8 pi r_1 a} w^{-1/2}, and K = log M_0/log 2 <= C(r + log(1/w)). Write sqrt(τ) = λ M_0^{-2}. If λ < 1, Lemma 4 bounds the measure of {x in [0,a] : |g(x)|² < τ} by 5a τ^{1/(4K)} M_0^{1/K} = 10 a τ^{1/(4K)}; if λ >= 1, the right side is at least a, and the bound is trivial. Q is star-shaped about y_0 (as closed cube), so integration in polar coordinates gives at most C a^{d-1}·a τ^{1/(4K)}. ∎

## 4. Putting back a few points

**Lemma 6.** Let theta - ε >= 1/4, ε in (0,1/8], S finite, y in 𝕋_R \ S, J ⊂ S, |J| <= M, where M >= 1 is an integer with M <= c ε R. Then

W^{R,theta}_S(y) >= (cε/M)^{2M} Π_{j in J} min(1,|y-j|)² · W^{R,theta-ε}_{S\J}(y).

*Proof.* Let b = ε r_0/M, so bR >= 1 if c is small. For j in J let z be the lift of y-j in [-R/2,R/2)^d and |z_i| = |z|_∞ > 0. Let a be the integer min(⌊bR⌋, max(1,⌊R/(2|z_i|)⌋)), v_j = (a/R) e_i (e_i the unit vector), and h_j(u) = exp(2 pi i v_j.(u-j)) - 1. Then |v_j| <= ε r_0/M, and |a z_i/R| <= 1/2, so |h_j(y)| = 2 sin(pi a|z_i|/R) >= 4a|z_i|/R >= min(1, 2b|z_i|), because a >= ½ min(bR, R/(2|z_i|)). So |h_j(y)| >= (cε/M) min(1,|y-j|). If W^{R,theta-ε}_{S\J}(y) = 0, for example because only the zero function in H_{R,theta-ε} vanishes on S\J, then the right side of the claim is 0, and the claim holds because W^{R,theta}_S(y) >= 0. Otherwise the supremum that defines W^{R,theta-ε}_{S\J}(y) is positive and is attained at a function of norm 1. So let f in H_{R,theta-ε} vanish on S\J with ||f|| = 1 and |f(y)|² = W^{R,theta-ε}_{S\J}(y). F = f Π_{j in J} h_j vanishes on S, its frequencies lie in (theta-ε)Omega + M·(ε/M)Omega = theta Omega, and ||F||² <= 4^M p_R(theta)/p_R(theta-ε) <= C 4^M. ∎

## 5. The chain argument

**Dead cubes.** For R >= 3 let N_R = ⌈(log R)²⌉ and divide 𝕋_R into N_R^d cubes of side r = r_R = R/N_R. For a finite T the cube Q of this partition is *dead* for T (and band theta) if sup_Q W^{R,theta}_T < e^{-r}. Let 𝔇^{R,theta}(T) be the event that some cube of the partition is dead for T. By (F1), 𝔇(T) ⊂ 𝔇(T') if T ⊂ T'.

**Proposition 7.** Let ζ, κ, B > 0. Let S_+ = S ∪ {y} be iid with at most p_R(1) points, theta in [1/4,1], and M = ⌊κR/log R⌋. For R >= R_0(ζ,κ,B),

P( W^{R,theta}_{S\J}(y) <= e^{-ζR} for all J ⊂ S with |J| <= M ) <= e^{-BR} + P(𝔇^{R,theta}(S_+)).

*Proof.* Let t = e^{-ζR}, m = |S|, and suppose the event occurs. We choose different j_1,...,j_M in S. Given j_1,...,j_{i-1} (i <= M), let S_{i-1} = S\{j_1,...,j_{i-1}}. As W_{S_{i-1}}(y) <= t < 1/4, S_{i-1} is not empty (W_∅ = 1) and there are c_s with ||k_y - Σ_{s in S_{i-1}} c_s k_s||² <= t. Since ||k_s|| = 1, Σ|c_s| >= 1/2, so some j_i in S_{i-1} has |c_{j_i}| >= 1/(2m). Dividing by c_{j_i} we get

W_{T_i}(j_i) <= 4m² t, T_i = S_+ \ {j_1,...,j_i}.  (5.1)

For a finite T let Z(T) = {u : W_T(u) <= 4m²t} if T has no dead cube, and Z(T) = ∅ otherwise. If T has no dead cube, then in each cube Q of the partition w = sup_Q W_T >= e^{-r}, and Lemma 5 with τ w = 8m²t gives, for R large, a relative measure at most C (8m² e^{r-ζR})^{c/(2r)} <= C e^{-c ζ R/r} <= C e^{-cζ (log R)²}. So |Z(T)| <= R^d C e^{-cζ(log R)²}. If 𝔇(S_+) does not occur, no T_i has a dead cube, so j_i in Z(T_i) for i = 1,...,M. Fix the M indices (at most m^M choices). T_M consists of the other points of S_+, and T_i = T_M ∪ {j_M, ..., j_{i+1}}. Reveal T_M, then j_M, then j_{M-1}, and so on: each j_i is uniform and independent of T_i. So the probability is at most

(m C e^{-cζ(log R)²})^M <= exp(-c'(ζ) κ R log R) <= e^{-BR} for R >= R_0. ∎

**Corollary 8.** Let ε in (0,1/8], theta - ε >= 1/4, 0 < q < d/2, and ζ, κ, B > 0. Let S_+ = S ∪ {y} be iid with at most p_R(1) points. For R >= R_0(ε,q,ζ,κ,B) and all s in (0,1),

P(W^{R,theta}_S(y) < s and not 𝔇^{R,theta-ε}(S_+)) <= C_q (s e^{(ζ+3κ)R})^q + e^{-BR}, C_q = C(q,d,Omega).

*Proof.* The proof of Proposition 7 shows that the event there, without 𝔇(S_+), has probability at most e^{-BR}. So, in the band theta-ε, outside 𝔇^{R,theta-ε}(S_+) and an event of probability at most e^{-BR}, there is J ⊂ S, |J| <= M, with W^{R,theta-ε}_{S\J}(y) > e^{-ζR}. If also W^{R,theta}_S(y) < s, Lemma 6 gives Π_{j in S} min(1,|y-j|)² <= s e^{ζR} (CM/ε)^{2M} <= s e^{(ζ+3κ)R} for R large, since 2M log(CM/ε) <= (2κR/log R)(log R + C_{ε,κ}). By Markov's inequality the probability is at most (s e^{(ζ+3κ)R})^q E Π_{j in S} min(1,|y-j|)^{-2q}, and this expectation is at most (1 + R^{-d}∫_{|z|<1}|z|^{-2q}dz)^{|S|} <= C_q. ∎

## 6. A first bound for the smallest eigenvalue

**Proposition 9.** Let ξ > 0, theta in [1/2,1], and let S_+ be iid with at most p_R(theta)/gamma_* points. For R >= R_0(ξ,gamma_*), P(λ_min^{R,theta}(S_+) < e^{-ξR}) <= R^{-1/2}.

*Proof.* Choose ε = ε(gamma_*) in (0,1/8] such that, for R large, |S_+| <= p_R(theta-ε)/gamma' with gamma' = (1+gamma_*)/2. By Lemma 3 in the band theta-ε, E R^{-d}∫ log(1/W_{S_+}) <= C(gamma_*) log R. A dead cube Q contributes at least r|Q|/R^d = r N_R^{-d}. So the expected number of dead cubes is at most C(gamma_*) N_R^d log R/r, and

**(6.1)** P(𝔇^{R,theta-ε}(S_+)) <= C(gamma_*) (log R)^{2d+4}/R <= ½ R^{-1/2}.

If λ_min(S_+) < e^{-ξR}, then by (F3) some s in S_+ has W_{S_+\{s}}(s) < |S_+| e^{-ξR}. Apply Corollary 8 with q = 1/4, ζ = κ = ξ/16, B = 1 to each s; the event 𝔇(S_+) is the same for all s and is counted once. The probability that 𝔇(S_+) does not occur and such an s exists is at most |S_+| ( C(|S_+| e^{-ξR} e^{ξR/4})^{1/4} + e^{-R}) <= ½ R^{-1/2}. ∎

(In (6.1), N_R^d log R/r = N_R^{d+1} log R/R <= C(log R)^{2d+3}/R.)

## 7. Localisers and patching

**Localiser.** For δ in (0,1], ϱ > 0 let η = 2δ r_0/sqrt(d), N = ⌊pi η ϱ/e⌋ and g(u) = Π_{i=1}^d sinc(η u_i/N)^N, sinc(x) = sin(pi x)/(pi x), sinc(0) = 1. Assume N >= d+3 (true for ϱ >= ϱ_0(δ)). Then: the Fourier transform of g is continuous and supported in [-η/2,η/2]^d ⊂ δ Omega; g is even, |g| <= g(0) = 1, ∇g(0) = 0; and

**(7.1)** |g(u)| + |∇g(u)| <= C e^{-N} (ϱ/|u|_∞)^N for |u|_∞ >= ϱ; N >= c δ ϱ - 1.

Indeed |sinc(x)| <= 1/(pi|x|), |sinc'(x)| <= min(C, 2/|x|), ∂_i(sinc(ηu_i/N)^N) = η sinc' sinc^{N-1}, and N/(pi η|u|_∞) <= ϱ/(e|u|_∞).

If f is a bounded function with spectrum in theta_1 Omega (a trigonometric polynomial with frequencies in theta_1 Omega, or an element of the space H of `target.md` for theta_1 Omega in place of Omega), δ = theta_2 - theta_1 and y in R^d, then φ = f g(.-y) is integrable with a continuous Fourier transform supported in theta_2 Omega. Its periodisation is Per φ(u) = Σ_{k in Z^d} φ(u+Rk), u in R^d. This series and the series of the gradients ∇φ(u+Rk) converge absolutely, and uniformly for u in any fixed bounded set. Indeed ∇f is bounded, because the spectrum of f is bounded. Let A > 0, |u|_∞ <= A and R|k|_∞ >= 2(A+|y|_∞+ϱ). Then |u+Rk-y|_∞ >= R|k|_∞ - A - |y|_∞ >= R|k|_∞/2 >= ϱ, and (7.1) gives

**(7.2)** |φ(u+Rk)| + |∇φ(u+Rk)| <= C (sup|f| + sup|∇f|) e^{-N} (2ϱ/(R|k|_∞))^N.

The right side does not depend on u, and its sum over these k is finite because N >= d+3 > d. (The convergence is in general not uniform for u in all of R^d: if f = 1 and y = 0, the k-th term is 1 at u = -Rk.) So Per φ is continuously differentiable and may be differentiated term by term. Replacing u by u+Rm, m in Z^d, only permutes the terms of an absolutely convergent series; so Per φ is a function on 𝕋_R, and it suffices to know it on one bounded cube of side R. Integration term by term over such a cube shows that its Fourier coefficients are R^{-d} φ^(w), w in R^{-1}Z^d. They vanish for w outside theta_2 Omega, so the continuous function Per φ is a trigonometric polynomial and lies in H_{R,theta_2}.

**Good cubes.** Let R/ℓ be a positive integer. The grid G_ℓ = (ℓ/4)Z^d/(R Z^d) has (4R/ℓ)^d points, and the cubes Q(a,ℓ/4), a in G_ℓ, tile 𝕋_R. A cube Q(a,ℓ) ⊂ 𝕋_R is identified with 𝕋_ℓ, so S ∩ Q(a,ℓ) is a subset of 𝕋_ℓ. Call it *(ξ,theta_1)-good* for S if it contains at most p_ℓ(theta_1) points of S and for every s in S ∩ Q(a,ℓ) there is f_s in H_{ℓ,theta_1} with f_s(s) = 1, f_s = 0 on the other points of S ∩ Q(a,ℓ), and sup|f_s| <= e^{ξℓ/2}. If λ_min^{ℓ,theta_1}(S ∩ Q(a,ℓ)) >= e^{-ξℓ}, the cube is good, by (F4) (nonsingularity gives the bound on the number of points). A good cube for S is good for every subset of S.

**Lemma 10.** There is c_1 = c_1(d,Omega) > 0 such that for 1/4 <= theta_1 < theta_2 <= 1, δ = theta_2-theta_1, 0 < ξ <= c_1δ, ℓ >= ℓ_0(δ,ξ), R/ℓ a positive integer: if all cubes Q(a,ℓ), a in G_ℓ, are (ξ,theta_1)-good for S, then λ_min^{R,theta_2}(S) >= e^{-2ξℓ}.

*Proof.* Take the localiser with this δ and ϱ = ℓ/4; N >= cδℓ. For s in S let a in G_ℓ be the centre with s in Q(a,ℓ/4), f_s the function of the good cube Q(a,ℓ), extended ℓ-periodically to R^d, and F_s = Per(f_s g(.-s)) in H_{R,theta_2} (with a lift of s in the lifted cube). Each s' in S has at most one lift in the lifted cube Q(a,ℓ) (as ℓ <= R), and there f_s(s') = δ_{ss'}. Lifts u outside have |u-s|_∞ >= 3ℓ/8 > ϱ. So |F_s(s') - δ_{ss'}| <= C e^{ξℓ/2-N} Σ_u (ϱ/|u-s|_∞)^N, sum over lifts u of s' with |u-s|_∞ >= ϱ. Every cube of side ℓ in R^d contains at most Cℓ^d lifts of points of S. Summing over dyadic shells, all row sums and column sums of E = (F_s(s') - δ_{ss'}) are at most C ℓ^d e^{ξℓ/2-N} <= 1/2, if c_1 is small and ℓ large. By Schur's test ||E|| <= 1/2. So for a in C^S there is b with |b| <= 2|a| such that f = Σ b_s F_s satisfies f|_S = a. In the same way sup_u Σ_s |F_s(u)| <= C e^{ξℓ/2}ℓ^d and sup_s ∫|F_s| <= C e^{ξℓ/2} ℓ^d, so by Schur's test ||f||² <= C ∫_{𝕋_R}|f|² <= C e^{ξℓ} ℓ^{2d}|a|² <= e^{2ξℓ}|a|². Existence of such f for every a means λ_min >= e^{-2ξℓ}: for x in C^S choose a = x; then |x|² = |<f, Σ_s x_s k_s>| <= ||f|| (x*A_S x)^{1/2} up to conjugations. ∎

## 8. Localisation of functions

**Lemma 11.** There is c_2 > 0 with the following property. Let 1/4 <= theta_1 < theta_2 <= 1, δ = theta_2-theta_1, β in (0,1/2], 0 < ξ <= c_2 δβ, ℓ >= ℓ_0(δ,β,ξ), R >= ℓ. Let S' ⊂ 𝕋_R have at most C ℓ^d points in every cube of side ℓ, λ_min^{R,theta_2}(S') >= e^{-2ξℓ}, and y in R^d. Let f be a function on R^d with spectrum in theta_1Omega as in section 7, |f| <= 1, |∇f| <= C, and f(u) = 0 for all lifts u of points of S' with |u-y|_∞ < βℓ. Let g be the localiser with parameters δ, ϱ = βℓ. Then there is F in H_{R,theta_2} with F = 0 on S',

|F(y)-f(y)| + |∇F(y)-∇f(y)| <= e^{-4ξℓ}, ||F|| <= (p_R(theta_2)/R^d)^{1/2} (∫_{R^d}|f g(.-y)|²)^{1/2} + e^{-4ξℓ}.

*Proof.* Let φ = f g(.-y), F_0 = Per φ. By (7.1), N >= cδβℓ and the bound for the number of points, Σ_{s in S'} |F_0(s)|² <= (C e^{-N} (ℓ/β)^{C})². Let h in H_{R,theta_2} interpolate F_0|_{S'} with ||h|| <= e^{ξℓ} C e^{-N}(ℓ/β)^C (F4), and F = F_0 - h. On the cube Q(y,R), F_0 - φ = Σ_{k≠0} φ(.+Rk) is at most C e^{-N}(2ϱ/R)^N in absolute value (2ϱ <= R), so its L² norm is at most C e^{-N}ϱ^{d/2}; at y also its gradient is at most C e^{-N}. Finally φ(y) = f(y), ∇φ(y) = ∇f(y), |h(y)| + |∇h(y)| <= C||h||. All errors are at most e^{-N/2} <= e^{-4ξℓ} if c_2 is small and ℓ is large. ∎

**Corollary 12.** In Lemma 11 let y in 𝕋_R and Q = Q(a,ℓ) a cube with y in Q.
(i) If β = 1/2 and a = y, then sqrt(W^{R,theta_2}_{S'}(y)) >= (1 - Cδ - C/ℓ) sqrt(W^{ℓ,theta_1}_{T}(y)) - 2e^{-4ξℓ} for every finite T with S' ∩ Q(y,ℓ) ⊂ T ⊂ Q(y,ℓ).
(ii) If y in Q(a,(1-2β)ℓ), then W^{R,theta_2}_{S'}(y) >= c W^{ℓ,theta_1}_{S'∩Q}(y) - e^{-4ξℓ}.

*Proof.* In (ii) put T = S' ∩ Q. If W^{ℓ,theta_1}_T(y) = 0, for example because only the zero function in H_{ℓ,theta_1} vanishes on T, then the right sides of (i) and (ii) are negative, and both bounds hold because W^{R,theta_2}_{S'}(y) >= 0. Otherwise let f in H_{ℓ,theta_1} be extremal for W^{ℓ,theta_1}_T(y), that is f = 0 on T, ||f|| = 1 and |f(y)|² = W^{ℓ,theta_1}_T(y) > 0, extended ℓ-periodically. In both cases lifts u of points of S' with |u-y|_∞ < βℓ lie in the lifted cube, so f(u) = 0. We have ∫_{R^d}|f g(.-y)|² <= ∫_{𝕋_ℓ}|f|² · sup_u Σ_k |g(u+ℓk-y)|², where ∫_{𝕋_ℓ}|f|² = ℓ^d/p_ℓ(theta_1). For β = 1/2 at most one term of the sum over k has |u+ℓk-y|_∞ < ℓ/2; the others add up to at most Ce^{-2N}, so the supremum is at most 1 + Ce^{-2N}. (On the null set where |u+ℓk-y|_∞ >= ℓ/2 for all k all terms are small.) In general it is at most C. As (p_R(theta_2)/R^d)(ℓ^d/p_ℓ(theta_1)) <= (theta_2/theta_1)^d(1+C/ℓ), we get ||F|| <= 1 + Cδ + C/ℓ in (i) and ||F|| <= C in (ii). As F lies in H_{R,theta_2} and vanishes on S', |F(y)| <= ||F|| W^{R,theta_2}_{S'}(y)^{1/2}, also if F = 0. Put x = |f(y)|, ν = e^{-4ξℓ} and b = Cδ + C/ℓ; so |F(y)| >= x - ν. In (i) this gives W^{R,theta_2}_{S'}(y)^{1/2} >= (x-ν)/(1+b) >= (1-b)x - ν, since the difference of the last two terms is (b²x+bν)/(1+b) >= 0. In (ii) it gives C²W^{R,theta_2}_{S'}(y) >= |F(y)|² >= ½x² - |F(y)-f(y)|² >= ½x² - ν², which is the claim (we may take C >= 1). ∎

## 9. Dead cubes are very rare when d >= 2

From here to section 15, d >= 2.

**Proposition 13.** Let theta in [5/8,1] and let S_+ be iid with m_+ points, 1 <= m_+ <= p_R(theta)/gamma_*. For R >= R_0(gamma_*), P(𝔇^{R,theta}(S_+)) <= exp(-R^{1.2}).

*Proof.* *Parameters.* Choose δ = δ(gamma_*) in (0,1/8] and γ_1 = γ_1(gamma_*) > 1 with γ_1 < gamma_*(1-δ/theta)^d for all theta in [5/8,1]; theta_1 = theta-δ >= 1/2. Let 2c_0 = 1 - 1/γ_1 and choose β = β(gamma_*) in (0,1/4] with 1-(1-2β)^d <= c_0. Let ξ > 0 be the smaller of c_1δ and c_2δβ. Let ℓ = R/⌈R^{3/4}⌉, so R/ℓ is an integer and ℓ ~ R^{1/4}. Let c_5 > 0 be a small constant (depending on gamma_*, chosen below) and K_0 = ⌈c_5 (r/ℓ)^d⌉, r = r_R.

*Poisson points.* Let P' be the law of a Poisson process on 𝕋_R with mean number m_+. Given that it has m_+ points it is the law of S_+, and this has probability >= 1/(3 sqrt(m_+)). So P(E) <= 3 sqrt(m_+) P'(E) for every event E.

*Few bad cubes.* Call Q(a,ℓ), a in G_ℓ, *bad* if it contains more than p_ℓ(theta_1)/γ_1 points or λ_min^{ℓ,theta_1}(S_+ ∩ Q(a,ℓ)) < e^{-ξℓ}. Under P' the number of points in the cube is Poisson with mean m_+(ℓ/R)^d <= (1+o(1)) theta^d|Omega|ℓ^d/gamma_*, which is smaller than (1-c)p_ℓ(theta_1)/γ_1 with c = c(gamma_*) > 0. So the first alternative has probability at most e^{-cℓ^d}. A cube without points is not bad, because λ_min(∅) = +∞. Given their number, if it is positive, the points are iid in 𝕋_ℓ. So Proposition 9 (with γ_1 for gamma_*) gives P'(Q(a,ℓ) bad) <= 2ℓ^{-1/2}. G_ℓ splits into 4^d classes such that the cubes of a class are disjoint, hence independent under P'; each class has N_1 = (R/ℓ)^d cubes. If there are at least K_0 bad cubes, some class has at least K' = K_0/4^d, and this has P'-probability at most

4^d (e N_1·2ℓ^{-1/2}/K')^{K'} <= 4^d (C(gamma_*) (log R)^{2d} R^{-1/8})^{K'} <= exp(-R^{1.3}),

because K' >= c(gamma_*)(r/ℓ)^d >= c(gamma_*) R^{3d/4}(log R)^{-3d} >= R^{1.4} for d >= 2 and large R (3d/4 >= 1.5).

*Few points in bad cubes.* The union of K_0 given cubes of side ℓ has a P'-number of points with mean at most 2c_5|Omega|r^d =: μ' (for large R), and more than 4μ' points with probability at most e^{-μ'}. There are at most (4R/ℓ)^{dK_0} <= e^{C K_0 log R} choices, and K_0 log R <= C r^d ℓ^{-d} log R is much smaller than r^d. So, except with P'-probability e^{-c(gamma_*) r^d}, any K_0 cubes contain together at most 4μ' points. Here r^d >= R^d(log R)^{-3d} >= R^{1.5} for large R.

*Conclusion.* Outside these events, whose P-probability is at most exp(-R^{1.2}), let J be the set of points of S_+ in bad cubes and S' = S_+\J. Then |J| <= 8c_5|Omega|r^d. All cubes Q(a,ℓ) are (ξ,theta_1)-good for S' (bad ones are empty now). Lemma 10 gives λ_min^{R,theta}(S') >= e^{-2ξℓ}. Let Q be a cube of the partition of section 5. It contains at least ½(r/ℓ)^d disjoint cubes Q(a,ℓ), a in G_ℓ. For each of them S' has at most p_ℓ(theta_1)/γ_1 points in Q(a,ℓ), so by (F2) the mean of W^{ℓ,theta_1}_{S'∩Q(a,ℓ)} over 𝕋_ℓ is at least 2c_0. As W <= 1, the integral over Q(a,(1-2β)ℓ) is at least (2c_0 - c_0)ℓ^d. By Corollary 12 (ii), ∫_{Q(a,ℓ)} W^{R,theta}_{S'} >= (c c_0 - e^{-4ξℓ})ℓ^d, so ∫_Q W^{R,theta}_{S'} >= c' r^d with c' = c'(gamma_*) > 0. By (F2), ∫_Q W^{R,theta}_{S_+} >= c'r^d - R^d|J|/p_R(theta) >= c' r^d - C c_5 r^d >= ½ c' r^d, if c_5 is chosen small. So sup_Q W^{R,theta}_{S_+} >= c'/2 > e^{-r}, and Q is not dead. ∎

**Corollary 14.** Let theta in [3/4,1], ε in (0,ε_0(gamma_*)], 0 < q < d/2, ζ, κ, B > 0, and let S_+ = S ∪ {y} be iid with at most p_R(theta)/gamma_* points. For R >= R_0(gamma_*,ε,q,ζ,κ,B):
(i) with probability at least 1 - e^{-BR} there is J ⊂ S, |J| <= κR/log R, with W^{R,theta-ε}_{S\J}(y) >= e^{-ζR};
(ii) P(W^{R,theta}_S(y) < s) <= C_q (s e^{(ζ+3κ)R})^q + e^{-BR} for all s in (0,1).

*Proof.* Choose ε_0 <= 1/8 such that |S_+| <= p_R(theta-ε)/gamma', gamma' = (1+gamma_*)/2, for ε <= ε_0 and R large. Use Proposition 7 and Corollary 8 (with B+1) and Proposition 13 in the band theta-ε >= 5/8. ∎

## 10. Reduction to a local problem, uniformly in R

**Proposition 15.** There is c_3 > 0 such that the following holds for ε in (0,ε_1(gamma_*)] and ξ = c_3ε. Let ℓ >= ℓ_0(gamma_*,ε), R/ℓ a positive integer, and S iid with at most p_R(1)/gamma_* points. There is a random S' ⊂ S, a function of S, such that λ_min^{R,1}(S') >= e^{-2ξℓ}, every cube of side ℓ has at most Cℓ^d points of S', and E|S\S'| <= R^d e^{-ξℓ/9}.

*Proof.* Let theta_1 = 1-ε, and c_3 <= min(c_1, c_2/2). Choose γ_1 = (1+gamma_*)/2 and ε_1 so small that gamma_*(1-ε_1)^d > γ_1. Call Q(a,ℓ), a in G_ℓ, bad if it has more than p_ℓ(theta_1)/γ_1 points of S or λ_min^{ℓ,theta_1}(S∩Q(a,ℓ)) < e^{-ξℓ}. The number of points in the cube is binomial with mean at most (1-c(gamma_*))p_ℓ(theta_1)/γ_1, so the first alternative has probability at most e^{-c(gamma_*)ℓ^d} <= e^{-ξℓ} for ℓ large (d >= 2). A cube without points is not bad, because λ_min(∅) = +∞. Given their number, if it is positive, the points are iid. By (F3) and Corollary 14 (ii) on 𝕋_ℓ (band theta_1, q = 1/2, ζ = κ = ξ/16, B = 1+ξ) the second alternative has probability at most Cℓ^d( C (Cℓ^d e^{-ξℓ}e^{ξℓ/4})^{1/2} + e^{-(1+ξ)ℓ}) <= ½e^{-ξℓ/4}, ℓ large. So P(bad) <= e^{-ξℓ/4}. Let S' be S without the points in bad cubes. Then all cubes are (ξ,theta_1)-good for S', and Lemma 10 applies with theta_2 = 1. By Cauchy-Schwarz E|S\S'| <= (4R/ℓ)^d·Cℓ^d·e^{-ξℓ/8} <= R^d e^{-ξℓ/9}. ∎

**Corollary 16.** In the situation of Proposition 15 let y be uniform and independent of S. With probability at least 1 - e^{-ξℓ/20},

W^{R,1}_S(y) >= (1-Cε) W^{ℓ,1-ε}_{S∩Q(y,ℓ)}(y) - e^{-ξℓ/20}.

*Proof.* By Corollary 12 (i) with theta_1 = 1-ε, theta_2 = 1 and ℓ >= 1/ε, W^{R,1}_{S'}(y) >= (1-Cε)W^{ℓ,1-ε}_{S∩Q(y,ℓ)}(y) - 4e^{-4ξℓ}. By (F2), E[W_{S'}(y) - W_S(y)] <= E|S\S'|/p_R(1) <= Ce^{-ξℓ/9}. By Markov's inequality W_{S'}(y)-W_S(y) <= ½e^{-ξℓ/20} except with probability Ce^{-ξℓ/9+ξℓ/20} <= e^{-ξℓ/20}. ∎

**Choice of ℓ.** For given H >= 1 and t >= e with H log t <= R put ℓ = R/⌊R/(H log t)⌋; then H log t <= ℓ <= 2H log t and R/ℓ is an integer.

**Proposition 17.** Let 0 < q' < min(d/2,2). There are C, t_0, c > 0 depending on d, Omega, gamma_*, q' such that for S_+ = S ∪ {y} iid with at most p_R(1)/gamma_* points and t_0 <= t <= e^{cR}, P(W^{R,1}_S(y) < 1/t) <= C t^{-q'}.

*Proof.* Let q in (q',min(d/2,2)), ε = ε(gamma_*) fixed with 1-Cε >= 1/2, ξ = c_3ε, H = 40/ξ, ℓ as above. Then e^{-ξℓ/20} <= t^{-2}. By Corollary 16, P(W_S(y) < 1/t) <= t^{-2} + P(W^{ℓ,1-ε}_{S∩Q(y,ℓ)}(y) < 4/t). The number of points of S∩Q(y,ℓ) is at most p_ℓ(1-ε)/γ_1 - 1 except with probability e^{-cℓ^d} <= t^{-2}, and given their number these points and y are iid in 𝕋_ℓ (translate y to a uniform point). By Corollary 14 (ii) with ζ, κ so small that (ζ+3κ)·2Hq <= q-q' and B = 2/H, the last probability is at most C(4t^{-1}t^{(q-q')/q})^q + t^{-2}. ∎

## 11. The infinite system

Let ρ = |Omega|/gamma and Λ the Poisson process of intensity ρ on R^d. H is the space of `target.md`, with kernel κ(x-x'), κ(x) = |Omega|^{-1}∫_Omega e^{2 pi i w.x}dw, κ(0) = 1. For r > 0 let w^{(r)} = sup{|g(0)|² : g in H, ||g|| <= 1, g = 0 on Λ∩B(0,r)}. The closed subspaces {g : g = 0 on Λ∩B(0,r)} decrease to {g : g = 0 on Λ}, so their orthogonal projections converge strongly and w^{(r)} decreases to w_gamma as r -> ∞.

Let R -> ∞, p/n -> gamma, S_n = {u_1,...,u_n}, S = {u_1,...,u_{n-1}}, y = u_n. For large R, n <= p_R(1)/gamma_* with gamma_* = (1+gamma)/2. Let W^{(r)}(y) = W^{R,1}_{S∩B(y,r)}(y) >= W^{R,1}_S(y).

(11.1) For fixed r the law of W^{(r)}(y) tends to the law of w^{(r)}. Indeed, the points of S-y in B(0,r) converge in total variation to Λ∩B(0,r); the kernels k_R of H_{R,1} converge to κ with all derivatives, locally uniformly; W^{(r)}(y) is 1 - b*A^{-1}b with entries of the kernel; and the matrix A of κ at different points is nonsingular (exponentials with different exponents are linearly independent on Omega).

**Lemma 18.** E w_gamma = 1 - 1/gamma for every gamma > 1 (d >= 2).

*Proof.* (F2) gives E W_S(y) = 1-(n-1)/p -> 1-1/gamma, and W^{(r)}(y) >= W_S(y). So E w^{(r)} >= 1-1/gamma for all r, and E w_gamma >= 1-1/gamma by dominated convergence. For the other inequality let gamma' > 1 be given and ε > 0 small, gamma = gamma'(1-ε)^{-d}. Consider the system with ratio gamma. For ℓ with R/ℓ an integer, ℓ in [L,2L], and S' from Proposition 15 (gamma_* = (1+gamma')/2), let f be extremal for the value at y among the functions of the space H for the body (1-ε)Omega that vanish at the points u of S with |u-y|_∞ < ℓ/2; let its norm be 1 and its value at y be the square root of w~. In Lemma 11 (theta_1 = 1-ε, theta_2 = 1, β = 1/2) ∫|f g(.-y)|² <= ∫|f|² = 1/((1-ε)^d|Omega|), so ||F|| <= 1+Cε+C/R+e^{-4ξℓ}. As in Corollary 16, E W_S(y) >= (1-Cε)E w~ - 3e^{-ξℓ/20}. Now w~ is at least the squared extremal value at y of the functions vanishing on S∩B(y,2 sqrt(d) L). So letting R -> ∞ as in (11.1), and then L -> ∞, we get 1-1/gamma >= (1-Cε) E w*, where w* is w for the body (1-ε)Omega and intensity |Omega|/gamma. Scaling R^d by the factor 1-ε shows that w* has the law of w_{gamma(1-ε)^d} = w_{gamma'}. So E w_{gamma'} <= (1-(1-ε)^d/gamma')/(1-Cε). Let ε -> 0. ∎

Consequently, with Δ_r := W^{(r)}(y) - W_S(y) >= 0,

**(11.2)** lim_{R→∞} E Δ_r = E w^{(r)} - (1-1/gamma), and this tends to 0 as r -> ∞.

## 12. Proof of part (c)

Let d >= 3. Take q' in (1, min(d/2,2)) in Proposition 17. By (1.1), V = (n/p)·(1/n)Σ_j X_j, and every X_j has the law of 1/W_S(y).

*Truncation.* For T >= t_0, E(min(X_j,n²)-T)_+ = ∫_{min(T,n²)}^{n²}P(X_j>t)dt <= C T^{1-q'} (if T >= n², the expectation and the integral are both 0), and P(max_j X_j > n²) <= C n^{1-2q'} -> 0 (n² <= e^{cR} for R large).

*Bounded part.* Let φ_T(w) = min(1/w,T), which is Lipschitz with constant T². By (11.2), E|φ_T(W_S(y)) - φ_T(W^{(r)}(y))| <= T² E Δ_r is small for R large, r large. For fixed r let W_j^{(r)} be W^{(r)} at the node u_j. The mean of φ_T(W_j^{(r)}) tends to Eφ_T(w^{(r)}). For j ≠ j' the nodes u_j, u_{j'} have distance > 2r with probability -> 1, and then the point configurations in the balls of radius r around them are, jointly, asymptotically two independent Poisson processes (total variation). So the variance of (1/n)Σ_jφ_T(W_j^{(r)}) tends to 0. Letting r -> ∞ we get (1/n)Σ_j min(X_j,T) -> Eφ_T(w_gamma) in probability, for every T.

*Limit.* The limits Eφ_T(w_gamma) are bounded by t_0 + ∫_{t_0}^∞ C t^{-q'}dt, so E[1/w_gamma] < ∞ by monotone convergence. Letting T -> ∞ and using the truncation bound, V -> v = (1/gamma)E[1/w_gamma] in probability. Clearly v >= 1/gamma > 0.

*Properties of v.* Let gamma < gamma'. Independent thinning of Λ_gamma with retention probability gamma/gamma' gives a version Λ_{gamma'} ⊂ Λ_gamma, so w_{gamma'} >= w_gamma and gamma'v(gamma') <= gamma v(gamma). Hence v(gamma') <= (gamma/gamma')v(gamma) < v(gamma). By Jensen's inequality and Lemma 18, v >= (1/gamma)/E w_gamma = 1/(gamma-1). Finally, 0 <= 1-w_gamma has mean 1/gamma, so w_gamma -> 1 in probability as gamma -> ∞. In a coupling by thinning, 1/w_gamma <= 1/w_2 for gamma >= 2, and E[1/w_2] < ∞. By dominated convergence gamma v(gamma) = E[1/w_gamma] -> 1. ∎

## 13. Pairs of points in the plane

From here to section 15, d = 2. For a finite T ⊂ 𝕋_R, y in 𝕋_R\T and u in R² let

q_{T,y}(u) = sup{|u.∇f(y)|² : f in H_{R,theta}, ||f|| <= 1, f = 0 on T ∪ {y}}.

Let D_u in H_{R,theta} represent f -> u.∇f(y), and P be the orthogonal projection onto V_{T∪{y}}. Then q_{T,y}(u) = ||P D_u||². The kernel is real, so D_u and P D_u are real functions, inner products of real functions are real, and u -> D_u is linear; so q_{T,y} is a real positive semidefinite quadratic form. Its matrix is denoted by the same letter. The supremum is attained by a real function f with u.∇f(y) = q(u)^{1/2} (if q(u) = 0 take f = 0). We have q <= C|u|². The same holds in the infinite system, with q^{(r)} for the points of Λ∩B(0,r) and y = 0; q^{(r)} decreases to q_gamma (strong convergence of projections onto decreasing subspaces).

**Lemma 19 (planar factors).** Let theta_1 = theta-ε >= 1/4, ε in (0,1/8], M >= 1 an integer, ℓ >= C M/ε. Let T ⊂ 𝕋_ℓ be finite, y not in T, J ⊂ T with |J| <= M, and let f in H_{ℓ,theta_1} vanish on T\J, ||f|| <= 1. Let z_1,...,z_k be the vectors x-y (shortest lifts) of the points x in J with |x-y| < 1, |z_1| <= ... <= |z_k|; let φ_{ij} be the angle between z_i and z_j; put z_{k+1} := 1 as a number and sin φ := 1 if an index exceeds k. For i < j let m_{ij} = |z_i| max(|sin φ_{ij}|, |z_j|). Let υ_0 = cε/M. Then

W^{ℓ,theta}_T(y) >= υ_0^{4M+8} |f(y)|² Π_{i odd, i<=k} m_{i,i+1}²,

(det q^{ℓ,theta}_{T,y})^{1/2} >= υ_0^{4M+8} |f(y)|² |z_1| Π_{i even, i<=k} m_{i,i+1}² (with |z_1| := 1 if k = 0).

*Proof.* Let υ = ⌊ε r_0 ℓ/(2(M+2))⌋/ℓ > 0, so cε/M <= υ <= ε r_0/(2(M+2)). We may assume that υ is smaller than any given constant c_4(d,Omega), by replacing r_0 by a smaller number. For b in 𝕋_ℓ put Ψ_b(u) = (e^{2 pi iυ(u-b)_1}-1, e^{2 pi iυ(u-b)_2}-1)/(2 pi iυ). For u-b = z with |z| <= 2 (shortest lift), Ψ_b(u) = (z_1E(υz_1), z_2E(υz_2)) with |E(s)-1| <= pi|s|; here z_1, z_2 are the coordinates of z. So ½|z| <= |Ψ_b(u)| <= 2|z|, and DΨ_b(b) is the identity. Each coordinate of υΨ_b is at most 1/pi in modulus, so |ν.υΨ_b| <= 1 for vectors ν in C² with |ν| <= 1. Write v∧v' = v_1v'_2 - v_2v'_1. A linear combination of the coordinates of Ψ_b has frequencies 0, υe_1, υe_2, all in (ε/(2(M+2)))Omega.

*One point.* For x with |x-y| < 1, h_x(u) = υ (conj Ψ_x(y)/|Ψ_x(y)|).Ψ_x(u) vanishes at x, |h_x| <= 1, |h_x(y)| >= ½υ|x-y|.

*Two points.* Let x, x' have z = x-y, z' = x'-y, |z| <= |z'| < 1, with angle φ. Suppose |sin φ| >= |z'|. Let h(u) = υ Ψ_x(u)∧Ψ_x(x')/|Ψ_x(x')|. It vanishes at x and x', |h| <= 1. With v = y-x = -z and v' = x'-x = z'-z we have v∧v' = -z∧z', |v'| <= 2|z'|, and |Ψ_x(y)∧Ψ_x(x') - v∧v'| <= Cυ|v||v'|(|v|+|v'|) <= Cυ|z||v'||z'|. So |h(y)| >= υ( |z||z'||sin φ| - Cυ|z||v'||z'| )/(2|v'|) >= υ|z|( |sin φ|/4 - Cυ|z'| ) >= υ|z||sin φ|/8 if υ is small. If |sin φ| < |z'|, use h_xh_{x'} with |h_xh_{x'}(y)| >= ¼υ²|z||z'|. In both cases we have a product h of at most two factors, vanishing at x and x', with |h| <= 1 and |h(y)| >= (υ²/8) m, m = |z|max(|sin φ|,|z'|).

*Distant points.* For x in J with |x-y| >= 1 use the factor h_x/2, where h_x is the function h_j of the proof of Lemma 6 for j = x, with R replaced by ℓ and M by 2(M+2). It vanishes at x, |h_x/2| <= 1, and its frequencies lie in (ε/(2(M+2)))Omega. Its value at y is a complex number and need not be positive (it is -1 if y-x = (ℓ/2,0) and the integer a of that proof is 1). Its modulus satisfies |h_x(y)/2| >= ½·(cε/(2(M+2)))·min(1,|x-y|) >= cε/M with a smaller c, by the lower bound for |h_j(y)| in that proof and M+2 <= 3M. Only this modulus is needed: for the product F of the first claim and the product G of the second claim, |F(y)| and |G(y)| are |f(y)| times the product of the moduli of the values at y of the other factors.

*First claim.* Let F be f times the two-point factors for the pairs (1,2),(3,4),..., the one-point factor for the last point if k is odd, and the factors of the distant points. There are at most M factors, so F in H_{ℓ,theta}, F = 0 on T, ||F||² <= p_ℓ(theta)/p_ℓ(theta_1) <= C, which gives the first claim (a one-point factor is >= ½υ|z_k| = ½υ m_{k,k+1}).

*Second claim.* Let k >= 1, x_1 = y+z_1, and G the product of f, of the two-point factors for (2,3),(4,5),..., of the one-point factor of the last point if k is even, and of the factors of the distant points. Let ν = Ψ_y(x_1)/|Ψ_y(x_1)|, ẑ = z_1/|z_1|; |ν-ẑ| <= Cυ. Put F_A = G·υΨ_y∧ν and F_B = G·(υ ẑ.Ψ_y)·h_{x_1}. Both vanish on T∪{y}, lie in H_{ℓ,theta} (at most M+2 factors) and have norm <= C. Since the factor containing Ψ_y vanishes at y, u.∇F_A(y) = G(y)υ u∧ν and u.∇F_B(y) = G(y)υ (u.ẑ)h_{x_1}(y) with |h_{x_1}(y)| >= ½υ|z_1|. So, for real u, q(u) >= cυ²|G(y)|²( (u∧Re ν)² + ¼υ²|z_1|²(u.ẑ)² ), and the determinant of the form in the bracket is ¼υ²|z_1|²(Re ν.ẑ)² >= υ²|z_1|²/16. So (det q)^{1/2} >= cυ³|G(y)|²|z_1|, which gives the claim after decreasing the constant in υ_0. If k = 0, use F = G υ û.Ψ_y, û = u/|u|, which gives q(u) >= cυ²|G(y)|²|u|². ∎

**Lemma 20 (moments).** Let T be a set of m <= C_0ℓ² iid points in 𝕋_ℓ, ℓ >= 2, y fixed. For J ⊂ T let z_i, m_{ij} be as in Lemma 19. Let ω = 1/16 and p_1 = 1+ω-ω² . Then

(i) E Σ_J |z_1|^{2ω} Π_{i odd, i<=k} m_{i,i+1}^{-2p_1} <= C(C_0), sum over nonempty J ⊂ T∩B(y,1);
(ii) E Σ_J |z_1|^{-9/8} Π_{i even, i<=k} m_{i,i+1}^{-9/4} <= C(C_0), sum over all J ⊂ T∩B(y,1) (the term of J = ∅ is 1).

*Proof.* For k given points of T, the probability that all are in B(y,1) is (pi/ℓ²)^k, and then z_1,...,z_k is the ordering of k independent uniform points of the unit disc. Given the lengths, the angles between z_i and z_{i+1} for disjoint pairs (i,i+1) are independent and uniform. For s in [1,9/8] and x in (0,1], the mean of max(|sin φ|,x)^{-2s} over uniform φ is at most Cx^{-(2s-1)}; this is used with s = p_1 in (i) and s = 9/8 in (ii). So (i): the conditional mean is at most C^k E[ |z_1|^{2ω} Π_{i odd}|z_i|^{-2p_1} Π_{i even}|z_i|^{-(2p_1-1)} ]. For odd i >= 3 use |z_i|^{-1/2} <= |z_{i-1}|^{-1/2}. Then the exponents are at most: 2p_1-2ω = 2-2ω² for i = 1, 2p_1-½ < 7/4 for i >= 2. All are <= 2-2ω² < 2. So the conditional mean is at most C^k E Π|z_i|^{-(2-2ω²)} <= C^k, as this product does not depend on the order. (ii) Similarly, the exponents are 9/8 for i = 1, 9/4 for even i, 9/4-1 for odd i >= 3; with |z_i|^{-1/2} <= |z_{i-1}|^{-1/2} for even i they are at most 9/8+1/2, 9/4-1/2, 9/4-1+1/2, all <= 7/4 < 2. In both cases the sum over J is at most Σ_k binom(m,k)(pi/ℓ²)^kC^k <= e^{C C_0}. ∎

**Proposition 21.** Let ω = 1/16. There are C, t_0, c, depending on Omega and gamma_*, such that for S_+ = S ∪ {y} iid with at most p_R(1)/gamma_* points:
(i) P( W^{R,1}_S(y) < 1/t and |x-y| >= t^{-1/2+ω} for all x in S ) <= C t^{-1-1/512} for t_0 <= t <= e^{cR};
(ii) P( (det q^{R,1}_{S,y})^{-1/2} > h ) <= C h^{-17/16} for t_0 <= h <= e^{cR}.

*Proof.* Fix ε = ε(gamma_*) small, ξ = c_3ε.

(i) Let H = 40/ξ and ℓ as in section 10. As in the proof of Proposition 17, up to probability 3t^{-2} it suffices to bound the probability that W^{ℓ,1-ε}_T(y) < 4/t, T = S∩Q(y,ℓ), |T| <= p_ℓ(1-ε)/γ_1 - 1, and |x-y| >= a := t^{-1/2+ω} on T. By Corollary 14 (i) on 𝕋_ℓ (band theta = 1-ε, B = 2/H; ζ, κ > 0 small, chosen below), up to probability t^{-2} there are J ⊂ T, |J| <= M = ⌊κℓ/log ℓ⌋ and f in H_{ℓ,1-2ε} vanishing on T\J with ||f|| = 1, |f(y)|² >= e^{-ζℓ}. For large ℓ, υ_0^{-(4M+8)} <= e^{5κℓ}. By Lemma 19, Y := Π_{i odd}m_{i,i+1}^{-2} >= ¼ t e^{-(ζ+5κ)ℓ} >= ¼ t^{1-ϑ} with ϑ = 2H(ζ+5κ). For large t this excludes k = 0. Since |z_1| >= a, the probability is at most E Σ_J (4Y t^{-1+ϑ})^{p_1}(|z_1|/a)^{2ω} <= C t^{-p_1(1-ϑ)+ω(1-2ω)} = C t^{-1-ω²+p_1ϑ} by Lemma 20 (i). (J in the sum stands for J∩B(y,1).) Here ω² = 1/256; choose ζ, κ with p_1ϑ <= 1/512.

(ii) Let H = 400/ξ, ℓ = R/⌊R/(H log h)⌋, η_0 = e^{-ξℓ/40} <= h^{-10}. Let S' be as in Proposition 15. Let (ψ_i) be an orthonormal basis of the orthogonal complement of V_S in V_{S'} (band 1) and a(y) = Σ_i(|ψ_i(y)|²+|∇ψ_i(y)|²). By Bernstein's inequality in L²(𝕋_R), R^{-d}∫a <= C|S\S'|/p_R(1), so E a(y) <= Ce^{-ξℓ/9} and P(a(y) > η_0²) <= Cη_0² <= Ch^{-20}. By Proposition 17 with q' = 3/4, P(W_S(y) < h^{-4}) <= Ch^{-3}. Outside these events let u be a unit vector and T = S∩Q(y,ℓ). Let f in H_{ℓ,1-ε} be real and extremal for q^ℓ(u) := q^{ℓ,1-ε}_{T,y}(u). Lemma 11 (β = 1/2, and the norm bound in the proof of Corollary 12) gives F_1 in V_{S'}, ||F_1|| <= 2, |F_1(y)| <= η_0, |u.∇F_1(y) - q^ℓ(u)^{1/2}| <= η_0. Let F_2 = F_1 - Σ_i<F_1,ψ_i>ψ_i in V_S; by Cauchy-Schwarz the value and the gradient at y change by at most 2η_0 each. Let φ in V_S, ||φ|| = 1, φ(y) = W_S(y)^{1/2} >= h^{-2}, and F_3 = F_2 - (F_2(y)/φ(y))φ. Then F_3 = 0 on S∪{y}, ||F_3|| <= 3 and |u.∇F_3(y)| >= q^ℓ(u)^{1/2} - Cη_0h² >= q^ℓ(u)^{1/2} - h^{-5} (h large). So

q^{R,1}_{S,y}(u)^{1/2} >= (q^ℓ(u)^{1/2} - h^{-5})/3 for all unit vectors u.

If (det q^ℓ)^{1/2} >= 36/h, then the smallest eigenvalue of q^ℓ is at least c h^{-2}, so h^{-5} <= ½ q^ℓ(u)^{1/2} for h large, q_{S,y} >= q^ℓ/36 and (det q_{S,y})^{1/2} >= 1/h. So P((det q_{S,y})^{-1/2} > h) <= Ch^{-3} + P((det q^ℓ)^{-1/2} > h/36). For the last term use, up to probability h^{-2}, Corollary 14 (i) and Lemma 19 as in (i): |z_1|^{-1}Π_{i even}m_{i,i+1}^{-2} >= (h/36) e^{-(ζ+5κ)ℓ} for some J. By Lemma 20 (ii) and Markov's inequality with exponent 9/8 this has probability at most C(h e^{-(ζ+5κ)ℓ})^{-9/8} <= Ch^{-17/16}, if ζ, κ are small. ∎

**Lemma 22.** Let R -> ∞, p/n -> gamma, and S_+ = S∪{y} iid with n-1 points in all (so S has n-2). Then q_{S,y} := q^{R,1}_{S,y} converges in law to q_gamma. Moreover E[(det q_gamma)^{-1/2}] < ∞, and for every sequence H_R -> ∞ with H_R <= n, E[min((det q_{S,y})^{-1/2}, H_R)] -> E[(det q_gamma)^{-1/2}].

*Proof.* Let q^{(r)}_{S,y} be the form for the points of S∩B(y,r). As in (11.1), it converges in law to q^{(r)} for R -> ∞, and q^{(r)} -> q_gamma for r -> ∞. So for the first claim it suffices that E trace(q^{(r)}_{S,y} - q_{S,y}) is small for R large, then r large. Let (ψ_i) be an orthonormal basis of the complement of V_{S∪{y}} in V_{(S∩B(y,r))∪{y}}. The trace is Σ_i|∇ψ_i(y)|². Let Θ be a Schwartz function whose Fourier transform is 1 on Omega. Then ψ_i = ψ_i*Θ on R^d, and Cauchy-Schwarz gives |∇ψ_i(y)|² <= ∫_{R²}|ψ_i(u)|²g_1(u-y)du with g_1(u) = C(1+|u|)^{-5}. Σ_i|ψ_i(u)|² = W_{(S∩B(y,r))∪{y}}(u) - W_{S∪{y}}(u) is at most 1, and for |u-y| <= r/2 it is at most Δ(u) := W_{S_+∩B(u,r/2)}(u) - W_{S_+}(u). So the trace is at most C/r + ∫_{𝕋_R}Δ(u) g_R(u-y)du, g_R the periodisation of g_1. By exchangeability the expectation of the integral is (n-1)^{-1} E∫Δ(u)Σ_{x in S_+}g_R(u-x)du <= C (E Δ(u)²)^{1/2}(E(Σ_xg_R(u-x))²)^{1/2} for a uniform point u independent of S_+; the second factor is bounded, and E Δ(u)² <= E Δ(u) -> E w^{(r/2)} - (1-1/gamma) as R -> ∞, which is small for large r by (11.2).

For the second claim, by Proposition 21 (ii), E[min((det q_{S,y})^{-1/2},H_R) - h]_+ <= C h^{-1/16} for t_0 <= h <= H_R. The function min((det q)^{-1/2},h) is bounded and continuous on positive semidefinite matrices. So E min((det q_{S,y})^{-1/2},h) -> E min((det q_gamma)^{-1/2},h) for every h. These are bounded uniformly in h, and h -> ∞ gives the claims. ∎

## 14. The tail of X_j for d = 2

Put K_* = pi ρ E[(det q_gamma)^{-1/2}] in (0,∞), ρ = |Omega|/gamma. (It is positive because q_gamma is bounded.) Let S_n, S, y be as in section 11 (S has n-1 points, y is the n-th node).

**Proposition 23.** (i) There are C, t_0, depending on Omega and on the fixed number gamma, with P(W_S(y) < 1/t) <= C/t for t_0 <= t <= n² and R large.
(ii) limsup t P(W_S(y) < 1/t) <= K_*, for R -> ∞ and t -> ∞ with t <= n².
(iii) For every r >= 2, liminf t P(W^{(r)}(y) < 1/t) >= K_r := pi ρ E[(det q^{(r-1)})^{-1/2}], for R -> ∞ and t -> ∞ with t <= n; and K_r -> K_* as r -> ∞.

*Proof.* (i), (ii). Let ω = 1/16, a = t^{-1/2+ω}. By Proposition 21 (i) it remains to bound the probability that W_S(y) < 1/t and |x-y| < a for some x in S. It is at most (n-1) times the probability of this for x = u_1. Let S'' = S\{u_1}, y = u_1+z. Given |z| < a, z is uniform in the disc and independent of S''∪{u_1}. Taking the extremal f for q(z), q := q_{S'',u_1}, Taylor's formula gives W_S(y)^{1/2} >= q(z)^{1/2} - C|z|². So W_S(y) < 1/t implies q(z)^{1/2} < t^{-1/2}(1+Ct^{-1/2+2ω}). The set of such z has area at most min(pi a², (1+o(1))pi t^{-1}(det q)^{-1/2}). So the probability is at most

(n-1)R^{-2}(1+o(1)) pi t^{-1} E min((det q)^{-1/2}, t^{2ω}),

where o(1) refers to t -> ∞. As t^{2ω} <= n^{1/4} <= n, Lemma 22 (S''∪{u_1} has n-1 points) shows that the expectation tends to E(det q_gamma)^{-1/2} when R, t -> ∞, and is bounded for t >= t_0. And n/R² -> ρ.

(iii) Fix r and A >= 1. For t large let N be the number of x in S with |x-y| <= At^{-1/2} and W^{(r)}(y) < 1/t. Then P(W^{(r)}(y)<1/t) >= E[1_{N>=1}] >= E N - E N(N-1), and E N(N-1) <= n²(pi A²/(tR²))² <= C_A t^{-2}. With S'', u_1, z as before, S∩B(y,r) contains u_1 and S''∩B(u_1,r-1). For functions f of norm 1 vanishing there, |f(y)| <= q'(z)^{1/2} + C|z|², q' := the form at u_1 for the points of S''∩B(u_1,r-1). So with z = t^{-1/2}x,

E N >= (n-1)R^{-2}t^{-1} ∫_{|x|<=A} P(q'(x)^{1/2} < 1 - CA²t^{-1/2}) dx.

q' converges in law to q^{(r-1)}, so the lower limit of t E N is at least ρ∫_{|x|<=A}P(q^{(r-1)}(x) < 1)dx. For A -> ∞ this tends to ρE|{x : q^{(r-1)}(x)<1}| = K_r. (E(det q^{(r-1)})^{-1/2} <= E(det q_gamma)^{-1/2} < ∞.) As q^{(r)} decreases to q_gamma, monotone convergence gives K_r -> K_*. ∎

## 15. Proof of part (b)

Let 0 < ω < 1/4, T = n^{1-ω}, X_j^{(r)} = 1/W^{(r)} at the node u_j. So X_j >= X_j^{(r)}.

*Lower bound.* Let Y_j = min(X_j^{(r)},T). By Proposition 23 (iii), E Y_j >= ∫_{t_1}^T P(X_j^{(r)}>t)dt >= (K_r - o(1))(1-ω)log n. Also E Y_j² <= 2∫_0^T tP(X_j>t)dt <= CT and E Y_j <= C log n.

Covariances. Let j ≠ j'. If |u_j-u_{j'}| <= 2r, let N_j be the number of other nodes at distance <= 2r from u_j. Then Σ_{j'≠j}E[Y_jY_{j'}1_{|u_j-u_{j'}|<=2r}] <= by symmetry E[Y_j²N_j] <= (log n)²E Y_j² + T²E[N_j1_{N_j>(log n)²}] <= CT(log n)² + o(1). If |u_j-u_{j'}| > 2r, the balls B, B' of radius r around them are disjoint. Let π = pi r²/R² <= C_r/n and N' = n-2. The numbers (b,b') of the other nodes in B, B' are multinomial; their joint probability divided by the product of the two binomial probabilities is

[(N'-b)!(N'-b')!/(N'!(N'-b-b')!)]·(1-2π)^{N'-b-b'}(1-π)^{-(2N'-b-b')} <= (1-π)^{-(b+b')},

since the first factor is <= 1 and 1-2π <= (1-π)². Given the numbers, positions are independent and uniform. (1-π)^{-(b+b')} is at most C_r always, and at most 1+C_rn^{-1/2} if b+b' <= n^{1/2}; the event b+b' > n^{1/2} has probability smaller than any power of n. Y_j is nondecreasing in the point set, so with N' other nodes its mean is at most E Y_j. So E[Y_jY_{j'}1_{|u_j-u_{j'}|>2r}] <= (1+C_rn^{-1/2})(E Y_j)² + O(n^{-1}). Altogether

Var(Σ_jY_j) <= C n T(log n)² + C_r n²·n^{-1/2}(log n)² + O(n) = o(n²).

By Chebyshev's inequality, with probability -> 1, Σ_jX_j >= Σ_jmin(X_j,T) >= Σ_jY_j >= (K_r-o(1))(1-ω) n log n.

*Upper bound.* By Proposition 23 (i),(ii), E min(X_j,T) <= t_1 + ∫_{t_1}^TP(X_j>t)dt <= (K_*+o(1))(1-ω)log n (first R -> ∞, then t_1 -> ∞). Let Z = Σ_jmin(X_j,T)/(n log n). Then limsup E Z <= K_*(1-ω), and Z >= K_*(1-ω) - η with probability -> 1 for every η > 0 (take r large). So with b = K_*(1-ω)-η, E(Z-b)_+ = E Z - b + E(b-Z)_+ has upper limit at most η. Hence Z -> K_*(1-ω) in probability. Next, P(max_jX_j > n^{1+ω}) <= n·Cn^{-1-ω} -> 0, and

E Σ_j(min(X_j,n^{1+ω})-T)_+ <= n∫_T^{n^{1+ω}}(C/t)dt = 2Cω n log n.

As ω > 0 is arbitrary, Σ_jX_j/(n log n) -> K_* in probability, and by (1.1) V/log n -> c := K_*/gamma = (pi|Omega|/gamma²)E[(det q_gamma)^{-1/2}].

*Properties of c.* Without the conditions g(0) = 0 and g = 0 on Λ the supremum of |u.∇g(0)|² over ||g|| <= 1 is |Omega|^{-1}∫_Omega(2 pi u.w)²dw = 4 pi² u^TMu. So q_gamma <= 4 pi²M, (det q_gamma)^{-1/2} >= (4 pi²)^{-1}(det M)^{-1/2}, and c >= |Omega|/(4 pi gamma² sqrt(det M)).

Couple the Λ_gamma by thinning (attach independent uniform marks to the points of a Poisson process), so that Λ_gamma decreases as gamma increases. Then q_gamma increases and gamma²c(gamma) is nonincreasing, so c is strictly decreasing. For gamma -> ∞ let U_gamma be the closed span in H of the functions κ_x = κ(.-x), x in Λ_gamma, and P_gamma the orthogonal projection onto it. The spaces U_gamma decrease, so P_gamma converges strongly to the projection P_∞ onto their intersection. For every fixed x in R², E||P_gammaκ_x||² = 1 - E w_gamma = 1/gamma by stationarity and Lemma 18. So P_∞κ_x = 0 almost surely, for all x in a countable dense set at once, and P_∞ = 0. Hence P_gamma -> 0 strongly almost surely. Let D_u represent g -> u.∇g(0); D_u is orthogonal to κ_0, because ∇κ(0) = 0. q_gamma(u) is the squared distance of D_u to U_gamma + Cκ_0, whose projection is P_gamma plus the projection onto the line of κ_0 - P_gammaκ_0. Since P_gammaD_u -> 0 and P_gammaκ_0 -> 0, q_gamma(u) -> ||D_u||² = 4 pi²u^TMu almost surely. For gamma >= 2, (det q_gamma)^{-1/2} <= (det q_2)^{-1/2}, which is integrable. By dominated convergence E(det q_gamma)^{-1/2} -> (4 pi²)^{-1}(det M)^{-1/2}, that is, the ratio of c to its lower bound tends to 1. ∎

## 16. Proof of part (a)

Let d = 1, Omega = [-h,h], |Omega| = 2h. Here r_1 = h, and f in H_{R,theta} satisfies |f(x+iy)| <= e^{2 pi h|y|}||f||. In this section theta, theta_1, theta_2 denote bands as before, while θ denotes an exponent in [0,1); θ(gamma) and τ(gamma) are the numbers theta(gamma) and tau(gamma) of `target.md`.

### 16.1 The functions I, θ and τ

For 0 <= θ < 1 let I(θ) = ∫_0^∞ e^{θu} sech u du. I is finite, continuous and strictly increasing, I(0) = pi/2, and I(θ) -> ∞ as θ -> 1 (monotone convergence). So for gamma > 1 there is exactly one θ(gamma) in (0,1) with I(θ(gamma)) = pi gamma/2, and gamma -> θ(gamma) is a continuous strictly increasing map of (1,∞) onto (0,1). Hence τ(gamma) = 2/θ(gamma) - 1 is continuous, strictly decreasing and larger than 1.

*Limits.* I'(0) = ∫_0^∞ u sech u du = 2Σ_{k>=0}(-1)^k/(2k+1)² = 2G (expand sech u = 2Σ(-1)^ke^{-(2k+1)u}; the double sum converges absolutely). As gamma -> 1+, θ(gamma) -> 0 and 2Gθ(gamma) ~ pi(gamma-1)/2, so (gamma-1)τ(gamma) -> 8G/pi. As sech u = 2e^{-u} - 2e^{-3u}/(1+e^{-2u}), we have 2/(1-θ) - 1 <= I(θ) <= 2/(1-θ). So for gamma -> ∞, 1-θ(gamma) ~ 4/(pi gamma), and gamma(τ(gamma)-1) = 2gamma(1-θ(gamma))/θ(gamma) -> 8/pi.

**(16.1)** ∫_0^1 arccosh(1/x)dx = pi/2, and ∫_0^1 (e^{θ arccosh(1/x)}-1)dx = θI(θ) for 0 <= θ < 1.

(Put x = sech u and integrate by parts.)

### 16.2 Lower bound

**Lemma 24.** Let H > 0, 2H < R, S ⊂ 𝕋_R finite, y in 𝕋_R\S. Then

½ log W^{R,1}_S(y) <= 2 pi h H - Σ arccosh(H/|s-y|), sum over the s in S with |s-y| < H.

Here log 0 = -∞. Equivalently, W^{R,1}_S(y) <= exp(4 pi h H - 2Σ arccosh(H/|s-y|)).

*Proof.* If W^{R,1}_S(y) = 0, that is if every f in H_{R,1} that vanishes on S vanishes at y, the left side is -∞ and nothing is to be proved. So let W^{R,1}_S(y) > 0. We may take y = 0. Let f in H_{R,1}, ||f|| <= 1, f = 0 on S, f(0) ≠ 0. The map z = 2Hw/(1+w²) = 2H/(w+1/w) maps the unit disc |w| < 1 conformally onto D = C \ {x real : |x| >= H}, with 0 -> 0. Put U = H Re((1-w²)/(1+w²)), a harmonic function on D with U(0) = H. Since (1-w²)/(1+w²) ∓ 2iw/(1+w²) = (1∓iw)/(1±iw) has positive real part for |w| < 1, U ± Im z > 0, that is U > |Im z| in D. For real s with 0 < |s| < H let w_s in (-1,1) be its preimage and g_s = -log|(w-w_s)/(1-w_sw)| > 0. Then 1/cosh(log(1/|w_s|)) = |s|/H, so g_s(0) = log(1/|w_s|) = arccosh(H/|s|). The function v = log|f| - 2 pi hU + Σ_sg_s, sum over the lifts s in (-H,H) of points of S, is subharmonic in D, because f vanishes at each s, where g_s has its only singularity. Since log|f| <= 2 pi h|Im z| < 2 pi hU, we have v <= Σg_s, which tends to 0 as |w| -> 1. By the maximum principle in the disc |w| < 1, v <= 0. At w = 0 this is log|f(0)| <= 2 pi hH - Σ arccosh(H/|s|). The supremum over these f is the claim. ∎

*The large deviation.* Let gamma_1 > gamma, ρ_1 = 2h/gamma_1 and θ_1 = θ(gamma_1). For a Poisson process of intensity ρ_1 on R and an integer H >= 1 let L_H be the sum of arccosh(H/|t|) over its points t in (-H,H), minus 2 pi hH. The number of these points is Poisson with mean 2ρ_1H, and given it the values arccosh(H/|t|) are independent with the law of arccosh(1/|U'|), U' uniform in (-1,1). So L_H has the law of a sum of H independent copies of L_1. By (16.1)

log E e^{θL_1} = 2ρ_1θI(θ) - 2 pi hθ = 2hθ(2I(θ)/gamma_1 - pi) =: K(θ), 0 <= θ < 1.

K is strictly convex and K(0) = K(θ_1) = 0, so α := K'(θ_1) > 0, and sup_θ(αθ - K(θ)) = αθ_1. By Cramér's theorem P(L_H >= αH) >= e^{-(θ_1+o(1))αH} as H -> ∞. (α exceeds the mean K'(0) < 0.)

*Conclusion.* Let 0 < η < 1 and H = ⌈(1-η)log n/(θ_1α)⌉. Then P(L_H >= αH) >= n^{-(1-η)-o(1)}. Consider a Poisson process P_1 of intensity ρ_1 on 𝕋_R. Its mean number of points is ρ_1R, and n/R -> 2h/gamma > ρ_1. So with probability -> 1 it has at most n points, and then it can be realised as a subset of S_n = {u_1,...,u_n}. Let E(y) be the event that the sum of arccosh(H/|s-y|) over the points s ≠ y of P_1 with |s-y| < H is at least 2 pi hH + αH. Choose ⌊R/(3H)⌋ disjoint intervals of length 3H in 𝕋_R, and in each the interval of length 1 with the same centre. Let N be the number of points y of P_1 in the latter with E(y); it depends only on the points of P_1 in the interval of length 3H (n large). So the numbers N for the different intervals are independent. By the Mecke formula E N = ρ_1P(L_H >= αH). As N is at most a Poisson variable N' with mean ρ_1, and E[N'1_{N'>log n}] <= n^{-3} for large n, P(N >= 1) >= (E N - n^{-3})/log n >= n^{-(1-η)-o(1)}. The numbers h, gamma, gamma_1 and η are fixed, so H <= C(h,gamma_1,η) log n, and with R/n -> gamma/(2h) the number of intervals is ⌊R/(3H)⌋ >= n^{1-o(1)}. So the probability that N = 0 for all intervals is at most (1-P(N >= 1))^{⌊R/(3H)⌋} <= exp(-⌊R/(3H)⌋P(N >= 1)) <= exp(-n^{η-o(1)}) -> 0. If N >= 1 for some interval, there is a node y = u_j with X_j = 1/W^{R,1}_{S_n\{y}}(y) >= e^{2αH} by Lemma 24 (further nodes only increase the sum). So with probability -> 1

**(16.2)** p^{-1}max_jX_j >= p^{-1}n^{2(1-η)/θ_1}.

Here η > 0 and gamma_1 > gamma are arbitrary, θ_1 -> θ(gamma) as gamma_1 -> gamma, and p/n -> gamma. So for every η' > 0, V >= p^{-1}max_jX_j >= n^{τ(gamma)-η'} with probability -> 1.

### 16.3 A first upper bound

We show that there is a constant C_0 = C_0(gamma,h) such that

**(16.3)** λ_min^{R,1}(S_n) >= n^{-C_0} with probability -> 1.

Fix theta_1 < 1 with theta_1 > (1+1/gamma)/2, δ = 1-theta_1, ξ = c_1δ (Lemma 10). Let K' >= 4 be an integer, C_1 >= 1, both chosen below depending on gamma, h; ℓ = R/⌊R/(C_1log n)⌋ in [C_1log n, 2C_1log n], and r = ℓ/K' (this r is the length of arcs). We show that with probability -> 1 all cubes (intervals) Q(a,ℓ), a in G_ℓ, are (ξ,theta_1)-good for S_n. Then Lemma 10 gives λ_min^{R,1}(S_n) >= e^{-2ξℓ} >= n^{-4ξC_1}, which proves (16.3) with C_0 = 4ξC_1. (The letters δ, ξ, ℓ, L, D, D' of this subsection are used only here.)

Let D' = 2⌊theta_1hℓ/K'⌋ and D = K'D'/2 <= theta_1hℓ. Divide the circle 𝕋_ℓ = Q(a,ℓ) into K' half-open arcs of length r. Since D' >= 2theta_1hr - 2 and the mean number of nodes in an arc is (2h/gamma+o(1))r, a Chernoff bound gives probability at most e^{-c(gamma,h)r} for more than D' nodes in an arc. This is at most n^{-3} if C_1/K' is large. There are O(n) arcs in all, so with probability -> 1 every arc of every cube has at most D' nodes; in particular a cube has at most 2D <= p_ℓ(theta_1) nodes.

Moreover, let a in G_ℓ and let s be a node in Q(a,ℓ); the product below is over the other nodes s' in Q(a,ℓ), with distances measured in 𝕋_ℓ. Given s, E Π_{s'≠s} max(1, r/|s-s'|)^{1/2} <= exp(nR^{-1}∫_{|z|<r}(r/|z|)^{1/2}dz) <= e^{Cr}, C = C(gamma,h). By Markov's inequality, with probability >= 1-n^{-2} we have Π_{s'≠s}max(1,r/|s-s'|) <= e^{L}, L := 2Cr + 4log n; so with probability -> 1 this holds for all these pairs (a,s), whose number is at most 5n.

Now let s be a node in the cube 𝕋_ℓ. Let A be a multiset of 2D points of 𝕋_ℓ that contains the other nodes of the cube and has exactly D' points in each arc: the added points in the arc of s and the two neighbouring arcs are chosen at distance >= r/4 from s, the others anywhere. Let f(u) = Π_{x in A} sin(pi(u-x)/ℓ). The number of factors is even, so f is a trigonometric polynomial with frequencies j/ℓ, |j| <= D, that is f in H_{ℓ,theta_1}. It vanishes at the other nodes of the cube. We compare it with f_0(u) = Π_{i=1}^{2D}sin(pi(u-b_i)/ℓ), b_i = b+iℓ/(2D); |f_0(u)| = 2^{1-2D}|sin(2 pi D(u-b)/ℓ)|. For given u choose b such that |f_0(u)| = 2^{1-2D}. The grid has exactly D' points in each arc (its spacing is r/D').

Call the arc of u and its two neighbours *near*, the other arcs *far*. The derivative of log|sin(pi x/ℓ)| is at most 1/dist(x,ℓZ) in modulus. So for the j-th arc from u, j >= 2, replacing a zero by a zero in the same arc changes the logarithm by at most 1/(j-1), and altogether the far zeros of f and f_0 give logarithms that differ by at most 2D'Σ_{j>=2}1/(j-1) <= 2D'(1+log K'), the sum over 2 <= j <= K'/2+1.

Near zeros: there are 3D'. A zero at distance x <= 2r gives |sin(pi x/ℓ)| <= 2 pi/K', and >= (2/K')(x/r) for x <= ℓ/2. For f_0, the distances from u to the near zeros are (i+½)r/D', 0 <= i < L_1, on one side and 0 <= i < L_2 on the other, L_1+L_2 = 3D'. As Π_{i<L}(i+½) >= (L/e)^L·½ and L_1^{L_1}L_2^{L_2} >= (3D'/2)^{3D'}, the near product of f_0 at u is at least ¼(2/K')^{3D'}(3/(2e))^{3D'}. (0^0 = 1.) Therefore, for every u,

log|f(u)| <= (1-2D)log 2 + 2D'(1+log K') + 3D'log(2 pi/K') - 3D'log(2/K') + CD' <= (1-2D)log 2 + CD'(1+log K'),

and at u = s, where the near product of f is at least (2/K')^{3D'}4^{-3D'}e^{-L},

log|f(s)| >= (1-2D)log 2 - 3D'log(2 pi/K') - 2D'(1+log K') + 3D'log(2/K') - CD' - L >= (1-2D)log 2 - CD'(1+log K') - L.

So f_s = f/f(s) satisfies log sup|f_s| <= CD'(1+log K')+L <= C_2( ℓ(1+log K')/K' + log n ) with C_2 = C_2(gamma,h). First choose K' with C_2(1+log K')/K' <= ξ/4, then C_1 so large that C_2 <= ξC_1/4 and that the Chernoff bound above holds. Then sup|f_s| <= e^{ξℓ/2}, and the cube is good. ∎

### 16.4 The key inequality

From here to the end of section 16, 𝕋 = R/Z, and "mean" is the integral over 𝕋. Let k(v) = log|2 sin(pi v)| = -Σ_{m>=1}cos(2 pi mv)/m, so mean k = 0. For δ > 0 let P_δ(v) = Σ_m e^{-2 pi|m|δ}e^{2 pi imv} > 0 be the Poisson kernel and k_δ(v) = log|2 sin(pi(v+iδ))|. Then

(16.4) k <= k_δ, and k_δ = P_δ*k + pi δ.

The first follows from |sin(a+ib)|² = sin²a + sinh²b, the second from |2 sin(pi(v+iδ))| = e^{pi δ}|1-e^{2 pi iv-2 pi δ}|. For a probability measure σ on 𝕋 let

J_σ = k*(P_δ*σ) - k, m_σ = -min J_σ, G_σ = J_σ + m_σ >= 0.

J_σ is continuous on 𝕋\{0}, tends to +∞ at 0, and mean J_σ = 0. So the minimum exists, and m_σ = mean G_σ > 0.

**Lemma 25.** For all δ > 0, 0 < θ < 1 and all probability measures σ on 𝕋, with G = G_σ and m = m_σ,

mean(e^{θG}-1) <= (2/pi)I(θ)(e^{θm}-1).

*Proof.* Put x = cot(pi v). This maps 𝕋\{0} onto R, and the mean becomes integration against dx/(pi(1+x²)), the Poisson kernel of the upper half plane C_+ at the point i. Let ς = P_δ*σ, a probability measure with a continuous density. From sin(a-b) = sin a sin b(cot b - cot a),

k(v-b) - k(v) = log|sin(pi b)| + log|x - x_b|, x_b = cot(pi b).

So G(v) = Re Ψ(x) for the function Ψ(z) = c_σ + ∫log(z-x_b)dς(b), with a real constant c_σ and arguments in [0,pi]. The image of ς on the x-line has a density at most C_{σ,δ}/(1+x²); so Ψ is holomorphic in C_+, continuous on its closure, and Re Ψ(z) <= C + log(1+|z|), C = C_{σ,δ}. In C_+ we have 0 < Im Ψ < pi. Moreover log|z-x_b| is the Poisson integral of its boundary values, so by Fubini's theorem Re Ψ is the Poisson integral of G >= 0. Hence Re Ψ > 0 in C_+ and Re Ψ(i) = mean G = m.

*A harmonic function in the strip.* Let b_0(t) = sgn(t)(e^{θ|t|}-1), t real, and for 0 < φ < pi let h_0(t,φ) = E b_0(t+U_φ), where U_φ has the density (1/pi)q cosh u/(sinh²u+q²), q = sin φ. This is the Poisson integral in the strip {t+iφ : 0 < φ < pi} of the boundary function b_0 on both sides (the sum of the two Poisson kernels sin φ/(2 pi(cosh u ∓ cos φ)) is this density). As the density is O(e^{-|u|}) and θ < 1, h_0 is harmonic, continuous on the closed strip with boundary values b_0, and |h_0| <= C_θe^{θ|t|}. Since b_0 is odd and U_φ is symmetric, h_0(0,φ) = 0. The function e^{θt}-1-h_0(t,φ) is subharmonic in the half strip t > 0, it is 0 on the boundary, and is O(e^{θt}) with θ < 1; by the Phragmén-Lindelöf principle in a half strip of width pi it is <= 0. So

(16.5) e^{θt}-1 <= h_0(t,φ) for t >= 0, 0 <= φ <= pi.

*Comparison.* h_0∘Ψ is harmonic in C_+, continuous on the closure, and O((1+|z|)^θ) with θ < 1. So it is the Poisson integral of its boundary values (the difference vanishes on R, extends to the plane by reflection and is o(|z|), so it is 0). By (16.5) at the boundary points, mean(e^{θG}-1) <= h_0(Ψ(i)) = h_0(m,φ_0) with φ_0 = Im Ψ(i) in (0,pi).

*The slope of h_0.* For t >= 0, ∂_th_0(t,φ) = θE e^{θ|t+U_φ|} <= θe^{θt}E e^{θ|U_φ|}. If β is uniform on (-pi/2,pi/2), then arcsinh(q tan β) has the law of U_φ. So E e^{θ|U_φ|} is nondecreasing in q in (0,1], and at q = 1 it is (2/pi)∫_0^∞e^{θu}sech u du = (2/pi)I(θ). Integration over t from 0 to m gives h_0(m,φ_0) <= (2/pi)I(θ)(e^{θm}-1). ∎

### 16.5 Duality

**Lemma 26.** Let δ in (0,1/4]. There are a finite set 𝒩 = 𝒩(δ) of probability measures on 𝕋, a number C_δ, and an absolute constant C, such that for every ε in (0,1/8], every ℓ with M := 2⌊(1-ε)hℓ⌋ >= 2, and every finite T ⊂ 𝕋\{0} with |T| <= M,

W^{ℓ,1-ε}_{ℓT}(0) >= (M+1)^{-1} exp( -2 max_{σ in 𝒩}D_σ(T) - CδM - C_δ ), D_σ(T) := Σ_{x in T}G_σ(x) - M m_σ.

*Proof.* Let K be an even integer with δ^{-2} <= K <= δ^{-2}+2 and X = {j/K : 1 <= j <= K-1} ⊂ 𝕋\{0}. For λ in the simplex Δ = {λ in [0,∞)^X : Σλ_x = M-|T|} and a probability measure σ on 𝕋 let

A(λ,σ) = ∫[ Σ_{x in T}(k_δ(v-x)-k(x)) + Σ_{x in X}λ_x(k_δ(v-x)-k(x)) ]dσ(v).

A is affine and continuous in λ in the compact convex set Δ, and in σ in the weak-* compact convex set of probability measures (k_δ is continuous). By the minimax theorem there is λ in Δ with max_σA(λ,σ) = Val := max_σmin_ΔA. As k_δ is even, (16.4) gives ∫k_δ(v-x)dσ(v) - k(x) = J_σ(x) + pi δ. So

Val = max_σ[ Σ_{x in T}J_σ(x) + (M-|T|)min_XJ_σ ] + pi δM.

*The minimum over X.* The function k*(P_δ*σ) = k_δ*σ - pi δ has Lipschitz constant at most sup|k_δ'|. Here k_δ'(v) is the real part of pi cot(pi(v+iδ)), so sup|k_δ'| <= sup_v pi|cot(pi(v+iδ))| <= pi coth(pi δ) <= C/δ. The function -k decreases as v moves from 0 to 1/2 on either side. From a minimum point of J_σ move away from 0, towards 1/2, to the next point of X (1/2 is in X); the distance is at most 1/K <= δ². So min_XJ_σ <= min J_σ + Cδ = -m_σ + Cδ, and

Val <= sup_σ[ Σ_{x in T}(G_σ(x)-m_σ) - (M-|T|)m_σ ] + CδM = sup_σD_σ(T) + CδM.

*A finite set of measures.* The functions k_δ*σ, σ a probability measure, are uniformly bounded and equicontinuous. So there is a finite set 𝒩 of probability measures such that every σ has a σ' in 𝒩 with |J_σ-J_{σ'}| = |k_δ*σ-k_δ*σ'| <= δ on 𝕋\{0}. Then |m_σ-m_{σ'}| <= δ, |G_σ-G_{σ'}| <= 2δ and D_σ(T) <= D_{σ'}(T) + 3δM. So Val <= max_𝒩D_σ(T) + CδM.

*A trigonometric polynomial.* Replace the numbers λ_x of the optimal λ by integers λ'_x >= 0 with |λ_x-λ'_x| < 1 and the same sum. This changes Σ_xλ_x(k_δ(v-x)-k(x)) by at most a number C_δ/2, for all v, as |X| < K and k_δ on 𝕋 and k on X are bounded by constants depending on δ. Let Z be the multiset of T and the points x in X with multiplicities λ'_x; it has M elements. Let F(u) = Π_{x in Z}sin(pi(u/ℓ-x)). As M is even, F is a trigonometric polynomial with frequencies j/ℓ, |j| <= M/2 <= (1-ε)hℓ. So F is in H_{ℓ,1-ε}; it vanishes on ℓT and F(0) ≠ 0. By (16.4), for every v,

log|F(ℓv)/F(0)| = Σ_{x in Z}(k(v-x)-k(x)) <= Σ_{x in Z}(k_δ(v-x)-k(x)) <= Val + C_δ/2.

Since ||F||² <= p_ℓ(1-ε)sup|F|² and p_ℓ(1-ε) = M+1, W^{ℓ,1-ε}_{ℓT}(0) >= |F(0)|²/||F||² >= (M+1)^{-1}e^{-2Val-C_δ}. ∎

### 16.6 The sharp upper bound

Let 0 < θ < θ(gamma) and 0 < η < 1. We show V <= n^{2/θ-1+5η} with probability -> 1. The constants are chosen in this order; they depend on gamma, h, θ, η only.

- ε in (0,1/8] with gamma(1-ε) > 1, θ < θ(gamma(1-ε)) (θ(.) is continuous), and factor 1-Cε >= 3/4 in Corollary 12 (i). Then gamma'' in (1,gamma(1-ε)) with (2/pi)I(θ) < gamma''. Put ξ = c_2ε/2.
- m_1 > 0 with (2/pi)I(θ)(e^{θm}-1) <= gamma''θm for 0 <= m <= m_1. Then κ in (0,θm_1] and c_6 > 0 with (2/pi)I(κ/m_1)(e^κ-1) <= gamma''(1-c_6)κ; this is possible, since (2/pi)I(κ/m_1) -> 1 as κ -> 0.
- L so large that for ℓ = L log n, M = 2⌊(1-ε)hℓ⌋ and all large n: 2ξL >= C_0 with C_0 from (16.3); 4ξL >= 2/θ+4; c_6κM >= 3 log n; and the two Chernoff bounds used below hold.
- δ in (0,1/4] with CδM <= η log n in Lemma 26 (M <= 2hL log n). This fixes 𝒩 = 𝒩(δ) and C_δ, which do not depend on n.

For a node u_j let T_j = {(u_i-u_j)/ℓ : i ≠ j, u_i in Q(u_j,ℓ)} ⊂ 𝕋. Given u_j, the other nodes are n-1 independent uniform points. As nℓ/(RM) -> 1/(gamma(1-ε)) < 1/gamma'', we have nℓ/R <= M/gamma'' for large n, so P(|T_j| > M) <= n^{-3} by a Chernoff bound, if L is large.

*Step 1: localisation.* With probability -> 1, (16.3) holds and every interval of length ℓ has at most Cℓ nodes (a Chernoff bound for O(n) intervals, L large). By (F1) and 2ξL >= C_0, λ_min^{R,1}(S_n\{u_j}) >= n^{-C_0} >= e^{-2ξℓ} for all j. Corollary 12 (i), which holds for every d, with S' = S_n\{u_j}, theta_1 = 1-ε, theta_2 = 1 gives for all j at once

(16.6) X_j^{-1/2} >= ½ W^{ℓ,1-ε}_{ℓT_j}(0)^{1/2} - 2n^{-2/θ-4}.

The exceptional event of this step is one event for all nodes.

*Step 2: one node.* Let D_j = max(0, max_{σ in 𝒩}D_σ(T_j)). For all w > 0 and large n (not depending on w)

(16.7) P(D_j >= w) <= |𝒩|(e^{-θw} + n^{-3}).

Let σ in 𝒩, G = G_σ, m = m_σ. For 0 < θ' <= θ, by Lemma 25, given u_j,

E e^{θ'D_σ(T_j)} = e^{-θ'Mm}(1+(ℓ/R)mean(e^{θ'G}-1))^{n-1} <= exp( M[ (2/(pi gamma''))I(θ')(e^{θ'm}-1) - θ'm ] ).

If m <= m_1, take θ' = θ: the bracket is <= 0, and P(D_σ(T_j) >= w) <= e^{-θw}. If m > m_1, take θ' = κ/m < κ/m_1 <= θ: since I is increasing, the bracket is at most (1-c_6)κ - κ = -c_6κ, and P(D_σ(T_j) >= w) <= e^{-c_6κM} <= n^{-3}. Summing over 𝒩 gives (16.7).

*Step 3: all nodes.* Let w_0 = (1/θ+η)log n. The probability that |T_j| > M or D_j > w_0 for some j is at most n(n^{-3} + |𝒩|(n^{-1-θη}+n^{-3})) -> 0. Outside this event Lemma 26 gives W^{ℓ,1-ε}_{ℓT_j}(0) >= n^{-2η}e^{-2D_j} for large n, and n^{-η}e^{-D_j} >= n^{-1/θ-2η} >= n^{-1/θ-2}. So with (16.6), X_j^{-1/2} >= ¼n^{-η}e^{-D_j}, that is X_j <= 16n^{2η}e^{2D_j} for all j. By (16.7)

E Σ_je^{2D_j}1_{D_j<=w_0} <= n( 1 + |𝒩|∫_0^{w_0}2e^{2w}(e^{-θw}+n^{-3})dw ) <= C|𝒩|( n·n^{(2-θ)(1/θ+η)} + n^{-2}·n^{2/θ+2η} ) <= C|𝒩|n^{2/θ+2η}.

By Markov's inequality Σ_jX_j <= n^{2/θ+5η} with probability -> 1, and V = p^{-1}Σ_jX_j <= n^{2/θ-1+5η} by (1.1). ∎

### 16.7 Conclusion

Letting θ -> θ(gamma) and η -> 0 in 16.6, for every η' > 0, V <= n^{τ(gamma)+η'} with probability -> 1. With 16.2 this gives log V/log n -> τ(gamma) in probability. Let λ_n be the smallest eigenvalue of Phi Phi*. The diagonal entries of (Phi Phi*)^{-1} are X_j/p, so p^{-1}max_jX_j <= 1/λ_n <= V. By (16.2) and 16.6 also log λ_n/log n -> -τ(gamma) in probability. The properties of τ are in 16.1. As τ(gamma) > 1, V/n -> ∞ in probability, and log V/log n is bounded in probability. ∎

*Numerical values (not used in the proof; digits cut off).* τ(1.5) = 5.754..., τ(2) = 3.406..., τ(3) = 2.220..., τ(4) = 1.820..., τ(10) = 1.278..., τ(50) = 1.051....

## 17. Proof of part (d)

Risk = B + σ²V with 0 <= B <= ∫f²dμ. If d <= 2, V -> ∞ in probability by (a), (b). If d >= 3, V -> v(Omega,gamma) in probability by (c), which gives the two bounds; and v(Omega,gamma) -> ∞ as gamma -> 1+.

*Infinite means for d <= 2.* Let d <= 2 and 2 <= n <= p. For the unit vector a = (1,-1,0,...,0)/√2, the smallest eigenvalue of Phi Phi* is at most a*Phi Phi*a = ½Σ_{k in Q_R}|e_k(x_1)-e_k(x_2)|² <= ½p(2 pi r_1R)²|x_1-x_2|², because |k| <= r_1R on Q_R; here |x_1-x_2| is the distance on the torus. So, almost surely, V >= 2/(p(2 pi r_1R)²|x_1-x_2|²). As x_1-x_2 is uniform on T^d and |z|^{-2} is not integrable at 0 for d <= 2, E V = ∞. (For d = 1 an infinite mean is known: Xu and Shen, arXiv:2609.29286, Theorem 6.) This is why the theorem speaks of limits in probability. ∎

*Remark (the three cases in terms of one node).* The growth of V is governed by the tail of X = 1/W at a single node. For d >= 3 Proposition 17 gives P(X > t) <= Ct^{-q'} with some q' > 1 for t_0 <= t <= e^{cR}. So the limit 1/w_gamma of X has a finite mean, as shown in section 12. The bound stops at t = e^{cR}; it does not show that X itself has a finite mean for a finite system, and section 12 uses only truncations of X. For d = 2 Proposition 23 gives a tail of order 1/t, which comes from one close neighbour and produces the logarithm. For d = 1 one close pair would only give a tail of order t^{-1/2}. The estimates of section 16 (Cramér's theorem in 16.2, and (16.7)) give t^{-θ(gamma)/2} up to factors n^{o(1)}, when t is a fixed power of n below n^{2/θ(gamma)}; here θ(gamma) < 1, and the tail is produced by all the nodes in a window of length of order log n together.
