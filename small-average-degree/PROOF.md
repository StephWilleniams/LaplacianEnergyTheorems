# LE(G) >= (8/5) tau(G) for small average degree: independent sets from local maxima of a Gaussian field

STATUS 31 December 2026. The proof is by hand up to an inequality (EI) in four real variables, which is certified by computer on 67 slices. Written by one AI agent and refereed by another (REVIEW.md), which re-derived sections 1 to 4b, found no error in the mathematics, and corrected the credits in 2.6.
The referee wrote its own checker from the text (`check.cpp`, interval arithmetic with directed rounding, with its own tables, and `check_side.py`, exact rationals). It accepts all 67 slices. Not checked in Lean, and not read by a human expert.
The author's own programs, described in sections 5 and 6, are not included in this repository, because the referee's replace them. The certificates are in `certificates/` (files `h_*` were in `cert16/`, files `s_*` in `cert16L/`). `myrefs.txt` and `myF.txt` are the referee's tables, with the numbers L0_i in `L0.txt`; `parameters.txt` is the author's `refs.txt`.
**The table of certified mean degrees is section 7.**

## 0. Result
G finite simple graph, c = mean degree, tau = vertex cover number, LE(G) = ||L - cI||_*.
**Theorem H.** Let I be one of the intervals of section 7. If the mean degree of G lies in I, then **LE(G) >= (8/5) tau(G)**.
There are two kinds of slices. *Star-only slices* (section 4b) are proved directly from section 2, without induction. *Hybrid slices* (sections 3, 4) use the following statement:
for each slice [cl,ch] there is a number b in (0,1) such that, with a = 4/5: for every real c in [cl,ch] and every (H,P) in the class
   **C(c):** H a finite simple graph, P = diag(p_v), p_v in Z - c and d_H(v) <= c + p_v for every v,
one has   Phi(H,P) := tr (P-A)^+ >= RHS(H,P) := a tau(H) + b tr P.   (S)
*(S) implies the theorem:* P = D - cI is in C(c), tr P = 0, P - A = L - cI has trace 0, so LE = 2 Phi >= 2a tau.
C(c) is closed under induced subgraphs with P restricted: p_v does not change and degrees do not increase.

## 1. Notation and known facts
X = P - A = M - N, M = X^+, N = X^-, MN = 0; mu, nu their diagonals, p = mu - nu, m = min(mu,nu) >= 0, D = max(mu,nu) = m + |p|. So mu = m + p^+, nu = m + p^-.
Edge u~v: t = -M_uv, N_uv = 1-t. Non-adjacent u != w: M_uw = N_uw. xi_v = column v of M outside N[v]. B = N(u), d = d_u.
(1) Minors: C1 = mu_u mu_v - t^2 >= 0, C2 = nu_u nu_v - (1-t)^2 >= 0.
(2) X = R - R', R,R' PSD => tr X^+ <= tr R. Hence Phi(H) >= sum_{W} mu + Phi(H-W), and sum_W mu >= Phi(H[W],P).
(3) d_v >= 1: D_v > 0 and Phi(H) >= Phi(H - N[v]) + sum_{N[v]} mu + |xi_v|^2/D_v.
(4) (row u of MN = 0) sum_{v in B} t(1-t) = mu_u nu_u + |xi_u|^2 = D_u m_u + |xi_u|^2.
Proofs of (2)-(4): (2) tr X^+ = tr(Pi X) <= tr(Pi R) <= tr R, Pi the projector on the positive eigenspace. (3) the columns v of M and N agree outside N[v]; subtract xi xi^T/D_v from both blocks (they stay PSD by Cauchy-Schwarz) and use (2). (4) is entry (u,u) of MN = 0.
(5) **(Y)** For all reals z_v >= 0 (v in B):  sum_{v in B} [ 2 z_v t_uv - z_v^2 (nu_v + p_v/d) ] <= d mu_u.
 Proof. Let z be the vector (z_v) on B. z^T M[B] z = z^T N[B] z + sum z_v^2 p_v - z^T A[B] z <= d sum z_v^2 nu_v + sum z_v^2 p_v. Test M with e_u + z/d: 0 <= mu_u - (2/d) sum z_v t_uv + (1/d^2) z^T M[B] z. Multiply by d. QED
(6) **(R)** sum_{v in B} [ nu_v + p_v/d - t_uv^2/D_u ] >= 0.
 Proof. Let J be all-ones on B, s the mean of t. M[B] >= t t^T/D_u and N[B] >= (1-t)(1-t)^T/D_u (Cauchy-Schwarz). tr (I-J/d) N[B] >= (1/D_u) sum (t-s)^2. tr (J/d) N[B] = tr (J/d) M[B] - (1/d) 1^T X[B] 1 >= d s^2/D_u - (1/d) sum p_v (the edges inside B only help). Add. QED
(7) **(S3)** For a set of degree values U let W = {v : c + p_v in U}. Then, with K = 1_W 1_W^T,
   sum over edges uv of { [u in W] ( mu_u p_u (mu_u+nu_u)/d_u + nu_u t(1-t) ) + [v in W] ( same for v ) - 2 [u,v in W] t^3 } >= 0.
 Proof. K o M o M o M is PSD (Schur), so 0 <= sum_W mu^3 - 2 sum_{edges in W} t^3 + sum_{non-adjacent ordered pairs in W} M_uw^3. By (4), 0 = sum_{u in W} nu_u ( sum_{v in B(u)} t(1-t) - mu_u nu_u - |xi_u|^2 ). Add. A non-adjacent ordered pair in W contributes M_uw^2 [ M_uw - (nu_u+nu_w)/2 ] <= 0, since |M_uw| = |N_uw| <= sqrt(nu_u nu_w);
 a pair with only u in W contributes -nu_u M_uw^2 <= 0. And mu^3 - mu nu^2 = mu p (mu+nu). QED

## 2. The star bound
### 2.1 The set
Fix eps_v > 0, a function of c + p_v only. V_v := mu_v + eps_v. Let g ~ N(0, M + diag(eps)), h_v = g_v/sqrt(V_v), I = {v : h_v > h_w for all w in N(v)}. I is independent, so
   **alpha(H) >= sum_v P_v,   P_v := P( h_w < h_v for all w ~ v ).**
For an edge vw let rho = t_vw/sqrt(V_v V_w), so Cov(h_v,h_w) = -rho, |rho| < 1. Put T_w = 1 + rho > 0 and n_w = eps_w/V_w.
### 2.2 Centred product inequality
**Lemma 1.** R a positive definite correlation matrix, Y ~ N(0,R), f_1..f_k : R -> [0,inf) bounded, log-concave, with int f_i dgamma > 0 and int x f_i(x) dgamma = 0 (gamma = N(0,1)). Then E prod f_i(Y_i) >= prod int f_i dgamma.
Proof. Normalise int f_i dgamma = 1 and let Q(f) = E prod f_i(Y_i). Let Y' be an independent copy of Y; U = (Y+Y')/sqrt2 and V = (Y-Y')/sqrt2 are independent, each N(0,R), and Q(f)^2 = E prod f_i((U_i+V_i)/sqrt2) f_i((U_i-V_i)/sqrt2).
 For fixed U the i-th factor is an even, bounded, log-concave function of V_i. By **Sidak's inequality** (Z. Sidak, JASA 62 (1967): P(|V_i| <= r_i for all i) >= prod P(|V_i| <= r_i), any covariance) and the layer-cake formula, the expectation over V is >= prod (Df_i)(U_i), Df(x) := int f((x+y)/sqrt2) f((x-y)/sqrt2) dgamma(y). So Q(f)^2 >= Q(Df).
 If S,S' are independent with law f dgamma, then Df dgamma is the law of (S+S')/sqrt2. So Df is bounded, log-concave (Prekopa), normalised and centred, and D can be iterated: Q(D^r f) <= Q(f)^(2^r).
 By the central limit theorem D^r f_i dgamma tends to N(0,s_i^2), s_i > 0. As R is positive definite, the density of N(0,R) with respect to gamma^k is >= some c_1 > 0 on [-1,1]^k, so Q(D^r f) >= c_1 prod_i (D^r f_i dgamma)([-1,1]), which has a positive limit. If Q(f) < 1 then Q(D^r f) -> 0, a contradiction. QED
### 2.3 Orthants with unequal thresholds
r(s) = phi(s)/Phi(s), H(s) = s + r(s), F(H(s)) := log Phi(s) + r(s)^2/2. Since r' = -rH and H' = 1 - rH > 0 (H' is the variance of a normal variable conditioned to be < s) and H > 0, H maps R increasingly onto (0,inf), F is defined on (0,inf), F'(H(s)) = r(s) [d/ds (log Phi + r^2/2) = r + r r' = r H'], so F is increasing and strictly concave; F -> 0 at infinity, so F < 0;
F -> -inf at 0 (Mills: s = -T, F <= 1 + 1/(2T^2) - log T - log(2 pi)/2).
**Lemma 2.** R positive definite correlation matrix, Y ~ N(0,R), any thresholds theta in R^k, any b in (0,inf)^k:
   log P(Y_i <= theta_i for all i) >= sum F(b_i) - (1/2) (b-theta)^T R^{-1} (b-theta).
Proof. The right side is a strictly concave function of b on (0,inf)^k, tending to -inf at the boundary and at infinity; let b be its maximiser. Then a_i := (R^{-1}(b-theta))_i = F'(b_i) = r(s_i), b_i = H(s_i). The functions f_i(z) = e^{a_i z} 1[z <= b_i] are bounded, log-concave, with int f_i = e^{a_i^2/2} Phi(b_i - a_i) = e^{a_i^2/2} Phi(s_i) and int z f_i = e^{a_i^2/2}(a_i Phi(s_i) - phi(s_i)) = 0.
 By the Cameron-Martin shift and Lemma 1: P(Y <= theta) = P(Y <= b - Ra) = e^{-a^T R a/2} E[ e^{a.Y} 1[Y <= b] ] >= e^{-a^T R a/2} prod e^{a_i^2/2} Phi(s_i) = exp( sum F(b_i) - a^T R a/2 ), the value of the right side at the maximiser. QED
### 2.4 Conditioning at a star
Fix v with neighbours w. Write h_v = B ~ N(0,1), h_w = -rho_w B + e_w, e independent of B. The event is e_w < T_w B for all w. Take lam in [0,1), B = sqrt(1-lam^2) x + lam B_2 with x, B_2 independent standard. Given x the event is Y'_w := e_w - lam T_w B_2 < sqrt(1-lam^2) T_w x.
Var Y'_w = sig_w^2 := 1 - rho_w^2 + lam^2 T_w^2. Cov(e) = [Schur complement of the normalised M + eps at v] >= diag(n_w), because M[N(v)] - t t^T/(mu_v+eps_v) is PSD. So the correlation matrix R of Y' satisfies
   R >= u u^T + diag(n_w/sig_w^2),   u_w = lam T_w/sig_w,   in particular R is positive definite.
If b - theta = gam u + del, then (b-theta)^T R^{-1} (b-theta) = sup_x [2 (b-theta).x - x^T R x] <= gam^2 + sum_w del_w^2 sig_w^2/n_w. Hence, with theta_w = sqrt(1-lam^2) x T_w/sig_w, Lemma 2 gives for p_v(x) := P(event | x):
**Lemma 3.** (Recall that eps_v > 0 for every v.) For every lam in [0,1), gam real and del_w with b_w > 0:  log p_v(x) >= -gam^2/2 + sum_w [ F(b_w) - del_w^2 sig_w^2/(2 n_w) ],   b_w = (sqrt(1-lam^2) x + lam gam) T_w/sig_w + del_w.
### 2.5 Linear form: reference stars
p_v is nondecreasing in x (T_w > 0), and log-concave in x (Prekopa: probability that a Gaussian vector lies in a convex set depending linearly on x). Nodes X_0 < ... < X_K (24 rational numbers from -1.5 to 4.2, first line of `refs.txt`).
Let L0_i be ANY real numbers <= 0, l0 their piecewise linear interpolation, constant after X_K, omega = e^{l0}, hat_i the hat functions (hat_K = 1 after X_K), and
   W_i >= int_{X_{i0}}^inf omega hat_i dgamma,   cst <= int_{X_{i0}}^inf omega (1 - l0) dgamma.
If log p_v(X_i) >= L_i with L_i <= 0 then, since log p >= sum L_i hat_i on [X_{i0},inf) and e^y >= e^{y0}(1 + y - y0):   **P_v = int p_v dgamma >= cst + sum_{i >= i0} W_i L_i.**
Lemma 3 at the nodes gives two types of bounds. Both hold for EVERY star, whatever its degree and data; the reference only decides how good they are.
 *Type A* (parameters lam, gam_i with A_i := sqrt(1-lam^2) X_i + lam gam_i > 0; del = 0):  P_v >= C + sum_{w~v} f(rho_w),  C = cst - sum W_i gam_i^2/2,  f(rho) = sum_i W_i F( A_i (1+rho)/sqrt(1 - rho^2 + lam^2 (1+rho)^2) ). f is increasing in rho.
 *Type N* (lam = gam = 0, nodes X_i >= 0 only):  P_v >= C + sum_w f_N(rho_w,V_w),  f_N = sum_i W_i sup_{b>0} [ F(b) - (b - X_i g)^2 kap V_w/(2 eps_w) ],  g = sqrt((1+rho)/(1-rho)), kap = 1 - rho^2 for rho >= 0 and kap = 1 (an upper bound) for rho < 0.
 f_N is increasing in rho; for fixed b's it is affine in V_w.
 Convex combinations of such bounds are again bounds; a combination with total weight < 1 is one too, because P_v >= 0.
### 2.6 Sources
The use of the local maxima of a Gaussian field as an independent set is due to V. Harangi and B. Virag (Annals of Probability 43 (2015); arXiv 1308.5173). Lemma 1 and its proof are due to A. Mulgund (arXiv 2607.14087v4, Appendix B); it is also a case of a theorem of E. Milman, S. Nakamura and H. Tsuji (arXiv 2602.07981, Theorem 1.10).
The proof is written out here so that the argument does not rest on a preprint. It uses the inequality of Sidak (1967) and Khatri (1967), Prekopa's theorem and the central limit theorem. The function F, its properties, and the idea to tilt and truncate the coordinates are also Mulgund's (Lemma 4.1 and section 5), for equal thresholds.
Conditioning a local maximum on the value at its centre occurs in his arXiv 2609.28452 for arc-transitive graphs. The simplex theorem of these papers is not used; numerically Lemma 3 reproduces its value for equal data to 3 digits.
We have not found the following in these sources, but no wider search was made: unequal thresholds with free trial values b, the bound that is a sum over the edges of a star in any graph, the covariance (L - cI)^+, and the combination with deletion.

## 3. Induction
Fix c in the slice, a, b. Induction on |V(H)|; the empty graph is trivial. G_v := mu_v - b p_v = m_v + g(p_v), g(p) = (1-b)p for p >= 0, b|p| for p <= 0.
 (i) *Isolated x*: mu_x = p_x^+ >= b p_x and tau(H-x) = tau(H); use (2).
 (ii) *G_x >= a*: Phi(H) >= mu_x + RHS(H-x) >= RHS(H) + G_x - a, as tau drops by at most 1. **So assume G_v < a for all v.** Then g(p_v) < a, and m_v < a - g(p_v).
 (iii) *d_u = 1, neighbour v*: tau(H) <= tau(H-u-v) + 1, and mu_u + mu_v >= Phi(K_2,diag(p_u,p_v)) >= max(S, S/2 + sqrt(1+(p_u-p_v)^2/4)), S = p_u+p_v. Condition (K2), checked by both programs: for each pair of admissible values c+p_u, c+p_v one of the two bounds is >= a + bS at both ends of the slice (both sides are affine in c). Then Phi(H) >= a + bS + RHS(H-u-v) >= RHS(H).
 (iv) *All degrees >= 2.* By (3), induction and tau(H) <= tau(H - N[v]) + d_v:   Phi(H) - RHS(H) >= T_v := sum_{u in N[v]} G_u + |xi_v|^2/D_v - a d_v for every v.
   By section 2:   Phi(H) - RHS(H) = sum_v (mu_v - b p_v) - a (n - alpha) >= sum_v L_v,   L_v := G_v - a + a P_v.
   **Let Lam >= 0. If sum_v T_v + Lam sum_v L_v >= 0, then (S) holds for H:** either some T_v >= 0, or all T_v < 0 and then sum L_v > 0.
   sum_v T_v = sum_u [ (d_u+1) G_u - a d_u + |xi_u|^2/D_u ].

## 4. The edge inequality
The state of u is (j_u, class of d_u, m_u) with j_u = c + p_u an integer, 2 <= d_u <= j_u. Degree classes: {2}, {3,...,j-1}, {j}. For each cell (j, class, interval of m) the certificate gives functions of m, affine on the cell: kappa <= 1 (any sign), zeta >= 0, r >= 0; and nonnegative weights q_1, q_2,... with sum q <= Lam on reference stars, i.e. a constant C_u = sum q C and functions
 f_u(rho,V) = sum q f with Lam P_u >= C_u + sum_{v~u} f_u(rho_uv,V_v). Further numbers theta_U >= 0 for some sets U of values j. For z = z_uv >= 0 (free for each ordered edge) put
  e(u;v) = (1+1/d_u) G_u - a + Lam (G_u - a)/d_u + a [ C_u/d_u + f_u(rho,V_v) ] + kappa_u [ t(1-t)/D_u - m_u/d_u ] - zeta_u [ mu_u - 2 z t + z^2 (nu_v + p_v/d_u) ] - r_u [ nu_v + p_v/d_u - t^2/D_u ],
  E(u,v) = e(u;v) + e(v;u) - sum_U theta_U { [j_u in U](mu_u p_u(mu_u+nu_u)/d_u + nu_u t(1-t)) + [j_v in U](same for v) - 2 [j_u,j_v in U] t^3 }.
Sum over all edges, with (4),(5),(6),(7):   sum_v T_v + Lam sum_v L_v - sum_{edges} E >= sum_u (1-kappa_u)|xi_u|^2/D_u + (nonnegative terms from (5),(6),(7)) >= 0. Hence (S) follows from
 **(EI)**  for every edge there are z_uv, z_vu >= 0 with E(u,v) >= 0, for all c in the slice, all states with G_u, G_v < a, all real t with C1, C2 >= 0.
*Degrees.* For fixed c, m_u, m_v, t, z's and class, E is affine in 1/d_u and affine in 1/d_v. So it is enough that for each (c,m_u,m_v,t) ONE pair of z's gives E >= 0 at all (at most four) combinations of end points of the two degree classes.
*p_v != 0*, as c is not an integer; so D_v >= |p_v| > 0.

## 4b. Star-only slices (no induction)
Here G itself is treated: P = D - cI, c = mean degree, so d_v = c + p_v exactly and sum p_v = 0. LE = 2 sum mu_v, so it is enough that sum_v (mu_v - a) + a alpha(G) - b sum_v p_v >= 0; b is a free number because sum p_v = 0.
*Active and inactive vertices.* For some degrees j a bound M_j > 0 is given (M_j = 0 for the others). v is active if m_v < M_j, j = d_v >= 1. Let I be the set of active v with h_v > h_w for all ACTIVE neighbours w; I is independent, and isolated vertices are added to it. Lemma 3 and 2.5 hold with w running over the active neighbours only. Let P_v = P(v in I).
 Isolated v: mu_v = 0, p_v = -c, contribution bc >= 0. Inactive v: P_v = 0 and the condition (own) mu_v - a - b p_v >= 0 is checked for all j >= 1, m >= M_j.
For an edge uv with u active put, with d = d_u, multipliers kappa_u, zeta_u >= 0 affine in m_u on the cell, reference weights with sum <= 1, z >= 0 free,
  e(u;v) = (mu_u - a - b p_u + a C_u)/d + a [v active] f_u(rho,V_v) - kappa_u [ t(1-t) - mu_u nu_u/d ] - (zeta_u/d) [ mu_u - 2zt + z^2 (nu_v + p_v/d) ],   and for v inactive e(v;u) = (mu_v - a - b p_v)/d_v.
E(u,v) = e(u;v) + e(v;u) - (the theta terms of section 4, with W = the ACTIVE vertices with degree in U). By (4), (5), (7) (true for any vertex set W), sum_v (mu_v - a - b p_v + a P_v) >= sum over edges with an active end of E. So it suffices that E >= 0 for all states with C1, C2 >= 0.
Checked: active-active pairs and active-inactive pairs with j_v <= n_0+8 (n_0 = integer part of cl), m_v <= 3, by boxes. For m_v >= 3 or j_v > n_0+8 the crude bound t(1-t) <= 1/4, z = 0 is used, with (mu_v-a-bp_v)/d_v >= the minimum of its values at m_v = 3 over 1 <= j <= n_0+8, of its value at j = n_0+9, m = 0, and of its limit 1-b.
Files cert16L/s_cl_ch.txt: `cl ch a 10^4b`; theta's; cells `j m_lo m_hi eps kappa kappa zeta zeta k` + k entries `type rho n_0 10^4 q` (reference of degree j). Checkers chk3.cpp and chkL2.py, same techniques as in 5 and 6.

## 5. Certificate and checker 1
**refs.txt**: nodes; then per reference star: type, name (degree, rho, n_0: only a label), lam, cst, gam_i, W_i. Produced by `mkref.py`: L0_i rounded to 6 decimals, then cst and W_i from closed formulas (integrals of e^{alpha+beta x} times 1, x against gamma) with 40 digits, W rounded up and cst down in the 12th decimal.
**ftab.txt**: points (b_k rounded up, F rounded down) from 40 digits; chords between them lie below F, as F is increasing and concave.
**cert16/h_cl_ch.txt**: line 1 `cl ch a 10^4b 10^4Lam`; then the theta's (`jmin jmax 10^4 theta`: U = {jmin..jmax}); then the cells: `j d_lo d_hi m_lo m_hi eps  kappa(m_lo) kappa(m_hi) zeta(..) zeta(..) r(..) r(..)  k` (multipliers times 10^4) and k entries `type degree rho n_0 10^4 q`.
**chkH.cpp** (`./chkH refs.txt ftab.txt slice`; interval arithmetic in doubles, after every operation the ends are moved outwards by 3e-16|x| + 1e-300, which exceeds the rounding error). It checks: signs, kappa <= 1, sum q <= Lam, eps a function of j; 0 < b < 1, slice inside an open unit interval;
 coverage: for each j with a - g(j-c) > 0 somewhere on the slice and each 2 <= d <= j the cells cover 0 <= m <= max(a - g); condition (K2); and (EI):
 for each pair of cells, boxes in (m_u,m_v,t,c), |t| <= max sqrt(mu_u mu_v), are bisected until one of the following is certain: a minor is negative; G_u > a or G_v > a; or, with z's chosen at the centre of the box, for each combination of degree end points E - y1 C1 - y2 C2 >= 0 for some y1,y2 >= 0.
 The last is shown by the mean value form (value at the centre minus sum of half width times gradient range, gradients by automatic differentiation). In it f_u is replaced by a lower bound alpha + beta rho - gamma V valid for all feasible points of the box: from tables on a grid of rho, using that f is increasing in rho and, for type N, that for b's fixed at one V the bracket is affine in V.
 Feasible points satisfy |rho| <= sqrt(mu_u mu_v/(V_u V_v)), which bounds the range of rho.
## 6. Checker 2 and tests
**chkH2.py** (numpy, written from sections 2-5): affine arithmetic instead of gradients (every quantity is c + sum g_i e_i + [-r,r]), other branching, own table of F (bisection on H(s) = b), own recomputation of W and cst by Gauss-Legendre quadrature with slack 1e-9, rational arithmetic for coverage and (K2). It uses plain doubles and accepts a box only if the bound exceeds 1e-6; accumulated rounding is far below that, but this is an estimate, not directed rounding.
What the checkers share: the same author, sections 2-4, and the parameters in refs.txt.
*Tests on true matrices* (floating point; `testH.py`, `testL.py`): random graphs, spectral pair, certified multipliers. Hybrid slices [6.15,6.18], [9.175,9.2025], [5.125,5.165]: 120 graphs, 1367 stars; star bound against Monte Carlo (20000 samples): smallest difference -.0003 (inside the sampling error);
 sum T + Lam sum L - sum E >= .36; smallest E .083. Star-only slices [4,4.025], [4.97,5], [6.1,6.125]: 120 graphs, 2698 active stars: smallest difference +.0009, sum L - sum E >= .36, smallest E .029.
*Independent evaluation* (`indepE.py`): 2184 random feasible points in boxes accepted by chk3 (a slice at a = 3/4): E computed by a separate program was never below the certified bound.
*Mutations* (`mutH.py`, chkH on the slice [6.15,6.18]): rejected: zeta = 0; kappa = 0; star weights halved; Lam = 0; a = .82; b + .03; a cell removed; weights above Lam; range prolonged by .05 (the last five at side conditions, so they say nothing about the box test).

*Least certain steps, for a referee:* Lemma 1 (the iteration), the inequality for R in 2.4, the linear form 2.5 (log-concavity, sign of L_i), the shared z over degree end points, the f_N table (monotonicity and the tangent in V), and the outward rounding constant 3e-16.

## 7. Certified mean degrees
67 slices, each accepted by checker 1 and by checker 2. Their union is
   **[4, 4.285], [4.495, 5.285], [5.49, 5.65], [6.05, 6.285], [7.13, 7.285], [8.15, 8.285], [9.165, 9.285], [10.185, 10.285], [11.195, 11.21625].**
Results of others with which this combines (not proved here): (a) LE >= (8/5) tau for mean degree <= 4.77 (bounded-degree/, exact certificate); (b) LE >= (8/5) tau for fractional part in [9/32, 1/2] (`../fractional-part/`, proved in Lean).
**Corollary (with (a) and (b)). LE(G) >= (8/5) tau(G) if the mean degree is at most 5.65, or lies in [6.05, 6.5], [7.13, 7.5], [8.15, 8.5], [9.165, 9.5], [10.185, 10.5] or [11.195, 11.21625].** New here: (4.77, 5.28], (5.5, 5.65], and the parts below fractional part 9/32 for 6 to 11.
Not certified: (5.65, 6.05); above fractional part 1/2 from 6.5 on; the neighbourhoods of the integers from 6 on; (11.21625, 11.28); everything from 12 on. For (11.21625, 11.285] and [12.205, 12.285] the linear programs have positive margin at the points tried, but no certificate was completed.
Checker 2 used 1000, 1500, 2000 or 4000 grid points for rho (variable NG; the star-only version always 2000). On three hybrid slices the coarser grid did not finish (no conclusion) and the finer one did.
Files that were rejected or abandoned are in `rejected/`. Star-only and hybrid slices overlap in places; one of them is enough.

| slice | kind | b | checker 2 |
|---|---|---|---|
| [4, 4.025] | star | 0.6347 | yes |
| [4.025, 4.05] | star | 0.6243 | yes |
| [4.05, 4.097] | hybrid | 0.5968 | yes |
| [4.097, 4.144] | hybrid | 0.5948 | yes |
| [4.144, 4.191] | hybrid | 0.5937 | yes |
| [4.191, 4.238] | hybrid | 0.5937 | yes |
| [4.238, 4.285] | hybrid | 0.5946 | yes |
| [4.495, 4.54] | hybrid | 0.6196 | yes |
| [4.54, 4.585] | hybrid | 0.6309 | yes |
| [4.585, 4.63] | hybrid | 0.6099 | yes |
| [4.63, 4.675] | hybrid | 0.6229 | yes |
| [4.675, 4.72] | hybrid | 0.6326 | yes |
| [4.72, 4.765] | hybrid | 0.6335 | yes |
| [4.765, 4.81] | hybrid | 0.6332 | yes |
| [4.81, 4.855] | hybrid | 0.6318 | yes |
| [4.85, 4.88] | star | 0.6320 | yes |
| [4.855, 4.9] | hybrid | 0.6328 | yes |
| [4.88, 4.91] | star | 0.6384 | yes |
| [4.91, 4.94] | star | 0.6440 | yes |
| [4.94, 4.97] | star | 0.6489 | yes |
| [4.97, 5] | star | 0.6520 | yes |
| [5, 5.03] | star | 0.6515 | yes |
| [5.03, 5.06] | star | 0.6391 | yes |
| [5.06, 5.09] | star | 0.6267 | yes |
| [5.065, 5.085] | hybrid | 0.6054 | yes |
| [5.085, 5.125] | hybrid | 0.6044 | yes |
| [5.125, 5.165] | hybrid | 0.6029 | yes |
| [5.165, 5.205] | hybrid | 0.6022 | yes |
| [5.205, 5.245] | hybrid | 0.6021 | yes |
| [5.245, 5.285] | hybrid | 0.6029 | yes |
| [5.49, 5.53] | hybrid | 0.6228 | yes |
| [5.53, 5.57] | hybrid | 0.6332 | yes |
| [5.57, 5.61] | hybrid | 0.6155 | yes |
| [5.61, 5.65] | hybrid | 0.6278 | yes |
| [6.05, 6.075] | star | 0.6421 | yes |
| [6.075, 6.1] | star | 0.6315 | yes |
| [6.1, 6.125] | star | 0.6250 | yes |
| [6.105, 6.12] | hybrid | 0.6096 | yes |
| [6.12, 6.15] | hybrid | 0.6090 | yes |
| [6.15, 6.18] | hybrid | 0.5987 | yes |
| [6.18, 6.21] | hybrid | 0.5935 | yes |
| [6.21, 6.2475] | hybrid | 0.6077 | yes |
| [6.2475, 6.285] | hybrid | 0.6083 | yes |
| [7.13, 7.145] | hybrid | 0.6129 | yes |
| [7.145, 7.18] | hybrid | 0.6124 | yes |
| [7.18, 7.215] | hybrid | 0.6117 | yes |
| [7.215, 7.25] | hybrid | 0.6116 | yes |
| [7.25, 7.285] | hybrid | 0.6121 | yes |
| [8.15, 8.165] | hybrid | 0.6154 | yes |
| [8.165, 8.195] | hybrid | 0.6150 | yes |
| [8.195, 8.225] | hybrid | 0.6146 | yes |
| [8.225, 8.255] | hybrid | 0.6146 | yes |
| [8.255, 8.285] | hybrid | 0.6151 | yes |
| [9.165, 9.175] | hybrid | 0.6174 | yes |
| [9.175, 9.2025] | hybrid | 0.6172 | yes |
| [9.2025, 9.23] | hybrid | 0.6169 | yes |
| [9.23, 9.2575] | hybrid | 0.6169 | yes |
| [9.2575, 9.27125] | hybrid | 0.6174 | yes |
| [9.27125, 9.285] | hybrid | 0.6178 | yes |
| [10.185, 10.21] | hybrid | 0.6189 | yes |
| [10.21, 10.235] | hybrid | 0.6241 | yes |
| [10.235, 10.2475] | hybrid | 0.6269 | yes |
| [10.2475, 10.26625] | hybrid | 0.6245 | yes |
| [10.26625, 10.285] | hybrid | 0.6261 | yes |
| [11.195, 11.200625] | hybrid | 0.6230 | yes |
| [11.200625, 11.20625] | hybrid | 0.6235 | yes |
| [11.20625, 11.21625] | hybrid | 0.6241 | yes |

## 8. Limits
* Star-only at a = 4/5: the linear program is negative by about .005 at c = 6.00-6.02 and 5.97-5.99, by .003 at 5.70, and by .014 at 7.00 [floating point, grid]. Binding at 6: the state p = 1, m about 1/4, t about 3/4 (local state of a graph like Clebsch or GQ(2,4)) together with K_5. At c = 9 it must fail: local maxima give 5.25 of 6 at GQ(2,4).
* Hybrid without a penalty for lost edges: K_n, K_{n+1} and K_2 leave no b in a neighbourhood of each integer n >= 5 (`win.py`). Above fractional part about .65 edges between two vertices of degree 2 with p about 1.2 bind.
* A weaker constant: a = 3/4 star-only, checker 1 accepted some slices with c in [6, 10] (cert15/); that work was put on hold and is not claimed as a theorem.

## 9. Files
PROOF.md, NOTES.md; refs.txt, ftab.txt (mkref.py, star2.py); cert16/, cert16L/; chkH.cpp, chk3.cpp (checker 1); chkH2.py, chkL2.py (checker 2); logs check1.log, check2.log; table.py.
Search (not trusted): lpHC.py, driveH.py, lpC.py, gen.py, drive.py. Tests: testH.py, testL.py, indepE.py, mutH.py. Run `./chkH refs.txt ftab.txt cert16/h_*.txt` and `python3 chkH2.py cert16/h_*.txt`, one file at a time (`chk3`, `chkL2.py` for cert16L).
