# Laplacian energy against vertex cover number for graphs of maximum degree 2, 3 and 4

STATUS 2026-12-30. Part A: complete proof by hand (sharp constant). Part B: proof by hand up to one polynomial inequality (EI), which is certified by finite lists of rational inequalities (`cert/*`),
all verified in exact rational arithmetic by `chk_s1.py`. Part C: the examples are verified exactly (`upper_check.py`); the statements marked NUMERICAL or CONJECTURE are not proved.
Written by one AI agent and refereed by another (REVIEW.md), which found no gap; its corrections are included. Later proved in Lean (`../lean/MaxDegree.lean`, `../lean/FewCycles.lean`), and not read by a human expert. In this repository `chk_s1.py` is `check.py`, `upper_check.py` is `check_examples.py`, and `cert/` is `certificates/`; the generators, test scripts and search programs are not included. Self-contained, except that Theorem B2(ii) quotes the 12/7 theorem of `bounded-degree/PROOF.md`.

## 0. Results

LE(G) = ||L - dbar I||_* (sum of |eigenvalues|), dbar = mean degree, tau = vertex cover number, alpha = n - tau. lambda_k := inf of LE/tau over all graphs with at least one edge and maximum degree <= k, connected or not.

| class | proved lower bound | best example | status |
|---|---|---|---|
| max degree <= 2 | lambda_2 = (43 sqrt5 - 15)/41 = 1.979291 | x C_5 + y K_2, mean degree -> (5-sqrt5)/2 | **sharp, proved** (infimum, not attained) |
| max degree <= 3 | 11/6 = 1.8333; 48/25 if dbar <= 2; 93/50 if dbar in [2, 2.2] or [2.8, 3]; 246/125 = 1.968 if dbar <= 1.34 or >= 2.98 | x K_3 + y M_8, limit 16 sqrt15 - 60 = 1.967734; 5 K_3 + 2 M_8 has 61/31 = 1.967742 | gap 0.134; upper value conjectured sharp |
| max degree <= 4 | 7/4 = 1.75 unless 2.93 < dbar < 3.05; 12/7 = 1.7143 there | 4 K_3 + C_12(2,3): LE = 30, tau = 16, ratio **15/8** = 1.875, attained, dbar = 3 | gap 0.161; upper value conjectured sharp |
| connected, max degree <= 2 | 2 | K_2, C_3, C_4 | sharp, proved |
| connected, max degree <= 3 or 4 | 11/6; 7/4 or 12/7 as above | K_2, K_3, K_4: ratio 2 | conjecture 2 |

M_8 = Wagner graph = Moebius ladder on 8 vertices = circulant C_8(1,4); C_12(2,3) = circulant (4-regular, triangle-free, alpha = 4).

## 1. The dual inequality

For a real c and a graph H put E_c(H) = ||L_H - cI||_*, Phi_c(H) = tr (L_H - cI)^+, b_c(H) = 2m_H - c n_H = tr(L_H - cI). So E_c = 2 Phi_c - b_c. All are additive over components, and sum b_c = 0 when c = dbar(G). Hence

**(1.1)** If for a given c there is a real s with E_c(H) >= lambda tau(H) + s b_c(H) for every component H of G, and dbar(G) = c, then LE(G) >= lambda tau(G).

Conversely (LP duality) the best lambda for unions of a finite list of connected graphs at mean degree c is the largest lambda for which such an s exists; an optimum uses at most two different components, and the infimum over c gives the
constant of the class. This is how the examples were found.

## Part A. Maximum degree at most 2

delta := (97 - 43 sqrt5)/41 = 0.020709..., lambda_2 := 2 - delta = (43 sqrt5 - 15)/41. gamma := (5 - sqrt5)/2 = 1.38197, k0 := 6 - 2 sqrt5 = 1.52786.

**Theorem A.** Every graph G with maximum degree <= 2 and at least one edge has LE(G) > lambda_2 tau(G). The constant is best possible. For connected G, LE(G) >= 2 tau(G), with equality for K_2, C_3, C_4.

Facts used. P_n has Laplacian eigenvalues 2 - 2cos(pi j/n), 0 <= j < n, tau = floor(n/2); C_n has 2 - 2cos(2 pi j/n), tau = ceil(n/2).
*Pinching:* ||X||_* >= sum of the trace norms of the diagonal blocks of X for any partition of the index set; a 2x2 block with off-diagonal entries -1 has trace norm >= 2.
For odd n: sum_j |2cos(2 pi j/n)| = 2/sin(pi/2n) >= 4n/pi.

**Lemma A1.** 2 Phi_c(H) >= (4 - 2c) tau(H) for 0 <= c <= 2 and H = P_n (n >= 1) or C_n (n >= 3).
Proof. P_n: the eigenvalues with j >= n/2 are >= 2 and there are floor(n/2) = tau of them. C_n: the eigenvalues >= 2 are those with n/4 <= j <= 3n/4. Their number is n/2+1, n/2, (n+1)/2 = tau for n = 0, 2, 3 mod 4. For n = 4k+1 it is
2k = tau - 1; then use also j = k: Phi_c >= sum_{j=k+1}^{3k} (lambda_j - c) + (lambda_k - c) = tau(2-c) + sum_{j=k+1}^{3k} (-2cos(2 pi j/n)) - 2cos(2 pi k/n) >= tau(2-c) + 1/sin(pi/2n) - 2, since the positive and negative parts of the
numbers 2cos(2 pi j/n) have the same sum 1/sin(pi/2n); and 1/sin(pi/2n) >= 1/sin(pi/10) > 3.2. QED

**Lemma A2.** Let 1 + delta/2 <= c < 2 and s := -delta/(2(c-1)), so -1 <= s < 0. Then E_c(H) >= lambda_2 tau(H) + s b_c(H) for H = P_n (n >= 1) and C_n (n >= 3). Equality holds only for K_2; for K_1 with s = -1; and for C_5 with c = gamma.
Proof. Write lambda_2 = 2 - delta.
*K_1:* E_c = c >= |s| c = s b_c.
*P_n, n = 2k:* pairing consecutive vertices, E_c >= 2k. b_c = 2(2k-1) - 2kc = 2k(2-c) - 2. The claim follows from delta k >= |s|(2 - 2k(2-c)) = delta (1 - k(2-c))/(c-1), i.e. k(c-1) + k(2-c) = k >= 1. Equality iff k = 1.
*P_n, n = 2k+1 >= 3:* pairing all vertices but an end vertex (diagonal entry 1-c), E_c >= 2k + c - 1. b_c = 4k - c(2k+1). The difference of the two sides is at least
delta k + c - 1 + delta(4k - c(2k+1))/(2(c-1)) = c - 1 + delta(2k-c)/(2(c-1)) > 0.
*C_n:* b_c = n(2-c) > 0 and s < 0, so E_c >= 2 tau is more than enough. n even: E_c >= n by pairing. n = 3: E_c = c + 2(3-c) = 6 - c > 4.
 n >= 7 odd: with x = 2 - c in [0,1), E_c = F(x) := sum_j |x - 2cos(2 pi j/n)|, a convex function of x. F'(0+) = #{cos < 0} - #{cos > 0} = -1 for n = 1 mod 4 and +1 for n = 3 mod 4 (no cosine vanishes, n odd).
 n = 7: F(x) >= F(0) = 2/sin(pi/14) > 8.98 > 8. n >= 9: F(x) >= F(0) - x >= 4n/pi - 1 > n + 1, because n(4/pi - 1) > 2 for n >= 8.
*C_5:* the eigenvalues are 0, gamma (twice), 5 - gamma (twice). E_c = 10 - 3c for c <= gamma and E_c = c + 2 sqrt5 for gamma <= c < 2. The claim is E_c - 6 + 3 delta + 5 delta(2-c)/(2(c-1)) >= 0, i.e. E_c - 6 + delta(c+4)/(2(c-1)) >= 0, i.e.
     g(c) := 2(6 - E_c)(c-1)/(c+4) <= delta.
 For c <= 4/3 or c >= k0, 6 - E_c <= 0. For 4/3 <= c <= gamma, 6 - E_c = 3c - 4 and (c-1)/(c+4) increase, so g(c) <= g(gamma). For gamma <= c <= k0, 6 - E_c = k0 - c and the logarithmic derivative of g is
 -1/(k0-c) + 1/(c-1) - 1/(c+4) < -1/(k0-gamma) + 1/(gamma-1) < -6.8 + 2.7 < 0, so g(c) <= g(gamma). Finally g(gamma) = 2(k0-gamma)(gamma-1)/(gamma+4) = (7-3 sqrt5)(3-sqrt5)/(13-sqrt5) = (36-16 sqrt5)/(13-sqrt5) = delta. QED

**Proof of Theorem A.** Let c = dbar(G) > 0, a rational number <= 2.
c < 1 + delta/2: Lemma A1 and additivity give LE = 2 Phi_c(G) >= (4-2c) tau > (2-delta) tau. (c = 1 + delta/2 is impossible, delta is irrational.)
1 + delta/2 < c < 2: (1.1) and Lemma A2. Equality would need all components equal to K_2 (K_1: s > -1 here; C_5: c = gamma is irrational), but then c = 1. So the inequality is strict.
c = 2: G is a union of cycles, and E_2(C_n) >= 2 tau: shown in Lemma A2 for n != 5 (x = 0 allowed), and E_2(C_5) = 2 + 2 sqrt5 > 6.
*Sharpness.* x C_5 + y K_2 has mean degree c = (10x+2y)/(5x+2y), and as c -> gamma through rationals, LE/tau = (x E_c(C_5) + 2y)/(3x+y) -> (x E_gamma(C_5) + 2y)/(3x+y) with x : y = (2 gamma-2) : (10-5 gamma), for which b = 0
and equality holds in both dual inequalities, so the limit is lambda_2. (C_5 + 4K_2: ratio (2 sqrt5 + 122/13)/7 = 1.97954.)
*Connected.* c = dbar, b = 0. P_n: E_c >= 2 floor(n/2) by pairing. C_n: c = 2, done above. QED

## Part B. Maximum degree at most 3 and at most 4

**Theorem B1.** Maximum degree <= 3 implies LE(G) >= (11/6) tau(G). If dbar <= 2: LE >= (48/25) tau. If dbar in [2, 11/5] or [14/5, 3]: LE >= (93/50) tau. If dbar <= 134/100 or dbar >= 298/100: LE >= (246/125) tau.
(246/125 = 1.968 exceeds the conjectured constant 1.96773..., so a graph below the conjectured constant would have 1.34 < dbar < 2.98.)
**Theorem B2.** Maximum degree <= 4 implies (i) LE(G) >= (7/4) tau(G) if dbar <= 293/100 or dbar >= 305/100; (ii) LE(G) >= (12/7) tau(G) always [the remaining dbar < 3.59: `bounded-degree/PROOF.md`, first row of its table, which depends on the certificate `n3_c3.59` there].

The scheme (peeling closed neighbourhoods, averaging, Bernstein certificates) is that of `bounded-degree/PROOF.md`. New here: the diagonal entries are k - c with an INTEGER label k <= Delta. There are then only 3 (Delta = 3) or 6 (Delta = 4) kinds of
vertices, the parameter b may depend on c, and three simple families of inequalities suffice.

### B1. The statement that is proved by induction

Delta in {3,4}; 0 <= c <= Delta real; 0 < a < 1, 0 <= b <= 1 real. A *labelled graph* is a graph H with integers k_v, d_H(v) <= k_v <= Delta. p_v := k_v - c, X := diag(p_v) - A_H, Phi(H) := tr X^+.

**(N)** Phi(H) >= a tau(H) + b sum_v p_v   for every labelled graph H.

(N) for some b (any b) implies LE(G) >= 2a tau(G) for every G with maximum degree <= Delta and dbar(G) = c: take k_v = d_G(v). Then X = L - cI has trace 0, so LE = 2 Phi and sum p_v = 0.
Labels stay admissible when vertices are deleted. A certificate gives, for a "c-cell" [c0,c1], numbers b0, b1 and proves (N) for all c in the cell with b = b(c) the affine function with b(c0) = b0, b(c1) = b1.

### B2. Notation and lemmas

X = M - N, M = X^+, N = X^- (PSD, MN = 0). mu_u = M_uu, nu_u = N_uu, p_u = mu_u - nu_u, m_u = min(mu_u,nu_u) >= 0, Th_u = max(mu_u,nu_u), G_u = mu_u - b p_u.
So p >= 0: mu = m+p, nu = m, G = m + (1-b)p; p <= 0: mu = m, nu = m+|p|, G = m + b|p|.
Edge u~v: t = t_uv := -M_uv; then N_uv = 1 - t. If u != w are not adjacent, M_uw = N_uw. |xi_u|^2 := sum of M_uw^2 over w != u not adjacent to u.
 C1 := mu_u mu_v - t^2 >= 0,  C2 := nu_u nu_v - (1-t)^2 >= 0  for edges; for non-adjacent u, w: M_uw^2 = N_uw^2 <= nu_u nu_w.
 Row u of MN = 0:  sum_{v~u} t(1-t) = mu_u nu_u + |xi_u|^2 = Th_u m_u + |xi_u|^2.                                   (2.1)

L1. (pinching) tr X^+ = max{tr QX : 0 <= Q <= I}. Hence Phi(H) >= tr(X[W])^+ + tr(X[V-W])^+ for every W. If X = R - R' with R, R' PSD, then tr X^+ <= tr R; hence Phi(H) >= sum_{u in W} mu_u + Phi(H-W).
L2. Z PSD, v an index, S other indices, z = Z[S,v], D >= Z_vv, D > 0: Z[S] - z z^T/D is PSD. [Cauchy-Schwarz.]
L3. v not isolated, S = V - N[v]: Th_v > 0 and Phi(H) >= Phi(H[S]) + sum_{u in N[v]} mu_u + |xi_v|^2/Th_v.
 [Th_v = 0 would make row v of X zero. On S the columns v of M and N coincide, = xi. X[S] = (M[S] - xi xi^T/Th_v) - (N[S] - xi xi^T/Th_v), both PSD by L2; now L1.]

### B3. Induction on |V(H)|

(0) x isolated: Phi(H) = max(p_x,0) + Phi(H-x), tau does not change, and max(p_x,0) >= b p_x since 0 <= b <= 1.
(1) G_x >= a for some x: Phi(H) >= mu_x + Phi(H-x) >= mu_x + a(tau(H)-1) + b(sum p - p_x) >= a tau(H) + b sum p.
(2) v has degree 1, neighbour u: by pinching Phi(H) >= Phi(K_2; k_v, k_u) + Phi(H-u-v), and tau(H) <= 1 + tau(H-u-v). So (N) follows from
  **(K2)** Phi(K_2; k,k') >= a + b(k + k' - 2c) for 1 <= k <= k' <= Delta, where Phi(K_2;k,k') = max{0, k+k'-2c, (k+k')/2 - c + sqrt(1 + ((k'-k)/2)^2)}.
(3) Otherwise all degrees are >= 2 and G_u < a for all u. By L3, induction, and tau(H) <= d_v + tau(H[S]) (take N(v) into the cover), for every v
  Phi(H) - a tau(H) - b sum p >= T_v := sum_{u in N[v]} G_u + |xi_v|^2/Th_v - a d_v.   So it suffices that **sum_v T_v >= 0**.

### B4. Three families of inequalities

Let u have neighbourhood B, |B| = d >= 2, e(B) = number of edges inside B, J = all-ones matrix on B.
**(K)** |xi_u|^2/Th_u = sum_{v~u} t(1-t)/Th_u - m_u >= 0.   [(2.1)]
**(R)** R_u := sum_{v~u} [ nu_v + p_v/d - t^2/Th_u ] >= 0.
 Proof. By L2, M[B] - t t^T/Th_u and N[B] - (1-t)(1-t)^T/Th_u are PSD (t = vector of the t_uv). With the projector J/d, rho = mean of t and V = sum (t-rho)^2:
 tr N[B] = tr((I-J/d)N[B]) + tr((J/d)M[B]) - tr((J/d)X[B]) >= V/Th_u + d rho^2/Th_u - (sum p_v - 2e(B))/d >= sum t^2/Th_u - sum p_v/d. QED
**(S)** Let om_1,...,om_g be functions of the type (k,d) of a vertex, K_uv := sum_i om_i(u) om_i(v), and V_u := K_uu mu_u p_u (mu_u+nu_u). Then sum over all edges uv of C_K(u,v) >= 0, where
  C_K(u,v) := V_u/d_u + V_v/d_v + (K_uu nu_u + K_vv nu_v) t(1-t) - 2 K_uv t^3.
 Proof. The entrywise product K o M o M o M is PSD (Schur), so 0 <= sum_u K_uu mu_u^3 - 2 sum_{edges} K_uv t^3 + sum_{(u,w) non-adjacent, ordered} K_uw M_uw^3. Add 0 = sum_u K_uu nu_u ( sum_{v~u} t(1-t) - mu_u nu_u - |xi_u|^2 ), i.e. (2.1).
 A non-adjacent ordered pair then contributes M_uw^2 [K_uw M_uw - (K_uu nu_u + K_ww nu_w)/2] <= 0, because |K_uw| <= sqrt(K_uu K_ww) and |M_uw| <= sqrt(nu_u nu_w). And mu^3 - mu nu^2 = mu p(mu+nu). QED
 (The bound |M_uw|^2 <= m_u m_w would be false in general when p_u and p_w have opposite signs; nu must be used on both sides.)

### B5. The edge inequality

sum_v T_v = sum_u [ (d_u+1) G_u - a d_u + |xi_u|^2/Th_u ]. Let kap_u <= 1 be a constant for each type (k,d), and lam_u = l0 + l1 m_u >= 0 with l0, l1 constants for each type. Put
  e(u;v) := G_u(1+1/d_u) - a + kap_u [ t(1-t)/Th_u - m_u/d_u ] - lam_u [ nu_v + p_v/d_u - t^2/Th_u ],     E'(u,v) := e(u;v) + e(v;u) - C_K(u,v).
Summing over the edges, with (2.1):  sum_v T_v = sum_{edges} E' + sum_{edges} C_K + sum_u [ (1-kap_u)|xi_u|^2/Th_u + lam_u R_u ] >= sum_{edges} E'(u,v). Hence (N) for the given c follows from (K2) and

**(EI)** E'(u,v) >= 0 for all pairs of types (k,d), (k',d') with 2 <= d <= k <= Delta, 2 <= d' <= k' <= Delta, and all m_u, m_v >= 0 and t with G_u < a, G_v < a, Th_u, Th_v > 0, C1 >= 0, C2 >= 0.

This is an inequality in four real variables (c, m_u, m_v, t) for each of the 6 (Delta = 3) or 21 (Delta = 4) unordered pairs of types.

### B6. Certificates

*Multiplier file* `cert/NAME.txt`. First line: a, Delta, number of cells. For each cell a line c0 c1 b0 b1 g, then one line per type (order (2,2),(3,2),[(4,2)],(3,3),[(4,3),(4,4)]):  k d cap kap l0 l1 om_1 ... om_g. All numbers rational.
The cells are chosen so that no k in {2,..,Delta} lies strictly inside a cell, so the sign of each p = k - c is constant on it and mu, nu, Th, G are polynomials.
The checker verifies, exactly: the cells are adjacent and cover the claimed interval; 0 <= b0, b1 <= 1; (K2) for all c in the cell (by subdivision of the cell, on each part one of the three linear functions minus the right side, a quadratic, has
nonnegative Bernstein coefficients; the square roots are replaced by rational lower bounds, whose squares are checked); G(c, m=cap) >= a on the cell, so that G < a implies m < cap (types with cap = 0 do not occur in case (3));
kap <= 1; l0 >= 0 and l0 + l1 cap >= 0; and that |t| <= 2 and t >= -1/2. [t^2 <= mu_u mu_v and (1-t)^2 <= nu_u nu_v, so mu <= 2 and nu <= 3/2 suffice; mu = G + bp < a + bp, or, if p >= 0, mu <= G/(1-b) < a/(1-b); nu = G - (1-b)p < a - (1-b)p if p <= 0, and nu = m <= G < a if p >= 0.]
*Tree file* `cert/NAME.tree`. For each cell and each unordered pair of types with positive caps a root box [c0,c1] x [0,cap_u] x [0,cap_v] x [-1/2,2], and a binary tree of bisections; each leaf has six rationals y1..y6 >= 0 (units 1/4096).
Format: `R q i j` starts the root for cell q (from 0) and types i <= j in the order of the multiplier file; then the tree in preorder; `S k` halves axis k (0 = c, 1 = m_u, 2 = m_v, 3 = t), lower half first; `L y1 ... y6` is a leaf.
*Leaf test.* On a leaf box consider the polynomial
  F := Th_u Th_v E' - (y1 + y5 Th_u Th_v) C1 - (y2 + y6 Th_u Th_v) C2 - y3 (a - G_u) - y4 (a - G_v).
It has degree <= 5 in c, <= 3 in m_u, <= 3 in m_v, <= 3 in t. [c: p, Th, b are of degree <= 1, G of degree <= 2; Th_u Th_v G: 4; Th_u Th_v V: 2 + 3 = 5; the others less. m_u: Th_u V_u has degree 1 + 2, all other terms <= 2 (V has degree 2 in m since
mu p (mu+nu) is quadratic). t: K_uv t^3.] From the values at the 6 x 4 x 4 x 4 grid of equidistant points one gets the 384 Bernstein coefficients on the box; the leaf is accepted if all are >= 0. Then F >= 0 on the box, hence E' >= 0 at every
point of the box that satisfies the conditions of (EI). No floating point is used.

| file | Delta | interval of dbar | 2a | cells | roots | leaves |
|---|---|---|---|---|---|---|
| d3 | 3 | [0, 3] | 11/6 | 9 | 54 | 877 |
| d3_0_2 | 3 | [0, 2] | 48/25 | 4 | 24 | 172 |
| d3_2_22 | 3 | [2, 11/5] | 93/50 | 2 | 12 | 85 |
| d3_28_3 | 3 | [14/5, 3] | 93/50 | 2 | 12 | 110 |
| d3_e1 | 3 | [0, 67/50] | 246/125 | 3 | 18 | 115 |
| d3_e2 | 3 | [149/50, 3] | 246/125 | 1 | 6 | 155 |
| d4_lo | 4 | [0, 293/100] | 7/4 | 6 | 111 | 570 |
| d4_hi | 4 | [305/100, 4] | 7/4 | 5 | 93 | 685 |
| d4 (not needed) | 4 | [358/100, 4] | 12/7 | 1 | 15 | 68 |

Commands: `python3 chk_s1.py cert/d3.txt cert/d3.tree 0 3` etc.; all outputs in `cert/all.ok` (about 2 minutes in total). The files were made by `mkcert.py` (LP for the multipliers, `lpu.py`) and `gens1.cpp` (trees); these use floating point and are not trusted.
This proves Theorem B1, and Theorem B2(i). Theorem B2(ii) for 2.93 < dbar < 3.05 is the quoted theorem. QED

Example of the multipliers (Delta = 3, cell 2.45 <= c <= 2.5, b from 137/250 to 14/25, kap = 1, one function om):
type (2,2): lam = 0, om = 4/25; type (3,2): lam = 29/200 - 41/200 m, om = 59/100; type (3,3): lam = 31/200 - 87/400 m, om = 61/100.

### B7. What limits the method

* (N) itself fails for larger a. For Delta = 3, c = 3 - q: K_2 with labels (3,3) gives 1 + q >= a + 2bq, and K_3 with labels (2,2,2) gives 2q >= 2a - 3b(1-q). Together a <= (3+q^2)/(3+q), whose minimum over q is 4 sqrt3 - 6 at q = 2 sqrt3 - 3.
  So 2a <= 8 sqrt3 - 12 = 1.8564 for any proof through (N) at c = 6 - 2 sqrt3 = 2.536.
* The three families stop at about 1.834 to 1.84 near c = 2.55 [NUMERICAL]: the uniform state "all vertices of type (3,3), m = .36, t = .64" satisfies them all. No condition on closed neighbourhoods only excludes it; it would be excluded by information at distance 2.
* For Delta = 4 and c = 3, K_2 with labels (4,4) (p = 1) gives a + 2b <= 2 and K_3 gives 3b >= 2a, so 2a <= 12/7: exactly at dbar = 3, where the best example lives, (N) gives nothing better than the known bound. This is the reason for the window.
  A version of (N) with a penalty for K_2(4,4) components was tried with an LP: about 1.74 at most.

## Part C. Examples, computations, conjectures

**C1 (exact).** For 2 <= c <= 4 - sqrt2: E_c(K_3) = 6 - c, E_c(M_8) = 16 - 2c [spectrum 0, 2, 2, 4-sqrt2 (x2), 4, 4+sqrt2 (x2)], tau = 2 and 5, b = 6 - 3c and 24 - 8c. Mixing with weights 8(3-c) : 3(c-2) gives mean degree c and
  LE/tau = r(c) = (2c^2 - 12c + 48)/(18 - c), with minimum 16 sqrt15 - 60 = 1.9677335 at c* = 18 - 4 sqrt15 = 2.50807 (r'(c*) = 0). c* is irrational, so the value is a limit. 5 K_3 + 2 M_8: n = 31, m = 39, tau = 20, LE = 1220/31, ratio 61/31.
**C2 (exact).** C_12(2,3) has Laplacian spectrum 0, 3 (x6), 4, 6 (x2), 7 (x2), tau = 8. 4 K_3 + C_12(2,3): n = 24, m = 36, dbar = 3, LE = 4*3 + 18 = 30, tau = 16, ratio 15/8.

**C3 (NUMERICAL, floating point, exhaustive).** With an explicit function s(c) (in `allc.cpp`), the dual inequality of section 1 with lambda = 16 sqrt15 - 60 holds for ALL c in [1,3] and all connected graphs of maximum degree <= 3 with n <= 16 vertices
(5.5 million graphs) and all connected cubic graphs with n = 18, 20. Equality only for K_3 (c >= 2.2) and M_8 at c = c*; the smallest slack over all graphs with 9 <= n <= 16 is 0.68.
So 16 sqrt15 - 60 is the exact constant for graphs of maximum degree <= 3 whose components have at most 16 vertices (up to rounding errors of size 1e-9 in the computation). For c < 1 see the known bound LE >= (4-2 dbar) tau.
The same with lambda = 15/8 for maximum degree <= 4, c in [1,4], n <= 12 (7.6 million graphs), and 4-regular graphs with n = 13, 14 (`allc4.cpp`); the dual LP on a grid of c also for 4-regular n = 15. Equality only for K_3 and C_12(2,3) at c = 3.
**C4 (NUMERICAL).** Simulated annealing of the dual slack over connected graphs, n <= 32 (degree 3) and n <= 28 (degree 4), at several c: recovers M_8 and C_12(2,3), finds nothing negative. At c* the slack per vertex of all other connected graphs found with n >= 7 is at least 0.055;
the smallest values are rings of copies of M_8 minus an edge (n = 16, 24, 32: 0.88, 1.44, 1.96).
**C5 (NUMERICAL).** Connected graphs: LE >= 2 tau for all connected graphs with maximum degree <= 3, n <= 16, and maximum degree <= 4, n <= 12, with equality only for n <= 6 and n <= 8 respectively; annealing over connected subcubic graphs up to n = 40 gives at least 2.14 for large n.

**Conjectures.** lambda_3 = 16 sqrt15 - 60; lambda_4 = 15/8; for connected graphs of maximum degree <= 3 (and <= 4) the constant is 2.

## Least certain steps (for a referee)

1. chk_s1.py: completeness of the roots, the degree bounds of B6, the bound on the range of t, and the treatment of types with cap = 0.
2. (S), in particular the sign of the contribution of non-adjacent pairs, and that K may depend on the type only (it is evaluated in H, after peeling).
3. B3 case (2): that (K2) is needed for the labels in the current graph, which can exceed the degrees.
4. Lemma A2 for C_5 and for odd n >= 7.
5. C3 is floating point: it is evidence, not proof.

## Literature

A short search (OpenAlex, alphaXiv; keywords Laplacian energy with vertex cover, independence number, matching number, maximum degree, chemical graphs) found no result for these classes. W. Ke (Zenodo, December 2026, 10.5281/zenodo.25621230) has
Lean disproofs of the constant 2; his graphs are dense. For independent sets in subcubic graphs: Harant, Henning, Rautenbach, Schiermeyer, Discrete Math. 308 (2008) 5829 [alpha >= (4n-m-lambda-tr)/7 for K_4-free graphs]; considered for a sharp proof, not used here.

## Tests (evidence only)

* `test_s1.py`: random labelled graphs, n <= 12, peeled as in B3, with true M, N: (N) holds (smallest slack .003 for d3, .16 for d4); the identity of B5 holds to 3e-14; R_u >= -3e-15, sum C_K >= 0, E' > 0 on all edges (about 38000). Same for the other certificates.
* `test_F.py` (exact): F of the checker equals its definition at 2700 random rational points. Mutated certificates (leaf or root removed, zero multipliers, a or b raised) are rejected.
* `test_A.py`: Lemmas A1, A2 for n < 80 on a fine grid of c. `upper_check.py`: C1, C2 and the algebra of Part A, exactly, with sympy.
