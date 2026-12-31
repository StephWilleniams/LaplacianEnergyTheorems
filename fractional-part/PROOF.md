# LE(G) >= (8/5) tau(G) when the mean degree has fractional part in [9/32, 1/2]

STATUS 2026-12-30. Section 1 and sections 4.1-4.3 are proofs by hand. They reduce the theorem to one inequality on edges (EI), which is certified by seven files of multipliers and a computer check.
Written by one AI agent and refereed by another (REVIEW.md), which re-derived every step and found no error. A third agent, a different AI model, also re-derived the argument by hand. The referee wrote `check.py` from the text, and it proves (EI) for all seven files in exact integer arithmetic. The theorem has since been proved in Lean (`../lean/Fractional.lean`). It has not been read by a human expert.
The author's own two checkers, `chk.cpp` and `chk2.py`, use floating point with controlled rounding. They are described in 4.4 and accept all seven files, but they are not included here because `check.py` replaces them. The numbers in the certificate files are the shortest decimals of double precision numbers and must be read as such; they are then multiples of 2^-20.
Section numbers are those of a longer working document. Sections 2, 3 and 5 of it are not included.

## 1. Notation and standard facts
H finite simple graph, A adjacency matrix, P = diag(p_v), X = P - A, tau = n - alpha, Phi(H,P) = tr X^+. L Laplacian, Q signless Laplacian, dbar mean degree, LE = ||L - dbar I||_*, QE = ||Q - dbar I||_*.
A *pair* for (H,P) is M, N >= 0 (PSD) with M - N = X; mu, nu are the diagonals, D_v = max(mu_v,nu_v), m_v = min(mu_v,nu_v), p = mu - nu. The *spectral pair* is M = X^+, N = X^-; then MN = 0.
Edge u~v: t = -M_uv, N_uv = 1 - t. Non-adjacent u != w: M_uw = N_uw. xi_v = column v of M on the vertices outside N[v].
(F1) X = R - R' with R,R' >= 0 implies tr X^+ <= tr R. Hence Phi(H) >= sum_W mu_u + Phi(H-W) for the spectral pair and every W, and sum_W mu_u >= Phi(H[W],P).
(F2) Z >= 0, z = Z[S,v], D >= Z_vv, D > 0: Z[S] - zz^T/D >= 0.
(F3) Spectral pair, v not isolated, S = V - N[v]: D_v > 0 and Phi(H) >= Phi(H[S]) + sum_{N[v]} mu_u + |xi_v|^2/D_v.
(F4) Spectral pair: sum_{v~u} t(1-t) = mu_u nu_u + |xi_u|^2 = D_u m_u + |xi_u|^2.  Minors: mu_u mu_v >= t^2, nu_u nu_v >= (1-t)^2.
Proofs. (F1) Pi = projector on the positive eigenspace of X: tr X^+ = tr(Pi X) <= tr(Pi R) <= tr R. For the consequences use X[V-W] = M[V-W] - N[V-W] and X[W] = M[W] - N[W].
(F2) (x.z)^2 <= (x^T Z[S] x) Z_vv by Cauchy-Schwarz for the form Z. (F3) On S the columns v of M and N coincide (no edges from v to S), both equal xi_v; subtract xi xi^T/D_v from M[S] and from N[S] (F2) and use (F1).
If D_v = 0 the rows v of M and N vanish, impossible if v has a neighbour. (F4) is the entry (u,u) of MN = 0. The minors are 2x2 minors of M and N.

## 4. Mean degrees that are not near an integer
**Observation.** p_v = d_v - dbar lies in Z - dbar. The two families that exclude a > 2/3 when P is arbitrary, K_2 with P = I and large K_n with P = -I, need p = +-1. If dbar is not close to an integer they do not occur.
Then no degree condition on P, no penalty and no account of lost edges is needed.

**Theorem L.** Let a = 4/5 and let [f1,f2], b be one of the seven strips
| strip | 9/32..5/16 | 5/16..11/32 | 11/32..3/8 | 3/8..13/32 | 13/32..7/16 | 7/16..15/32 | 15/32..1/2 |
|---|---|---|---|---|---|---|---|
| b | .625 | .622 | .596 | .594 | .599 | .600 | .612 |
| boxes, chk / chk2 | 43626 / 42116 | 49708 / 45302 | 38282 / 43398 | 39504 / 44384 | 44594 / 50972 | 45292 / 51172 | 57126 / 55374 |

For every real phi in [f1,f2], every finite simple graph H and every diagonal P with all p_v in Z - phi:   Phi(H,P) >= a tau(H) + b tr P.        (L)

*End points.* The strips are closed and consecutive ones share an end point, so they cover [9/32, 1/2] with nothing missing, both ends included. At a common end point (L) holds with either value of b; one proof uses one fixed phi and one fixed b throughout. phi is a real parameter of each box, not a sample.
**Corollary.** Let f be the fractional part of the mean degree dbar(G). If 9/32 <= f <= 1/2 then **LE(G) >= (8/5) tau(G)**. If 1/2 <= f <= 23/32 then **QE(G) >= (8/5) tau(G)**. The degrees and dbar are not bounded.
Proof. LE: P = D - dbar I has entries in Z - f, P - A = L - dbar I has trace 0, so LE = 2 Phi(G,P) >= 2a tau. QE: P = dbar I - D has entries in Z + f = Z - (1-f), P - A = -(Q - dbar I) has trace 0, and 1 - f is in [9/32, 1/2]. QED
(f is not 0, so G has an edge.)
**Corollary 2 (any mean degree; found by the helper agent n1f, checked by me).** Let G have n vertices and Laplacian eigenvalues lambda_i, let c' be a real number whose fractional part lies in a strip, with its number b.
 If c' <= dbar and #{lambda_i > c'} <= bn, or if c' >= dbar and #{lambda_i >= c'} >= bn, then LE(G) >= (8/5) tau(G).
 Proof. f(s) := tr(L-sI)^+ satisfies f(c') >= a tau + bn(dbar-c') by (L) for P = D - c'I. For c' <= dbar: f(dbar) = f(c') - int_{c'}^{dbar} #{lambda > s} ds >= f(c') - (dbar-c')#{lambda > c'} >= a tau. For c' >= dbar: f(dbar) >= f(c') + (c'-dbar)#{lambda >= c'} >= a tau. And LE = 2f(dbar). QED

### 4.1 Reduction to an inequality on edges
Fix phi in a strip, a = 4/5, and b. RHS(H) := a tau(H) + b tr P. Induction on the number of vertices; the empty graph is trivial. **The hypothesis p_v in Z - phi concerns the numbers p_v only, so it passes to every induced subgraph with P restricted, with the same phi and b.** (p_v is not recomputed from degrees.)
Take the spectral pair M,N of (H,P); after each deletion a new spectral pair is taken. Put g(p) := (1-b)p for p >= 0 and b|p| for p <= 0, and G_v := mu_v - b p_v = m_v + g(p_v) >= g(p_v). Write p_v = k_v - phi, k_v an integer.
 (i) *Isolated x.* mu_x = max(p_x,0) >= b p_x as 0 < b < 1, and tau(H-x) = tau(H). By (F1) and induction Phi(H) >= mu_x + Phi(H-x) >= RHS(H).
 (ii) *A vertex with G_x >= a.* Phi(H) >= mu_x + Phi(H-x) >= mu_x + a(tau(H)-1) + b(tr P - p_x) = RHS(H) + G_x - a >= RHS(H).
 (iii) *Large |p|.* If k_x <= -1 then G_x >= b|p_x| >= b(1+phi); if k_x >= 3 then G_x >= (1-b)(3-phi). Condition (C1): b(1+f1) >= a and (1-b)(3-f2) >= a. So these x fall under (ii). **From now on every k_v is 0, 1 or 2, and G_v < a for all v.**
 (iv) *Leaves and K_2 components.* Let u have degree 1 and neighbour v (v may also have degree 1). By (F1) mu_u + mu_v >= Phi(K_2, diag(p_u,p_v)). The eigenvalues there are S/2 +- sqrt(1+delta^2), S = p_u+p_v, delta = (p_u-p_v)/2, so Phi(K_2) >= S and Phi(K_2) >= S/2 + sqrt(1+delta^2).
  Condition (C2): for each pair of k's from {0,1,2}, one of these two lower bounds is >= a + bS at both f1 and f2, hence on the strip (both sides are affine in phi). The pairs (k_u,k_v) and values of S: (0,0): -2phi; (0,1): 1-2phi; (1,1), (0,2): 2-2phi; (1,2): 3-2phi; (2,2): 4-2phi; delta = 0, 1/2, 0, 1, 1/2, 0.
  {v} covers all edges at u and v, so tau(H) <= tau(H-u-v) + 1, and Phi(H) >= mu_u + mu_v + RHS(H-u-v) >= a + bS + a(tau(H)-1) + b(tr P - S) = RHS(H).
 (v) *Otherwise all degrees are >= 2.* For any v, N(v) together with a cover of H[S], S = V - N[v], covers H, so tau(H) <= tau(H[S]) + d_v. By (F3) and induction
   Phi(H) - RHS(H) >= T_v := sum_{u in N[v]} G_u + |xi_v|^2/D_v - a d_v.      It is enough that sum_v T_v >= 0.
   Each G_u is counted d_u + 1 times:   sum_v T_v = sum_u [ (d_u+1) G_u - a d_u + |xi_u|^2/D_u ].        (4.1)

### 4.2 The inequalities at a vertex
u is a vertex, B = N(u), d = d_u >= 1, sums over v in B, t = t_uv, rho = mean of t, V = sum (t-rho)^2, J = all-ones matrix on B, e = number of edges inside B. By (F2) M[B] >= tt^T/q for every q >= mu_u, q > 0, and N[B] >= (1-t)(1-t)^T/q for every q >= nu_u, q > 0.
 **(K)** sum t(1-t)/D_u - m_u = |xi_u|^2/D_u >= 0. [(F4)]
 **(R)** R_u := sum [ nu_v + p_v/d - t^2/D_u ] >= 0. Proof. tr N[B] = tr (I-J/d)N[B] + tr (J/d)N[B]. The first term is >= V/D_u. The second is tr (J/d)M[B] - tr (J/d)X[B] >= d rho^2/D_u - (sum p_v - 2e)/d >= d rho^2/D_u - sum p_v/d. And V + d rho^2 = sum t^2.
 **(R')** If p_u <= 0, then for every real s: sum [ m_u(nu_v + p_v/d) - m_u t^2/D_u - (|p_u|/D_u)(2st - s^2) ] >= 0.
  Proof. Here mu_u = m_u, nu_u = D_u. If m_u = 0 all t are 0 and the sum is d|p_u|s^2/D_u. Otherwise, as for (R) but with q = nu_u in the first and q = mu_u in the second term: m_u sum(nu_v + p_v/d) >= m_u V/D_u + d rho^2 = m_u sum t^2/D_u + (1 - m_u/D_u) d rho^2. Now 1 - m_u/D_u = |p_u|/D_u and d rho^2 >= sum(2st - s^2).
 **(S)** Let K be a PSD matrix on V and V_u := K_uu mu_u p_u (mu_u+nu_u). Then sum over edges of [ V_u/d_u + V_v/d_v + (K_uu nu_u + K_vv nu_v) t(1-t) - 2 K_uv t^3 ] >= 0.
  Proof. K o M o M o M is PSD (Schur), so 0 <= sum_u K_uu mu_u^3 - sum_{ordered adjacent} K_uv t^3 + sum_{ordered non-adjacent} K_uw M_uw^3. Multiply (F4) by K_uu nu_u and add over u: 0 = sum_u K_uu nu_u (sum_{v~u} t(1-t) - mu_u nu_u) - (1/2) sum_{ordered non-adjacent} (K_uu nu_u + K_ww nu_w) M_uw^2.
  Add both. A non-adjacent pair contributes M_uw^2 [K_uw M_uw - (K_uu nu_u + K_ww nu_w)/2] <= 0, because |K_uw| <= sqrt(K_uu K_ww) and |M_uw| = |N_uw| <= sqrt(nu_u nu_w). Finally mu^3 - mu nu^2 = mu p (mu+nu), and no vertex is isolated.
 None of these uses a bound on degrees or on P.

### 4.3 The edge inequality (EI)
The state of a vertex is (k, degree class, m), degree class 0 meaning d = 2 and class 1 meaning d >= 3. Let kappa in [0,1], lam >= 0, r_1,...,r_4 >= 0 (used only for k = 0, where p < 0) and real w_1,...,w_R be functions of the state, s_1..s_4 = 0, .15, .3, .5, K_uv := sum_g w_g(u) w_g(v). Put
  e(u;v) := G_u(1+1/d_u) - a + kappa_u[ t(1-t)/D_u - m_u/d_u ] - lam_u[ nu_v + p_v/d_u - t^2/D_u ]
        - sum_l r_l(u) [ m_u(nu_v + p_v/d_u) - m_u t^2/D_u - (|p_u|/D_u)(2 s_l t - s_l^2) ] - K_uu[ mu_u p_u (mu_u+nu_u)/d_u + nu_u t(1-t) ],
  E(u,v) := e(u;v) + e(v;u) + 2 K_uv t^3.
Adding over the edges and using (4.1), (K):  sum_v T_v - sum_{edges} E = sum_u [ (1-kappa_u)|xi_u|^2/D_u + lam_u R_u + sum_l r_l(u) R'_u(s_l) ] + [left side of (S)] >= 0. So (L) follows from
 **(EI)** E >= 0 for all phi in the strip, k_u,k_v in {0,1,2}, degrees >= 2, m_u,m_v >= 0 with G_u,G_v <= a, and real t with mu_u mu_v >= t^2, nu_u nu_v >= (1-t)^2.
*Only 1/d in {1/2, 1/3, 0} matters:* with the multipliers fixed in a degree class, E is affine in 1/d_u for fixed 1/d_v and conversely; class 0 is 1/d = 1/2, class 1 has 0 < 1/d <= 1/3.
*Ranges:* m <= M_k, any number >= a - g(k-phi) on the strip (condition (C3)). mu_v = G_v + b p_v <= a + b(2-phi), and condition (C4) a + b(2-f1) <= 2 gives |t| <= 2. D_v = m_v + |p_v| >= |p_v| > 0.

### 4.4 The certificate
**Files.** For each strip `cert/st_0.8_f1_f2.txt` (read by chk) and `.json` (read by chk2), with the same numbers. The .txt file: line 1 `f1 f2 a b`; line 2 `NK NW R` (NK = 6, NW = 5, R = 7..14); line 3 `M_0 M_1 M_2` (multiples of 1/1024); line 4 the multipliers; then R lines, one for each w_g.
 Line 4 lists for k = 0,1,2, for degree class 0,1, for the functions kappa, lam (and r_1..r_4 if k = 0), the values at the NK knots j M_k/(NK-1), j = 0..NK-1: 2(6+2+2)6 = 120 numbers. A line w_g lists for k, for degree class, the values at the NW knots j M_k/(NW-1): 30 numbers.
 Between knots the functions are affine. All these values are multiples of 2^-20, so they are exact in double precision; a and b are rationals with denominator at most 10000, recovered from their decimals.
 All values of kappa lie in [2^-20, 1-2^-20], those of lam and r_l are >= 2^-20 (checked). K is PSD because it is given as a Gram matrix: nothing has to be checked.
**Cells.** [0,M_k] is cut at the knots of both kinds into 8 cells; on a cell all functions are affine. The cell ends used are double precision numbers next to the true knots, with the affine pieces continued by the same formula; as a vertex may choose its multipliers freely, any one of two neighbouring pieces may be used at such a point,
 and the margins 2^-20 keep the signs. States: 3 values of k, 8 cells, 1/d in {1/2,1/3,0}: 72, hence 72*73/2 = 2628 unordered pairs; for each a box in (phi,m_u,m_v,t), phi in [f1,f2], t in [-2,2].
**What is checked on a box.** Boxes are bisected until one of these is certain on the whole box: (1) a minor is negative; (2) G_u > a or G_v > a; (3) E - y1(mu_u mu_v - t^2) - y2(nu_u nu_v - (1-t)^2) > 0 for constants y1,y2 >= 0 that the program finds (any choice is valid). (3) gives E > 0 where the minors are >= 0. If all 2628 boxes finish, (EI) holds.
**Checker 1, `chk.cpp`.** Interval arithmetic, each operation rounded outwards by `nextafter`; value and gradient by automatic differentiation; lower bound = value at the midpoint minus sum over the variables of (half width)(largest |partial derivative| on the box). It checks (C1)-(C3) and the multiplier signs. Build: `g++ -O2 -march=native -ffp-contract=off`.
**Checker 2, `chk2.py`.** Python, written from the formulas above. Affine arithmetic: each quantity is c + sum g_i z_i + [-r,r], |z_i| <= 1, with 16 units of 2^-50 of relative allowance in every operation; no gradients, other branching order. (C1)-(C4) and the K_2 bounds are checked in exact rational arithmetic (with sqrt(5/4) >= 1.118033, sqrt 2 >= 1.414213).
 Both report PROVED on all seven strips (`chk1_8.log`, `chk2_8.log`); boxes in the table. Each run needs a few seconds of processor time.
**What the checkers have in common.** The same author wrote both, and both rely on (EI) and on the text of 4.1-4.3; they rely on IEEE double arithmetic. This is not exact rational arithmetic, unlike the 28/19 certificate. (C4) is checked only by chk2.

### 4.5 Tests (evidence, not part of the proof)
* `indep.py`: random phi in each strip, random integers k in {0,1,2}, graphs with 3 to 7 vertices and 6 larger ones (Petersen, K_4,4, cube, K_2,2,2,2, two circulants), 6000 instances per strip with matrices computed by an eigenvalue routine. Smallest slack of (L) over all strips: .033.
  Of these, 232 to 321 per strip satisfy case (v); there T_v and E are computed separately from the definitions: sum_v T_v - sum E was never negative (smallest value 0 to 5 decimals), and the smallest E was .022.
* `mutate.py` (checker 1 on altered copies of the strip 3/8..13/32), see `mutate.log`: the unchanged copy is accepted. Halving kappa, or using the multipliers on a strip prolonged to 1/2, gives points with E about -.04. With lam times .7, or with the kernel K set to 0, the bisection stops at boxes where no bound > 0 is found (E there 0 and -.0001).
  Two mutants (M_k too small; a = .84) are stopped by side condition (C3), so the a = .84 mutant says nothing about the box test.
* Not tested: that the mutants are rejected by chk2 for the right reason. (Five were not accepted within 60 seconds; one stopped at a side condition.)
