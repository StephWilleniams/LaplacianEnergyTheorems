# LE(G) >= (28/19) tau(G) for every finite simple graph G

STATUS 2026-12-30. 28/19 = 1.4737. Sections 1-6 are proofs by hand. Section 7 reduces the remaining inequality (EI) to finitely many inequalities between rational numbers (the certificate: 40 lines of multipliers and 7658 boxes), which two programs verify in exact integer arithmetic.
Written by one AI agent. The argument was refereed for the constant 16/11, with the same text and other numbers, by a different AI model, which found no error (REVIEW.md). The numbers for 28/19 are checked in section 0.1. A third agent wrote the second program from the text, and it accepts the certificates for both constants (REVIEW-certificate.md).
The theorem has since been proved in Lean (`../lean/Universal.lean`). It has not been read by a human expert.
In this repository `cert/n7.txt` is `multipliers.txt`, `cert/n7.tree` is `boxes.tree`, `check_full.py` is `check.py` and `chk11.cpp` is `check_independent.cpp`. The certificate `n8` for 16/11, which the reviews mention, the search programs and the test scripts are not included.

## 0. Statement
L = Laplacian, dbar = mean degree, tau = vertex cover number, LE(G) = ||L - dbar I||_* (sum of |eigenvalues|), X^+ = positive part of a symmetric matrix.

Constants: **a = 14/19**, **c0 = 2a/(3a-2) = 7**, **Bm = 7/50**, PM = (a+Bm)/(1-a) = 833/250 = 3.332, NM = max((a+Bm)/a, c0/(c0-1)) = max(119/100, 7/6) = 119/100.
Penalty function B: B(p) = 0 for p <= 0; B is continuous and affine between the knots
| p | 0 | 1/2 | 1 | 3/2 | 11/5 | 833/250 |
|---|---|---|---|---|---|---|
| B(p) | 0 | 2/25 | 1/8 | 7/50 | 7/50 | 7/50 |

 so 0 <= B <= Bm everywhere (put B(p) = Bm for p > 833/250 = PM).
For real c >= c0 put y = 1/c in (0,1/c0], b = b(y) = a(1-y), s = s(y) = 1 - c0 y in [0,1).
The text uses a, c0, Bm, B as symbols; the properties needed are listed in 0.1 and 7.1 and checked by the program.

**Theorem S.** Let c >= c0 be real, H a finite simple graph, P = diag(p_u) real diagonal with e_u := p_u - d_H(u) + c >= 0 for all u ("(H,P) is in the class c"). Then
   Phi(H,P) := tr (P - A)^+  >=  RHS(H,P) := a tau(H) + b tr P - s y sum_u B(p_u) e_u.                                                        (S)
**Corollary.** LE(G) >= 2a tau(G) = (28/19) tau(G) for every graph G with at least one vertex.
Proof. P = D - dbar I, P - A = L - dbar I has trace 0, so LE = 2 Phi(G,P). If dbar >= c0 take c = dbar: all e_u = 0, so Phi >= a tau. If dbar < c0 take c = c0: e_u = c0 - dbar > 0 and s = 0, so again Phi >= a tau. QED

### 0.1 The numerical conditions used in sections 3, 5 and 6
| condition | value here | used in |
|---|---|---|
| 2/3 < a < 1, 0 < Bm < a | .7368, .14 | c0 > 0; 3 (range p >= 0); 6 |
| a(1 - 1/c0) = 1 - a/2 (from c0 = 2a/(3a-2)) | 12/19 = 12/19 | 6.2 at y = 1/c0 |
| NM >= (a+Bm)/a and NM >= c0/(c0-1) | 1.19 >= 1.19, 1.1667 | 3 (range p <= 0) |
| NM < c0 | 1.19 < 7 | 1 + p y > 0 for p >= -NM, y <= 1/c0 |
| a NM <= c0 Bm | 833/950 = .8768 <= .98 | 3 (bound for m, p <= 0) |
| a + Bm <= 1 | 833/950 = .8768 | 5.2, 6.1 |
| a + Bm + (1-a)NM <= 3/2 | 1.19 | 5.2 |
| PM (a+Bm) <= 4 | 2.9217 | 5.2 |
| a' = a + a/(c0(c0-1)) < 1, a > 1/2 | 14/19 + 1/57 = 43/57 | 6.1 |

 a' < 1 is not an extra condition: by the third and fifth lines a/(c0-1) <= a NM/c0 <= Bm, so a/(c0(c0-1)) < Bm and a' < a + Bm <= 1.

## 1. Notation and standard facts
X = P - A = M - N, M = X^+, N = X^- (PSD, MN = 0); mu_u = M_uu, nu_u = N_uu, p_u = mu_u - nu_u, D_u = max(mu_u,nu_u), m_u = min(mu_u,nu_u) >= 0. If p >= 0: mu = m+p, nu = m, D = mu. If p <= 0: mu = m, nu = m+|p|, D = nu.
Edge u~v: t = t_uv := -M_uv, N_uv = 1-t. Non-adjacent u != w: M_uw = N_uw. |xi_u|^2 := sum of M_uw^2 over w != u not adjacent to u.
Minors: C1 := mu_u mu_v - t^2 >= 0, C2 := nu_u nu_v - (1-t)^2 >= 0.   Row u of MN = 0:  sum_{v~u} t(1-t) = mu_u nu_u + |xi_u|^2 = D_u m_u + |xi_u|^2.   (1.1)
**Lemma 1.** X = R - R' with R,R' PSD implies tr X^+ <= tr R. [tr X^+ = tr(Pi X) <= tr(Pi R) <= tr R, Pi the projector on the positive eigenspace.] Hence Phi(H) >= sum_{u in W} mu_u + Phi(H-W) for every vertex set W.
**Lemma 2.** Z PSD, z = Z[S,v], v not in S, D >= Z_vv, D > 0: Z[S] - z z^T/D is PSD. [Cauchy-Schwarz for the form Z.]
**Lemma 3.** v not isolated, S = V - N[v]: D_v > 0 and Phi(H) >= Phi(H[S]) + sum_{u in N[v]} mu_u + |xi_v|^2/D_v. [On S the columns v of M and N coincide; subtract xi xi^T/D_v from M[S] and N[S], Lemmas 2 and 1. D_v = 0 would make row v of X zero.]

Also eps_u := y e_u = 1 + p_u y - d_u y >= 0,   G_u := mu_u - b p_u = (1-b) mu_u + b nu_u >= 0,   g_u := G_u + s eps_u B(p_u).   Then RHS(H) = a tau + sum_u (mu_u - g_u).

## 2. Accounting of lost edges
Delete a vertex set W, restrict P. The result is in the class c again; for a remaining w, p_w is unchanged and e_w increases by |N(w) n W|. So
   RHS(H) - RHS(H-W) = a(tau(H) - tau(H-W)) + sum_{u in W} (b p_u - s eps_u B(p_u)) + s y sum_{w not in W} B(p_w) |N(w) n W|.                  (2.1)
**One step at v** (v not isolated, W = N[v]): tau(H) <= tau(H-W) + d_v. Lemma 3, (2.1) and (S) for H-W give
   Phi(H) - RHS(H) >= **T_v := sum_{u in N[v]} g_u + |xi_v|^2/D_v - a d_v - s y sum_{w not in N[v]} B(p_w) |N(w) n N(v)|.**                    (2.2)
**Sum over v.** sum_v sum_{w not in N[v]} B(p_w)|N(w) n N(v)| = sum_u (sum over ordered pairs (v,w) of distinct non-adjacent vertices of N(u) of B(p_w)) <= sum_u (d_u-1) sum_{x~u} B(p_x). Hence
   sum_v T_v >= sum_u [ (d_u+1) g_u - a d_u + |xi_u|^2/D_u ] - s y sum_u (d_u-1) sum_{x~u} B(p_x).                                             (2.3)

## 3. Induction on |V(H)| (c fixed; empty graph trivial)
(i) *Isolated x.* mu_x = max(p_x,0) >= b p_x - s eps_x B(p_x), tau(H-x) = tau(H); (2.1) and Lemma 1.
(ii) *Peeling.* If g_x >= a + s d_x y Bm for some non-isolated x, delete x: tau drops by at most 1, B <= Bm; (2.1) and Lemma 1 give Phi(H) - RHS(H) >= g_x - a - s y d_x Bm >= 0.
(iii) *K_2 components.* (S) holds for K_2 (section 6.2), and Phi and RHS are additive over components (e_u does not change): delete the component.
(iv) *Any v with T_v >= 0*: done by (2.2). For a leaf v with neighbour u: |xi_v|^2 = t(1-t) - mu_v nu_v, mu_v nu_v/D_v = m_v, and each w in N(u) - v contributes B(p_w) <= Bm at most once, so
   T_v >= g_u + g_v - a + t(1-t)/D_v - m_v - s y (d_u - 1) Bm.                                                                               (3.1)
**From here on (WLOG):** no isolated vertex, no K_2 component; g_u <= a + s d_u y Bm for every u; the right side of (3.1) is <= 0 for every leaf v; and it is enough to show **sum_v T_v >= 0**. (B(p_u) is only used for p_u <= PM from now on, except in (i), (ii), where 0 <= B <= Bm suffices.)
**Ranges.** d_u y <= 1 + p_u y, so G_u <= g_u <= a + (1+p_u y) s Bm.                                                                        (3.2)
 * p >= 0: G = m + (1-b)p, so m + p(1 - b - s y Bm) <= a + s Bm, and 1 - b - s y Bm = 1 - a + y(a - s Bm) >= 1-a as Bm < a. So **m <= a + Bm - (1-a)p** and **p <= PM**.
 * p <= 0: G = m + b|p| <= a + s Bm. The function NM b - a - s Bm is affine in y and >= 0 at y = 0 (NM >= (a+Bm)/a) and at y = 1/c0 (NM >= c0/(c0-1)); so **|p| <= NM**. And m <= a + Bm - a|p| + y(a|p| - c0 Bm) <= **a + Bm - a|p|**, because a NM <= c0 Bm.

## 4. Inequalities at a vertex, and one global inequality
**(K)** |xi_u|^2/D_u = sum_{v~u} t(1-t)/D_u - m_u >= 0, by (1.1).
**(Y2+)** Let d = d_u >= 1. For all real numbers z_v >= 0 (v ~ u):   **sum_{v~u} [ 2 z_v t_uv - z_v^2 (nu_v + p_v/d) - mu_u ] <= 0.**
 Proof. Let J = N(u) and x_v = z_v/d >= 0. Cauchy-Schwarz for the PSD matrix N gives x^T N[J] x <= (sum_v x_v sqrt(nu_v))^2 <= d sum_v nu_v x_v^2. As M[J] = N[J] + diag(p_v) - A[J] and x^T A[J] x >= 0,
 x^T M[J] x <= sum_v (d nu_v + p_v) x_v^2. M[J+u] is PSD and M_uv = -t_uv; the test vector (1 at u, x on J) gives 0 <= mu_u - 2 sum x_v t_uv + sum (d nu_v + p_v) x_v^2. Multiply by d. QED
 (The optimal z gives mu_u >= sum (t^+)^2/(mu_v + (d-1)nu_v). In the present form nothing is lost when d is large: the factor d-1 is compensated by the d neighbours.)
**(S3) Schur cube.** For every real function w_u on V, with V_u := w_u^2 mu_u p_u (mu_u+nu_u):
   sum_{edges uv} C(u,v) >= 0,   C(u,v) := V_u/d_u + V_v/d_v + (w_u^2 nu_u + w_v^2 nu_v) t(1-t) - 2 w_u w_v t^3.
 Proof. 0 <= sum_{u,v} w_u w_v M_uv^3 (M o M o M is PSD by Schur) = sum_u w_u^2 mu_u^3 - sum_{ordered adjacent} w_u w_v t^3 + sum_{ordered non-adjacent} w_u w_x M_ux^3. Add 0 = sum_u w_u^2 nu_u ( sum_{v~u} t(1-t) - mu_u nu_u - |xi_u|^2 ).
 A non-adjacent ordered pair contributes M_ux^2 [ w_u w_x M_ux - (w_u^2 nu_u + w_x^2 nu_x)/2 ] <= 0, since |M_ux| = |N_ux| <= sqrt(nu_u nu_x). And w^2(mu^3 - mu nu^2) = V. QED

## 5. The edge inequality
**Classes of degrees:** class 0: d = 1; class 1: 2 <= d <= 6; class 2: d >= 7 (and d <= c + p by e >= 0). In general class k is [lo_k, hi_k], and the last class is [lo, c+p].
**Multipliers** kappa in [0,1], zeta >= 0, w >= 0 are functions of the class and of (p,m), given in section 7. For an edge uv and numbers z_u, z_v >= 0 put
   E'(u,v) := e(u;v) + e(v;u) + 2 w_u w_v t^3,
   e(u;v) := (1+1/d_u) g_u - a - s y (d_u-1) B(p_v) + kappa_u [ t(1-t)/D_u - m_u/d_u ] + zeta_u [ 2 z_u t - z_u^2 (nu_v + p_v/d_u) - mu_u ] - w_u^2 [ mu_u p_u (mu_u+nu_u)/d_u + nu_u t(1-t) ].
 (z_u belongs to the ordered pair (u,v); it may be a different number for every edge at u.) Summing over all edges, by (2.3), (K), (Y2+), (S3):
   sum_v T_v >= sum_{edges} E' + sum_u (1-kappa_u)|xi_u|^2/D_u + sum_u zeta_u (non-negative slack of (Y2+)) + sum_{edges} C  >=  sum_{edges} E'.        (5.1)
So (S) follows from
**(EI)** For every edge uv, not both ends of degree 1, under the conditions of section 3, there are z_u, z_v >= 0 with E'(u,v) >= 0.

**5.1 Only the end points of the classes matter, if z is shared.** Fix c, the classes, the states (p,m) of both ends, t, AND z_u, z_v. As a function of d = d_u (all else fixed, also d_v), E' = alpha/d + beta - gamma d with gamma = s y (B(p_u) + B(p_v)) >= 0 and alpha, beta independent of d:
 (1+1/d) eps_u = (1+1/d)(1+p_u y) - d y - y; the cost is s y (d-1) B(p_v); -zeta_u z_u^2 p_v/d, -kappa_u m_u/d, -V_u/d go into alpha; e(v;u) contains d_v but not d_u. If alpha >= 0 this is decreasing in d > 0, otherwise concave; so on an interval its minimum is at an end point.
 Apply this first to d_u, then to d_v. **Consequence: it is enough that for every state (p_u,m_u,p_v,m_v,t,y) there is ONE pair (z_u,z_v) for which E' >= 0 at all (up to four) combinations of end points of the two classes.**
 It would be wrong to choose z separately for each end point: E' maximised over z is not of the above form. (The dependence on the two options is additive, E' = f_u(o_u,z_u) + f_v(o_v,z_v) + rest, so sharing costs little; numerically about .004 of margin.)
 End points: {1}; [2,6]; [7, c+p_u] (non-empty if a vertex of class 2 with this p exists). For class 1 we use 6 even if c+p_u < 6; the formula for E' is then just evaluated there.
 *The conditions must not depend on the end point.* With dU_u y := the value of d_u y at the UPPER end of the class (y, 6y, 1+p_u y for class 0, 1, 2) and gU_u := G_u + s(1+p_u y - dU_u y) B(p_u), every state satisfies
   Peel_u := a + s (dU_u y) Bm - gU_u >= 0,     Low_u := 1 + p_u y - lo y >= 0  (lo = lower end of the class of u; lo <= d_u <= c+p_u),
   and for a leaf u with neighbour v:  Leaf_u := a + s (dU_v y - y) Bm + m_u - gU_u - gU_v - t(1-t)/D_u >= 0   and   t(1-t) - mu_u nu_u >= 0.           (5.2)
 [Peel and Leaf get weaker as the degrees grow: g decreases because B >= 0, the right sides increase.] These conditions are used at all end points.
**5.2 Range of t.** p >= 0: mu <= PM [mu = m+p <= a+Bm+a p <= a+Bm+a PM = PM], nu = m <= a+Bm <= 1. p <= 0: mu = m <= a+Bm, nu = m+|p| <= a+Bm+(1-a)NM <= 3/2. So 1-t <= max sqrt(nu nu') <= 3/2.
 If p_u, p_v >= 0: |1-t| <= 1, t <= 2. Otherwise t^2 <= PM (a+Bm) <= 4. So **-1/2 <= t <= 2**.

## 6. Two lemmas
**6.1 Lemma H'.** Let p_u, p_v <= 0, kappa = 1 and zeta = w = 0 at both ends, d_u, d_v >= 1 the ACTUAL degrees with e_u, e_v >= 0, y in (0,1/c0]. Then E' >= 0 (for any z, since zeta = 0). The lemma is applied directly at the actual degrees; no end-point step is needed for such pairs.
Proof. B = 0 at both ends. Write P = |p|, nu = m+P = D, G = m+bP. With x = 1/d: e(u;v) = (1+x)G - a - m x + t(1-t)/nu_u = m + (1+x) b P - a + t(1-t)/nu_u. From d <= c - P: x >= y/(1-Py) [Py <= NM/c0 < 1], so
 (1+x) b >= a(1-y)(1-Py+y)/(1-Py) = a[ 1 - y^2(1-P)/(1-Py) ]. And (1-P)/(1-y) - P(1-P)/(1-Py) = (1-P)^2/((1-y)(1-Py)) >= 0. So (1+x) b P >= aP - K(1-P), K := a y^2/(1-y).
 Let a' := a+K. K increases in y; at y = 1/c0 = 1/7 it is a/(c0(c0-1)) = 1/57, so a' <= 43/57 < 1. Then e(u;v) >= m + a'P - a' + t(1-t)/nu_u. With X := m_u+m_v, S := nu_u+nu_v = X + P_u + P_v:
   E' >= (1-a')X + a'S - 2a' + t(1-t)(1/nu_u + 1/nu_v),   X >= 2 sqrt(m_u m_v) >= 2|t|,  S >= 2 sqrt(nu_u nu_v) >= 2|1-t|.   Note a' > 1/2.
 t = -T <= 0: 1/nu_u+1/nu_v = S/(nu_u nu_v) <= S/(1+T)^2, so E' >= (1-a')X - 2a' + S(a' - T/(1+T)). If T <= 1 the last bracket is > 0 (T/(1+T) <= 1/2), so E' >= 2(1-a')T - 2a' + 2(1+T)a' - 2T = 0. T <= m-bound a+Bm <= 1 always holds here.
 0 <= t <= 1: 1/nu_u+1/nu_v >= 4/S. g(S) := a'S + 4t(1-t)/S increases for S^2 >= 4t(1-t)/a'.
   t <= a'/(1+a'): 4t(1-t)/a' <= 4(1-t)^2 <= S^2, so g(S) >= g(2(1-t)) = 2a'(1-t)+2t and E' >= 4(1-a')t.
   t >= 1/(1+a'): S >= X >= 2t and 4t^2 >= 4t(1-t)/a', so g(S) >= g(2t) = 2a't + 2(1-t) and E' >= 2(1-a').
   Between: g(S) >= 4 sqrt(a't(1-t)), so E' >= f(t) := 2(1-a')t - 2a' + 4 sqrt(a't(1-t)), concave, f(a'/(1+a')) = 4a'(1-a')/(1+a') > 0, f(1/(1+a')) = 2(1-a') > 0. QED   (t <= sqrt(m_u m_v) <= a+Bm <= 1.)
 (Equality: K_n with P = -I, c = n.)
**6.2 Lemma K2: (S) holds for K_2** with -NM <= p <= q <= PM. (After step (ii) and by section 3 these ranges hold; steps (i), (ii) come first.)
 Claim: Phi(K_2) - a - b(p+q) + s[ B(p)(1+(p-1)y) + B(q)(1+(q-1)y) ] >= 0 for 0 <= y <= 1/c0.
 Proof. Put Bt(p) := B(p) min(1, 1 - (1-p)/c0) >= 0 for p >= 0 and Bt(p) := 0 for p <= 0. As 1+(p-1)y >= min(1, 1-(1-p)/c0), it is enough that  h_y := Phi - a - a(1-y)(p+q) + (1-c0 y)(Bt(p)+Bt(q)) >= 0. This is affine in y: check y = 1/c0 and y = 0. Let S = p+q, delta = (q-p)/2.
 The eigenvalues are S/2 +- sqrt(1+delta^2), so Phi >= S and Phi >= S/2 + sqrt(1+delta^2) >= S/2 + 1.
 y = 1/c0: a/c0 = (3a-2)/2, so a(1-y) = 1 - a/2. If S >= 2: h >= S - a - (1-a/2)S = a(S/2-1) >= 0. If S <= 2: h >= S/2 + 1 - a - (1-a/2)S = (1-a)(1-S/2) >= 0.
 y = 0: h_0 = Phi - a - aS + Bt(p) + Bt(q) >= max{ (1-a)S, (1/2-a)S + sqrt(1+delta^2) } - a + Bt(p) + Bt(q). `check_full.py` proves h_0 >= 0 on the square [-NM,PM]^2, p <= q, by bisection into rational boxes [p1,p2]x[q1,q2] (92 boxes visited): on a box, S lies in [p1+q1,p2+q2],
 delta >= max(0,(q1-p2)/2), Bt >= (min of B over the box: end points and knots) * max(0, min(1, 1-(1-p1)/c0)), sqrt is rounded down to a multiple of 1e-6; the box is accepted if one of the two lower bounds is >= 0. QED

## 7. Certificate for (EI)
**7.1 Multiplier file** `cert/n7.txt` (rationals written x or x/y).
 Line 1: `a cmin cmax Bm` (cmax = 0 means infinity; the certificate covers 1/cmax <= y <= 1/cmin). **Theorem S needs all of (0,1/c0], so cmin = c0 and cmax = 0 are required here** (line 1 is `14/19 7 0 7/50`. Line 2: number of knots, then pairs `p B(p)`. Line 3: number of degree classes, then pairs `lo hi` (hi = 0 means c+p). Line 4: number of cells. Then one line per cell i = 0,1,...:
   class  hand  p_lo p_hi  m_lo m_hi  kappa  z0 z1 z2  w       with zeta = z0 + z1 p + z2 m;  kappa, w constant on the cell.
| cell | class | p | m <= | kappa | zeta | w |
|---|---|---|---|---|---|---|
| 0 | d = 1 | [-6/5, 0] | 877/1000 | 0 | 0 | 0 |
| 1 | d = 1 | [0, 1/2] | 877/1000 | 0 | 0 | 1/2 |
| 2 | d = 1 | [1/2, 1] | 373/500 | 0 | 0 | 39/100 |
| 3 | d = 1 | [1, 3/2] | 307/500 | 0 | 0 | 29/100 |
| 4 | d = 1 | [3/2, 11/5] | 483/1000 | 0 | 0 | 1/50 |
| 5 | d = 1 | [11/5, 833/250] | 149/500 | 0 | 0 | 0 |
| 6 (hand) | 2..6 | [-6/5, -9/10] | 107/500 | 1 | 0 | 0 |
| 7 | 2..6 | [-9/10, -9/20] | 273/500 | 4/5 | 13/40 + 7/20 p + 1/200 m | 47/100 |
| 8 | 2..6 | [-9/20, 0] | 877/1000 | 49/50 | 31/100 + 67/200 p - 7/40 m | 41/50 |
| 9 | 2..6 | [0, 1/4] | 877/1000 | 93/100 | 43/100 - 29/200 p - 89/200 m | 37/50 |
| 10 | 2..6 | [1/4, 1/2] | 203/250 | 87/100 | 8/25 - 51/200 p - 47/200 m | 16/25 |
| 11 | 2..6 | [1/2, 3/4] | 373/500 | 39/50 | 33/200 - 13/200 p - 3/25 m | 51/100 |
| 12 | 2..6 | [3/4, 1] | 17/25 | 17/25 | 3/25 + 9/200 p - 11/50 m | 2/5 |
| 13 | 2..6 | [1, 23/20] | 307/500 | 24/25 | 1/5 - 13/40 m | 8/25 |
| 14 | 2..6 | [23/20, 13/10] | 23/40 | 1 | 3/100 + 3/25 p - 9/40 m | 23/100 |
| 15 | 2..6 | [13/10, 3/2] | 107/200 | 1 | 31/200 + 3/200 p - 8/25 m | 21/100 |
| 16 | 2..6 | [3/2, 9/5] | 483/1000 | 1 | 4/25 - 13/40 m | 9/50 |
| 17 | 2..6 | [9/5, 11/5] | 101/250 | 99/100 | 37/200 - 3/200 p - 73/200 m | 3/20 |
| 18 | 2..6 | [11/5, 833/250] | 149/500 | 17/25 | - 1/50 + 1/20 p - 51/200 m | 3/25 |
| 19 (hand) | >= 7 | [-6/5, -9/10] | 107/500 | 1 | 0 | 0 |
| 20 | >= 7 | [-9/10, -9/20] | 273/500 | 9/10 | 73/200 + 13/40 p - 1/8 m | 19/50 |
| 21 | >= 7 | [-9/20, 0] | 877/1000 | 49/50 | 47/200 + 57/200 p - 23/200 m | 11/25 |
| 22 | >= 7 | [0, 1/4] | 877/1000 | 99/100 | 37/200 - 17/200 p - 9/50 m | 16/25 |
| 23 | >= 7 | [1/4, 1/2] | 203/250 | 99/100 | 1/10 - 1/200 p - 3/25 m | 41/50 |
| 24 | >= 7 | [1/2, 3/4] | 373/500 | 1 | 11/100 - 1/100 p - 27/200 m | 83/100 |
| 25 | >= 7 | [3/4, 1] | 17/25 | 1 | 19/200 - 27/200 m | 3/4 |
| 26 | >= 7 | [1, 9/8] | 307/500 | 1 | 3/100 + 3/40 p - 33/200 m | 71/100 |
| 27 | >= 7 | [9/8, 5/4] | 581/1000 | 1 | 1/200 + 17/200 p - 4/25 m | 67/100 |
| 28 | >= 7 | [5/4, 11/8] | 137/250 | 1 | 1/200 + 13/200 p - 23/200 m | 31/50 |
| 29 | >= 7 | [11/8, 3/2] | 103/200 | 1 | - 1/40 + 2/25 p - 23/200 m | 29/50 |
| 30 | >= 7 | [3/2, 33/20] | 483/1000 | 1 | - 1/40 + 13/200 p - 9/100 m | 27/50 |
| 31 | >= 7 | [33/20, 9/5] | 443/1000 | 1 | 3/200 + 1/25 p - 11/100 m | 49/100 |
| 32 | >= 7 | [9/5, 2] | 101/250 | 1 | - 3/40 + 17/200 p - 4/25 m | 11/25 |
| 33 | >= 7 | [2, 11/5] | 351/1000 | 1 | - 11/100 + 1/10 p - 43/200 m | 39/100 |
| 34 | >= 7 | [11/5, 13/5] | 149/500 | 1 | 1/50 + 3/100 p - 6/25 m | 17/50 |
| 35 | >= 7 | [13/5, 833/250] | 193/1000 | 99/100 | 7/100 - 1/200 p - 47/200 m | 27/100 |

 If the state of a vertex lies on a common border of cells, choose one of them for that vertex and use it for all of its edges. The check covers all closed cells, so any choice is allowed.
 The checker verifies: 2/3 < a < 1, 0 < Bm < a, cmin = c0, cmax = 0; the knots are strictly increasing, the first is 0, B(0) = 0, 0 <= B <= Bm at the knots, last knot >= PM; the classes are 1, then consecutive non-empty intervals starting at 2, the last one with hi = 0; a NM <= c0 Bm, a+Bm <= 1, a+Bm+(1-a)NM <= 3/2, PM(a+Bm) <= 4;
 the cells are listed by class, class 0 first (so in a root of a leaf with a non-leaf the leaf is u, to which Y_8, Y_9 belong); in each class the p-strips are non-empty intervals listed in increasing order, adjacent, cover [-NM,PM] (they start at -6/5 <= -NM), do not contain 0 in the interior, have m_lo = 0 and m_hi >= a+Bm-(1-a)p_lo (p_lo >= 0) resp. a+Bm-a|p_hi| (p_hi <= 0), and each strip with p_hi > 0 lies between two consecutive knots (so B = b0 + b1 p on it);
 0 <= kappa <= 1, w >= 0, zeta >= 0 at the four corners, zeta = 0 in class 0; "hand" cells have p_hi <= 0, class > 0, kappa = 1, zeta = w = 0 (pairs of hand cells are Lemma H'; here the two hand cells are p in [-6/5,-9/10], m <= 107/500, in classes 1 and 2; Lemma H' does not use the bound on m); and Lemma K2 at y = 0.
**7.2 Roots.** One root for each pair of cells i <= j (order of the file) except when both are hand cells and except when both have class 0: 36 cells give 666 - 3 - 21 = 642 roots. (Pairs i > j are covered by exchanging u and v; for i = j the root covers both orders.) The root box is
   (p_u,m_u,p_v,m_v,t,y) in [p_lo,p_hi]_i x [m_lo,m_hi]_i x [p_lo,p_hi]_j x [m_lo,m_hi]_j x [-1/2,2] x [1/cmax,1/cmin]      (variables numbered 0..5).
 Options: o = 0 is the lower end of the class, o = 1 the upper end; class 0 has only o = 0. The combinations (o_u,o_v) are taken in the order (0,0),(0,1),(1,0),(1,1) (those that exist).
**7.3 Tree file** `cert/n7.tree`. For each root in lexicographic order a line `R i j`, then a binary tree in preorder: `S k` = bisect variable k at the midpoint, lower half first;
 `L zu zv Y...` = leaf: z_u = zu/64, z_v = zv/64, and then for each option combination in the above order the multipliers Y_0..Y_7 (and Y_8, Y_9 if u has class 0) in units of 1/4096; all are integers >= 0. **One pair (z_u,z_v) per leaf, shared by all combinations.**
**7.4 Leaf test.** Put E_u = 1+p_u y, E_u/d_u = y if u is at the end c+p ("full"), and E_u = 1 otherwise. On a cell the sign of p is constant, so mu, nu, D are affine in (p,m). For each combination consider the polynomial
   F := D_u D_v E_u E_v E' - (Y_0 + Y_2 D_uD_v) C1 - (Y_1 + Y_3 D_uD_v) C2 - Y_4 Peel_u - Y_5 Peel_v - Y_6 Low_u - Y_7 Low_v - Y_8 ( t(1-t) - mu_u nu_u ) - Y_9 D_u Leaf_u      (the last two only if u has class 0).
 Declared degrees: p_u: 4 and m_u: 3 if w_i or zeta_i is not identically 0, otherwise 3 and 2; the same for v; t: 3 if w_i w_j > 0, otherwise 2; y: 2 + (number of full ends).
 [p_u, m_u: zeta_u mu_u D_u E_u has degree at most (4,3), V_u D_u (4,3), nu_u D_u E_u (3,2), D_u G_u E_u (3,2), D_u eps_u B(p_u) (3,1), zeta_v z_v^2 p_u D_u E_u (3,1), D_u Leaf_u (3,2). y: a full end u gives (E_u + y) G_u E_v and s(1+p_u y - y) B(p_v) E_u E_v; a non-full end gives s eps_u E_v and s(d_u-1) y E_v.]
 Bernstein form: a polynomial f of degree <= n on [l,h] is f(l+(h-l)x) = sum_k C(n,k) x^k (1-x)^(n-k) c_k, the c_k being a fixed linear function of the values of f at the n+1 equidistant nodes. Doing this in all six variables at the declared degrees gives between 1296 and 8000 numbers. The degree bounds are part of the proof (a coefficient list at too small a degree would prove nothing); `check_full.py` confirms them for every root and combination by exact degree arithmetic, and `chk11.cpp` by symbolic expansion.
 **The leaf is accepted if z, Y >= 0 and all these numbers are >= 0 for every combination.** Then F >= 0 on the box, hence E' >= 0 at all points of the box that satisfy the conditions of section 5 (D_u, D_v > 0 by Lemma 3, as no vertex is isolated; E_u >= 1 - (6/5)/7 > 0 on every box, and at an actual full end E_u = y(c+p_u) >= y d_u > 0), for all end-point combinations with the same z_u, z_v; (EI) follows by 5.1.
**7.5 Checkers.** `python3 check_full.py cert/n7.txt cert/n7.tree` (integers with a common denominator in numpy object arrays, no floating point, does not use `assert`). Output: EXACT OK, 642 roots, 7658 leaves, 29858 Bernstein tests, depth 24, smallest coefficient 1.01e-6, largest Y 256, largest z 40.
 `chk11.cpp` (independent, symbolic expansion of F, guarded wide integers) accepts the same files with the same counts and the same smallest coefficient.
 Neither shares code with the generator `gz.cpp`, which uses floating point and is not trusted.

(EI) is proved, so sum_v T_v >= 0, and Theorem S follows by induction. **LE(G) >= (28/19) tau(G).** QED

## 8. Tests (evidence, not part of the proof)
* `test_S.py` (floating point, exact tau; 3855 graphs with up to 14 vertices, no reductions, real c >= 7): (S) itself (smallest gap .0074), (2.2) and (2.3) never violated beyond rounding (2e-12); (Y2+) with random z and (S3) hold; the identity behind (5.1) with RANDOM kappa, zeta, w, z holds to 2.2e-14 on 130332 ordered edges, 5334 of them at leaves.
* `test_y2.py` (true matrices, graphs up to 45 vertices, reduced by section 3): 1291 surviving graphs, 13578 edges, certified multipliers: identity to 8e-15, (Y2+) to 4e-15, E' >= .0205 on every edge, sum T_v >= sum E'. Only 18 of the 36 cells occur; no leaf survived the reductions. So these graphs say little about the other cells.
* `test_F2.py` (exact): at 1200 random rational points F equals a separate direct implementation of the definitions; at 48 of them the Bernstein form reproduces F.
* Independent tests (REVIEW-certificate.md): 3000 exact random points without a mismatch; 200000 random admissible states with REAL degrees inside the classes: min E' = .0099 (476 of the 642 roots hit); 24 of 25 damaged certificates rejected, the accepted one being still a valid certificate.
* Mutations with `check_full.py`: rejected are a leaf with Y zeroed, all z zeroed, a leaf with z doubled, and headers with cmax = 100 or cmin = 71/10 (range of c not complete).
## 9. Least certain steps (for a referee)
1. 5.1: the shared z, and the conditions taken at the upper end of the class.
2. (Y2+) with the multiplier zeta_u d_u, and z_u depending on the ordered edge and on t.
3. Lemma K2 for the general B (reduction to y = 0 and y = 1/c0, and the box check).
4. The degree bounds of 7.4 and the correspondence between check_full.py and the text.
5. The ranges at the end of section 3 for general a, Bm.

## 10. Files
Needed to check the proof: this file, `cert/n7.txt`, `cert/n7.tree`, `check_full.py`; second checker `chk11.cpp` . Not included here: gz.cpp (generator, untrusted), orcz.c, lpz.py, rnz.py, lp28.py, job28.sh (search), test_S.py, test_y2.py, test_F2.py, mutate_y2.py (tests), NOTES.md.
sha256: n7.txt dc05b148616d69e7f85370522f8073d46574ba05da36da773be99acb959184ed ; n7.tree 0a7dab8d9cae45f548b42448791cc81f253ec87165efa1e08f6644bf927d75a2
