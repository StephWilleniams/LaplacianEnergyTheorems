# LE(G) >= (36/25) tau(G) for every finite simple graph G

STATUS 2026-12-30. Sections 1-6 are proofs by hand. Section 7 reduces the one remaining inequality (EI) to finitely many inequalities between rational numbers, stored in `cert/a72.txt`
(20 lines of multipliers) and `cert/a72.tree` (1725 leaves), all verified in exact integer arithmetic by `chk6.py` (35 seconds). Written by one AI agent and refereed by another (REVIEW.md), which found no gap; its corrections F1 and F2 are included. Not checked in Lean, and not read by a human expert.
In this repository the certificate is `multipliers.txt` and `boxes.tree`, and `chk6.py` is `check.py`; the search programs and test scripts are not included. Self-contained: no other
certificate is used (neither MC.md nor PROOF_P2.md nor PROOF75.md); the methods come from them and from PLANS.md (Lemma K3).

## 0. Statement

L = Laplacian, dbar = mean degree, tau = vertex cover number, LE(G) = ||L - dbar I||_* (sum of |eigenvalues|), X^+ = positive part of a symmetric matrix.

Constants: **a = 18/25**, c0 = 9 (= 2a/(3a-2)), B0 = 3/25, PM = 3 (= (a+B0)/(1-a)). Penalty function **B(p) = B0 min(1, 2p) for p >= 0, B(p) = 0 for p <= 0**.
For real c >= 9 put y = 1/c in (0,1/9], b = b(y) = a(1-y), s = s(y) = 1 - 9y in [0,1).

**Theorem S.** Let c >= 9 be real, H a finite simple graph, P = diag(p_u) real diagonal with e_u := p_u - d_H(u) + c >= 0 for all u ("(H,P) is in the class c"). Then
   Phi(H,P) := tr (P - A)^+  >=  RHS(H,P) := a tau(H) + b tr P - s y sum_u B(p_u) e_u.                                                        (S)

**Corollary.** LE(G) >= 2a tau(G) = (36/25) tau(G) for every graph G.
Proof. P = D - dbar I, so P - A = L - dbar I has trace 0 and LE = 2 Phi(G,P). If dbar >= 9 take c = dbar: e_u = 0 for all u, so Phi >= a tau. If dbar < 9 take c = 9: e_u = 9 - dbar > 0 and s = 0, so again Phi >= a tau. QED

Used below: 16/25 <= b < 18/25 for y in (0,1/9]; s = 1-9y.

## 1. Notation and standard facts

X = P - A = M - N, M = X^+, N = X^- (PSD, MN = 0); mu_u = M_uu, nu_u = N_uu, p_u = mu_u - nu_u, D_u = max(mu_u,nu_u), m_u = min(mu_u,nu_u) >= 0. If p >= 0: mu = m+p, nu = m, D = mu. If p <= 0: mu = m, nu = m+|p|, D = nu.
Edge u~v: t = t_uv := -M_uv, N_uv = 1-t. Non-adjacent u != w: M_uw = N_uw. |xi_u|^2 := sum of M_uw^2 over w not adjacent to u, w != u.
Minors: C1 := mu_u mu_v - t^2 >= 0, C2 := nu_u nu_v - (1-t)^2 >= 0.   Row u of MN = 0:  sum_{v~u} t(1-t) = mu_u nu_u + |xi_u|^2 = D_u m_u + |xi_u|^2.   (1.1)
**Lemma 1.** X = R - R' with R,R' PSD implies tr X^+ <= tr R. Hence Phi(H) >= sum_{u in W} mu_u + Phi(H-W) for every vertex set W.
**Lemma 2.** Z PSD, z = Z[S,v], v not in S, D >= Z_vv, D > 0: Z[S] - z z^T/D is PSD (Cauchy-Schwarz for the form Z).
**Lemma 3.** v not isolated, S = V - N[v]: D_v > 0 and Phi(H) >= Phi(H[S]) + sum_{u in N[v]} mu_u + |xi_v|^2/D_v.  [On S the columns v of M and N coincide; Lemmas 2 and 1. D_v = 0 would make row v of X zero.]

Also eps_u := y e_u = 1 + p_u y - d_u y >= 0,   G_u := mu_u - b p_u = (1-b) mu_u + b nu_u >= 0,   **g_u := G_u + s eps_u B(p_u)**.
With this notation RHS(H) = a tau + sum_u (mu_u - g_u) whenever mu_u, d_u are those of (H,P).

## 2. Accounting of lost edges

Delete a vertex set W from (H,P), restrict P. The result is in the class c again; for a remaining vertex w, p_w is unchanged and e_w increases by the number of its neighbours in W. So
   RHS(H) - RHS(H-W) = a(tau(H) - tau(H-W)) + sum_{u in W} (b p_u - s eps_u B(p_u)) + s y sum_{w not in W} B(p_w) |N(w) n W|.                  (2.1)
(The last sign: RHS(H-W) contains -s y B(p_w)(e_w + |N(w) n W|).)
**One step at v** (v not isolated, W = N[v]): tau(H) <= tau(H-W) + d_v; v itself has no neighbour outside W. Lemma 3, (2.1) and (S) for H - W give
   Phi(H) - RHS(H) >= **T_v := sum_{u in N[v]} g_u + |xi_v|^2/D_v - a d_v - s y sum_{w not in N[v]} B(p_w) |N(w) n N(v)|.**                    (2.2)
**Sum over v.** sum_v sum_{w not in N[v]} B(p_w)|N(w) n N(v)| = sum over u and over ordered pairs (v,w) of distinct non-adjacent vertices of N(u), of B(p_w)
 = sum_u sum_{ {x,x'} in N(u), x not~ x' } (B(p_x)+B(p_x')) <= sum_u (d_u - 1) sum_{x~u} B(p_x), because x lies in at most d_u - 1 pairs and B >= 0. Hence
   sum_v T_v >= sum_u [ (d_u+1) g_u - a d_u + |xi_u|^2/D_u ] - s y sum_u (d_u-1) sum_{x~u} B(p_x).                                             (2.3)
There is no rule about "forced neighbours": B vanishes for p <= 0, and every pair is paid in full.

## 3. Induction on |V(H)| (c fixed; empty graph trivial)

(i) *Isolated x.* mu_x = max(p_x,0) >= b p_x - s eps_x B(p_x); tau(H-x) = tau(H); by (2.1) and Lemma 1 (S) for H-x gives (S) for H.
(ii) *Peeling.* If g_x >= a + s d_x y B0 for some non-isolated x: delete x alone. tau drops by at most 1, B <= B0, so (2.1) gives Phi(H) - RHS(H) >= g_x - a - s y d_x B0 >= 0.
(iii) *Leaf rule.* If T_v >= 0 for some v: done by (2.2). For a leaf v with neighbour u, |xi_v|^2 = t(1-t) - mu_v nu_v, mu_v nu_v/D_v = m_v, and each w in N(u) - v contributes B(p_w) <= B0 once, so
   T_v >= g_u + g_v - a + t(1-t)/D_v - m_v - s y (d_u - 1) B0.                                                                               (3.1)
(iv) *K_2 components.* Section 6.2 shows T_v >= 0 there.
**From here on (WLOG):** no isolated vertex, no K_2 component; for every vertex g_u <= a + s d_u y B0; for every leaf v with neighbour u the right side of (3.1) is <= 0; and it is enough to show **sum_v T_v >= 0**.

**Ranges.** By e_u >= 0, d_u y <= 1 + p_u y, so G_u <= g_u <= a + (1+p_u y) s B0.                                                              (3.2)
 * p >= 0: G = m + (1-b)p with 1-b = 7/25 + (18/25) y. (3.2): p(1-b - s y B0) <= a + s B0, and 1-b-s y B0 >= 7/25, so **p <= (a+B0)/(7/25) = 3 = PM**. For p <= 3 (1+py)(1-9y) <= 1, so **m <= 21/25 - (7/25)p**.
 * p <= 0: G = m + b|p| and (3.2) give b|p| <= a + s B0; a + sB0 = 21/25 - (27/25)y <= (6/5) b = (108/125)(1-y), so **|p| <= 6/5**; and m <= 21/25 - (27/25)y - (18/25)(1-y)|p| <= **21/25 - (18/25)|p|** (as (18/25)|p| <= 27/25).

## 4. Constraints at a vertex, and one global constraint

**(K)** |xi_u|^2/D_u = sum_{v~u} t(1-t)/D_u - m_u >= 0, by (1.1).
**(R) Three-point inequality for a subset.** Let B' be a non-empty subset of N(u), k = |B'|. Then  sum_{v in B'} ( t_uv^2/D_u - nu_v ) <= (1/k) sum_{v in B'} p_v.
 Proof. J = all-ones on B', rho = mean of t on B', V = sum_{B'}(t-rho)^2. tr N[B'] = tr((I-J/k)N[B']) + tr((J/k)M[B']) - tr((J/k)X[B']). By Lemma 2 at u (N_vu = 1-t, M_vu = -t, both with D_u) the first
 term is >= V/D_u and the second >= k rho^2/D_u; the third is (1/k)(sum p_v - 2e(B')) <= (1/k) sum p_v. And V + k rho^2 = sum t^2. QED
 Two uses:  **(R1)** B' = N(u):  R_u := sum_{v~u} [ nu_v + p_v/d_u - t^2/D_u ] >= 0.
            **(R2)** B' = {v~u : t^2/D_u > nu_v} (the excess set), with p_v <= PM = 3:  sum_{v~u} ( t^2/D_u - nu_v )^+ <= PM  (trivial if B' is empty).
**(S3) Schur cube** (Lemma K3 of PLANS.md, rank one). For every real function w_u on V, with V_u := w_u^2 mu_u p_u (mu_u+nu_u):
   sum_{edges uv} C(u,v) >= 0,   C(u,v) := V_u/d_u + V_v/d_v + (w_u^2 nu_u + w_v^2 nu_v) t(1-t) - 2 w_u w_v t^3.
 Proof. 0 <= sum_{u,v} w_u w_v M_uv^3 (Schur: M o M o M is PSD) = sum_u w_u^2 mu_u^3 - sum_{ordered adjacent} w_u w_v t^3 + sum_{ordered non-adjacent} w_u w_w M_uw^3. Add 0 = sum_u w_u^2 nu_u ( sum_{v~u} t(1-t) - mu_u nu_u - |xi_u|^2 ).
 A non-adjacent ordered pair contributes M_uw^2 [ w_u w_w M_uw - (w_u^2 nu_u + w_w^2 nu_w)/2 ] <= 0, since |M_uw| = |N_uw| <= sqrt(nu_u nu_w). And w^2(mu^3 - mu nu^2) = V. QED

## 5. The edge inequality

**Classes of degrees:** class 0: d = 1; class 1: 2 <= d <= 8; class 2: d >= 9 (and d <= c + p by e >= 0).
**Multipliers** kappa in [0,1], lam >= 0, Lam >= 0, w >= 0 are functions of the class and of (p,m), given by the table in section 7. For an edge uv put
   E'(u,v) := e(u;v) + e(v;u) + 2 w_u w_v t^3,
   e(u;v) := (1+1/d_u) g_u - a - s y (d_u-1) B(p_v) + kappa_u [ t(1-t)/D_u - m_u/d_u ] + lam_u [ t^2/D_u - nu_v - p_v/d_u ] + Lam_u [ (t^2/D_u - nu_v)^+ - PM/d_u ]
             - w_u^2 [ mu_u p_u (mu_u+nu_u)/d_u + nu_u t(1-t) ].
Summing over all edges, by (2.3), (K), (R1), (R2), (S3):
   sum_v T_v >= sum_{edges} E' + sum_u [ (1-kappa_u)|xi_u|^2/D_u + lam_u R_u + Lam_u (PM - sum_v (t^2/D_u-nu_v)^+) ] + sum_{edges} C  >=  sum_{edges} E'.        (5.1)
So (S) follows from

**(EI)** E'(u,v) >= 0 for every edge uv, not both ends of degree 1, under the conditions collected in section 3.

**5.1 Only the end points of the classes matter.** Fix c, the class, the states (p,m) of both ends, t and d_v. As a function of d = d_u, E' = alpha/d + beta - gamma d with gamma = s y (B(p_u) + B(p_v)) >= 0, alpha, beta independent of d
 [(1+1/d) eps_u = (1+1/d)(1+p_u y) - d y - y; the cost is s y (d-1) B(p_v); all other terms are constant or multiples of 1/d]. If alpha >= 0 this is decreasing in d > 0, otherwise concave; so on an interval of d its minimum is at an end point.
 The intervals are {1}, [2,8], [9, c+p_u] (the last one is non-empty whenever a vertex of class 2 with this p exists). For class 1 we use [2,8] even if c+p_u < 8; the formula for E' is then just evaluated at d = 8 (eps < 0 is harmless).
 *The conditions must not depend on the end point.* The peeling condition g_u <= a + s d_u y B0 and (3.1) <= 0 do depend on d_u, but both get weaker as d_u grows (g_u decreases, the right side increases). So with
 dU_u y := the value of d_u y at the UPPER end of the class (y, 8y, 1+p_u y for class 0, 1, 2) and gU_u := G_u + s(1+p_u y - dU_u y) B(p_u), every state of (EI) satisfies
   Peel_u := a + s (dU_u y) B0 - gU_u >= 0,    and for a leaf v with neighbour u:  Leaf_v := a + s (dU_u y - y) B0 + m_v - gU_u - gU_v - t(1-t)/D_v >= 0,   t(1-t) - mu_v nu_v >= 0,           (5.2)
 and these are the conditions used at both end points. (Using the conditions at the end point itself would be wrong; an earlier version of this work did that.)

**5.2 Range of t.** mu <= 21/25 + (18/25)p <= 3 for p >= 0 and mu = m <= 21/25 for p <= 0; nu = m <= 21/25 for p >= 0 and nu <= 21/25 + (7/25)|p| <= 1.18 for p <= 0. If both p >= 0: |1-t| <= 21/25. If both p <= 0: |t| <= 21/25.
 If one is >= 0 and one <= 0: |t| <= sqrt(3*21/25) < 1.6 and |1-t| <= sqrt(1.18*21/25) < 1. In all cases 1-t <= 1.18, so **-1/2 <= t <= 2**.

## 6. Two hand lemmas

**6.1 Lemma H'.** Let p_u, p_v <= 0, kappa = 1 and lam = Lam = w = 0 at both ends. Then E' >= 0 (any degrees with e_u, e_v >= 0, any y in (0,1/9]).
Proof. B = 0 at both ends. Write P = |p|, nu = m+P, G = m+bP, D = nu. With x = 1/d, e(u;v) = (1+x)G - a - m x + t(1-t)/nu_u = m + (1+x) b P - a + t(1-t)/nu_u. From d <= c - P: x >= y/(1-Py), so
 (1+x) b >= a(1-y)(1-Py+y)/(1-Py) = a[ 1 - y^2(1-P)/(1-Py) ]. And (1-P)/(1-y) - P(1-P)/(1-Py) = (1-P)^2/((1-y)(1-Py)) >= 0. So (1+x) b P >= aP - K(1-P), K := a y^2/(1-y) <= 1/100.
 With a' := a+K < 1, X := m_u+m_v, S := nu_u+nu_v = X + P_u + P_v:   E' >= (1-a')X + a'S - 2a' + t(1-t)(1/nu_u + 1/nu_v),   X >= 2 sqrt(m_u m_v) >= 2|t|,  S >= 2 sqrt(nu_u nu_v) >= 2|1-t|,  |t| <= sqrt(m_u m_v) <= 21/25.
 (Everything below is Lemma H of PROOF_P2.md with a' for a.)
 t = -T <= 0: 1/nu_u+1/nu_v = S/(nu_u nu_v) <= S/(1+T)^2, so E' >= (1-a')X - 2a' + S(a' - T/(1+T)); T/(1+T) < 1/2 < a', so E' >= 2(1-a')T - 2a' + 2(1+T)a' - 2T = 0.
 0 <= t < 1: 1/nu_u+1/nu_v >= 4/S. g(S) := a'S + 4t(1-t)/S increases for S^2 >= 4t(1-t)/a'.
   t <= a'/(1+a'): 4t(1-t)/a' <= 4(1-t)^2 <= S^2, so g(S) >= g(2(1-t)) = 2a'(1-t)+2t and E' >= 4(1-a')t.
   t >= 1/(1+a'): S >= X >= 2t and 4t^2 >= 4t(1-t)/a', so g(S) >= g(2t) = 2a't + 2(1-t) and E' >= 2(1-a').
   Between: g(S) >= 4 sqrt(a't(1-t)), so E' >= f(t) := 2(1-a')t - 2a' + 4 sqrt(a't(1-t)), concave, f(a'/(1+a')) = 4a'(1-a')/(1+a') > 0, f(1/(1+a')) = 2(1-a') > 0. QED
 (Equality: K_n with P = -I, c = n.)

**6.2 K_2 components.** Let u~v both have degree 1, p = p_u <= q = p_v. Then T_v = Phi(K_2) - a - b(p+q) + s[ B(p)(1+(p-1)y) + B(q)(1+(q-1)y) ] >= 0. (All brackets 1+(p-1)y = eps are >= 0.)
Proof. (I) p >= 1/2: G_u+G_v >= 2(1-b) sqrt(mu_u mu_v) + 2b sqrt(nu_u nu_v) >= 2(1-b)(|t|+|1-t|) >= 2(1-b) = 14/25 + (36/25)y = a - (4/25)s; the bonus is >= 2 B0 (1-y/2) s >= (4/25)s.
 (II) p < 1/2. Let S = p+q. The larger eigenvalue gives Phi >= S/2 + sqrt(1 + (q-p)^2/4) >= S/2 + 1. If S <= 127/100: Phi - bS >= 1 - (b-1/2)S >= min(1, 1 - (22/100)(127/100)) = .7206 > a.
 If S > 127/100: q > 77/100, so the bonus is >= B0 (1 - (23/100)/9) s >= (29/250) s, and q-p >= S-1 > 0. With z = (S-1)/2 it is enough that  S/2 + sqrt(1+z^2) - bS + (29/250)(1-9y) - a >= 0, which is affine in y.
  y = 0: sqrt(1+z^2) - .22 - .44 z >= sqrt(1-.44^2) - .22 > .677 > .604 = a - 29/250.   y = 1/9: sqrt(1+z^2) - .14 - .28 z >= .96 - .14 = .82 > .72 = a.   [sqrt(1+z^2) >= sqrt(1-r^2) + r z.] QED

## 7. Certificate for (EI)

**7.1 Multipliers** (file `cert/a72.txt`). Line 1: a, c_min, B0, D0 = 18/25, 9, 3/25, 8. Line 2: number of cells. Then one line per cell i = 0,1,...:
   class  hand  p_lo p_hi  m_lo m_hi  kappa  l0 l1 l2  Lam  b0 b1  w      (rationals; lam = l0 + l1 p + l2 m, B(p) = b0 + b1 p on the cell; kappa, Lam, w constant on the cell)
| cell | class | p | m <= | kappa | lam | Lam | w |
|---|---|---|---|---|---|---|---|
| 0 | d = 1 | [-6/5, 0] | 21/25 | 0 | 0 | 0 | 0 |
| 1 | d = 1 | [0, 1/2] | 21/25 | 129/250 | 0 | 0 | 13/25 |
| 2 | d = 1 | [1/2, 1] | 7/10 | 107/250 | 0 | 0 | 43/100 |
| 3 | d = 1 | [1, 3/2] | 14/25 | 1/2 | 0 | 0 | 7/20 |
| 4 | d = 1 | [3/2, 11/5] | 21/50 | 0 | 0 | 0 | 2/25 |
| 5 | d = 1 | [11/5, 3] | 28/125 | 0 | 0 | 0 | 0 |
| 6 (hand) | 2..8 | [-6/5, -4/5] | 53/200 | 1 | 0 | 0 | 0 |
| 7 | 2..8 | [-4/5, 0] | 21/25 | 499/500 | 51/250 + 127/500 p | 0 | 16/25 |
| 8 | 2..8 | [0, 1/2] | 21/25 | 363/500 | 28/125 + 21/500 p - 133/500 m | 0 | 31/50 |
| 9 | 2..8 | [1/2, 1] | 7/10 | 411/500 | 9/20 - 33/250 p - 113/250 m | 0 | 2/5 |
| 10 | 2..8 | [1, 3/2] | 14/25 | 473/500 | 127/250 - 61/500 p - 289/500 m | 0 | 27/100 |
| 11 | 2..8 | [3/2, 11/5] | 21/50 | 497/500 | 1/2 - 39/500 p - 133/250 m | 0 | 19/100 |
| 12 | 2..8 | [11/5, 3] | 28/125 | 289/500 | 9/20 + 13/500 p + 59/100 m | 0 | 11/100 |
| 13 (hand) | >= 9 | [-6/5, -4/5] | 53/200 | 1 | 0 | 0 | 0 |
| 14 | >= 9 | [-4/5, 0] | 21/25 | 1 | 93/500 + 29/125 p | 23/500 | 49/100 |
| 15 | >= 9 | [0, 1/2] | 21/25 | 1 | 7/50 + 9/125 p - 83/500 m | 63/250 | 18/25 |
| 16 | >= 9 | [1/2, 1] | 7/10 | 1 | 131/500 - 4/125 p - 41/125 m | 13/50 | 17/25 |
| 17 | >= 9 | [1, 3/2] | 14/25 | 1 | 13/50 - 63/500 p + 51/500 m | 3/10 | 14/25 |
| 18 | >= 9 | [3/2, 11/5] | 21/50 | 1 | 157/500 - 23/500 p - 253/500 m | 49/125 | 3/10 |
| 19 | >= 9 | [11/5, 3] | 28/125 | 1 | 57/250 - 1/500 p - 467/500 m | 131/250 | 11/50 |

 If the state of a vertex lies on a common border of two cells, choose one of them for that vertex and use it for all of its edges (the inequalities (R1), (R2) and (S3) are sums with fixed multipliers). The check below covers all closed cells, so any choice is allowed. In each class the strips cover [-6/5,3] and m runs over [0, m_hi], m_hi at least the bound of section 3; so every state of (EI) lies in a cell.
 The checker verifies this, 0 <= kappa <= 1, Lam, w >= 0, lam >= 0 at the four corners, that b0 + b1 p is B(p), and that the two "hand" cells (p_hi <= 0) have kappa = 1, lam = Lam = w = 0 (pairs of hand cells are Lemma H').
 **The whole proof uses one rank-one Schur-cube kernel (the column w); Lam is used only in class 2, where kappa = 1.**
**7.2 Roots.** Options for the degree of a vertex: class 0: d = 1; class 1: option 0: d = 2, option 1: d = 8; class 2: option 0: d = 9, option 1: d = c+p ("full"; 1/d = y/(1+py), d y = 1+py).
 For cells i <= j (order of the file), options o, o' (o <= o' if i = j), except when both cells are hand cells and except when both have class 0, we need E' >= 0 on the box
   (p,m,p',m',t,y) in [p_lo,p_hi]_i x [m_lo,m_hi]_i x [p_lo,p_hi]_j x [m_lo,m_hi]_j x [-1/2,2] x [0,1/9]      (variables numbered 0..5)
 at all points with D_u,D_v > 0, C1, C2 >= 0, Peel_u, Peel_v >= 0 and, if u has class 0, the two leaf conditions (5.2). There are 564 roots.
**7.3 Tree file** (`cert/a72.tree`). For each root, in lexicographic order of (i,o,j,o'), a line `R i o j o'`, then a binary tree in preorder: `S k` = bisect variable k at the midpoint, lower half first; `L Y_0 Y_1 ...` = leaf, integers >= 0
 in units of 1/4096. The multipliers of a leaf are, in this order: Y_0..Y_5; then theta_u if Lam_i > 0; then theta_v if Lam_j > 0; then Z_1, Z_2 if u has class 0.
**7.4 Leaf test.** Put E_u = 1+p_u y if u is "full" and E_u = 1 otherwise. On a cell the sign of p is constant, so mu, nu, D are affine in (p,m). For 0 <= theta <= Lam we have Lam (z)^+ >= theta z. Let E'_theta be E' with Lam_u(t^2/D_u - nu_v)^+ replaced by
 theta_u (t^2/D_u - nu_v), same for v (the terms -Lam PM/d stay). Consider
   F := D_u D_v E_u E_v E'_theta - (Y_0 + Y_2 D_uD_v) C1 - (Y_1 + Y_3 D_uD_v) C2 - Y_4 Peel_u - Y_5 Peel_v - Z_1 ( t(1-t) - mu_u nu_u ) - Z_2 D_u Leaf_u      (the last two only if u has class 0; D_u Leaf_u is a polynomial).
 F is a polynomial. Its degree is at most: in p_u: 4 if w_i > 0, else 3; in m_u: 3 if w_i > 0, else 2; the same for v with w_j; in t: 3 if w_i w_j > 0, else 2; in y: 2 + (number of full ends).
 [p_u: the largest products are D_u G_u E_u, D_u B(p_u) eps_u or D_u B(p_u) E_u, lam_u D_u E_u, p_u D_u E_u: degree 3 (m_u: at most 2); V_u D_u (1/d_u) E_u has degree 4 in p_u and 3 in m_u, nu_u D_u E_u degree 3.
  y: the full end u contributes (E_u + y) G_u E_v and s(1+p_u y - y) E_u B E_v; a non-full end contributes s eps_u E_v and s(d_u-1)y E_v.]
 Bernstein form: for a polynomial f of degree <= n on [l,h], f(l+(h-l)z) = sum_k C(n,k) z^k (1-z)^(n-k) c_k, the c_k being a fixed linear function of the values of f at the n+1 equidistant nodes. Doing this in all six variables with the degrees above gives
 (always at the declared degrees: at a lower actual degree some coefficients could be negative)
 between 3^2*4^2*3*3 = 432 and 5^2*4^2*4*5 = 8000 numbers. **The leaf is accepted if 0 <= theta <= Lam, all Y, Z >= 0 and all these numbers are >= 0.** Then F >= 0 on the box, hence E' >= E'_theta >= 0 at all points of the box that satisfy the conditions.
 No derivatives, square roots or interval arithmetic occur. Smallest coefficient over all leaves: 5.1e-5; largest Y: 256.
**7.5 Checker.** `python3 chk6.py cert/a72.txt cert/a72.tree` (integers with a common denominator in numpy object arrays, about 130 lines) checks 7.1, that the 564 roots are exactly those required, that each tree is complete, and the leaf test.
 Output: EXACT OK, 564 roots, 1725 leaves, depth 13. It shares no code with the generator `gen6.cpp`, which uses floating point and is not trusted.

(EI) is proved, so sum_v T_v >= 0, and Theorem S follows by induction. **LE(G) >= (36/25) tau(G).** QED

## 8. Tests (evidence, not part of the proof)

* `acc.py`: about 2300 random (H,P), real c, any s in [0,1]: the accounting identity of section 2 to 1e-15, the one-step inequality (2.2) with exact tau on both sides never violated, (R) for random subsets, Schur inequalities.
* `test_graph.py`: 9000 random and structured graphs (up to 45 vertices, c >= 9 real), reduced by section 3 until (iii) applies; on the 1350 remaining graphs (13300 edges) with the certified multipliers, written independently of chk6.py and gen6.cpp:
  the identity behind (5.1) holds to 1e-14, R_u, (R2), sum C >= -1e-14, and E' >= -3e-16 on every edge (0 at cliques). No edge at a leaf survived the reduction, so leaf edges were tested only in `test_graph2.py`
  (no peeling: the identity on 18500 edges, 1320 of them at leaves, to 5e-15).
* `test_F.py` (exact): at 1418 random rational points F as computed by chk6.py equals the direct definition of section 5 / 7.4; at 95 of them the Bernstein form reproduces F (degree bounds).
* `mutate6.py`: chk6.py rejects the certificate when a leaf's multipliers are zeroed, a root or a cell is removed, a is replaced by 73/100, or E' by E' - 1/200.

## 9. Limits

* [numerical, LP with a continuous adversary] With these 20 cells the margin at a = .72 is about .014-.019. At a = .725 (1.45, c >= 8.286) it is -.03 with 20 cells and B0 = .1, and +.006 with 34 cells and B0 = .132 (`t7.py`): borderline,
  not rounded, no certificate. At a = .73 it was negative in every variant tried (-.02 to -.03), at a = .74 about -.07 (earlier variants of the LP).
  The binding states at a = .72: (p,m) = (1.5,.27) at both ends, full degree, y = 0, t = .73; paths and cycles, (1.5,0) at both ends, d = 2, t = 1; and (1,.05), d = 2, against (2.2,.04), d = 9.
* Without the Schur cube the averaged method stops at 10/7 (LARGE.md, PLANS.md). Without the excess-set inequality (R2) the LP with these 20 cells is negative at a = .72 (-.034) [numerical].
* The endpoint error described in 5.1 was real: the certificate made with the wrong conditions failed when the conditions were corrected, and had to be recomputed.

## 10. Least certain steps (for a referee)

1. Section 5.1 (conditions taken at the upper end of the class, interval [2,8] also when c+p < 8, class 2 non-empty only if c+p >= 9).
2. The accounting (2.1)-(2.3) and the leaf rule (3.1).
3. (R2): the excess set may be any subset of N(u), and p_v <= 3 for all vertices after the reductions of section 3 (needed for every vertex of H, since all conditions of section 3 are assumed at once).
4. The degree bounds of 7.4 and the correspondence between chk6.py and the text.
5. The ranges at the end of section 3, and Lemma 6.2.

## 11. Files in /home/claude/p1
PROOF_P1.md, NOTES.md; cert/a72.txt, cert/a72.tree (certificate), chk6.py (exact checker), gen6.cpp (generator: `./gen6 mult.txt out.tree maxleaves`); lp3.py, slp.py, rnd2.py, t3.py, t6.py, orc3.c, mkf.py (search for the multipliers:
LP with a continuous adversary, sequential LP for w, rounding, feedback from failed boxes; run `t6.py`); acc.py, test_graph.py, test_graph2.py, test_F.py, mutate6.py (tests). Older: lp.py, lp2.py, orc.c, orc2.c.
