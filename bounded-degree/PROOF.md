# LE(G) >= [4n/(3n-2)] tau(G) for real mean degree up to almost c*(n), n = 3,...,13

STATUS 2026-12-30. Sections 1-6 are proofs by hand. Section 7 reduces the one remaining inequality (EI) to finitely many rational inequalities, listed in the files `cert/*`, all
verified in exact rational arithmetic by `chk.py`. Written by one AI agent and refereed by another (REVIEW.md), which found no gap. Later proved in Lean (`../lean/Bounded.lean`, `../lean/BoundedThree.lean`), and not read by a human expert.
In this repository the certificates are in `certificates/`, `chk.py` is `check.py`, and the generators and test scripts are not included. Self-contained: nothing from MC.md is used, although sections 1-3 repeat its scheme.

## 0. Result

n >= 3 is an integer, a = 2n/(3n-2), b = 2(n-1)/(3n-2). Constants used: a + 2b = 2, a(n-1) = bn, 1-b = a/2, 1/2 <= b < a < 1, a/b = n/(n-1).
tau = vertex cover number, L = Laplacian, dbar = mean degree, LE(G) = ||L - dbar I||_* (sum of |eigenvalues|). X^+ = positive part of a symmetric matrix.

**Theorem.** Let (n,c) be one of the pairs in the table. For every finite simple graph H and every real diagonal matrix P = diag(p_u) with p_u >= d_H(u) - c for all u,
   Phi(H,P) := tr (P - A)^+  >=  a tau(H) + b tr P.                                     (S_c)

**Corollary.** For every graph G with dbar(G) <= c:  LE(G) >= 2a tau(G) = [4n/(3n-2)] tau(G).
Proof. Put P = D - dbar I, so P - A = L - dbar I. Its trace is 0, hence LE = 2 Phi(G,P). Since dbar <= c, p_u = d_u - dbar >= d_u - c. Apply (S_c) with tr P = 0. QED
The class {p_u >= d_u - c} grows with c, so (S_c) implies (S_c') for every real c' <= c with the SAME constant 2a: one certificate per n covers all mean degrees in [0,c].

| n | constant 2a | certified for dbar <= c | c*(n) | file cert/... | families used | cells | roots | leaves |
|---|---|---|---|---|---|---|---|---|
| 3 | 12/7 = 1.7143 | **3.59** | 3.6000 | n3_c3.59 | K R Q S | 8 | 119 | 656 |
| 3 | 12/7 = 1.7143 | 3.5 | 3.6000 | n3_c3.5 | K R R' S | 5 | 44 | 438 |
| 3 | 12/7 = 1.7143 | 3 | 3.6000 | n3_c3 | K R R' | 7 | 27 | 686 |
| 4 | 8/5 = 1.6000 | **4.77** | 4.8000 | n4_c4.77 | K R Q R' | 8 | 133 | 840 |
| 4 | 8/5 = 1.6000 | 4.5 | 4.8000 | n4_c4.5 | K R R' | 5 | 52 | 333 |
| 4 | 8/5 = 1.6000 | 4.5 | 4.8000 | n4_c4.5_KR | K R | 5 | 52 | 517 |
| 5 | 20/13 = 1.5385 | **5.86** | 5.8824 | n5_c5.86 | K R Q R' | 9 | 168 | 922 |
| 6 | 3/2 = 1.5000 | **6.9** | 6.9231 | n6_c6.9 | K R Q | 8 | 133 | 529 |
| 7 | 28/19 = 1.4737 | **7.93** | 7.9459 | n7_c7.93 | K R Q | 8 | 133 | 512 |
| 8 | 16/11 = 1.4545 | **8.95** | 8.9600 | n8_c8.95 | K R Q | 7 | 102 | 387 |
| 9 | 36/25 = 1.4400 | **9.96** | 9.9692 | n9_c9.96 | K R Q | 7 | 102 | 375 |
| 9 | 36/25 = 1.4400 | 9.8 | 9.9692 | n9_c9.8_KR | K R | 5 | 52 | 204 |
| 9 | 36/25 = 1.4400 | 9.5 | 9.9692 | n9_c9.5_KR | K R | 5 | 52 | 158 |
| 10 | 10/7 = 1.4286 | **10.97** | 10.9756 | n10_c10.97 | K R Q | 7 | 102 | 481 |
| 11 | 44/31 = 1.4194 | **11.97** | 11.9802 | n11_c11.97 | K R Q | 7 | 102 | 278 |
| 12 | 24/17 = 1.4118 | **12.98** | 12.9836 | n12_c12.98 | K R Q | 7 | 102 | 315 |
| 13 | 52/37 = 1.4054 | **13.98** | 13.9862 | n13_c13.98 | K R Q | 7 | 102 | 312 |

Bold: the largest certified c for that n. The other rows are smaller certificates for a smaller c. (MC.md, c = n only: 94323 leaves for n = 4, 294432 for n = 9.) Leaves have 243 inequalities each, 1600 in the two files using S.

c*(n) = n^2(n-1)/(n^2-2n+2) is where (S_c) with these a, b becomes FALSE: H = K_{n+1}, P = (n-c) I has Phi = n(n+1-c), and Phi >= an + b(n+1)(n-c) fails for c > c*(n).
So for every n the bold value is within 0.031 of the largest possible one for (S_c) with this a, b. (The inequality for LE itself may hold longer.)

## 1. Notation and three standard facts

X = P - A = M - N with M = X^+, N = X^-  (M, N PSD, MN = 0). mu_u = M_uu, nu_u = N_uu, p_u = mu_u - nu_u, D_u = max(mu_u,nu_u), m_u = min(mu_u,nu_u) >= 0,
G_u = mu_u - b p_u = (1-b) mu_u + b nu_u.  So p >= 0: mu = m+p, nu = m, D = mu, G = m + (1-b)p;   p <= 0: mu = m, nu = m+|p|, D = nu, G = m + b|p|.
Edge u~v: t = t_uv := -M_uv, and N_uv = M_uv - X_uv = 1 - t. Non-adjacent u != w: M_uw = N_uw. |xi_u|^2 := sum over w not adjacent to u, w != u, of M_uw^2.
Minors:  C1 := mu_u mu_v - t^2 >= 0,  C2 := nu_u nu_v - (1-t)^2 >= 0.
Row u of MN = 0:  sum_{v~u} t(1-t) = mu_u nu_u + |xi_u|^2 = D_u m_u + |xi_u|^2.                                       (1.1)

**Lemma 1.** If X = R - R' with R, R' PSD, then tr X^+ <= tr R.  [tr X^+ = tr(Pi X) <= tr(Pi R) <= tr R, Pi the projector on the positive eigenspace.]
 Consequence: Phi(H,P) >= sum_{u in W} mu_u + Phi(H - W, P) for every W, since X[V-W] = M[V-W] - N[V-W].
**Lemma 2.** Z PSD, v an index, S a set of other indices, z = Z[S,v], D >= Z_vv, D > 0. Then Z[S] - z z^T/D is PSD.  [(x^T z)^2 <= (x^T Z[S] x) Z_vv by Cauchy-Schwarz for the form Z.]
**Lemma 3.** v not isolated, S = V - N[v] (closed neighbourhood removed). Then D_v > 0 and Phi(H,P) >= Phi(H[S],P) + sum_{u in N[v]} mu_u + |xi_v|^2/D_v.
 [D_v = 0 would make row v of X zero. On S the columns v of M and N coincide (= xi_v). By Lemma 2, X[S] = (M[S] - xi xi^T/D_v) - (N[S] - xi xi^T/D_v) is a difference of PSD matrices; Lemma 1.]

## 2. Induction on |V(H)|

The hypothesis p_u >= d_u - c passes to induced subgraphs (degrees drop, P is restricted). The empty graph is trivial.
(i) If some x has G_x >= a: Phi(H) >= mu_x + Phi(H-x) >= mu_x + a(tau(H)-1) + b(tr P - p_x) = a tau(H) + b tr P + (G_x - a). Done.
  If x is isolated: mu_x = max(p_x,0) >= b p_x and tau(H-x) = tau(H). Done.
(ii) If v has degree 1, with neighbour u: delete both; tau(H) <= tau(H-u-v) + 1, and
  G_u + G_v >= 2(1-b) sqrt(mu_u mu_v) + 2b sqrt(nu_u nu_v) >= 2(1-b)|t| + 2b|1-t| >= 2(1-b)(|t|+|1-t|) >= 2(1-b) = a   (b >= 1/2). Done.
(iii) Otherwise d_u >= 2 and G_u < a for all u. Then for every u:  m_u < a - (1-b)p_u and p_u < a/(1-b) = 2 if p_u >= 0;  m_u < a - b|p_u| and |p_u| < a/b if p_u <= 0.
  By Lemma 3, induction, and tau(H) <= tau(H[S]) + d_v (N(v) plus a cover of H[S]), for every v
     Phi(H,P) - a tau(H) - b tr P >= T_v := sum_{u in N[v]} G_u + |xi_v|^2/D_v - a d_v.
  So it is enough to show **sum_v T_v >= 0**.

## 3. Four families of inequalities at a vertex, and one global one

Let u have neighbourhood B, d = |B| >= 2, and write sums over v in B, t = t_uv. rho = mean of t over B, V = sum (t-rho)^2, J = all-ones on B (J/d is a projector).
2e(B) = number of ordered adjacent pairs in B; 0 <= 2e(B) <= sum_v (d_v - 1), because u is a neighbour of v outside B.
From Lemma 2 at u:  M[B] - tt^T/mu_u and N[B] - (1-t)(1-t)^T/nu_u are PSD (if mu_u, nu_u > 0), and the same with D_u instead of mu_u, nu_u.
Trace identity: X[B] = diag(p_v) - A[B], so tr((J/d)M[B]) - tr((J/d)N[B]) = tr((J/d)X[B]) = (sum p_v - 2e(B))/d.                       (3.0)

**(K)**  |xi_u|^2/D_u = sum t(1-t)/D_u - m_u >= 0.   [(1.1)]
**(R)**  R_u := sum_v [ nu_v + p_v/d - t^2/D_u ] >= 0.
  Proof. tr N[B] = tr((I-J/d)N[B]) + tr((J/d)N[B]) >= V/D_u + tr((J/d)M[B]) - (sum p_v - 2e(B))/d >= V/D_u + d rho^2/D_u - (sum p_v)/d, and V + d rho^2 = sum t^2. QED
**(Q)**  Q_u := sum_v [ mu_v + (d_v - 1 - p_v)/d - (1-t)^2/D_u ] >= 0.
  Proof. tr M[B] = tr((I-J/d)M[B]) + tr((J/d)M[B]) >= V/D_u + tr((J/d)N[B]) + (sum p_v - 2e(B))/d >= V/D_u + d(1-rho)^2/D_u + sum (p_v - d_v + 1)/d, and V + d(1-rho)^2 = sum (1-t)^2. QED
**(R')** If p_u <= 0, then for every real s:  R'_u(s) := sum_v [ m_u(nu_v + p_v/d) - m_u t^2/D_u - (|p_u|/D_u)(2st - s^2) ] >= 0.
  Proof. If m_u = mu_u = 0 then all t = 0 (C1 >= 0) and R'_u = d|p_u|s^2/D_u >= 0. Otherwise as for (R), but with the sharp denominators:
  sum nu_v >= V/nu_u + d rho^2/mu_u - (sum p_v)/d. Multiply by mu_u = m_u; nu_u = D_u:  m_u sum(nu_v + p_v/d) >= m_u V/D_u + d rho^2 = m_u (sum t^2)/D_u + (1 - m_u/D_u) d rho^2,
  1 - m_u/D_u = |p_u|/D_u, and d rho^2 >= 2s d rho - d s^2 = sum (2st - s^2). QED

**(S) Schur cube.** Let K = (K_uv) be a real symmetric PSD matrix on V, k_u = K_uu, V_u := k_u mu_u p_u (mu_u + nu_u). Then
     sum_{edges uv} C_K(u,v) >= 0,   C_K(u,v) := V_u/d_u + V_v/d_v + (k_u nu_u + k_v nu_v) t(1-t) - 2 K_uv t^3.
  Proof. The entrywise product K o M o M o M is PSD (Schur), so 0 <= sum_{u,v} K_uv M_uv^3 = sum_u k_u mu_u^3 - sum_{(u,v), u~v} K_uv t^3 + sum_{(u,w) non-adjacent} K_uw M_uw^3 (ordered pairs).
  (1.1) times k_u nu_u, summed over u:  0 = sum_u k_u nu_u ( sum_{v~u} t(1-t) - mu_u nu_u ) - sum_{(u,w) non-adjacent} (1/2)(k_u nu_u + k_w nu_w) M_uw^2.  Add the two. A non-adjacent pair contributes
  M_uw^2 [ K_uw M_uw - (k_u nu_u + k_w nu_w)/2 ] <= 0, since |K_uw| <= sqrt(k_u k_w) and |M_uw| = |N_uw| <= sqrt(nu_u nu_w). And k mu^3 - k mu nu^2 = V. Split V_u equally over the d_u edges at u. QED
  (This is Lemma K3 of PLANS.md with gamma = k nu.)

## 4. The averaged inequality as a sum over edges

sum_v T_v = sum_u [ (d_u+1) G_u - a d_u + |xi_u|^2/D_u ]  (G_u is counted once for each v in N[u]).
**Multipliers.** Let kappa_u in [0,1], lam_u >= 0, q_u >= 0, r_u >= 0 (r_u = 0 if p_u > 0), s_u real, all functions of the state (d_u,p_u,m_u) of the vertex. For an edge uv put
  E(u,v) := e(u;v) + e(v;u),
  e(u;v) := G_u(1+1/d_u) - a + kappa_u [ t(1-t)/D_u - m_u/d_u ] - lam_u [ nu_v + p_v/d_u - t^2/D_u ] - q_u [ mu_v + (d_v-1-p_v)/d_u - (1-t)^2/D_u ]
            - r_u [ m_u(nu_v + p_v/d_u) - m_u t^2/D_u - (|p_u|/D_u)(2 s_u t - s_u^2) ].
Summing over all edges and using (1.1),
  (no vertex is isolated in case (iii)) sum_v T_v = sum_{edges} E(u,v) + sum_u [ (1-kappa_u)|xi_u|^2/D_u + lam_u R_u + q_u Q_u + r_u R'_u(s_u) ]  >=  sum_{edges} E(u,v).
The matrix K of (S) is built from the states as well: K_uv = sum_g th_g w_g(u) w_g(v), th_g >= 0, w_g(u) a function of the state of u. By (S), sum E >= sum (E - C_K).
So (iii), and with it the Theorem, follows from

**(EI)** E'(u,v) := E(u,v) - C_K(u,v) >= 0 for all degrees d_u,d_v >= 2 and all states with p >= d - c, m >= 0, D > 0, G < a at both ends, C1 >= 0 and C2 >= 0.

Range of t under these conditions: t^2 <= mu_u mu_v and mu = G + bp < a + 2b = 2 give t < 2; nu = G + (1-b)|p| < a + (1-b)a/b = a/b (p <= 0), nu = m < a (p >= 0) give 1 - t < a/b, so t > -1/(n-1).

## 5. Only extreme degrees matter

Let the multipliers be the same for all d in {d1,...,d2} (same p, m). For fixed (p_u,m_u,p_v,m_v,t,d_v), E as a function of d_u is alpha/d_u + beta - (q_v/d_v) d_u with alpha, beta independent of d_u
(the terms of e(u;v) and V_u/d_u go into alpha, the term - q_v(d_u-1-p_u)/d_v of e(v;u) gives the last one); the same for E'.
If alpha >= 0 this is decreasing in d_u > 0; if alpha < 0 it is concave. In both cases its minimum over d1 <= d_u <= d2 is at d1 or d2. The same holds for d_v. The other conditions of (EI)
(minors, G < a) do not involve the degrees. So E' >= 0 need only be checked at the four corners of the degree rectangle.

## 6. Hand lemma: both ends of clique type

**Lemma H.** Let p_u,p_v <= 0, 2 <= d_u,d_v <= n-1, kappa = 1, lam = q = r = 0 and K_uu = 0 at both ends, and the conditions of (EI). Then E' = E >= 0. (Any a in (0,1) with (1+1/(n-1)) b = a; no other condition on c.)
Proof. Write P = |p|, nu = m + P, G = m + bP. e(u;v) = m + (1+1/d)bP - a + t(1-t)/nu_u >= m + aP - a + t(1-t)/nu_u, because (1+1/d)b >= (n/(n-1))b = a. With X = m_u+m_v, S = nu_u+nu_v = X+P_u+P_v:
     E >= (1-a)X + aS - 2a + t(1-t)(1/nu_u + 1/nu_v),   X >= 2 sqrt(m_u m_v) >= 2|t|,   S >= 2 sqrt(nu_u nu_v) >= 2|1-t|,   |t| <= sqrt(m_u m_v) < a.
 t = -T <= 0: 1/nu_u + 1/nu_v = S/(nu_u nu_v) <= S/(1+T)^2, so E >= (1-a)X - 2a + S(a - T/(1+T)). As T < a we have T/(1+T) < a, so E >= 2(1-a)T - 2a + 2(1+T)a - 2T = 0.
 t >= 0: 1/nu_u + 1/nu_v >= 4/S, so E >= 2(1-a)t - 2a + g(S), g(S) = aS + 4t(1-t)/S, which is increasing for S >= sqrt(4t(1-t)/a).
   If t <= a/(1+a): 4t(1-t)/a <= 4(1-t)^2 <= S^2, so g(S) >= g(2(1-t)) = 2a(1-t) + 2t and E >= 4(1-a)t >= 0.
   If t >= 1/(1+a): S >= X >= 2t and 4t^2 >= 4t(1-t)/a, so g(S) >= g(2t) = 2at + 2(1-t) and E >= 2(1-a) > 0.
   If a/(1+a) <= t <= 1/(1+a): g(S) >= 4 sqrt(a t(1-t)), so E >= f(t) := 2(1-a)t - 2a + 4 sqrt(a t(1-t)), a concave function with f(a/(1+a)) = 4a(1-a)/(1+a) > 0 and f(1/(1+a)) = 2(1-a) > 0. QED
E = 0 is attained: K_n with P = -I (m = 0, P = 1, t = 0, d = n-1). This lemma replaces section 4 of MC.md and all boxes near the tight point.

## 7. Certificate for the remaining pairs of states

**7.1 Multiplier file** (`cert/NAME.txt`). Line 1: n c. Line 2: number of cells NC, optionally followed by a number W and rationals th_1..th_W (absent: W = 0, K = 0).
Then one line per cell, cells numbered 0,1,...; 18 + W entries, rationals written as x or x/y:
   h  dlo dhi  plo phi  mlo mhi  k0 k1  l0 l1 l2  q0 q1 q2  r0 r1  s  w_1 ... w_W
A state (d,p,m) belongs to the cell if dlo <= d <= dhi, plo <= p <= phi, mlo <= m <= mhi. In the cell: kappa = k0 + k1 p, lam = l0 + l1 p + l2 m, q = q0 + q1 p + q2 m, r = r0 + r1 p, s = s, w_g(u) = w_g (constant in the cell).
If a state lies in several cells take the first one in the file. The checker verifies
 (C1) for every integer d >= 2 with d - c < 2, the cells with dlo <= d <= dhi, in file order, form strips plo <= p <= phi that are adjacent to one another and cover [max(d-c,-a/b), 2]; no strip contains 0 in its interior; in each strip the m-intervals are
      adjacent, start at 0 and end at or above a - (1-b)plo (if plo >= 0), a - b|phi| (if phi <= 0). By (iii) and p >= d - c every state of (EI) lies in some cell. (d - c <= p < 2 bounds d.)
 (C2) 0 <= kappa <= 1, lam, q, r >= 0 at the corners of the cell (hence in the cell, all are affine), r = 0 in cells with plo >= 0.
 (C3) cells with h = 1: phi <= 0, dhi <= n-1, kappa = 1, lam = q = r = 0, sum_g th_g w_g^2 = 0. Also th_g >= 0.
**7.2 Roots.** For cells i <= j, not both with h = 1 (those pairs are Lemma H), and d in {dlo_i,dhi_i}, d' in {dlo_j,dhi_j} we need E' >= 0 on the box
   p_u in [plo_i,phi_i], m_u in [mlo_i,mhi_i], p_v in [plo_j,phi_j], m_v in [mlo_j,mhi_j], t in [-1/(n-1), 2],       (variables numbered 0,1,2,3,4)
 at all points satisfying G <= a, C1 >= 0, C2 >= 0, D > 0. For i = j the pairs (d,d') and (d',d) are equivalent; the one with d >= d' is stored. By section 5 this gives (EI).
**7.3 Tree file** (`cert/NAME.tree`). For each root a line `R i d j d'`, then a binary tree in preorder: `S k` = bisect variable k at the midpoint, first the lower half, then the upper half; `L y1 y2 y3 y4 y5 y6` = leaf, six
 integers >= 0 in units of 1/4096.
**7.4 Leaf test.** On a cell the sign of p is constant, so mu, nu, D, G are affine in (p,m). Consider
   F := D_u D_v E' - (y1 + y5 D_u D_v) C1 - (y2 + y6 D_u D_v) C2 - y3 (a - G_u) - y4 (a - G_v).
 If W = 0, F is a polynomial in (p_u,m_u,p_v,m_v,t) of degree at most 2 in EACH variable. [In (p_u,m_u): D_u G_u, lam_u D_u, q_u D_u, nu_u D_u, p_u D_u, mu_u D_u, r_u|p_u| have degree <= 2 in each of p_u, m_u; so do kappa_u m_u D_u and r_u m_u D_u
 (the products k1 p m (m+|p|), r1 p m (m+|p|) are quadratic in p and in m); D_u, kappa_u, lam_u, q_u, r_u m_u, m_u less. Every term of F is a product of one such factor for u, one for v, and 1, t, t(1-t), t^2 or (1-t)^2.]
 If W > 0 the extra terms D_u V_u (degree 4 in p_u, 3 in m_u), nu_u D_u and t^3 give degree at most (4,3,4,3,3) in (p_u,m_u,p_v,m_v,t).
 Bernstein coefficients on a box: for one variable x in [l,h] and f of degree <= 2, c0 = f(l), c1 = 2f((l+h)/2) - (f(l)+f(h))/2, c2 = f(h), and f(l+(h-l)z) = (1-z)^2 c0 + 2z(1-z) c1 + z^2 c2.
 Doing this in each of the five variables one gets 3^5 = 243 numbers, computed from the values of F at the 3^5 grid points {l, midpoint, h}^5; F is a convex combination of them at every point of the box.
 In general f = sum_k C(D,k) z^k (1-z)^(D-k) c_k for degree D, the c_k being determined by the values at the D+1 equidistant nodes; for W > 0 there are 5*4*5*4*4 = 1600 coefficients.
 **The leaf is accepted if all these numbers are >= 0.** Then F >= 0 on the box, and at points with C1, C2 >= 0, G <= a, D > 0 we get D_u D_v E' >= 0, so E' >= 0.
 (Infeasible boxes need no separate treatment: large y's make F >= 0 there.) No derivatives, square roots or interval arithmetic occur; everything is exact rational arithmetic.
**7.5 Checker.** `chk.py NAME.txt NAME.tree` (Python, fractions.Fraction, about 110 lines) checks (C1)-(C3), that all required roots are present, that each tree is complete, y >= 0, and the 243 (or 1600) inequalities at each leaf.
 It shares no code with the generators `gen.cpp` (W = 0) and `genk.cpp` (W > 0), which use floating point and are not trusted. All files of the table: `bash chkall.sh` (about 8 minutes on one core); outputs in cert/*.ok.

**7.6 The multipliers in the simplest cases.** They do not depend on the degree; the strips of p are cut at k - c (where degree k becomes possible) and at 0.
n = 9, dbar <= 9.8 (families K, R only, 204 leaves):
| degrees | p | m | kappa | lam |
|---|---|---|---|---|
| 2..8 (hand) | [-9/8, -4/5] | [0, 26/125] | 1 | 0 |
| 2..9 | [-4/5, 0] | [0, 18/25] | 4/5 | 1/4 + 31/100 p |
| 2..9 | [0, 1/5] | [0, 18/25] | 3/5 | 9/50 + 27/100 p |
| 2..10 | [1/5, 6/5] | [0, 81/125] | 81/100 | 7/25 + 7/50 p |
| 2..11 | [6/5, 2] | [0, 36/125] | 93/100 | 33/100 + 11/100 p |

n = 4, dbar <= 4.5 (K, R only, 517 leaves):
| degrees | p | m | kappa | lam |
|---|---|---|---|---|
| 2..3 (hand) | [-4/3, -1/2] | [0, 1/2] | 1 | 0 |
| 2..4 | [-1/2, 0] | [0, 4/5] | 4/5 | 6/25 + 9/25 p |
| 2..4 | [0, 1/2] | [0, 4/5] | 77/100 | 6/25 + 13/50 p |
| 2..5 | [1/2, 3/2] | [0, 3/5] | 49/50 | 41/100 + 1/25 p |
| 2..6 | [3/2, 2] | [0, 1/5] | 33/50 | 59/100 - 13/100 p |

n = 4, dbar <= 4.5 (with R', 333 leaves):
| degrees | p | m | kappa | lam | r (s) |
|---|---|---|---|---|---|
| 2..3 (hand) | [-4/3, -1/2] | [0, 1/2] | 1 | 0 | 0 (0) |
| 2..4 | [-1/2, 0] | [0, 4/5] | 69/100 - 2/5 p | 4/25 + 8/25 p | 9/100 (1/2) |
| 2..4 | [0, 1/2] | [0, 4/5] | 69/100 + 47/100 p | 6/25 + 17/50 p | 0 (1/2) |
| 2..5 | [1/2, 3/2] | [0, 3/5] | 41/50 + 3/25 p | 37/100 + 2/25 p | 0 (1/2) |
| 2..6 | [3/2, 2] | [0, 1/5] | 9/10 | 1/2 - 1/25 p | 0 (1/2) |

n = 3, dbar <= 3.5 (438 leaves of 1600 inequalities):
| degrees | p | m | kappa | lam | r (s) | w |
|---|---|---|---|---|---|---|
| 2..2 (hand) | [-3/2, -1/2] | [0, 4/7] | 1 | 0 | 0 (0) | 0 |
| 2..3 | [-1/2, 0] | [0, 6/7] | 377/500 - 491/1000 p | 79/500 + 63/200 p | 3/125 (1/2) | 37/50 |
| 2..3 | [0, 1/2] | [0, 6/7] | 401/500 + 77/250 p | 377/1000 + 1/250 p - 431/1000 m | 0 (1/2) | 1 |
| 2..4 | [1/2, 3/2] | [0, 9/14] | 1 | 689/1000 - 241/1000 p - 509/1000 m | 0 (1/2) | 3/5 |
| 2..5 | [3/2, 2] | [0, 3/14] | 2999/1000 - 1333/1000 p | 619/1000 - 1/5 p - 1/25 m | 0 (1/2) | 23/50 |

th = 221/1000, K_uv = th w(u) w(v).


## 8. Tests (floating point unless said otherwise; evidence, not part of the proof)

* `test_F.py` (exact): at 3000 random points of random leaf boxes of each of 6 certificates, the polynomial F of chk.py equals D_uD_v E' - (multiplier terms), with E' computed by separate code from the definition
  in section 4; and F >= 0 there.
* `chkgraph.py`: random and structured graphs with P in the class, peeled as in section 2 until (iii) applies, true matrices M, N. For every certificate (200-1400 graphs, 2600-11500 edges each): the identity
  sum T_v = sum E' + sum C_K + sum_u[...] of section 4 holds to 6e-13; R_u, Q_u, R'_u, sum C_K >= -2e-14; E' >= -6e-16 on every edge with the certified multipliers.
* `truth2.py`: min over P in the class of Phi - a tau - b tr P for 212 graphs (all connected graphs on <= 6 vertices, cliques to K_15, Petersen, Clebsch, random regular, ...) at the bold c for n = 3,4,5,6,7,8,9,13: minimum 0, at K_2.
* `mutate.py`: chk.py rejects a certificate when E is replaced by E - 0.001, when a root or a cell is missing, when a leaf's multipliers are zeroed, when a split is replaced by a leaf.
* `hh.py`: Lemma H at 5e5 to 1e6 random feasible states for each n = 3,...,14 (t at both ends and the middle of its range): smallest value of E 1.2e-7, never negative.

## 9. What limits the method, and what was tried

* c > c*(n): (S_c) is false (K_{n+1}). For c in [c*(n), n+1] the constant would have to drop to 4c/((n+1)c - n(n-1)); the certificate for n+1 takes over within 0.03.
* Between the bold value and c*(n): the linear programme for the multipliers (piecewise affine on cells) becomes infeasible at about 3.592, 4.777, 5.861, 6.907, 9.963 for n = 3,4,5,6,9 [numerical].
  What binds: edges between a K_{n+1}-type vertex (d = n, p = n-c, m between f/2 and nf/(n+1), f = n+1-c) and a K_n-type vertex with p slightly below -1, with t <= 0 small. (Q) is the only family that helps there, but at c*(n)
  its multiplier must vanish on the K_{n+1} state, where E' = 0. A further inequality that is an equality at K_{n+1} would be needed.
* Families K, R alone stop at c = n + n/(n+1) for n >= 5 [by hand]: at p_u = -(1-f), m_u = 0, d_u = n against p_v = -1/(1-f), m_v = 0, d_v = n-1, t = 0 all multiplier terms are harmful or zero and
  E = a[ f^2/(1-f) - (1-f)/n^2 ] < 0 iff f < 1/(n+1).
* n = 3: with K, R, Q, R' only, feasible up to c about 3.11 (a certificate at 3.1 exists, old/n3_c3.1.*). The blocking state is U: d = 3, p = -.15, m = .59 against W: d = 4, p = 1.05, m = .05, t = .81. The 2x2 minors force
  N_uu' ~ .745 for all pairs of neighbours of W while sqrt(mu mu') = .59, so all neighbours of W would be adjacent and U would have degree >= 4. No per-vertex averaged inequality sees this, the Schur cube (S) does: the LP margin at
  c = 3.5 rises from -.007 to +.010 with one rank-one kernel, constant on 5 cells.
* For n = 4, (S) raises the LP margin at c = 4.5 (K, R only: .009 -> .025) but does not move the limit 4.777. Not used, since it costs 1600 instead of 243 inequalities per leaf.

## 10. Least certain steps (for a referee)

1. The implementation of the leaf test in chk.py (degree bounds of section 7.4; root coverage (C1)). Everything else in section 7 is bookkeeping.
2. The three-point type inequalities (Q) and (R'), which are new here (used in all bold rows; the K R rows do not need them), and (S) for n = 3.
3. Section 5 in the presence of q (dependence on d_v through d_v/d_u).
4. Lemma H, middle range of t.

## 11. Files in /home/claude/p2

PROOF_P2.md, NOTES.md; cert/ (17 certificates: .txt multipliers, .tree, .ok = checker output); chk.py, chkall.sh (exact checker); gen.cpp, genk.cpp (generators: `./gen NAME.txt NAME.tree maxleaves`);
lpc.py + advc.cpp (LP for the multipliers with a continuous adversary), lpk.py + advk.cpp (the same with (S), kernel by column generation), ex11.py, runk.py, runk3.py, n3.py (drivers), ls.py (local search on multipliers for fewer leaves);
test_F.py, chkgraph.py, truth2.py, mutate.py, hh.py (tests); old/ (superseded versions).

