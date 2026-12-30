STATUS 2026-12-30: complete proofs of Theorem 1 (by hand) and Theorem 2 (by hand plus a finite exact certificate). Checked by the author's scripts only. NOT refereed, no Lean.

# All-P inequalities for tr(P-A)^+ with a positive vertex term

G is a finite simple graph on n vertices, A its adjacency matrix, alpha its independence number, tau = n - alpha. P = diag(p_u) is a real diagonal matrix.

**Theorem 1.** tr(I-A)^+ >= (3/2) n - alpha(G). Equivalently, the sum of (lambda_i - 1) over the eigenvalues lambda_i > 1 of A is at least n/2 - alpha(G).
**Theorem 2.** For every G and every real diagonal P:   tr(P-A)^+ >= (4/5) tau + (7/10) tr P - n/10.
**Corollary.** LE(G) >= (8/5) tau - n/5 and QE(G) >= (8/5) tau - n/5.  [P = D - cI, resp. cI - D, tr P = 0, LE (QE) = 2 tr(P -+ ...)^+; for QE use Q - cI = -(P - A).]
Theorem 2 is F(1/10) of PLANS.md section 5 (a = 4/5, b = 7/10, kappa = 1/10; a = b + kappa, 3b - kappa = 2). Theorem 1 is F(1/4) restricted to P = I. Equality: K_2 with P = I in both.

## 1. Notation and standard facts
X = P - A = M - N, M = X^+, N = X^-, MN = 0; mu_u = M_uu, nu_u = N_uu, p = mu - nu, D = max(mu,nu), m = min(mu,nu).
u ~ v: t = -M_uv, so N_uv = 1 - t. Non-adjacent u != w: M_uw = N_uw. |xi_u|^2 = sum of M_uw^2 over the non-neighbours w != u.
(F1) If X = R - R' with R, R' PSD then tr X^+ <= tr R. Hence tr X^+ >= tr X[S]^+ + tr X[Q]^+ for a partition V = S u Q, and tr X^+ >= tr X[S]^+ + sum_Q mu_u.  [tr Y^+ = max{tr(Pi Y): 0 <= Pi <= I}; take Pi block-diagonal, resp. R = M[S].]
(F2) Z PSD, z = Z[S,v], q >= Z_vv, q > 0: Z[S] - zz^T/q is PSD. In particular t^2 <= mu_u mu_v and (1-t)^2 <= nu_u nu_v on edges.
(F3) (MN)_uu = 0:  sum_{v~u} t(1-t) = mu_u nu_u + |xi_u|^2 = D_u m_u + |xi_u|^2.
(F4) For a non-isolated v (then D_v > 0) and S = V - N[v]:  tr X^+ >= tr X[S]^+ + sum_{N[v]} mu_u + |xi_v|^2/D_v.  [X[S] = (M[S] - xi xi^T/D) - (N[S] - xi xi^T/D), F2, F1.]
(F5) For a vertex u of degree d >= 1:  R_u := sum_{v~u} [ nu_v + p_v/d - t^2/D_u ] >= 0.
 Proof. B = N(u), J = all-ones on B, rho = mean of t, V = sum (t-rho)^2. By F2, tr N[B] = tr((I-J/d)N[B]) + tr((J/d)N[B]) >= V/D_u + tr((J/d)M[B]) - tr((J/d)X[B]) >= V/D_u + d rho^2/D_u - (1/d) sum p_v,
 as tr((J/d)X[B]) = (sum p_v - 2e(B))/d; and V + d rho^2 = sum t^2. QED

## 2. Proof of Theorem 1
Induction on n. If v is isolated: tr(I-A)^+ = 1 + tr(I-A')^+ >= 1 + (3/2)(n-1) - (alpha-1) > (3/2)n - alpha. So let there be no isolated vertex.
P = I: mu = 1 + nu, D = 1 + nu. Choose v with nu_v least; d its degree, S = V - N[v], t_u = t_uv. alpha(G) >= alpha(G[S]) + 1. By F4 and induction
  tr(I-A)^+ - (3/2)n + alpha >= T := 1 - (d+1)/2 + sum_{N[v]} nu_u + |xi_v|^2/D_v = 1/2 + sum_{u~v} [ nu_u - 1/2 + t_u(1-t_u)/(1+nu_v) ],   using F3 with m_v = nu_v.
By F5, R_v = 1 + sum_{u~v} [nu_u - t_u^2/(1+nu_v)] >= 0. As t - t^2 + t^2/2 = (1 - (1-t)^2)/2,
  T - R_v/2 = (1/2) sum_{u~v} [ nu_u - (nu_v + (1-t_u)^2)/(1+nu_v) ] >= (1/2) sum_{u~v} (nu_u - nu_v)/(1+nu_v) >= 0,   by (1-t_u)^2 <= nu_u nu_v and the choice of v. QED

## 3. Theorem 2: reductions
a = 4/5, b = 7/10, kappa = 1/10. Induction on n; n = 0 is trivial. Put h_u := b - (1-b) mu_u - b nu_u, so mu_u - b p_u = b - h_u.
(i) *Peeling.* If h_x <= 0, delete x: tau drops by at most 1, tr X^+ >= mu_x + tr X[V-x]^+, and mu_x - a - b p_x + kappa = -h_x >= 0. Done.
(ii) *Isolated x.* mu_x >= p_x^+ >= b p_x - kappa, tau unchanged. Done.
(iii) *Leaf v with neighbour u.* Delete both; tau drops by at most 1. Needed: (mu_u - b p_u) + (mu_v - b p_v) >= a - 2 kappa = 3/5. The left side is (1-b)(mu_u+mu_v) + b(nu_u+nu_v) >= 2(1-b)|t| + 2b|1-t| >= 2(1-b) = 3/5. Done.
(iv) *Two vertices v, v' of degree 2 with a common neighbour x.* Let Q = N[v] u N[v'], and I0 = {v} if v ~ v', I0 = {v,v'} otherwise; i = |I0|. Then alpha(G) >= alpha(G-Q) + i. Let R be a matrix on Q with entries >= 0, diagonal 1-b, 0 <= R <= I.
 With Pi = I - R:  tr X[Q]^+ >= tr(Pi X[Q]) = b sum_Q p_u + <R, A[Q]>. So by F1 and induction it suffices that <R, A[Q]> >= b|Q| - a i. As R >= 0 entrywise only edges known to exist need be counted. (`red10.py`, exact.)
  * v ~ v': Q is a triangle, R = (3/10)J:  9/5 >= 13/10.
  * |Q| = 4 (both neighbours common): Q contains a 4-cycle; R has 4/25 on its edges, 3/20 on the two diagonals: 32/25 >= 6/5.
  * |Q| = 5: Q contains the path w v x v' w'; in this order 100 R = [[30,26,18,6,0],[26,30,22,12,6],[18,22,30,22,18],[6,12,22,30,26],[0,6,18,26,30]]: 48/25 >= 19/10.
From now on: **h_u > 0 for all u, all degrees are >= 2, and every vertex has at most one neighbour of degree 2.**
Consequences of h > 0: p >= 0: nu = m, mu = D = m + p, (1-b)p + m < b, so p < 7/3. p <= 0: mu = m, nu = D = m + |p|, m + b|p| < b, so |p| < 1 and nu < 1. So nu < 1 always, and (1-t)^2 <= nu nu' < 1 gives 0 < t < 2.

## 4. The step
For each v, F4, induction and tau(G) <= tau(G[S]) + d_v give  tr X^+ - a tau - b tr P + kappa n >= T_v := a - sum_{u in N[v]} h_u + |xi_v|^2/D_v.
[sum_{N[v]}(mu_u - b p_u + kappa) - a d_v = (d_v+1)(b+kappa) - a d_v - sum h_u, and b + kappa = a.]
So it is enough to find weights w_v > 0 with sum_v w_v T_v >= 0. Let w_v, k_v, l_v be functions of (degree 2 or not, p_v, m_v) with w > 0, 0 <= k <= w, l >= 0. For an edge put
  e(u;v) = w_u[ (a - h_u)/d_u - h_v ] + k_u[ t(1-t)/D_u - m_u/d_u ] - l_u[ nu_v + p_v/d_u - t^2/D_u ],    E(u,v) = e(u;v) + e(v;u).
By F3, |xi_u|^2/D_u = sum_{v~u} t(1-t)/D_u - m_u, so
  sum_v w_v T_v = sum_{edges} E(u,v) + sum_u [ (w_u - k_u)|xi_u|^2/D_u + l_u R_u ] >= sum_{edges} E(u,v).
*Share.* Let s = 1/40. An edge between two vertices of degree 2 is called double. At a vertex of degree 2 at most one edge is double, so the double edge uv has two further edges, one at u and one at v; they join degree 2 to degree >= 3, and different
double edges give different ones. So sum_{edges} E >= sum over double edges of (E + 2s) + sum over edges (degree 2, degree >= 3) of (E - s) + sum over the other edges of E. Hence Theorem 2 follows from

**(EI)** For all states with h > 0, D > 0 at both ends, t^2 <= mu_u mu_v, (1-t)^2 <= nu_u nu_v:  E' >= 0, where E' = E + 2s (d_u = d_v = 2), E - s (exactly one of them is 2), E (both >= 3).

*Degrees.* w, k, l are the same for all degrees >= 3 and E' is affine in 1/d_u and in 1/d_v. So it suffices to check x = 1/d in {0, 1/3} (class d >= 3) and x = 1/2 (d = 2).
*Multipliers* (`mult10.json`): p is cut at -1, -4/5, 0, 3/5, 6/5, 7/3. In each cell w, k are constants and l = l0 + l1 p + l2 m. In the cell [-1,-4/5]: w = k = 1, l = 0.

| degree | p | k | l0 | l1 | l2 | w |
|---|---|---|---|---|---|---|
| >= 3 | [-1,-4/5] | 1 | 0 | 0 | 0 | 1 |
| >= 3 | [-4/5,0] | 67/40 | 52/125 | 13/25 | 23/200 | 67/40 |
| >= 3 | [0,3/5] | 59/100 | 11/200 | 7/20 | 33/200 | 83/100 |
| >= 3 | [3/5,6/5] | 9/25 | 17/50 | 1/20 | -81/200 | 23/50 |
| >= 3 | [6/5,7/3] | 23/50 | 169/200 | -13/50 | -211/200 | 23/50 |
| 2 | [-1,-4/5] | 1 | 0 | 0 | 0 | 1 |
| 2 | [-4/5,0] | 0 | 0 | -13/25 | 83/50 | 2 |
| 2 | [0,3/5] | 9/40 | 0 | 13/40 | 29/200 | 129/200 |
| 2 | [3/5,6/5] | 67/100 | 73/200 | 3/200 | -13/50 | 193/200 |
| 2 | [6/5,7/3] | 4/5 | 201/200 | -43/100 | -41/100 | 229/200 |

(Any choice may be made at a cut.)

## 5. (EI) when both ends have -1 <= p <= -4/5 (by hand)
Here w = k = 1, l = 0, nu = D = m + |p|, -h = (1-b)m + b nu - b, and a - h_u - m_u = kappa + b|p_u| > 0. Let Y = m_u + m_v, S = nu_u + nu_v. Then
  E = (1-b)Y + bS - 2b + t(1-t)(1/nu_u + 1/nu_v) + (kappa + b|p_u|)/d_u + (kappa + b|p_v|)/d_v.
If exactly one degree is 2, its last term is >= (1/10 + 14/25)/2 > s. So E' >= (1-b)Y + bS - 2b + t(1-t)(1/nu_u + 1/nu_v). Moreover Y >= 2 sqrt(m_u m_v) >= 2t, S >= 2 sqrt(nu_u nu_v) >= 2|1-t|, S >= Y, and 0 < t <= sqrt(m_u m_v) < b (m < b).
As t < b < 1, 1/nu_u + 1/nu_v >= 4/S. So E' >= 2(1-b)t - 2b + g(S), g(S) = bS + 4t(1-t)/S, increasing for S >= sqrt(4t(1-t)/b).
 * t <= b/(1+b): 4t(1-t)/b <= 4(1-t)^2 <= S^2, so g(S) >= g(2(1-t)) = 2b(1-t) + 2t and E' >= 4(1-b)t >= 0.
 * t >= 1/(1+b): S >= 2t and 4t^2 >= 4t(1-t)/b, so g(S) >= g(2t) = 2bt + 2(1-t) and E' >= 2(1-b) > 0.
 * between: g(S) >= 4 sqrt(b t(1-t)), and 2(1-b)t - 2b + 4 sqrt(b t(1-t)) is concave in t with values 4b(1-b)/(1+b) and 2(1-b) at the two ends. QED
(This is Lemma H of p2/PROOF_P2.md with a replaced by b. Equality at m = 0, p = -1, t = 0: large cliques with P = -I.)

## 6. (EI) for the other 114 pairs of cells: certificate
Classes: 5 cells x {x = 0, 1/3} for degree >= 3, 5 cells with x = 1/2; 15 classes, 120 unordered pairs, 6 of them settled in section 5. Variables (p_u, m_u, p_v, m_v, t); root box: p in its cell, 0 <= m <= the largest value compatible with h >= 0 in the cell, 0 <= t <= 2.
Each leaf of a binary tree of boxes (halving) is one of
 V: h_u <= 0 or h_v <= 0 on the whole box (h is affine and decreasing in m: check the two values of p at the smallest m);
 Y (y1,..,y4 >= 0 rational):  F := D_u D_v E' - y1(mu_u mu_v - t^2) - y2(nu_u nu_v - (1-t)^2) - D_u D_v (y3 h_u + y4 h_v) >= 0 on the box, so D_u D_v E' >= 0 at every admissible point.
F is a polynomial of degree <= 2 in each of the five variables . F >= 0 is shown by its 3^5 = 243 Bernstein coefficients on the box: in one variable, from the values f0, f1, f2 at left end, midpoint, right end: f0, 2 f1 - (f0+f2)/2, f2.
Result: **1411 Y-leaves, 14 V-leaves**; `python3 chk10.py mult10.json cert10.json` (exact rational arithmetic, 1 minute) prints ALL OK. It also checks w > 0, 0 <= k <= w and l >= 0. The generator `gen10.py` (floating point) is not trusted and shares no code with the checker.
QED (Theorem 2)

## 7. Tests (floating point, evidence only)
`test10.py`: 104 random states with h > 0: R_u >= 0, sum w T >= sum E, E' >= .035; Theorem 2 minimised over P and Theorem 1 on 150 random graphs. Changing one multiplier or the share makes the checker fail (two mutations tried).
Exhaustive: F(1/4) and F(2/5), which are stronger than Theorem 2, hold numerically for all connected graphs with n <= 9.

## 8. Least certain points
1. Degree <= 2 of F in every variable is checked symbolically (deg.py), not by chk10.py. 2. The accounting of the share s (it uses "at most one neighbour of degree 2" also for vertices of degree 2). 3. The reduction (iv) when Q has extra edges (only guaranteed edges are counted). 4. Section 5, middle range.
