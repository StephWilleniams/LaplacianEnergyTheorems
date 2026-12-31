# LE(G) >= (8/5) tau(G) by an elementary induction with a penalty for lost edges

STATUS 31 December 2026 (work interrupted; written in haste from the author's derivation).
| part | status |
|---|---|
| 1 notation, facts | statements complete; short proofs given; all already proved in the repository (bounded-degree secs 1, 3; all-graphs secs 1, 4) and in Lean |
| 2 penalty accounting, 3 induction and peeling, 4 sum over v, 5 edge inequality, 6 degree corners with shared z | WRITTEN OUT here in full. New combination; NOT refereed, NOT in Lean |
| 7 hand lemma (c near 5) | reduction written out; the calculus is Lemma H of bounded-degree sec 6, restated and re-proved here |
| 8 certificate, leaf test | written out; matches `chky.py`, `geny.cpp` |
| the edge inequality on the slices | COMPUTER certificates. Only [4.98,5] has been accepted by the exact checker. All other slices: floating-point generator only (HANDOFF.md) |
So at present this is a proof ONLY for mean degree in [4.98, 5], subject to refereeing; for the other slices it becomes one when `chky.py` accepts them.

## 0. Statement
a = 4/5. A slice is [cl,ch] with cl < ch and no integer strictly inside; n := floor(cl), so [cl,ch] is contained in [n,n+1]. A slice has rational constants b in (0,1), Delta_j >= 0 for integers j (Delta_j = 0 outside a finite list J of consecutive integers), and Dbar >= max Delta_j.
For real c in the slice, class C(c): pairs (H, j), H a finite simple graph, j_v integers with j_v >= d_H(v). Put p_v := j_v - c, P = diag(p_v), X = P - A, Phi(H) := tr X^+.
   RHS(H) := a tau(H) + b sum_v p_v - sum_v Delta_{j_v} (j_v - d_H(v)).
**(S)** Phi(H) >= RHS(H) for every (H,j) in C(c), every c in the slice.
**(S) implies LE(G) >= (8/5) tau(G) when the mean degree c of G lies in the slice:** take j_v = d_G(v). Then P - A = L - cI, sum p_v = 0, all penalties vanish, and LE = 2 Phi >= 2a tau.
C(c) is closed under induced subgraphs with j restricted (degrees only drop). j_v is never recomputed.

*Why a penalty.* Without it (all Delta = 0) (S) is FALSE for c in about (4.93,5.06), (5.88,6.09), (6.84,7.12), (7.82,8.14), (8.79,9.16), (9.77,10.17) (`obst.py`, floating point): K_n with all j = n-1 needs b >= ((n-1)a - Phi)/(n(c-n+1)), K_2 with both j = n+1 needs b <= (Phi-a)/(2(n+1-c)). At c = 5: b >= .64 and b <= .60.

## 1. Notation and facts
X = M - N, M = X^+, N = X^- (PSD, MN = 0). mu, nu the diagonals, p = mu - nu, m = min(mu,nu) >= 0, D = max(mu,nu). p >= 0: mu = m+p, nu = m, D = mu. p <= 0: mu = m, nu = m+|p|, D = nu.
Edge u~v: t := -M_uv, N_uv = 1-t. Non-adjacent u != w: M_uw = N_uw. |xi_u|^2 := sum of M_uw^2 over w != u not adjacent to u. d = d_u is the degree in the current H.
(F0) C1 := mu_u mu_v - t^2 >= 0, C2 := nu_u nu_v - (1-t)^2 >= 0.
(F1) X = R - R', R,R' PSD => tr X^+ <= tr R. Hence Phi(H) >= sum_{u in W} mu_u + Phi(H-W).
(F2) v not isolated => D_v > 0 and Phi(H) >= Phi(H - N[v]) + sum_{N[v]} mu_u + |xi_v|^2/D_v. [Outside N[v] column v of M and of N coincide (= xi_v); subtract xi xi^T/D_v from both blocks, which stay PSD by Cauchy-Schwarz; (F1).]
(K) sum_{v~u} t(1-t) = D_u m_u + |xi_u|^2. [entry (u,u) of MN = 0; mu nu = D m]
(R) sum_{v~u} [ nu_v + p_v/d - t^2/D_u ] >= 0.
(R') if p_u <= 0, every real s: sum_{v~u} [ m_u(nu_v + p_v/d) - m_u t^2/D_u - (|p_u|/D_u)(2st - s^2) ] >= 0.
(Y) any reals z_v >= 0 (v~u): sum_{v~u} [ mu_u - 2 z_v t + z_v^2 (nu_v + p_v/d) ] >= 0.
  [Test M with 1 at u, z_v/d at v; z^T N z <= (sum z_v sqrt nu_v)^2 <= d sum z_v^2 nu_v; M[B] = N[B] + diag p - A[B], z^T A[B] z >= 0; multiply by d.]
(S3) K a PSD matrix on V: sum_{edges uv} { K_uu [mu_u p_u(mu_u+nu_u)/d_u + nu_u t(1-t)] + the same for v - 2 K_uv t^3 } >= 0. [Schur product K o M o M o M, plus K_uu nu_u times (K).]
All hold for every d >= 1, with no assumption on degrees. (R),(R'),(S3): bounded-degree sec 3. (Y): (Y2+) in all-graphs sec 4.
Also G_u := mu_u - b p_u = m_u + h(p_u), h(p) = (1-b)p (p >= 0), b|p| (p <= 0); and **g_u := G_u + Delta_{j_u}(j_u - d_u) >= G_u**.

## 2. Accounting of lost edges
Delete W, H' = H - W, j restricted. For w not in W the degree drops by |N(w) n W|, so its penalty grows by Delta_{j_w}|N(w) n W|. Therefore
  RHS(H) - RHS(H') = a(tau(H)-tau(H')) + sum_{u in W}( b p_u - Delta_{j_u}(j_u-d_u) ) + sum_{w notin W} Delta_{j_w} |N(w) n W|.
With Phi(H) >= sum_W mu + Phi(H') + e (e >= 0 from (F1)/(F2)) and (S) for H':
  **Phi(H) - RHS(H) >= sum_{u in W} g_u + e - a(tau(H)-tau(H')) - sum_{w notin W} Delta_{j_w}|N(w) n W|.**      (2.1)

## 3. Induction on |V(H)|, c fixed; the empty graph is trivial
(i) *Isolated x*, W = {x}: tau does not change, g_x >= G_x >= 0. Done.
(ii) *Peeling*, W = {x}: tau drops by at most 1, so Phi - RHS >= g_x - a - sum_{w~x} Delta_{j_w} >= g_x - a - d_x Dbar. If g_x >= a + d_x Dbar, done.
 **From now on no isolated vertex and g_u < a + d_u Dbar for all u**, that is G_u < a + d_u Dbar - (j_u-d_u) Delta_{j_u}. The right side is non-decreasing in d_u. In particular G_u < a + j_u Dbar, which leaves only finitely many j:
 for j above the list J use (1-b)(j-c) >= a + j Dbar at the first such j and 1-b >= Dbar; below the list use b(c-j) >= a + j Dbar at the last such j. (Checked by the program at both ends of the slice.)
(iii) *Every other case*, W = N[v]: tau(H) <= tau(H-N[v]) + d_v, and by (F2), (2.1)
   Phi - RHS >= T_v := sum_{u in N[v]} g_u + |xi_v|^2/D_v - a d_v - sum_{w notin N[v]} Delta_{j_w}|N(w) n N(v)|.
 So it is enough that **sum_v T_v >= 0**. Degree 1 is allowed; no separate treatment of leaves or K_2 is needed.

## 4. Sum over v
sum_v sum_{u in N[v]} g_u = sum_u (d_u+1) g_u. And sum_v sum_{w notin N[v]} Delta_{j_w}|N(w) n N(v)| = sum_u sum over ordered pairs (v,w) of distinct non-adjacent vertices of N(u) of Delta_{j_w} <= sum_u (d_u-1) sum_{w~u} Delta_{j_w}. Hence
   sum_v T_v >= sum_u [ (d_u+1) g_u - a d_u + |xi_u|^2/D_u ] - sum_u (d_u-1) sum_{v~u} Delta_{j_v}.      (4.1)

## 5. The edge inequality
Multipliers kappa in [0,1], lam, r, zeta >= 0 (r = 0 if p_u > 0) are functions of the state (j_u, d_u, m_u) of the vertex; s is a fixed rational (1/2 in all files); K_uv = K_{j_u j_v} is a PSD matrix indexed by J (a sum th_g w_g w_g^T, th_g >= 0); z_uv >= 0 is a free number for each ORDERED edge.
 e(u;v) := (1+1/d_u) g_u - a - (d_u-1) Delta_{j_v} + kappa_u [ t(1-t)/D_u - m_u/d_u ] - lam_u [ nu_v + p_v/d_u - t^2/D_u ]
      - r_u [ m_u(nu_v + p_v/d_u) - m_u t^2/D_u - (|p_u|/D_u)(2st-s^2) ] - zeta_u [ mu_u - 2 z_uv t + z_uv^2 (nu_v + p_v/d_u) ] - K_uu [ mu_u p_u (mu_u+nu_u)/d_u + nu_u t(1-t) ],
 E'(u,v) := e(u;v) + e(v;u) + 2 K_uv t^3.
Summing over the edges, with (K):  (right side of 4.1) - sum_{edges} E' = sum_u (1-kappa_u)|xi_u|^2/D_u + sum_u [lam_u (R)_u + r_u (R')_u + zeta_u (Y)_u] + (S3) >= 0.
 (The K-term: sum_{v~u}[t(1-t)/D - m/d] = |xi|^2/D.) So (S) follows from
**(EI)** For every edge there are z_uv, z_vu >= 0 with E'(u,v) >= 0, for all c in the slice, all states with 1 <= d <= j, m >= 0, D > 0, G_u <= a + d_u Dbar - (j_u-d_u)Delta_{j_u} at both ends, and all t with C1, C2 >= 0.
Real variables: **c, m_u, m_v, t** (four), for finitely many (j_u,d_u,j_v,d_v). If a state lies in two cells of the certificate, choose one cell for that vertex and use it for all its edges.
Not used: family (Q), triangle counts, leaf or K_2 conditions, Gaussian sets (numerically they add nothing or little here).

## 6. Only the end points of a degree class matter, if z is shared
Let the multipliers (as functions of j, m) be the same for all d in {d1..d2}. Fix c, j's, m's, t, d_v, AND z_uv, z_vu. As a function of d = d_u: E' = alpha/d + beta - gamma d, gamma = Delta_{j_u} + Delta_{j_v} >= 0, because
 (1+1/d)(G_u + (j_u-d)Delta_u) = G_u + (j_u-1)Delta_u - d Delta_u + (G_u + j_u Delta_u)/d, the loss is -(d-1)Delta_v, and d_u enters otherwise only through m/d, p_v/d, z^2 p_v/d, V/d. e(v;u) does not contain d_u.
 If alpha >= 0 this decreases in d > 0; if alpha < 0 it is concave. So the minimum over [d1,d2] is at an end. The same then for d_v.
 The condition used at both ends must be implied by the one at the actual d: use the weakest, **G_u <= B_u := a + d2 Dbar - (j_u-d2)Delta_{j_u}**. C1, C2 contain no degree.
 **Hence: it is enough to find for each (c,m_u,m_v,t) ONE pair (z_uv,z_vu) with E' >= 0 at all (up to four) combinations of class ends.** z must not be chosen separately for each end.

## 7. Hand lemma, needed at c = 5
At c = 5 the graph K_5 with j = 4 (P = -I, m = 0, t = 0) has Phi = 0 and RHS = 4a - 5b, so b >= 16/25 is forced, and with b = 16/25 there is equality. For slices touching 5 take **b = 16/25** and Delta_4 = 0.
**Lemma H.** Let both ends have p <= 0, Delta_{j} = 0, kappa = 1, lam = r = zeta = 0, K_jj = 0, m <= 1, and (1+1/d_u) b >= a, (1+1/d_v) b >= a. Then E' >= 0 whenever C1, C2 >= 0.
 (For b = 16/25: the condition is d <= 4. So all cells with j = 4 are "hand" cells. K_jj = 0 forces K_jj' = 0 as K is PSD.)
 Proof. P := |p|, nu = m+P = D, G = m+bP. e(u;v) = (1+1/d)(m+bP) - a + t(1-t)/nu_u - m/d >= m + aP - a + t(1-t)/nu_u. With X := m_u+m_v, S := nu_u+nu_v = X+P_u+P_v:
  E' >= (1-a)X + aS - 2a + t(1-t)(1/nu_u + 1/nu_v), X >= 2 sqrt(m_u m_v) >= 2|t|, S >= 2 sqrt(nu_u nu_v) >= 2|1-t|, |t| <= 1.
  t = -T <= 0: 1/nu_u+1/nu_v = S/(nu_u nu_v) <= S/(1+T)^2, so E' >= (1-a)X - 2a + S(a - T/(1+T)); as T <= 1, T/(1+T) <= 1/2 < a, so E' >= 2(1-a)T - 2a + 2(1+T)a - 2T = 0.
  0 <= t <= 1: 1/nu_u+1/nu_v >= 4/S, so E' >= 2(1-a)t - 2a + f(S), f(S) = aS + 4t(1-t)/S, increasing for S^2 >= 4t(1-t)/a.
   t <= a/(1+a): f(S) >= f(2(1-t)) = 2a(1-t)+2t, E' >= 4(1-a)t >= 0.   t >= 1/(1+a): S >= X >= 2t, f(S) >= 2at + 2(1-t), E' >= 2(1-a) > 0.
   Between: f(S) >= 4 sqrt(a t(1-t)), and q(t) = 2(1-a)t - 2a + 4 sqrt(a t(1-t)) is concave with q(a/(1+a)) = 4a(1-a)/(1+a) > 0, q(1/(1+a)) = 2(1-a) > 0. QED
*The other tight patterns at c = 5* need no hand argument; numerically (floating point LP, b = 16/25, Delta_6 about .0080) all pairs other than (j=4, j=4) have margin about +.0004:
 K_2 with j = 6 (needs 10 Delta_6 >= .08, i.e. Delta_6 >= .008) and the 6-regular pattern j = d = 6, m = .262, t = 1-m (wants Delta_6 small; a "strongly regular" pattern with non-integer multiplicities: N = m J, 19 vertices). The window for Delta_6 is therefore narrow, but not empty.

## 8. Certificate for (EI) on a slice
**NAME.txt** (white-space separated; rationals x or x/y): `cl ch b Dbar s`; `#J` then `j Delta_j` for each j; `NW` then NW lines `th w(j) for each j in J`; `NC` then NC cells
  `hand j d1 d2 m0 m1  k0 k1  l0 l1  r0 r1  z0 z1`, meaning kappa = k0+k1 m, lam = l0+l1 m, r = r0+r1 m, zeta = z0+z1 m for m in [m0,m1], d in {d1..d2}.
**Side conditions:** 0<b<1; no integer inside the slice; 0 <= Delta_j <= Dbar; th >= 0; the two conditions of 3(ii) for j outside J; 1 <= d1 <= d2 <= j; 0 <= kappa <= 1 and lam, r, zeta >= 0 at m0, m1; r = 0 if j > n;
 hand cells: j <= n, (1+1/d2)b >= a, Delta_j = 0, kappa = 1, others 0, K_jj = 0, m1 <= 1; for each j in J, 1 <= d <= j, the cells containing d cover 0 <= m <= max over the slice of a + d Dbar - (j-d)Delta_j - h(j-c).
**NAME.tree:** for cells i <= j (file order), not both hand: a line `R i j`, then a binary tree in preorder: `S k` halves variable k (0 = c, 1 = m_u, 2 = m_v, 3 = t), lower half first;
 `L zu zv` + six integers y1..y6 >= 0 per combination of class ends, order (d2,d2'),(d2,d1'),(d1,d2'),(d1,d1') (those that exist). z_uv = zu/64, z_vu = zv/64, y in units 1/4096.
 Root box: c in [cl,ch], m_u, m_v in the cells, t in [-1,2].
**Leaf test**, for each combination: F := D_uD_v E' - (y1 + y5 D_uD_v) C1 - (y2 + y6 D_uD_v) C2 - y3 (B_u - G_u) - y4 (B_v - G_v) is a polynomial of degree at most (5,3,3,3) in (c,m_u,m_v,t) (sign of p is constant on a slice); all its 384 Bernstein coefficients at this declared degree on the box are >= 0. Then F >= 0, so E' >= 0 at all admissible points.
 *Range of t.* Suppose t is outside [-1,2]. By C1, C2 >= 0, (mu_u nu_u)(mu_v nu_v) >= t^2(1-t)^2 > 4, so mu nu > 2 at one end. But with B := a + j Dbar >= G: for p >= 0, m <= B-(1-b)p, so
  mu nu = m(m+p) <= (B-(1-b)p)(B+bp) <= B^2/(4b(1-b)) [maximum over p of a product of two affine functions]; for p <= 0 the same with b and 1-b exchanged. So the **side condition (a + j Dbar)^2 <= 8 b (1-b) for the largest j in J** excludes it. (It is checked by `chky.py` since this text was written; `chky_as_run.py` is the version, without this line, that accepted [4.98,5].)

## 9. What remains to be done
Not done: a referee's reading of 2-6 and 8; exact check of all slices but one; Lean. Tests on true matrices: HANDOFF.md, section 5.
