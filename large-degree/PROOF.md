STATUS: complete proof, written 2026-12-30 by one AI agent and refereed by another, which found no gap (REVIEW.md, which also lists small improvements to the text).
Not checked in Lean, and not read by a human expert. The scripts named in section 9 are not in this repository; the proof does not use them.

# liminf LE(G)/tau(G) = 12/7 as the mean degree tends to infinity

G is a finite simple graph on n vertices with adjacency matrix A, degrees d_u, mean degree c = 2m/n, vertex cover number tau, independence number alpha = n - tau.
LE(G) = ||L - cI||_*, QE(G) = ||Q - cI||_* (signless Laplacian).

**Theorem 1.** For every integer 1/eta >= 10 there is an explicit c0(eta) (section 7) such that every graph with mean degree c >= c0(eta) satisfies
   LE(G) >= (12/7 - 46 eta) tau(G)   and   QE(G) >= (12/7 - 46 eta) tau(G).
**Corollary.** liminf_{c -> infinity} inf{ LE(G)/tau(G) : mean degree c } = 12/7.
(The upper bound: K_{s,s} with a perfect matching added inside each side, s even, together with two disjoint K_s: n = 4s, mean degree s, LE = 6s, tau = 7s/2 - 2; ALT A1.)
c0(eta) is a double exponential in a power of 1/eta, so the theorem is an asymptotic one in practice. For example LE >= 1.5 tau for all c >= c0(1/215).

Nothing is used from the other files of this project; the inputs are the spectral theorem, Cauchy-Schwarz, the Schur product theorem and the minimax theorem.

## 0. Conventions and three elementary facts
Matrices are real symmetric, >= 0 means PSD, X^+ and X^- are the PSD parts, X = X^+ - X^-, X^+X^- = 0, ||X||_* = tr X^+ + tr X^-. Z[S] principal submatrix. |.| Euclidean norm, ||.||_F Frobenius norm.
**(L1)** If X = R - R' with R, R' >= 0 then tr X^+ <= tr R and tr X^- <= tr R'. Consequently tr(Y+Z)^+ <= tr Y^+ + tr Z^+; tr X[S]^+ <= tr X^+; for a partition V = S u S', tr X^+ >= tr X[S]^+ + tr X[S']^+;
  and sum_u |X_uu| <= ||X||_*. Also tr X^- >= -tr(YX) for every 0 <= Y <= I. [Pi = projector on the range of X^+: tr X^+ = tr Pi X <= tr Pi R <= tr R. The rest: tr X^+ = max{tr YX : 0 <= Y <= I}.]
**(L2)** If Z >= 0, v an index, S a set not containing v, z = Z[S,v], q >= Z_vv, q > 0, then Z[S] - zz^T/q >= 0. In particular Z_uv^2 <= Z_uu Z_vv.
**(L3)** For vectors a, e: tr(aa^T - (a+e)(a+e)^T)^+ <= |a||e| - a.e <= 2|a||e|. [The matrix is <= -(ae^T + ea^T), whose eigenvalues are -a.e +- |a||e| and 0.] Similarly tr(bb^T - (b-e)(b-e)^T)^+ <= 2|b||e|.

## 1. The base lemma
**Lemma B.** Let S be any graph on N vertices, P any real diagonal matrix, M = (P-S)^+, N = (P-S)^- (S also denotes the adjacency matrix), mu = diag M, nu = diag N. Then
   tau(S) <= R(S,P) := sum_u ( 1/6 + mu_u/3 + 2 nu_u ).        (B)
Equivalently tr(P-S)^+ >= (3/7) tau(S) + (6/7) tr P - N/14. Equality for disjoint unions of K_2 with P = I.
(R = N/6 + tr M/3 + 2 tr N = N/6 + tr P/3 + (7/3) tr N; the equivalence is linear algebra with tr N = tr M - tr P.)

*Induction on N; the empty graph is trivial.* X = P - S.

**1.1 Reduction.** Let Q be a set of k <= 7 vertices, e(Q) the number of edges inside, I0 a set of i independent vertices with N(I0) contained in Q and I0 contained in Q. If 4 e(Q) >= 5k - 6i then (B) for S - Q implies (B) for S.
Proof. alpha(S) >= alpha(S-Q) + i, so tau(S) <= tau(S-Q) + k - i. By (L1) tr X^- >= tr X[V-Q]^- + tr X[Q]^-, and since J/7 <= I on Q (k <= 7), tr X[Q]^- >= -(1/7) 1^T X[Q] 1 = (2e(Q) - p(Q))/7, p(Q) = sum_Q P_uu.
So R(S,P) >= R(S-Q) + k/6 + p(Q)/3 + (2e(Q) - p(Q))/3 = R(S-Q) + k/6 + 2e(Q)/3 >= R(S-Q) + k - i. QED
Call S irreducible if no such Q (nonempty) exists. Call a vertex *low* if its degree is <= 3, *high* if it is >= 4. In an irreducible S:
 (a) no isolated vertex (k = 1, e = 0, i = 1), no vertex v of degree 1 (Q = N[v]: k = 2, e = 1, i = 1: 4 >= 4);
 (b) no low vertex v lies in a triangle (Q = N[v], k = d+1 in {3,4}, e >= d+1 = k, i = 1: 4k >= 5k - 6);
 (c) two nonadjacent low vertices v,v' have no common neighbour (Q = N[v] u N[v'], connected, k <= 7, e >= k-1, i = 2: 4k - 4 >= 5k - 12);
 (d) hence every vertex x has at most one low neighbour (two adjacent ones would give a triangle with a low vertex, two nonadjacent ones the common neighbour x);
 (e) hence, if S is nonempty, there is a high vertex (a low vertex has degree >= 2 and at most one low neighbour).
From now on S is irreducible and nonempty.

**1.2 The step.** Let v be a high vertex with D := D_v least among the high vertices, where D_u = max(mu_u,nu_u). Write d = d_v >= 4, B = N(v), t_u = -M_uv (u in B), so N_uv = 1 - t_u, S' = V - N[v], xi = M[S',v] = N[S',v].
D > 0 (else rows v of M and N vanish). (MN)_vv = 0 gives |xi|^2 = sum_B t_u(1-t_u) - mu_v nu_v. By (L2) and (L1), X[S'] = (M[S'] - xi xi^T/D) - (N[S'] - xi xi^T/D) gives
 R(S',P) <= sum_{S'} (1/6 + mu/3 + 2nu) - (7/3)|xi|^2/D. As tau(S) <= tau(S') + d, (B) for S follows from (B) for S' if
   T := sum_{u in N[v]} (1/6 + mu_u/3 + 2nu_u) + (7/3)|xi|^2/D - d >= 0.
Available: mu_u >= t_u^2/D, nu_u >= (1-t_u)^2/D (u in B), and D_u >= D for u in B high. At most one vertex of B is low; call it w if it exists.
*Vertex v.* Dropping xi: mu_v/3 + 2nu_v >= D/3. Or, with m = min(mu_v,nu_v), mu_v nu_v = mD: mu_v/3 + 2nu_v + (7/3)|xi|^2/D >= mu_v/3 + 2nu_v - 2m + (2/D) sum t(1-t) >= D/3 + (2/D) sum t(1-t)
 (if mu_v >= nu_v the first three terms are D/3; if nu_v > mu_v they are 2nu_v - (5/3)mu_v >= nu_v/3 = D/3). Hence
   (T0)  T >= 1/6 + D/3 + sum_B ( mu_u/3 + 2nu_u - 5/6 ),
   (T2)  T >= 1/6 + D/3 + sum_B f_u,   f_u := mu_u/3 + 2nu_u + 2t_u(1-t_u)/D - 5/6.

**Lemma S (star inequality).** Let zeta_u >= 0 for u in a subset B' of B and Z = sum zeta_u. Then sum_{B'} [ zeta_u^2 mu_u + zeta_u(Z - zeta_u) nu_u ] >= (Z/D) sum_{B'} zeta_u t_u^2.
Proof. By (L2) M[B'] >= tt^T/D and N[B'] >= (1-t)(1-t)^T/D. So nu_u + nu_u' - 2N_uu' >= (t_u - t_u')^2/D for u != u' and zeta^T M zeta >= (zeta.t)^2/D. Multiply the first by zeta_u zeta_u', sum over pairs, add the second:
 sum_u zeta_u(Z-zeta_u) nu_u + sum_u zeta_u^2 mu_u + 2 sum_{pairs} zeta_u zeta_u'(M_uu' - N_uu') >= [ sum_{pairs} zeta zeta'(t-t')^2 + (zeta.t)^2 ]/D = (Z/D) sum zeta_u t_u^2,
 and M_uu' - N_uu' = -S_uu' <= 0. QED

**1.3 Classes of neighbours.** A high u in B is of type mu if mu_u >= D, otherwise of type nu (then nu_u >= D). Let Y = {u in B of type nu with t_u < 0}, k = |Y|, B' = B - Y, d' = d - k. All u of type nu in B' have t_u >= 0.
*Y.* For u in Y put r = 1 - t_u > 1; nu_u >= max(D, r^2/D) >= r > 1, so the term of u in (T0) is >= 2 - 5/6 = 7/6. In (T2) also f_u >= 7/6: 2nu_u + 2r(1-r)/D >= 2, because for r > D it is >= 2r^2/D + 2r/D - 2r^2/D = 2r/D > 2,
 and for 1 < r <= D it is >= 2D + 2r(1-r)/D, concave in r, with values 2D >= 2 at r = 1 and 2 at r = D.
*Two estimates for type nu, t >= 0.* Put w = (1-t)^2, nu >= max(D, w/D); note t^2 + 2t(1-t) = 1 - w.
 (E1) If w <= 1: max(D,w/D) + (1-w)/D >= 1. [D >= 1: >= D. D < 1: >= w/D + (1-w)/D = 1/D.]
 (E2) If w > 1, then t = 1 + q with q = sqrt w > 1. Let g1, g2 >= 0 with g1 + g2 = 1/3. Then (1+g2) max(D,w/D) + (1-w)/D + g1 (1+q)^2/D >= 1. [q >= D: >= (1 + (g1+g2) q^2)/D >= 1/q + q/3 >= 2/sqrt3. q < D: concave in q on [1,D] as g1 < 1;
   at q = 1: >= D > 1; at q = D: >= g2 D + 1/D + g1 D = D/3 + 1/D >= 2/sqrt3.]

**Case d' <= 2.** (T0): T >= 1/6 - (5/6)d' + (7/6)(d - d') >= 1/6 - 10/6 + 14/6 > 0.
**Case d' = 3** (so k >= 1). Lemma S with zeta = 1, Z = 3: sum_{B'}(mu+2nu) >= (3/D) sum t^2. So sum_{B'} (mu/3 + 2nu) >= sum [t^2/D + (4/3)nu] and sum_{B'}(f_u + 5/6) >= sum [t^2 + (4/3)(1-t)^2 + 2t(1-t)]/D = sum [1 + (1-t)^2/3]/D >= 3/D.
 (T2): T >= 1/6 + D/3 + 3/D - 15/6 + 7/6 >= 2 - 7/6 > 0.
**Case d' >= 5, or d' = 4 and no low vertex in B'.** Lemma S with zeta_u^2 = 3/d', divided by 3: sum_{B'} [mu/d' + (1 - 1/d')nu] >= sum_{B'} t^2/D. With g1 = 1/3 - 1/d' >= 0, g2 = 1/d':
   sum_{B'} f_u >= sum_{B'} g_u,   g_u = g1 mu_u + (1+g2) nu_u + [t^2 + 2t(1-t)]/D - 5/6.
 Type mu: mu >= D, nu >= (1-t)^2/D: g_u >= g1 D + [t^2 + 2t(1-t) + (1-t)^2 + g2(1-t)^2]/D - 5/6 >= g* := g1 D + 1/D - 5/6. Low vertex w: g_w >= 1/D - 5/6 in the same way. Type nu: g_u >= 1 - 5/6 > 0 by (E1), (E2) (mu >= t^2/D).
 If g* >= 0: T >= 1/6 + D/3 + (1/D - 5/6) >= 2/sqrt3 - 2/3 > 0. If g* < 0: every term except that of w is >= g*, so
   with w:    T >= 1/6 - 5d'/6 + d'/D + (D/3)[1 + (d'-1)(1 - 3/d')] >= (1-5d')/6 + 2 sqrt((d'^2 - 3d' + 3)/3) >= 0,
 because 48(d'^2 - 3d' + 3) - (5d'-1)^2 = 23d'^2 - 134d' + 143 > 0 for d' >= 5 (48 at d' = 5, increasing);
   without w: the bracket is 1 + d'(1 - 3/d') >= the previous one, which settles d' >= 5; for d' = 4: T >= -19/6 + 4/D + 2D/3 >= 2 sqrt(8/3) - 19/6 > 0.
**Case d' = 4 with a low vertex w in B'.** Lemma S with zeta_w = 1, zeta_u = 5/6 for the other three, Z = 7/2, divided by 3:
   sum_{u != w} [ (25/108)mu_u + (20/27)nu_u ] + mu_w/3 + (5/6)nu_w >= (1/D) [ (35/36) sum_{u != w} t_u^2 + (7/6) t_w^2 ].
 So sum_{B'} f_u >= sum_{B'} g_u with g_u = (11/108)mu_u + (34/27)nu_u + [(35/36)t^2 + 2t(1-t)]/D - 5/6 (u != w), g_w = (7/6)nu_w + [(7/6)t^2 + 2t(1-t)]/D - 5/6.
 w: g_w + 5/6 >= [t^2/3 - t/3 + 7/6]/D >= (13/12)/D.
 Type mu: g_u + 5/6 >= (11/108)D + [(25/108)t^2 - (14/27)t + 34/27]/D >= (11/108)D + (218/225)/D =: g* + 5/6.
 Type nu: mu >= t^2/D and 35/36 + 11/108 = 1 + 2/27, so g_u + 5/6 >= (34/27)max(D,w/D) + (1-w)/D + (2/27)t^2/D (here w = (1-t)^2) >= 1 by (E1), (E2) with g1 = 2/27, g2 = 7/27. So g_u > 0.
 If g* >= 0: T >= 1/6 + D/3 + (13/12)/D - 5/6 >= 2 sqrt(13/36) - 2/3 > 0. If g* < 0: T >= 1/6 - 20/6 + (13/12 + 3*218/225)/D + (1/3 + 11/36) D = -19/6 + (399/100)/D + (23/36)D, and 4*(399/100)*(23/36) = 3059/300 > 361/36 = (19/6)^2, so T > 0.
In every case T >= 0. QED (Lemma B)

## 2. Set-up for Theorem 1
Write W = diag(w_u), w_u = d_u - c for LE and w_u = c - d_u for QE; X = W - A. Then tr W = 0, LE or QE = ||X||_* = 2 Phi with Phi = tr X^+ = tr X^- (for Q: Q - cI = -(W - A)). a := 6/7.
If Phi >= (6/7) tau there is nothing to prove; assume Phi < (6/7)tau. So Phi < n.
**(2.1)** n <= 2(1 + 1/c) tau. [Let T be a minimum cover: sum_T d_u >= m = cn/2, so sum_T (d_u - c) >= c(n/2 - tau); and sum_u (d_u-c)^+ = sum_u (d_u-c)^- = sum w_u^+ <= Phi < tau by (L1).]

Parameters (eta <= 1/10, 1/eta integer): R = C = 1/eta, C1 = C + 1 (<= 1.1/eta), Lam = 256 C1^2/eta^3, B = exp(Lam C1), delta = eta^5/(96 B^2), eta1 = eta^8 delta/B^2, om = eta eta1/3, eta3 = eta^2/6,
J = ceil(2/om), **c0(eta) = 16 eta^-5 om^-J**. Let c >= c0.

**2.2 Hubs.** Let Hb = {u : d_u - c > eta3 c}, V' = V - Hb, G' = G[V'], d'_u degrees in G', X' = X[V'], M = X'^+, N = X'^-, mu, nu their diagonals (so mu_u - nu_u = w_u, u in V').
* sum_u |d_u - c| = 2 sum w_u^+ <= 2 Phi < 2n, so |Hb| <= n/(eta3 c), and sum_{Hb} d_u <= sum_{Hb} (c + (d_u-c)) <= n/eta3 + n <= 2n/eta3.
* Gershgorin: ||X'||_op <= max_{V'} (|d_u - c| + d_u) <= (1 + 2eta3) c. By (L1) tr M, tr N <= Phi < n, so sum_{V'} (mu+nu) <= 2n.
* By (L1) Phi >= tr M + sum_{Hb} w_u^+, and sum_{V'} w = - sum_{Hb} w, so tr M - a sum_{V'} w_u <= Phi - sum_{Hb}(w_u^+ - a w_u) <= Phi. As mu - a w = (1-a)mu + a nu = a(nu + mu/6):
      sum_{V'} (nu_u + mu_u/6) <= (7/6) Phi.        (2.3)
**What has to be shown:**   alpha(G') >= sum_{V'} (1 - nu_u - mu_u/6) - 12 eta n.        (2.4)
Then tau(G) <= |Hb| + |V'| - alpha(G') <= eta n + (7/6)Phi + 12 eta n, so 2Phi >= (12/7)tau - (156/7) eta n >= (12/7 - 46 eta) tau by (2.1).

**2.5 The cut.** The intervals [om^{-(j-1)}, om^{-j}), j = 1..J, are disjoint and sum |lambda| over the eigenvalues of X' is <= 2n, so for some j, with K := om^{-j}, the eigenvalues with om K <= |lambda| < K have sum |lambda| <= 2n/J <= om n.
 So 1/om <= K <= om^{-J} <= eta^5 c/16. Let X' = X_b + X_s, X_b the spectral part with |lambda| >= K. Put
   x = diag X_b^-, y = diag X_b^+, sig = diag X_s^-, pi = diag X_s^+;   nu = x + sig, mu = y + pi.
 ||X_s||_F^2 <= om K * 2n + K * om n = 3 om K n;  (X_s^2)_uu <= K(mu_u+nu_u);  rank X_b <= 2n/K.
 Let E = off-diagonal part of X_s, E_u its row u. For u != v:  -(X_b)_uv = A_uv + E_uv.        (2.6)
**2.7 Good vertices.** V0 = set of u in V' with (g1) mu_u + nu_u <= C, (g2) |E_u|^2 <= eta1 K, (g3) d'_u >= (1 - eta3)c. Exceptions: (g1) <= 2 eta n; (g2) <= 3 om n/eta1 = eta n; (g3): sum_{V'} (c - d'_u)^+ <= sum (d_u-c)^- + sum_{Hb} d_u <= n + 2n/eta3 <= 3n/eta3, so <= 3n/(eta3^2 c) <= eta n.
 On V0: x + y >= 1 - eta^2.        (2.8)
 [ (1+2eta3)c(x_u+y_u) >= (X_b^2)_uu = |X_b e_u|^2 and |X_b e_u| >= |X'e_u| - |X_s e_u| >= sqrt(d'_u) - sqrt(KC). KC/c <= eta^4/16. So x+y >= (sqrt(1-eta3) - eta^2/4)^2/(1+2eta3) >= (1 - eta3 - eta^2/2)(1 - 2eta3) >= 1 - 3eta3 - eta^2/2 = 1 - eta^2. ]

## 3. The key lemma: on sparse sets the large part disappears in trace norm
**Lemma 3.** If I is a subset of V0 with e(A[I]) <= delta R K n, then ||X_b[I]||_* <= kap n with kap := eta^2/(2B). In particular sum_I |x_u - y_u| <= kap n.
Proof. X_b[I] = W[I] - A[I] - X_s[I], |w_u| <= mu_u + nu_u <= C on V0, so ||X_b[I]||_F^2 <= 2(C^2 n + 2 delta R K n) + 2*3 om K n. Rank <= 2n/K. So ||X_b[I]||_*^2 <= rank * Frob^2 <= n^2 (4C^2/K + 8 delta R + 12 om).
 Each term is <= eta^4/(12B^2): 8 delta R = eta^4/(12B^2); 12 om = 4 eta^9 delta/B^2 is far smaller; K >= 1/om = 288 B^4/eta^14 >= 48 B^2/eta^6. The last claim is (L1), diag X_b = y - x. QED
(This replaces any description of the large-scale structure of A.)

## 4. Sparse sets of positive density where x < 1
**Lemma 4.** Let U be a subset of V0 with x_u <= 1 - eta on U. There is a subset I of U with e(A[I]) <= delta K n and |I| >= |U|/B - 12 eta^3 n/B.
Proof. We keep an active set S (start S = U), a set I (start empty), PSD matrices M,N on S with M - N = X_b[S] (start X_b^+[U], X_b^-[U]; note these are not the M,N of section 2), and numbers s_w >= 0 (start 0), psi_w = exp(Lam s_w).
*Freezing.* While some u in S has degree < delta K in A[S], move it from S to I (keep psi_u from then on fixed; restrict M,N).
*Deletion.* Otherwise all degrees in A[S] are >= delta K. Choose u in S as in (4.2) below. S' = S - N_S[u], alpha' = M[S',u], beta' = N[S',u]; by (2.6) and A = 0 there, beta' = alpha' + e, e = E[S',u]. Write (alpha' alpha'^T - beta' beta'^T)/C1 = R_+ - R_- (positive and negative parts) and replace
   M by M[S'] - alpha' alpha'^T/C1 + R_+,   N by N[S'] - beta' beta'^T/C1 + R_-,   s_w by s_w + alpha'_w^2/C1.
 M - N = X_b[S'] still holds. Then discard from S' every w whose accumulated sum of (R_+)_ww exceeds 1 or whose accumulated sum of (R_-)_ww exceeds eta/2. Repeat until S is empty.
*Invariants* at the start of each deletion: M_ww <= y_w + 1 <= C1; N_ww <= 1 - eta/2 (<= C1); so by (L2) the new matrices are PSD. Also s_w = y_w + sum (R_+)_ww - M_ww <= y_w + sum (R_+)_ww; and just before the correction R_+ of a step is added the diagonal entry M_ww - alpha'_w^2/C1 is >= 0,
 so the updated s_w is <= y_w + (sum of (R_+)_ww over earlier steps) <= C + 1 = C1. Hence 1 <= psi_w <= B always.
*Total noise.* Each deletion removes >= delta K vertices, so there are <= n/(delta K) deletions, and sum |e|^2 <= (n/(delta K)) eta1 K = q n, q := eta1/delta = eta^8/B^2. Let rM, rN be the total traces of all R_+, R_-. By (L3) tr R_+ <= 2|alpha'||e|/C1, tr R_- <= 2|beta'||e|/C1. Since diagonal entries stay >= 0,
   sum |alpha'|^2 <= C1(2n + rM), sum |beta'|^2 <= C1(2n + rN). By Cauchy-Schwarz rM^2 <= (4/C1)(2n + rM) q n. If rM > 2n this gives rM <= 8qn/C1 < 2n, a contradiction; so rM^2 <= 16 q n^2/C1 and rM <= 4 sqrt(q) n; same for rN.
 The number of discarded vertices is <= rM + 2rN/eta <= 12 sqrt(q) n/eta = 12 eta^3 n/B (4.1) [sqrt q = eta^4/B].
*Choice of u.* (4.2) There is u in S with (Lam/C1) sum_{w in S - N_S[u]} psi_w M_uw^2 >= sum_{w in N_S[u]} psi_w.
 Let Q = sum over ordered nonadjacent pairs u != w in S of psi_u psi_w M_uw^2 and W_u = sum_{w in N_S(u)} psi_w >= deg_S(u) >= delta K >= B. By the Schur product theorem 0 <= sum_{u,w in S} psi_u psi_w M_uw^3.
 Diagonal terms: <= C1^3 B sum psi_u. Nonadjacent pairs: <= C1 Q. Adjacent pairs: M_uw = N_uw - 1 - E_uw with N_uw <= 1 - eta/2; if |E_uw| <= eta/4 then M_uw <= -eta/4 and M_uw^3 <= -eta^3/64. For each u at most 16 eta1 K/eta^2 neighbours have |E_uw| > eta/4, and there M_uw^3 <= C1^3. So
   (eta^3/64) sum_u psi_u W_u <= C1 Q + sum_u psi_u [ B C1^3 + 2 C1^3 B * 16 eta1 K/eta^2 ] <= C1 Q + (eta^3/128) sum_u psi_u W_u,
 because B C1^3 <= (eta^3/256) delta K and 32 C1^3 B eta1/eta^2 <= (eta^3/256) delta (section 7). Hence Q >= (eta^3/(128 C1)) sum psi_u W_u, and
   sum_u psi_u [ (Lam/C1) sum_{w nonadj} psi_w M_uw^2 - W_u - psi_u ] >= (Lam/C1) Q - 2 sum psi_u W_u >= [Lam eta^3/(128 C1^2) - 2] sum psi_u W_u = 0   (psi_u <= B <= W_u). So some bracket is >= 0.
*Conclusion.* Psi := sum_{S u I} psi_w starts at |U|. By (4.2) and exp(z) >= 1 + z a deletion does not decrease Psi, apart from the discarded vertices, which cost <= B each. At the end B|I| >= Psi >= |U| - 12 B sqrt(q) n/eta, i.e. |I| >= |U|/B - 12 eta^3 n/B.
 Each vertex of I had < delta K neighbours among the later ones, so e(A[I]) <= delta K n. QED

**Corollary 4'.** U := {u in V0 : x_u <= 1 - eta, |x_u - y_u| >= eta} has |U| <= eta n.
Proof. With I from Lemma 4, Lemma 3 gives eta |I| <= sum_I |x-y| <= kap n = eta^2 n/(2B). So |U| <= B|I| + 12 eta^3 n <= (eta/2) n + 12 eta^3 n <= eta n, as 12 eta^2 <= .12. QED

## 5. Random sparse sets with large marginals (a robust weighted form of E(G) >= 2 tau(G))
h_u := max(x_u,y_u).
**Lemma 5.** There is a random subset I of V0 with e(A[I]) <= delta R K n always, and with rho_u = P(u in I): sum_{V0} (1 - h_u - rho_u)^+ <= 4 eta n.
Proof. *Step 1: integer weights.* Let g: V0 -> {0,1,...,R}. Blow up: V~ = {(u,i) : 1 <= i <= g_u}, A~ = A_uv, E~ = E_uv between copies of u != v, both 0 between copies of the same vertex, Z = -(A~ + E~) (zero diagonal). By (2.6), Z is the blow-up of X_b - diag(y-x) = [X_b^+ + diag((x-y)^+)] - [X_b^- + diag((y-x)^+)],
 a difference of PSD matrices with the same diagonal h; so tr Z^+ <= sum g_u h_u. Rows satisfy |E~_{(u,i)}|^2 <= R eta1 K.
 Process: S = V~, I~ empty. (i) If some vertex has degree < delta K in A~[S], move it from S to I~. (ii) Otherwise let M,N = Z[S]^+, Z[S]^-, h' = diag M = diag N, choose v in S with h := h'_v least, put v in I~, and delete N[v] from S. Repeat.
 f(S) := tr Z[S]^+ does not increase in (i). *Claim:* in (ii), with d = |N_S(v)| >= delta K and r := R eta1/delta: f(S) - f(S') >= (1 - 3 sqrt r - 6r) d >= (1 - eta) d.
 Proof of the claim. For u in N(v): t_u = -M_uv, s_u = 1 + E~_uv, N_uv = s_u - t_u. On S': alpha' = M[S',v], N[S',v] = alpha' + e'. Let e be the row E~_v restricted to S, |e|^2 <= R eta1 K <= r d. h > 0, else s = 0 on N(v) and |e|^2 >= d. Z[S'] = (M[S'] - alpha'alpha'^T/h) - (N[S'] - (alpha'+e')(alpha'+e')^T/h) + (alpha'alpha'^T - (alpha'+e')(alpha'+e')^T)/h, so by (L1), (L2), (L3)
   f(S') <= sum_{S'} h' - |alpha'|^2/h + (|alpha'||e'| - alpha'.e')/h.  And (MN)_vv = 0 reads h^2 - sum t(s-t) + |alpha'|^2 + alpha'.e' = 0. Hence
   f(S) - f(S') >= sum_{u in N(v)} [ h'_u + t_u(s_u - t_u)/h ] - |alpha'||e'|/h.
 Here h'_u >= max(h, t^2/h, (s-t)^2/h). *Elementary:* the bracket is >= s_u and >= s_u^2/(2h) if s_u > 0, and >= 0 >= s_u if s_u <= 0. [s > 0, by symmetry t <= s/2: if t <= s-h use (s-t)^2/h: s(s-t)/h >= s. If t > s-h: t(s-t) is increasing on t <= s/2, so h + t(s-t)/h >= h + (s-h) = s. Always s(s-t)/h >= s^2/(2h).
  s <= 0: max(t^2,(s-t)^2) >= |t(s-t)|.]
 From the identity |alpha'|^2 - |alpha'||e'| <= |s|^2/4 with |s| <= sqrt d + |e| (s as a vector on N(v)), so |alpha'| <= |e| + (sqrt d + |e|)/2 = sqrt d/2 + (3/2)|e|.
 If h >= 1/4: f(S) - f(S') >= sum s_u - 4|alpha'||e| >= d - sqrt d |e| - 2 sqrt d |e| - 6|e|^2 >= d(1 - 3 sqrt r - 6r).
 If h < 1/4: sum_{s_u>0} s_u^2 >= |s|^2 - |e|^2 >= d - 2 sqrt d|e|, so f(S) - f(S') >= (1/h)[ d/2 - sqrt d|e| - sqrt d|e|/2 - (3/2)|e|^2 ] >= (d/h)(1/2 - (3/2)sqrt r - (3/2) r) >= d/(4h) >= d, as sqrt r <= 1/8.
 Finally r = eta^7/B^2, sqrt r <= eta/8, so 3 sqrt r + 6r <= eta. This proves the claim.
 Summing, |V~ - I~| = sum of the d's <= (1-eta)^{-1} sum g_u h_u. So |I~| >= sum g_u(1-h_u) - (eta/(1-eta)) sum g_u h_u >= sum g_u(1 - h_u) - (5/2) eta R n (sum h <= sum(x+y) <= 2n). Each vertex of I~ has < delta K neighbours among those put into I~ later (none in case (ii)), so e(A~[I~]) <= delta K R n.
 Let I = {u : some (u,i) in I~}. Then e(A[I]) <= e(A~[I~]) <= delta R K n and g(I) >= |I~|.
 *Step 2: weights in [0,1].* For g in [0,1]^{V0} round down to multiples of 1/R; this changes sum g_u(1-h_u) by at most n/R = eta n in the bad direction. So for every g in [0,1]^{V0} there is I in the family F = {I subset V0 : e(A[I]) <= delta R K n} with g(I) >= sum g_u(1-h_u) - 4 eta n.
 *Step 3: minimax.* min over probability distributions on F of max_{g in [0,1]^V0} sum g_u (1 - h_u - rho_u) = max_g min_{I in F} [sum g_u(1-h_u) - g(I)] <= 4 eta n; the inner maximum on the left is sum (1-h-rho)^+. QED

## 6. Conclusion: proof of (2.4)
Let V1 = V0 - U (Corollary 4'). |V' - V1| <= 2eta n + eta n + eta n + eta n = 5 eta n. Put r_u = (1-h_u)^+. Take I from Lemma 5, intersect with V1, and keep each u independently with probability min(1, r_u/rho_u): the new random set I (still sparse) lies in V1 and has
 P(u in I) = rho'_u with r_u - z_u <= rho'_u <= r_u, z_u >= 0, sum z_u <= 4 eta n.
*For each value of I.* Lemma B for the graph A[I] and diagonal W[I]: tr X'[I]^+ >= (3/7) tau(A[I]) + (6/7) tr X'[I] - |I|/14. By Lemma 3 and (L1), tr X'[I]^+ <= tr X_s[I]^+ + kap n <= sum_I pi + kap n and tr X'[I] >= sum_I (pi - sig) - kap n. Therefore
   tau(A[I]) <= sum_I ( 1/6 + pi_u/3 + 2 sig_u ) + (13/3) kap n,   alpha(G') >= |I| - tau(A[I]) >= sum_I ( 5/6 - pi_u/3 - 2 sig_u ) - (13/3)kap n.
*Average over I* (dropping z_u only costs (5/6) z_u):   alpha(G') >= sum_{V1} r_u ( 5/6 - pi_u/3 - 2sig_u ) - (10/3) eta n - (13/3) kap n.
*Pointwise.* For u in V1 let F_u = r_u(5/6 - pi_u/3 - 2sig_u) - (1 - nu_u - mu_u/6) = (5/6) r - 1 + x + y/6 + (1-2r)(sig + pi/6). Claim F_u >= -3 eta.
 - If x_u >= 1 - eta: h >= 1-eta, 0 <= r <= eta <= 1/2, F_u >= -1 + x >= -eta.
 - Otherwise |x_u - y_u| < eta (u not in U), so h < 1, r = 1 - h, x + y/6 >= (7/6)h - eta, and h >= (1 - eta^2)/2 by (2.8), so 1 - 2r = 2h - 1 >= -eta^2. As sig + pi/6 <= C = 1/eta: F_u >= (5/6)(1-h) - 1 + (7/6)h - eta - eta = h/3 - 1/6 - 2eta >= -eta^2/6 - 2eta >= -3eta.
So alpha(G') >= sum_{V1} (1 - nu - mu/6) - 3eta n - (10/3)eta n - (13/3)kap n >= sum_{V'} (1 - nu - mu/6) - (5 + 3 + 10/3)eta n - (13/3)kap n, and the error is <= 12 eta n. This is (2.4). QED (Theorem 1)

*Where 12/7 is tight:* x = y = h = 1/2, sig = 0 (any pi), and Lemma B tight, for instance K_2's with diagonal 1, as in K_{s,s} plus perfect matchings. (No uniqueness or stability statement is proved.)

## 7. The parameter conditions
With eta <= 1/10: C1 <= 1.1/eta, C1^3 <= 1.331/eta^3, B = exp(256 C1^3/eta^3) >= exp(10^8). 1/om = 3/(eta eta1) = 3B^2/(eta^9 delta) = 288 B^4/eta^14 <= K.
 * delta K >= B: K >= 96B^3/eta^5. yes.   * B C1^3 <= (eta^3/256) delta K: K >= 256*1.331*96 B^3/eta^11, about 3.3*10^4 B^3/eta^11. yes (B >= 114).
 * 32 C1^3 B eta1/eta^2 <= (eta^3/256) delta: eta1/delta = eta^8/B^2 <= eta^5/(8192 B C1^3); suffices B >= 8192*1.331. yes.
 * sqrt q = eta^4/B; r = R eta1/delta = eta^7/B^2.   * |Hb| <= 6n/(eta^2 c) <= eta n and 3/(eta3^2 c) = 108/(eta^4 c) <= eta: c >= 16K/eta^5 >= 108/eta^5. yes.   * (13/3)kap = (13/6)eta^2/B < eta/100.
**Explicit form.** c0(eta) = 16 eta^-5 om^-ceil(2/om), 1/om = 288 B^4 eta^-14, B = exp(256 (1/eta+1)^3/eta^3) <= exp(341/eta^6): log log c0 is of order 1364/eta^6.

## 8. Remarks
1. Lemma B is weaker than the base lemma F(1/7) of PLANS section 5 (there nu has weight 5/6 instead of 2). F(1/7) is not needed. The extra room comes from the factor 1 - 2 r_u >= 0 in section 6: vertices with sig > 0 pay in full on the whole vertex set but are used only with probability <= 1/2.
2. Dual form of Lemma B: every graph S on N vertices has a correlation matrix C (PSD, unit diagonal) with C <= 7I and sum_{u~v ordered} C_uv >= 3 tau(S) - N/2. (Minimax over P, with C = 7Y, 0 <= Y <= I, diag Y = 1/7.) Not used.
3. No statement about the large-scale structure of A (blocks, near-twins, cliques) is used or proved. What replaces it: Lemma 3 (rank times Frobenius norm on sparse sets) and Corollary 4'.
4. Known structure theorems (e.g. Balla, Hambardzumyan, Tomon, Factorization norms and an inverse theorem for MaxCut, arXiv 2506.23989, on 0-1 matrices of bounded normalised trace norm) are not needed.

## 9. Scripts (floating point unless said otherwise; evidence, not part of the proof)
testB.py (Lemma B, minimised over P), testT.py (Lemma S; T >= 0 at the chosen vertex, adversarial P), symB.py (exact algebra of 1.3), casesB.py (each case bound of 1.3 on random local data), testR.py (the claim in Lemma 5 with noise), sel.py (cube inequality and pair update of Lemma 4), rigid.py (x >= 1 or x = y >= 1/2 on structured graphs), params.py (section 7 and the upper bound example).
