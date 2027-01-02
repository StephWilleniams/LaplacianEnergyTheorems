# The limit theorem: a short proof, as checked in Lean

Names in `code` are the Lean lemmas in `../lean` (namespace `LapEnergy`). Files: `BaseLemma`, `BaseLemma2` (section 2), `LimitSharp` (3), `LimDense` (4), `LimWeight` (5), `LimSpec` (6), `LimCore` (7), `Limit` (8).

Graphs are finite and simple. G has n vertices, m edges, adjacency matrix A, degrees d_u, mean degree c = 2m/n, independence number alpha, tau = n - alpha. LE(G) = sum |mu_i - c| over the eigenvalues of D - A, and LE^+(G) is the same sum for D + A.

**Theorem.** (a) For every eps > 0 there is c_0 such that every G with c >= c_0 satisfies LE(G) >= (12/7 - eps) tau(G) and LE^+(G) >= (12/7 - eps) tau(G). [`limit_lap`, `limit_signless`]
(b) For every eps > 0 and c_0 there is G with c >= c_0 and LE(G) < (12/7 + eps) tau(G), and likewise for LE^+. [`limit_sharp_lap`, `limit_sharp_signless`]

## 1. Notation and standard facts

For real weights p on V let X = diag(p) - A = M - N, where M, N are the positive and negative parts: M, N are positive semidefinite (PSD) and MN = 0. Write mu_u = M_uu, nu_u = N_uu, so p_u = mu_u - nu_u. If v ~ u put t_u = -M_vu; then N_vu = 1 - t_u. If v, u are distinct and not adjacent, M_vu = N_vu.

* **(F1)** If X = R - R' with R, R' PSD, then tr M <= tr R and tr N <= tr R'. [last clause of `parts`]
* **(F2)** If R, R' are PSD and R - R' agrees with X on S x S, then the parts M', N' of X[S] satisfy tr M' <= sum_S R_uu, tr N' <= sum_S R'_uu. [`exists_pair_induced`; the second bound follows from the first, as tr M' - tr N' = sum_S p]
* **(F3)** If Z is PSD, D > 0 and D >= Z_vv, then Z - z z^T/D is PSD, where z is column v of Z. [`psd_sub`] Also Z_uw^2 <= Z_uu Z_ww [`minor`], and (sum_u x_u Z_uv)^2 <= D x^T Z x [`cs`].
* **(F4)** (MN)_vv = 0 reads sum_{u~v} t_u(1 - t_u) = mu_v nu_v + xi_v, where xi_v is the sum of M_vw^2 over the w != v not adjacent to v. [`Pair.row`]
* **(F5)** Let v be not isolated, D = max(mu_v, nu_v). Then D > 0, and for S = V minus the closed neighbourhood N[v]: tr M' + xi_v/D <= sum_S mu_u and tr N' + xi_v/D <= sum_S nu_u. [`Pair.D_pos`, `Pair.del_nbhd`]

For (F5): if D = 0, row v of M and of N vanishes, but N_vu - M_vu = 1 for a neighbour u. The two columns v agree on S, so subtracting (column)(column)^T/D from M and N does not change M - N on S; use (F3), (F2).

## 2. The base inequality

**Lemma B.** [`lemmaB`; induction form `lemmaB_core`] For every graph G and all real weights p, with phi(u) = 1/6 + mu_u/3 + 2 nu_u, there is an independent set I with |V| - |I| <= sum_u phi(u). Thus tau(G) <= n/6 + (1/3) tr M + 2 tr N.

*Proof.* Induction on |V|.

**2.1 Reduction step** [`ClaimB.step`]. Let S be a proper subset of V, J an independent set disjoint from S with no edge between J and S, and x >= 0 with tr M' + x <= sum_S mu_u, where M', N' are the parts for G[S]. If

    |V| - |S| - |J| <= sum_{V-S} phi(u) + (7/3) x,          (2.1)

then the lemma for G[S] implies it for G. Indeed tr N' + x <= sum_S nu_u too, since tr M' - tr N' = sum_S p, so the sum of phi over G[S] is at most sum_S phi - (7/3)x; add J to the independent set of G[S].

**2.2 Small sets** [`small_set`]. If |Q| <= 7 and Q spans e(Q) edges, then |Q|/6 + 2e(Q)/3 <= sum_Q phi. For, with 1 the indicator vector of Q, 7 sum_Q nu >= 1^T N 1 = 1^T M 1 - sum_Q p + 2e(Q) >= 2e(Q) - sum_Q mu + sum_Q nu, so 2e(Q) <= sum_Q mu + 6 sum_Q nu; divide by 3.

By 2.1 with S = V - Q, x = 0, the induction step is done as soon as there are Q with 1 <= |Q| <= 7 and an independent J in Q, all of whose neighbours lie in Q, such that |Q| - |J| <= |Q|/6 + 2e(Q)/3. This happens in the following cases [in the proof of `lemmaB_core`].

* deg v = 0: Q = J = {v}. deg v = 1, neighbour w: Q = {v,w}, J = {v}; 1 <= 1/3 + 2/3.
* v has degree d <= 3 and lies in a triangle: Q = N[v], J = {v}, e(Q) >= d + 1; d <= 5(d+1)/6.
* v, w not adjacent, both of degree <= 3, with a common neighbour: J = {v,w}, Q = J + B, B = N(v) + N(w) (union). Then |B| <= d_v + d_w - 1 <= 5 and e(Q) >= d_v + d_w >= |B| + 1; |B| <= (|B|+2)/6 + 2(|B|+1)/3 because |B| <= 6.

Call a vertex *low* if its degree is at most 3, otherwise *high*. We may now assume that all degrees are at least 2 and that every vertex has at most one low neighbour. So there is a high vertex. **Let v be a high vertex with D = max(mu_v, nu_v) as small as possible among the high vertices**, and i = 1/D, d = d_v >= 4.

**2.3 The local inequality** [`vertexB`]. We delete N[v] and put v into J. By 2.1 and (F5) with x = xi_v/D it suffices to show d <= phi(v) + sum_{u~v} phi(u) + (7/3) xi_v/D. Now mu_v/3 + 2nu_v >= D/3 + 2 mu_v nu_v/D >= D/3 (look at D = mu_v and D = nu_v), and by (F4) mu_v nu_v/D + xi_v/D = sum t_u(1-t_u) i. Hence it suffices to prove one of

    (A)  1/6 + D/3 + sum_{u~v} (mu_u/3 + 2nu_u - 5/6) >= 0,
    (B)  1/6 + D/3 + sum_{u~v} (mu_u/3 + 2nu_u + 2t_u(1-t_u) i - 5/6) >= 0.

For the neighbours u of v we know: mu_u >= t_u^2 i and nu_u >= (1-t_u)^2 i (minors); at most one is low; if u is high then mu_u >= D or nu_u >= D (choice of v); and

**Star inequality** [`Pair.star`]. For a set B of neighbours of v and weights z_u >= 0 with sum Z over B,

    Z sum_B z_u t_u^2 i <= sum_B ( z_u^2 mu_u + z_u (Z - z_u) nu_u ).

*Proof.* W = N - (column v of N)(column v of N)^T/D is PSD, so W_uw <= (W_uu + W_ww)/2 and z^T W z <= Z sum z_u W_uu [`wsum_le`]. Let T = sum z_u M_vu and S_2 = sum z_u t_u^2. As N_uv = 1 + M_vu, this says z^T N z - (Z+T)^2 i <= Z sum z_u nu_u - Z(Z + 2T + S_2) i. Off the diagonal M_uw <= N_uw, so z^T N z >= z^T M z - sum z_u^2 (mu_u - nu_u), and z^T M z >= T^2 i by (F3). Add up; the terms in Z^2, ZT, T^2 cancel. []

With equal weights and |B| = k:  k sum_B t_u^2 i <= sum_B (mu_u + (k-1) nu_u).      (2.2)

**2.4 Two scalar facts.**
* [`BL.typeNu`] If t >= 0, nu >= D, nu >= (1-t)^2 i, mu >= t^2 i, g_1, g_2 >= 0, g_1 + g_2 = 1/3, then g_1 mu + (1+g_2) nu + (t^2 + 2t(1-t)) i >= 1.
  *Proof.* t^2 + 2t(1-t) = 1 - (1-t)^2. Let (1-t)^2 <= 1. If D >= 1, use nu >= 1; if D <= 1, use nu >= (1-t)^2 i, leaving i >= 1. Otherwise t = 1 + r, r > 1, and mu >= r^2 i. If D <= r, use nu >= r^2 i: the left side is at least (1 + r^2/3) i >= 1, since 1 + r^2/3 >= r >= D. If D >= r, then r^2 i <= D and the left side is at least (1+g_2) D + i - (1-g_1) r^2 i >= D/3 + i >= 2/sqrt(3) > 1. []
* [`BL.typeY`] If t < 0, nu >= D, nu >= (1-t)^2 i, mu >= 0, then mu/3 + 2nu - 5/6 >= 7/6 and mu/3 + 2nu + 2t(1-t) i - 5/6 >= 7/6.
  *Proof.* Put r = 1 - t > 1; nu >= max(D, r^2/D) >= r gives the first. For the second we need nu + (r - r^2) i >= 1. If D <= r use nu >= r^2 i, leaving r i >= 1; if D >= r use nu >= D and D + (r-r^2)/D - 1 = (D-r)(D+r-1)/D >= 0. []

**2.5 Conclusion** [`BL.localB`]. Let Y be the set of high neighbours u with mu_u < D and t_u < 0, and B the other neighbours, k = |B|. For u in Y we have nu_u >= D, so u contributes at least 7/6 in (A) and in (B). A high u in B has mu_u >= D, or nu_u >= D and t_u >= 0.

*k <= 2.* Then |Y| >= 2 and (A) holds: 1/6 + (7/6)|Y| - (5/6) k >= 1/6 + 7/3 - 5/3 > 0. From now on we prove (B).

*k = 3.* Then |Y| >= 1. By (2.2) sum_B t^2 i <= sum_B (mu/3 + 2nu/3), so sum_B (mu/3 + 2nu + 2t(1-t) i) >= sum_B ((4/3) nu + i - (1-t)^2 i) >= 3i. The left side of (B) is at least 1/6 + D/3 + 3i - 5/2 + 7/6 >= 2 - 7/6 > 0.

*k >= 4, except k = 4 with a low vertex in B.* Subtract 1/k times (2.2): the sum over B in (B) is at least sum_B g(u), where g = (1/3 - 1/k) mu + (1 + 1/k) nu + (t^2 + 2t(1-t)) i - 5/6. If u is low, g(u) >= i - 5/6. If u is high with mu_u >= D, g(u) >= gamma := (1/3 - 1/k) D + i - 5/6. If u is high with nu_u >= D, t_u >= 0, then g(u) >= 1/6 by the first scalar fact. So g(u) >= min(gamma, 0) for high u.
 If gamma >= 0, the left side of (B) is at least 1/6 + D/3 when B has no low vertex, and at least D/3 + i - 2/3 > 0 when it has one.
 If gamma < 0 and B has no low vertex, it is at least ((k-2)/3) D + k i - (5k-1)/6 >= 0, by the arithmetic-geometric mean inequality, because 48 k(k-2) >= (5k-1)^2 for k >= 4.
 If gamma < 0 and B has a low vertex (k >= 5), it is at least ((k - 3 + 3/k)/3) D + k i - (5k-1)/6 >= 0, because 48(k^2 - 3k + 3) >= (5k-1)^2 for k >= 5.

*k = 4 with one low vertex.* **Equal weights are not enough here.** Use the star inequality with weight 6 at the low vertex and 5 at the other three, divided by 108 (Z = 21). The sum over B in (B) is at least sum_B g(u), where now
 low u: g = (7/6) nu + ((7/6) t^2 + 2t(1-t)) i - 5/6 >= (13/12 + (t - 1/2)^2/3) i - 5/6 >= (13/12) i - 5/6;
 high u: g = (11/108) mu + (34/27) nu + ((35/36) t^2 + 2t(1-t)) i - 5/6.
 If mu_u >= D, then g(u) >= gamma' := (11/108) D + (218/225) i - 5/6, since (34/27)(1-t)^2 + (35/36)t^2 + 2t(1-t) = 218/225 + (25/108)(t - 28/25)^2. If nu_u >= D, t_u >= 0, then g(u) >= 1/6 by the first scalar fact with g_1 = 2/27, g_2 = 7/27 and mu_u/36 >= t^2 i/36.
 If gamma' >= 0 the left side of (B) is at least D/3 + (13/12) i - 2/3 > 0. If gamma' < 0 it is at least (23/36) D + (399/100) i - 19/6 >= 0, because 4 (23/36)(399/100) = 10.197 > 10.028 > (19/6)^2. []

Equality holds in Lemma B for disjoint edges with p = 1.

## 3. The upper bound

[`sharpG`, `LS.split`, `LS.tr_R`, `LS.tr_R'`, `LS.alpha`, `LS.ratio`] Let H be K_{2k,2k} with a perfect matching added inside each side (4k vertices, regular of degree 2k + 1), and let G consist of r disjoint copies of H and 4k disjoint copies of K_r. Then n = 8kr. The vertex set is covered by rk copies of K_4 (one matching edge from each side of a copy of H) and the 4k cliques K_r, so alpha <= rk + 4k and tau >= 7kr - 4k.
Let w = 1 on the copies of H and w = -1 on the cliques. Then diag(w) - A = R - R', where
 R = sum over matching edges {x,y} of (e_x - e_y)(e_x - e_y)^T + (1/2) sum over copies of H of s s^T, with s = 1 on one side and -1 on the other,
 R' = (1/2) sum over copies of H of 1 1^T + sum over the cliques of 1 1^T.
Both are PSD with trace 6kr.
*Laplacian:* r = 2k. Then the degrees are 2k + 1 and 2k - 1, the mean degree is 2k (half of the vertices are of each kind), D - A - 2k I = R - R', and LE(G) <= tr R + tr R' = 12kr by (F1) [`sum_abs_sub_le`].
*Signless:* r = 2k + 4. The degrees are 2k + 1 and 2k + 3, the mean is 2k + 2, and D + A - (2k+2) I = R' - R; again LE^+(G) <= 12kr.
As 12kr/(7kr - 4k) = 12/(7 - 4/r) tends to 12/7, part (b) follows.

## 4. First sparse-set lemma: positive density

**Lemma D** [`sparse_dense`]. Let 0 < eta <= 1 <= C. There is beta > 0 such that for every delta > 0 there are eta_1, K_0 > 0 with the following property for all K >= K_0. Let M, N be PSD (not necessarily the parts of a matrix), U a set of vertices, N_uu <= 1 - eta and M_uu <= C on U, and suppose that E_uw := N_uw - M_uw - A_uw satisfies sum_{w in U, w != u} E_uw^2 <= eta_1 K for all u in U. Then there is I in U with |I| >= beta |U| that spans at most delta K |U| edges.

*Proof.* Put C_1 = C + 1, Lambda = 128 C_1^2/eta^3, B = exp(Lambda C_1), L = 2B/eta, c' = (C_1^3 + 1) 16/eta^2, beta = 1/(2B), eta_1 = min( eta^3 delta/(256 c'B), delta/(8L) ), K_0 = max( 256 B C_1^3/(eta^3 delta), 4B/delta ), e_1 = eta_1 K.

We run a process that keeps an active set S in U, PSD matrices M, N with the original difference, and functions s, z on S with [`StD`]

    s >= 0,  0 <= z <= eta/2,  M_ww + s_w <= C + z_w,  N_ww + s_w <= 1 - eta + z_w.          (4.1)

At the start S = U, s = z = 0. Note M_ww + s_w <= C_1 and N_ww <= 1 - eta/2 on S. Write psi_w = exp(Lambda s_w); then 1 <= psi_w <= B.

*Freezing step.* If some u in S has fewer than delta K neighbours in S, put u into I and remove it from S.

*Deleting step.* Otherwise there is u in S such that, with S' the set of w in S different from u and not adjacent to u [`choose_u`],

    sum_{w in S, w~u} psi_w <= (Lambda/C_1) sum_{w in S'} psi_w M_uw^2.          (4.2)

To see this, the entrywise cube of M is PSD, so sum_{u,w in S} psi_u psi_w M_uw^3 >= 0. If (4.2) failed for every u, we would show sum_{w in S} psi_w M_uw^3 < 0 for every u, a contradiction. The term w = u is at most B C_1^3. As |M_uw| <= C_1, the terms w in S' give at most C_1 sum_{S'} psi_w M_uw^2, which is less than (eta^3/128) sum_{w~u} psi_w if (4.2) fails. For w ~ u we have M_uw = N_uw - 1 - E_uw <= -eta/2 - E_uw and |M_uw| <= C_1, hence [`cube_bound`]

    M_uw^3 <= -eta^3/64 + c' E_uw^2:

if E_uw >= -eta/4 then M_uw <= -eta/4; otherwise 16 E_uw^2/eta^2 > 1 and the right side is at least C_1^3. Altogether the sum is less than B C_1^3 + c'B e_1 - (eta^3/128) sum_{w~u} psi_w <= B C_1^3 + c'B e_1 - (eta^3/128) delta K <= 0.

Let a, a+f be the columns u of M, N, so that f_w = E_uw on S'. Replace [`updM`, `updN`]

    M by M - (1/C_1) a a^T + (2/C_1) f f^T,   N by N - (1/C_1) a a^T + (2/C_1) f f^T,
    s_w by s_w + a_w^2/C_1,   z_w by z_w + 2f_w^2/C_1,

and let the new active set T consist of the w in S' whose new z_w is at most eta/2. The new M is PSD by (F3), as M_uu <= C_1. **The rank-one correction 2ff^T/C_1 makes the new N PSD as well:** N_uu <= 1 <= C_1/2, so N - (2/C_1)(a+f)(a+f)^T is PSD, and -a a^T + 2 f f^T + 2 (a+f)(a+f)^T = (a+2f)(a+2f)^T. The conditions (4.1) are preserved. [`dense_core`]

*The potential.* Let Psi(S) = sum_S (psi_w - L z_w). We claim that the set I built from the state (S, M, N, s, z) satisfies B |I| >= Psi(S) - |S|/2. A freezing step adds 1 to |I| and removes a term at most B from Psi. In a deleting step:
 - |S| drops by at least delta K, as u has at least delta K neighbours;
 - exp(x) >= 1 + x and (4.2) give sum_{S'} psi_w^new >= sum_{S'} psi_w + sum_{w~u} psi_w, so only the term psi_u <= B is lost;
 - the sum of z over S' grows by at most 2e_1/C_1 <= 2e_1;
 - a vertex w in S' outside T has psi_w^new <= B = L eta/2 < L z_w^new, so discarding it does not lower Psi. (psi_w^new <= B, as s_w + a_w^2/C_1 <= s_w + M_ww <= C_1.)

So Psi drops by at most B + 2L e_1 <= delta K/2, and Psi - |S|/2 does not drop. By induction the claim holds; with Psi(U) = |U| we get |I| >= |U|/(2B). Each vertex of I had fewer than delta K neighbours in the active set when it was frozen, and the later members of I lie in that set; so I spans at most delta K |U| edges. []

## 5. Second sparse-set lemma: large weight

**Lemma W** [`sparse_weight`]. Let 0 < eps, g_0 <= 1 and delta > 0. There is eta_1 > 0 with the following property for all K > 0. Let M, N be PSD, S a set of vertices, g_0 <= g_u <= 1 on S, h_u = max(M_uu, N_uu), and suppose that E_uw = N_uw - M_uw - A_uw satisfies sum_{w in S, w != u} E_uw^2 <= eta_1 K for all u in S. Then there is I in S spanning at most delta K |S| edges with

    sum_I g_u >= sum_S g_u (1 - h_u) - eps sum_S g_u h_u.

*Proof.* Put theta = eps/8, eta_1 = theta^2 g_0 delta/8, e_1 = eta_1 K. Let Z = N - M off the diagonal, Z_uu = 0, and for T in S let H_T be the matrix with entries -sqrt(g_u g_w) Z_uw on T x T and 0 elsewhere. We prove by induction on |T| [`weight_core`]: if H_T = P - Q with P, Q PSD, there is I in T spanning at most delta K |T| edges with

    g(I) >= g(T) - (1 + 8 theta) tr P.

For T = S take P, Q to be the restrictions to S of g^{1/2}(M + diag(h - M_uu)) g^{1/2} and g^{1/2}(N + diag(h - N_uu)) g^{1/2}; tr P = sum_S g_u h_u, which gives the lemma.

By (F1) we may replace P, Q by the positive and negative parts of H_T; we call these M, N in the rest of the proof. They vanish outside T x T, and M_uu = N_uu since H_T has zero diagonal. If some u in T has fewer than delta K neighbours in T, put u into I and continue with T - u and the restrictions of M, N. Otherwise choose **v in T with M_vv/g_v minimal**, put v into I, and continue with T' = T - N[v]. Let Gamma = g(N(v) cap T) >= g_0 delta K. By induction it suffices to find PSD P', Q' with P' - Q' = H_{T'} and

    tr P' <= tr M - (1 - 4 theta) Gamma,          (5.1)

because (1 + 8 theta)(1 - 4 theta) >= 1, and v has no neighbour in T'.

*Proof of (5.1)* [`dropW`]. Let k = M_vv, h = k/g_v, let a, b be the columns v of M, N, and x = b - a; thus x_u = sqrt(g_u g_v) Z_vu. Write Z_vu = A_vu + eps_u. If k = 0 then a = b = 0, so Z_vu = 0 and eps_u = -1 for all neighbours, and e_1 >= |N(v) cap T| >= delta K, which is false. So k > 0. On T' x T' put

    P' = M - a a^T/k + (theta/k) a a^T + (1/(theta k)) x x^T,
    Q' = N - b b^T/k + (1/(theta k)) (theta a + x)(theta a + x)^T + (1/k) x x^T.

Both are PSD by (F3), and P' - Q' = M - N. With e_2 = sum_{T'} x_u^2,

    tr M - tr P' = k + sum_{N(v)} M_uu + (1-theta) sum_{T'} a_u^2/k - e_2/(theta k).

The entry (MN)_vv = 0 gives k^2 + sum_{N(v)} a_u b_u + sum_{T'} a_u b_u = 0, and a_u b_u = a_u^2 + a_u x_u <= (1+theta) a_u^2 + x_u^2/(4 theta). With q = (1-theta)/(1+theta), which lies between 1 - 2 theta and 1, we get

    tr M - tr P' >= q sum_{N(v)} (M_uu - a_u b_u/k) - (5/(4 theta)) e_2/k.          (5.2)

*Each neighbour* [`elemW`]. Let u ~ v, alpha = a_u/sqrt(k), beta = b_u/sqrt(k). Then alpha^2, beta^2 <= M_uu, and by the choice of v, Pi := sqrt(g_u h) satisfies Pi^2 <= M_uu. Hence M_uu - alpha beta is at least (beta - alpha)^2/2 and at least Pi (beta - alpha). The first is clear. The second is clear for beta <= alpha. Let beta > alpha: if beta >= Pi use M_uu >= beta^2; if -alpha >= Pi use M_uu >= alpha^2; otherwise Pi^2 - alpha beta - Pi(beta - alpha) = (Pi - beta)(Pi + alpha) >= 0. Since beta - alpha = sqrt(g_u)(1 + eps_u)/sqrt(h),

    M_uu - a_u b_u/k >= max( g_u (1 + eps_u),  g_u (1 + eps_u)^2/(2h) ).

Let F_N, F_{T'} be the sums of eps_u^2 over N(v) cap T and T'; F_N + F_{T'} <= e_1. Also e_2/k <= F_{T'}/h.
If h >= 1/4, use 1 + eps_u >= 1 - theta - eps_u^2/(4 theta): the right side of (5.2) is at least (1-2theta)(1-theta) Gamma - F_N/(4 theta) - 5F_{T'}/theta >= (1 - 3 theta) Gamma - 7e_1/theta.
If h < 1/4, use (1 + eps_u)^2 >= 1/2 - eps_u^2: it is at least br/h, where br = q(Gamma/4 - F_N/2) - 5F_{T'}/(4 theta), and 4 br >= (1 - 2 theta) Gamma - 7e_1/theta.
As 7e_1/theta = (7/8) theta g_0 delta K <= theta Gamma, br is positive, br/h >= 4 br, and in both cases we obtain at least (1 - 4 theta) Gamma. []

## 6. Two facts about spectra

* [`sparse_trace`] If H is symmetric of rank at most r and sum_{u,w in I} H_uw^2 <= F, then H[I] = P - Q with P, Q PSD and tr P + tr Q <= sqrt(rF). (Positive and negative parts of H[I], which has rank at most r; Cauchy-Schwarz for its nonzero eigenvalues.)
* [`exists_cut`] Let a_i >= 0, sum a_i <= 2m, K_0 > 0, 0 < omega < 1 and J >= 2/omega. Then there is K with K_0 <= K <= K_0 omega^{-J} such that the sum of the a_i in [omega K, K) is at most omega m. (Otherwise J disjoint intervals would each carry more than omega m.)

## 7. The core inequality

**Proposition** [`core_limit`]. For 0 < eta <= 1/10 there is c_0 such that the following holds for all c >= c_0. Let G be a graph, p weights, lambda_i the eigenvalues of X = diag(p) - A, and m >= |V| a real number with
 sum |lambda_i| <= 2m,  |lambda_i| <= (1 + eta^2/4) c for all i,  and d_u >= (1 - eta^2/4) c for all but at most eta m vertices.
Then G has an independent set of size at least |V| - tr X^- - (1/6) tr X^+ - 20 eta m.

*Proof.* **Parameters.** C = 1/eta; beta from Lemma D for (eta, C); kappa = min(eta^2 beta, eta); delta = kappa^2/32; e = the minimum of the eta_1 of Lemma D (for delta), the eta_1 of Lemma W (for eps = g_0 = eta and delta), kappa^2/16 and 1; omega = eta e/3; K_0 = the maximum of the K_0 of Lemma D and 8C^2/kappa^2; J an integer >= 2/omega; K_max = K_0 omega^{-J}; c_0 = 2 K_max C/eta^2.

**Cutting the spectrum.** Choose K in [K_0, K_max] by section 6 with a_i = |lambda_i|. Let X_b and X_s be the parts of X with |lambda| >= K and |lambda| < K, and
 x_u = (X_b^-)_uu, y_u = (X_b^+)_uu, sigma_u = (X_s^-)_uu, pi_u = (X_s^+)_uu, so nu = x + sigma, mu = y + pi.
Off the diagonal X_b^- - X_b^+ = A + X_s, so E = X_s plays the part of the error in Lemmas D and W. The squared Frobenius norm of X_s is at most omega K sum|lambda_i| + K omega m <= 3 omega K m = eta e K m.

**Good vertices.** Let V_0 be the set of u with mu_u + nu_u <= C, sum_w (X_s)_uw^2 <= eK and d_u >= (1 - eta^2/4) c. At most 2 eta m + eta m + eta m = 4 eta m vertices are not in V_0. For u in V_0,

    d_u <= (X^2)_uu <= (1 + eta^2/4) c (x_u + y_u) + K (sigma_u + pi_u),  K(sigma_u + pi_u) <= K_max C <= (eta^2/2) c,

so x_u + y_u >= (1 - 3 eta^2/4)/(1 + eta^2/4) >= 1 - eta^2.          (7.1)

**Sparse sets carry little of X_b.** Let I in V_0 span at most delta K m edges. Then X_b[I] = P - Q with P, Q PSD and tr P + tr Q <= kappa m.          (7.2)
Indeed rank X_b <= 2m/K; the diagonal entries of X_b on I are at most C in absolute value; and off the diagonal (X_b)_uw^2 <= 2A_uw + 2E_uw^2. So the sum of squares over I x I is at most (C^2 + 4 delta K + 2eK) m, and section 6 gives (tr P + tr Q)^2 <= (2C^2/K + 8 delta + 4e) m^2 <= kappa^2 m^2.

**The vertices with x and y apart.** Let U be the set of u in V_0 with x_u <= 1 - eta and |x_u - y_u| >= eta. Lemma D with M = X_b^+, N = X_b^- gives I in U with |I| >= beta|U| and at most delta K |U| edges. By (7.2) eta |I| <= sum_I |x_u - y_u| <= kappa m <= eta^2 beta m. Hence |U| <= eta m.

**One fixed weight.** Let q_u = 5/6 - pi_u/3 - 2 sigma_u, h_u = max(x_u, y_u), and S = { u in V_0 - U : q_u >= eta, h_u <= 1 }. Lemma W with M = X_b^+, N = X_b^-, g = q, eps = g_0 = eta gives I in S with at most delta K |S| edges and

    sum_I q_u >= sum_S q_u (1 - h_u) - eta m.          (7.3)

Take P, Q from (7.2) for this I. On I x I, X = (X_s^+ + P) - (X_s^- + Q). By (F2) and **Lemma B for the graph G[I]** with the weights p, there is an independent set I' in I with

    |I'| >= |I| - ( |I|/6 + (1/3)(sum_I pi + tr P) + 2(sum_I sigma + tr Q) ) >= sum_I q_u - (7/3) kappa m.          (7.4)

(No random set and no minimax argument is needed: the bound of Lemma B is itself linear on I, with the weight q.)

**Pointwise comparison** [`point_ineq`]. For every u in V_0 - U,

    1 - nu_u - mu_u/6 <= [u in S] q_u (1 - h_u) + 4 eta.          (7.5)

If x_u > 1 - eta, the left side is at most eta. Otherwise |x_u - y_u| < eta, so x_u, y_u >= h_u - eta, and with rho = sigma_u + pi_u/6 <= 1/eta the left side minus q_u(1 - h_u) is at most 1/6 - h_u/3 + 7 eta/6 + rho (1 - 2h_u) <= 3 eta, because 1 - 2h_u <= eta^2 by (7.1). If u is not in S, then either h_u > 1, which forces x_u > 1 - eta, or q_u < eta and h_u <= 1, so that q_u (1 - h_u) <= eta.

**Sum.** The left side of (7.5) is at most 1 for every u. Summing over V and using (7.3), (7.4), and kappa <= eta,

    |V| - tr X^- - (1/6) tr X^+ <= sum_S q(1-h) + 4 eta m + 4 eta m + eta m <= |I'| + (10 + 7/3) eta m. []

## 8. Proof of the lower bound

[`limit_aux`] Let G have mean degree c, and let p_u = d_u - c, X = diag(p) - A = L - cI for the Laplacian; for the signless case p_u = c - d_u, X = cI - (D + A). In both cases |p_u| = |d_u - c|, tr X = 0, and the energy equals tr X^+ + tr X^- = 2 Phi with Phi = tr X^+ = tr X^-.

Let eta = min(1/10, eps/144), e = eta^2/4, and let c be at least the c_0 of section 7, at least 8, and at least 8(1 + 2/e)/(eta e). Suppose 2 Phi < (12/7 - eps) tau. Then Phi <= tau <= n, and sum_u |d_u - c| <= sum_u (mu_u + nu_u) = 2 Phi <= 2n.          (8.1)

**n <= 4 tau.** Let J be a maximum independent set. The degree sum of J is at most that of V - J [`indep_deg`], so cn/2 <= sum_{V-J} d_u <= c tau + 2 Phi <= c tau + 2n <= c tau + cn/4.

**Removing the hubs.** Let Hb = { u : d_u - c > (e/2) c }, V' = V - Hb, G' = G[V']. By (8.1) |Hb| <= 4n/(ec) <= eta n, and since d_u <= (1 + 2/e)(d_u - c) on Hb, the degree sum of Hb is at most (1 + 2/e) 2n. Apply the Proposition to G', the restriction of p, and m = n. Its hypotheses hold:
 - X[V'] = M[V'] - N[V'], so by (F2) tr X[V']^+ <= Phi and tr X[V']^- <= Phi; the sum of the |lambda_i| is at most 2 Phi <= 2n. **(Since both traces are at most the same number Phi, nothing more is needed about the hubs.)**
 - By Gershgorin's theorem [`gersh`] every eigenvalue satisfies |lambda| <= |p_u| + d'_u <= |d_u - c| + d_u for some u in V'. This is c if d_u <= c, and 2d_u - c <= (1 + e) c otherwise.
 - If d'_u < (1 - e) c, then |d_u - c| >= ec/2 or u has at least ec/2 neighbours in Hb. The number of such u is at most 4n/(ec) + (1 + 2/e) 4n/(ec) <= eta n.

So G has an independent set of size at least |V'| - Phi - Phi/6 - 20 eta n, and

    tau <= |Hb| + (7/6) Phi + 20 eta n <= (7/6) Phi + 21 eta n <= (7/6) Phi + 84 eta tau.

Therefore 2 Phi >= (12/7) tau - 144 eta tau >= (12/7 - eps) tau, a contradiction. []

[`limit_lap` and `limit_signless` are the two choices of p.]
