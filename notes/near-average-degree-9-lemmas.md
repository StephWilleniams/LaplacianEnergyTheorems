# n2: statements with proofs (31 December 2026)
One AI agent; NOT refereed, not in Lean, not read by a human expert. No new constant for LE/tau is proved here. Tests: `test_scheme.py` (sections 2, 3), `chainkept.py` (section 4).
Notation of y2/PROOF_Y2.md. A *pair* for (H,P): M,N PSD with M-N = P-A; mu,nu the diagonals, D = max(mu,nu), t_uv = -M_uv on edges (N_uv = 1-t), M_uw = N_uw on non-adjacent u != w. No condition MN = 0.

## 1. The step with the pair kept
Delete N[v], S = V-N[v], xi = M[S,v] = N[S,v], v not isolated (so D_v > 0). M' = M[S]-xi xi^T/D_v and N' = N[S]-xi xi^T/D_v are PSD (Cauchy-Schwarz) and form a pair for (H[S],P). Exactly:
 tr M = sum_{N[v]} mu + |xi|^2/D_v + tr M',   nu'_w = nu_w - M_vw^2/D_v,   e'_w = e_w + k_vw (k_vw = number of common neighbours).
An inequality tr M >= a tau + sum psi(nu_u,p_u,e_u) for ALL pairs is therefore inherited step by step. For the spectral pair it bounds Phi.

## 2. Averaged step for all pairs (replacement of (MN)_uu = 0)
**Lemma 1.** For real vectors f on V and any pair, with sums over ordered adjacent pairs (adj) and ordered non-adjacent pairs u != w (non):
 (MN)  sum_non f_u f_w M_uw^2 >= sum_adj f_u f_v t(1-t) - sum f_u^2 mu_u nu_u
 (MM)  sum_non f_u f_w M_uw^2 >= - sum_adj f_u f_v t^2 - sum f_u^2 mu_u^2;      (NN) the same with (1-t)^2 and nu_u^2
 (MMM) sum_non f_u f_w M_uw^3 >= sum_adj f_u f_v t^3 - sum f_u^2 mu_u^3;        (MMN) >= - sum_adj f_u f_v t^2(1-t) - sum f_u^2 mu_u^2 nu_u;    (MNN) >= sum_adj f_u f_v t(1-t)^2 - sum f_u^2 mu_u nu_u^2.
Proof. The entrywise products M o N, M o M, N o N, M o M o M, M o M o N, M o N o N are PSD (Schur). Evaluate the quadratic form at f and separate diagonal, adjacent and non-adjacent terms. QED
**Proposition 2.** Let y = 1/c, b = a(1-y), 0 <= s <= 1, e_u = p_u-d_u+c >= 0, f_u = 1+p_u y, psi = b p - s y e Q, Q_u = B(p_u) - C(p_u) nu_u >= 0, C >= 0, s C_u f_u <= 1, and let H have no isolated vertex.
 Let T_v = sum_{N[v]} (mu_u - psi_u) + |xi_v|^2/D_v - a d_v + sum_{w not in N[v]} (psi'_w - psi_w). Let each vertex carry vectors k,g,h,w1,w2,q with
   (cap)  D_u ( |k_u|^2+|g_u|^2+|h_u|^2 + (|w1_u|^2+|w2_u|^2) nu_u + |q_u|^2 mu_u ) <= 1 - s C_u f_u,       zeta_u >= 0, and z_uv >= 0 for each ordered edge.
 Then sum_v T_v >= sum over ordered edges (u,v) of
   (1+1/d_u)(mu_u - psi_u) - a - s y (d_u-1) Q_v - Delta_u/d_u + zeta_u[2 z t - z^2(nu_v+p_v/d_u) - mu_u] + k_u.k_v t(1-t) - g_u.g_v t^2 - h_u.h_v (1-t)^2 + w1_u.w1_v t^3 - w2_u.w2_v t^2(1-t) + q_u.q_v t(1-t)^2,
 Delta_u = |k|^2 mu nu + |g|^2 mu^2 + |h|^2 nu^2 + |w1|^2 mu^3 + |w2|^2 mu^2 nu + |q|^2 mu nu^2.
Proof. With r = M_vw^2/D_v and k = k_vw: psi'_w - psi_w = -s y [ k Q_w + (e_w+k) C_w r ] >= -s y k Q_w - s C_w f_w r, because e_w+k = c+p_w-d'_w <= c+p_w. So a non-adjacent ordered pair (v,w) contributes at least (1-sC_w f_w) M_vw^2/D_v - s y k_vw Q_w.
 The terms k_vw Q_w are counted as paths v-u-w; there are at most d_u-1 for each ordered edge (u,w), and Q >= 0. For the first terms, the two orders together have coefficient (l_w/D_v + l_v/D_w) >= 2 sqrt(l_v l_w/(D_v D_w)), l = 1-sCf. By (cap), Cauchy-Schwarz and |M_vw| = |N_vw| <= min(sqrt(mu_v mu_w), sqrt(nu_v nu_w)),
 this is >= 2[ k_v.k_w + g_v.g_w + h_v.h_w ] M_vw^2 + 2[ w1_v.w1_w + w2_v.w2_w + q_v.q_w ] M_vw^3 after multiplication by M_vw^2. Apply Lemma 1 to every component. The zeta terms are (Y2+) of PROOF_Y2.md section 4, whose proof uses only that M and N are PSD. QED
*Remark.* (cap) forces the net multiplier of M o N to be >= 0 and gives k_u.k_v instead of (|k_u|^2+|k_v|^2)/2 on edges: this is the price of non-minimal pairs. y2/NOTES 32 shows how to avoid it when psi is linear in nu.

## 3. The codegree inequality (Z)
**Lemma 3.** Let v != w be any two vertices, B the set of their common neighbours, k = |B| >= 1. For every pair (M,N) and every real x:
   x^2 (mu_v + mu_w + 2 M_vw) - 2x sum_{u in B} (t_vu + t_wu) + sum_{u in B} (k nu_u + p_u) >= 0.
 Hence for x > 0, sum_B (t_vu+t_wu) <= sqrt( (mu_v+mu_w+2M_vw) sum_B (k nu_u + p_u) ).
Proof. Apply the PSD matrix M to the vector with value x at v and w and 1 on B: x^2(mu_v+mu_w+2M_vw) - 2x sum_B(t_vu+t_wu) + 1^T M[B] 1 >= 0. Here 1^T M[B] 1 = 1^T N[B] 1 + sum_B p_u - 2 e(B), and 1^T N[B] 1 <= (sum_B sqrt nu_u)^2 <= k sum_B nu_u. Minimise over x. QED
Equality at GQ(2,4) with P = I for every non-adjacent pair: k = 5, M_vw = 1/3, t = 2/3, mu = 4/3, nu = 1/3, x = 2: 40/3 - 80/3 + 40/3 = 0.

## 4. The chain at c = 9
**Lemma 4.** P = I, N = J/m (J all ones), M = I-A+J/m PSD. After deleting any N[v] with the pair kept, N' = J/(m+1). [xi = 1/m, D_v = 1+1/m, 1/m - 1/(m(m+1)) = 1/(m+1).]
 GQ(2,4) has N = J/3; so the chain GQ(2,4) -> Clebsch -> Petersen -> C_6 -> P_3 -> K_1 has m = 3,...,8 and tr M = 36, 20, 12, 7, 24/7, 9/8.
 K_{s,s} plus a perfect matching in each side has N = J/2; one step leaves disjoint K_2's with N = J/3: the loss of c/3 of the old step at this graph disappears.
**Lemma 5.** Let a = 4/5, c = 9 and let psi(nu,p,e) satisfy (i) psi(nu,1,0) >= 32/45, (ii) tr M >= a tau + sum psi for all pairs in the chain, with psi = mu at isolated vertices, (iii) T_v >= 0 at GQ(2,4), Clebsch, Petersen, C_6. Then equality holds in (ii) along the chain up to P_3, and at P_3 the sum of T_v over the three vertices is <= -4/5.
 So the rule "average over all v" fails at P_3 for EVERY potential of this kind; leaves must be treated separately.
Proof. Let sigma(H) = tr M - a tau - sum psi >= 0. By section 1, T_v = sigma(H) - sigma(H') + a( tau(H) - tau(H') - d_v ). On the first four graphs all steps are equivalent and tau drops by exactly d_v (tau = 21, 11, 6, 3, 1; d = 10, 5, 3, 2), so sigma does not increase. sigma(GQ) <= 36 - 84/5 - 27*32/45 = 0. So sigma = 0 up to P_3.
 At P_3: deleting the neighbourhood of an end leaves K_1 with sigma = 0 and tau drops by 1 = d: T = 0. Deleting that of the centre: T = a(1-2) = -a. QED
