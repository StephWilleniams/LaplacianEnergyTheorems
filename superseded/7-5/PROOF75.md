# LE(G) >= (7/5) tau(G) for every finite simple graph G

STATUS (2026-12-29, evening). Complete proof, written by one AI agent and refereed by another (REVIEW.md), which found no gap; its four corrections (C1-C4) are included here. Not checked in Lean, and not read by a human expert. Sections 1-6, 7.1, 7.2, 8.1, 8.3 and 9 are by hand.
Three finite families of scalar inequalities (sections 6.3-6.4, 7.3, 8.2) are proved by certificates: lists of boxes with rational multipliers, checked in
exact rational arithmetic by `verify.py` (standard library only, 7 seconds). Section 10 specifies every check so that a checker can be written from this text.
Nothing here uses the 4/3 + eps papers (EPS.md, REVIEW6.md) except ideas; Lemmas 1-3 are REVIEW.md section 2 and are re-proved.

Conventions. Real symmetric matrices; "PSD" = positive semidefinite; Z[S] principal submatrix, Z[S,v] column; 1 = all-ones vector; y+ = max(y,0).
G = (V,E) has n_G vertices, adjacency matrix A, degrees d_u, vertex cover number tau, Laplacian L, mean degree dbar; LE(G) = ||L - dbar I||_* (trace norm).

## 0. Constants
 a = 7/10,  b = 3/10 (a+b = 1),  e0 = 21/400,  eta = 1/2,  c0 = eta/e0 = 200/21,  p+ = (a+e0)/b = 301/120,  kap = 2 p+ e0/eta = 6321/12000.
For real c >= c0 put
 h = eta/c in (0,e0],  e' = e0 - h >= 0,  g = e'/c = h e'/eta  ("gamma"),  s = h/e0 in (0,1],  Lam = c + 2p+.
Then e' = (1-s)e0, g = (e0^2/eta) s(1-s), and (Lam/c) e' = e0 (1-s)(1 + kap s).
(0.1) g <= h, since e' <= e0 <= eta.   (0.2) h + g <= e0: h + h e'/eta <= h + e', as h <= eta.
(0.3) g <= e0^2/(4 eta) < .00138.      (0.4) (Lam/c)e' <= e0(1 - (1-kap)s), since (1-s)(1+kap s) = 1-(1-kap)s - kap s^2.
At c = c0: h = e0, e' = g = 0.

## 1. The statement proved by induction
H is a graph, P = diag(p_u) a real diagonal matrix, X = P - A_H, M = X^+, N = X^- (PSD, MN = NM = 0, M - N = X), Phi(H,P) = tr M.
Class P_c: all (H,P) with e_u := p_u - d_H(u) + c >= 0 for every vertex u.

**Theorem S.** Let c >= c0. For every (H,P) in P_c:   Phi(H,P) >= a tau(H) + (a-h) tr P - g sum_u e_u =: RHS(H).

**S implies LE >= (7/5) tau.** For every real c1, L - c1 I = P - A with P = D_G - c1 I. Take c1 = dbar. Then tr P = 0, so LE = 2 tr(P-A)^+ - tr(P-A) = 2 Phi(G,P).
If dbar >= c0, use S with c = dbar: e_u = 0 for all u, so Phi >= a tau. If dbar < c0, use S with c = c0: e_u = c0 - dbar > 0, so (G,P) is in P_{c0}, and g = 0; again
Phi >= a tau. So LE >= 2a tau = (7/5) tau. QED

## 2. Linear algebra
**Lemma 1.** If X = R - R' with R, R' PSD then tr X^+ <= tr R. (Let Pi project onto the range of X^+; tr X^+ = tr Pi X <= tr Pi R <= tr R.)
**Lemma 2.** Let Z be PSD, v not in S, z = Z[S,v], q >= Z_vv, q > 0. Then Z[S] - zz^T/q is PSD. If Z_vv = 0 then z = 0. (Cauchy-Schwarz for the form Z.)
**Lemma 3.** Let v be non-isolated in H, S = V - N[v], xi = M[S,v], D = max(M_vv,N_vv). Then D > 0, N[S,v] = xi, and
 Phi(H,P) >= Phi(H[S],P|S) + sum_{u in N[v]} M_uu + |xi|^2/D.
Proof. D = 0 would make row v of X zero. X_wv = 0 for w in S, so N[S,v] = M[S,v]. X[S] = (M[S]-xi xi^T/D) - (N[S]-xi xi^T/D), both PSD; Lemma 1. QED

## 3. Induction (on |V(H)|, c fixed; the empty graph is trivial)
**3.1 Isolated vertex u.** By Lemma 1 (X[V-u] = M[V-u]-N[V-u]) Phi(H) >= M_uu + Phi(H-u), M_uu >= p_u^+ >= (a-h)p_u - g e_u (as 0 <= a-h <= 1, e_u >= 0). tau, and all other e_w, are unchanged.
**3.2 Peeling.** Let p_x >= p+ for some x, not isolated. Phi(H) >= M_xx + Phi(H-x), M_xx >= p_x, tau(H) <= tau(H-x)+1, and e_w rises by 1 at the d_x neighbours of x. By induction
 Phi(H) - RHS(H) >= p_x - a - (a-h)p_x + g e_x - g d_x = (b+h)p_x - a - g(d_x - e_x), and d_x - e_x = c + p_x - 2e_x <= c + p_x. So it is
 >= (b+h-g)p_x - a - e' >= b p+ - a - e0 = 0, using g <= h (0.1) and e' <= e0.
From here on: **(R) no isolated vertex and p_u < p+ for all u.**
**3.3 Norm bounds.** 0 <= N <= c I and 0 <= M <= Lam I. Gershgorin: the eigenvalues of A-P are <= max(d_u - p_u) = max(c - e_u) <= c; those of P-A are
 <= max(p_u + d_u) <= max(c + 2p_u) <= Lam. Hence |Ny|^2 <= c y^T N y and |My|^2 <= Lam y^T M y for every vector y.
**3.4 The vertex.** Let D_u = max(M_uu,N_uu), m_u = min(M_uu,N_uu). Choose v minimising D_u + m_u/2 over all vertices.
 Notation at v: D = D_v, m = m_v, x = m/D in [0,1], mu = M_vv, nu = N_vv, mu^ = mu/D, nu^ = nu/D (one of them is 1, the other x), K = D + m/2 = D(1+x/2), d = d_v >= 1,
 S = V - N[v], xi = M[S,v]. For u ~ v: t_u = -M_uv, r_u = 1 - t_u = N_uv, o_u = |N(u) n S|, k_u = |N(u) n N(v)|, so d_u = 1 + k_u + o_u.
**3.5 One step.** H[S] with P|S is in P_c, with e_w replaced by e_w + |N(w) n N(v)|, a total increase sum_{u~v} o_u; and tau(H) <= tau(H[S]) + d. By Lemma 3 and induction
 Phi(H) - RHS(H) >= T := sum_{u in N[v]} (M_uu - (a-h)p_u + g e_u) + |xi|^2/D - a d - g sum_{u~v} o_u.
**So Theorem S follows from: T >= 0 under (R), for the vertex v of 3.4.** The rest of the paper proves this.

## 4. Local facts at v
**4.1 The sign rule.** For u ~ v:  p_u >= 0 implies M_uu + N_uu/2 >= K;  p_u < 0 implies N_uu + M_uu/2 >= K.   (phi_u >= phi_v and M_uu - N_uu = p_u.)
**4.2 Minors.** N_uu >= r_u^2/nu, M_uu >= t_u^2/mu, more generally N[U] - rr^T/nu and M[U] - tt^T/mu are PSD for U a set of neighbours (Lemma 2; if nu = 0 then all r_u = 0 and the
 fraction is read as 0; same for mu). So N_uu >= r_u^2/(nu^ D), M_uu >= t_u^2/(mu^ D), and nu^ may be replaced by anything larger.
**4.3** (MN)_vv = 0 gives  sum_{u~v} t_u r_u = mu nu + |xi|^2.
**4.4 Identity.** For theta = a + dl, any real dl, put F_u = a N_uu + b M_uu - a + theta t_u r_u/D and
 V0 = bD - dl m if mu >= nu ("sign +"),   V0 = bD + (a-b)(D-m) - dl m if nu > mu ("sign -").
 Then  T = V0 + h p_v + g e_v + (b-dl)|xi|^2/D + sum_{u~v} [ F_u + h p_u + g(e_u - o_u) ].                                   (4.4)
Proof. M_uu - (a-h)p_u = N_uu + (b+h)p_u, and N_uu + b p_u = a N_uu + b M_uu. By 4.3 |xi|^2/D = theta(sum t_u r_u/D - m) + (1-theta)|xi|^2/D, as mu nu/D = m. The v-part is
 a nu + b mu - theta m, which is V0 in both cases. QED     Note p_v = mu - nu = D(1-x) in sign +, -D(1-x) in sign -.
**4.5 Types of neighbours.** W: p_u < 0.   Z: p_u >= 0 and t_u <= 0.   U: p_u >= 0 and t_u > 0; n := |U|.  In sign - with mu = 0 we have t = 0, so U is empty.
**4.6 Regions.** R1: sign +.   R2: sign -, x >= 1/2.   R3: sign -, x <= 1/2.
**4.7 dl is one number per step** (it may depend on the state). Block certificates and one-neighbour lemmas may use different sample values of dl, because for a fixed state
 every one-neighbour bound below is affine in dl; if it is >= 0 at dl1 and dl2, it is >= 0 between them (equivalently its minimum over states is concave in dl).

## 5. Lost edges: accounting
Since e_v = p_v - d + c:   g e_v = g p_v + e' - g d, i.e. each neighbour can be asked to carry -g.                                                                (5.1)
**5.2 Crude bound.** e_u = p_u + c - 1 - k_u - o_u >= 0, so e_u - o_u >= -o_u >= -(p_u+c-1-k_u), and with g c = e':
 F_u + h p_u + g(e_u-o_u) - g >= Cr_u + g k_u,   Cr_u := F_u + (h-g)p_u - e'.
**5.3 Block edge lemma.** Let U be a set of n neighbours of v, h_z = |N(z) n U| for z in S, S_U = {z in S: h_z >= 1}, 0 < al < 1,
 N0 = 1^T N[U] 1 - (2-nu^)(sum_U r)^2/D,   M0 = 1^T M[U] 1 - (2-mu^)(sum_U t)^2/D. Then N0, M0 >= 0 and
 sum_U o_u = sum_z h_z <= sum_z h_z^2 <= (n^2/(al D^2)) sum_{z in S_U} xi_z^2 + (c N0 + Lam M0)/(1-al).
Proof. y = 1_U - (sum_U r/D)e_v, y' = 1_U + (sum_U t/D)e_v. As N_vu = r_u, M_vu = -t_u: y^T N y = N0, y'^T M y' = M0. For z in S: N_zu - M_zu = A_zu, N_zv = M_zv = xi_z, so
 (Ny)_z - (My')_z = h_z - n xi_z/D (since sum r + sum t = n). As MN = 0, |Ny - My'|^2 = |Ny|^2 + |My'|^2 <= c N0 + Lam M0 (3.3). Hence sqrt(sum h_z^2) <= n|xi_{S_U}|/D + sqrt(c N0 + Lam M0);
 square with (p+q)^2 <= p^2/al + q^2/(1-al). QED
**5.4 Form I** (used in R1, R2, and in R3 when D <= 1/2): from (4.4), (5.1)
 T = V0 + (h+g)p_v + e' + (b-dl)|xi|^2/D + sum_{u~v} [ F_u + h p_u + g(e_u-o_u) - g ].
**5.5 Form II** (R3, D >= 1/2): from (4.4) and g e_v >= 0:   T >= V0 + h p_v + (b-dl)|xi|^2/D + sum_{u~v} [ F_u + h p_u + g(e_u-o_u) ].
 Here a crudely treated neighbour contributes >= Cr_u (even Cr_u + g).
**5.6 h versus its end points.** For p_u < 0, Cr_u = [F_u - e0] + h(1 - (N_uu-M_uu)) + g(N_uu - M_uu) >= the function of h that is affine and equals Cr_u at h = 0 and h = e0 (g >= 0 is dropped).
 So Cr_u(h) >= (1-s) Cr_u(0) + s Cr_u(e0), where Cr_u(0) := F_u - e0 and Cr_u(e0) := F_u - e0(N_uu - M_uu). Whenever something of size g is charged against such a bound, the
 charge is compared with g = .0055125 s(1-s) for all s (see 6.3), not only at the end points.
 For p_u >= 0, Cr_u >= F_u - e0 for every h, as h >= g and e' <= e0.

## 6. One-neighbour lemmas
**6.1 (small D).** If D <= 19/50 and dl = 0 then Cr_u >= 0 for every neighbour u.
Proof. N_uu >= r^2/D, M_uu >= t^2/D. h = 0: D(F_u + a) >= .7r^2 + .3t^2 + .7tr = .7 - .7t + .3t^2 >= .7 - .49/1.2 > .2916 > (19/50)(.7525). This settles p_u >= 0, and p_u < 0 at h = 0.
 p_u < 0, h = e0: D(...) >= .6475r^2 + .3525t^2 + .7tr = .6475 - .595t + .3t^2 >= .6475 - .354025/1.2 > .352 > (19/50)(.7). Use 5.6. QED
**6.2 (type Z).** If p_u >= 0, t_u <= 0, theta <= 9/10, then Cr_u >= 1/20.
Proof. Put q = -t_u >= 0, r = 1+q; theta tr >= -.9 q r. M_uu >= N_uu >= r^2/D and M_uu + N_uu/2 >= D. So aN+bM >= w[.3D + .55 N] + (1-w)N for w in [0,1]
 (first bracket: bM >= b(D - N/2); second: M >= N). q <= 4/7, w = 1: .3D + r(.55r - .9q)/D, r(.55r-.9q) = .55 + .2q - .35q^2 >= .55, so >= 2 sqrt(.165) > .812.
 4/7 <= q <= 4, w = 1/2: .15D + (1+q)(.775-.125q)/D, and (1+q)(.775-.125q) >= 1.105 there (concave; end points 1.105.., 1.375), so >= 2 sqrt(.1657) > .814.
 q >= 4, w = 1/10: .03D + (1+q)(.955+.055q)/D >= 2 sqrt(.03*5.8) > .83. As .812 - .7525 > 1/20, done. QED
**6.3 (Lemma W1: type W, crude cost, R1 and R2) [CERTIFICATE].** Let p_u < 0. For all D > 0 and all states satisfying 4.1, 4.2:
 R1, x in [0,1], dl = -1/20;  R1, x in [0,9/10], dl = 1/5;  R1, x in [9/10,1], dl = 1/10:      Cr_u(0) >= 1/100,  Cr_u(e0) >= 1/25.
 R2, x in [1/2,1], dl = -1/20 and dl = 1/10:                                                   Cr_u(0) >= 3/200,  Cr_u(e0) >= 3/1000.
 Consequence (4.7, 5.6): for dl in **Dl(R1,x) := [-1/20,1/5] if x <= 9/10, [-1/20,1/10] if x > 9/10;  Dl(R2,x) := [-1/20,1/10]**, and every h:
 Cr_u >= s(1-s)(Cr_u(0)+Cr_u(e0)) >= .018 s(1-s) >= 3g, since 3g = .0165375 s(1-s).
 *Duality.* Let l1,l2,l3,l4 >= 0 with l1+l2+l4 = a-h, l1/2+l3-l4 = b+h. Then with N >= M (p_u < 0), 4.1, 4.2:
 (a-h)N + (b+h)M >= l1 K + l2 r^2/(nu^ D) + l3 t^2/(mu^ D), so (a-h)N+(b+h)M+theta tr/D >= D l1(1+x/2) + q(t)/D >= 2 sqrt(l1(1+x/2) q(t)),
 q(t) = (l2/nu^) r^2 + (l3/mu^) t^2 + theta tr. So 4 l1 (1+x/2) q(t) >= C^2 proves the claim with C = a+e0+1/100 etc. (h = 0: subtract a+e0; h = e0: subtract a.)
**6.4 (Lemma W2: type W, block edge lemma with n = 1, R3).** Let al = 2/5, f = 1/(1-al) = 5/3, sign -, x <= 1/2, p_u < 0, and
 W^_u := (a-h)N_uu + (b+h)M_uu - a + theta t r/D - f[ e'(N_uu - r^2/D) + e0(1-(1-kap)s)(M_uu - (2-x)t^2/D) ].
 (i)  dl = 0,    0 <= x <= 1/2:                W^_u + hD >= x/10.
 (ii) dl = 1/8, 1/10 <= x <= 1/2:              W^_u + hD >= x/20.
 (iii) dl = 1/20, 1/20 <= x <= 1/10:           W^_u + hD >= x/20.
 W^_u + hD is affine in s for a fixed state (h = s e0, e' = (1-s)e0), so s = 0 and s = 1 suffice. With E_N = f e', E_M = f e0(1-(1-kap)s) and multipliers
 l1+l2+l4 = a-h-E_N, l1/2+l3-l4 = b+h-E_M (all >= 0), duality as in 6.3 gives
 W^_u + hD >= D[l1(1+x/2)+h] + q(t)/D - a,  q(t) = (l2+E_N) r^2 + (l3/x + E_M(2-x)) t^2 + theta tr.                               (6.4)
 *(i) for x <= 1/10, by hand (this contains the tight clique state x = t = 0, D = N = 1, M = 0).* l1 = .35-h, l2 = .35-E_N, l4 = 0, l3 = .125+1.5h-E_M. Here E_N <= .0875, and
 l3 is affine in s with values .0375 (s=0) and .15766 (s=1), so all are >= 0 and l3 >= .0375. (l2+E_N)r^2 + .7tr = .35 - .35t^2, and l3/x + E_M(2-x) >= .375 > .35, so q >= .35.
 The D-coefficient is .35 + (.35-h)x/2 >= .35 + .14875x. Now 4(.35+.14875x)(.35) = .49 + .20825x >= .49 + .14x + .01x^2 = (.7+x/10)^2. QED
 *(i) for 1/10 <= x <= 1/2, (ii), (iii)* **[CERTIFICATE]**: 4[l1(1+x/2)+h] q(t) >= (a + w x)^2, w = 1/10 or 1/20.
 Consequence: dl may be any number in **Dl(R3,x) := {0} for x < 1/20, [0,1/20] for 1/20 <= x < 1/10, [0,1/8] for x >= 1/10**, always with W^_u + hD >= x/20 (x/10 if dl = 0).
**6.5 (R3, D <= 1/2, dl = 0).** Cr_u >= 0 for type W. Proof. M_uu >= t^2/(xD) >= 2t^2/D. h = 0: D(F_u+a) >= .7r^2+.6t^2+.7tr = .7-.7t+.6t^2 >= .7-.49/2.4 > .495 > .7525/2.
 h = e0: .6475r^2+.705t^2+.7tr = .6475-.595t+.6525t^2 >= .6475-.354025/2.61 > .51 > .35. Use 5.6. QED
**6.6 (R3, D >= 3, dl = 0).** W^_u > 0. Proof. (6.4) without the term hD, l1 = 1/4, l4 = 0. s = 0: l2 = .3625, l3 = .0875, l2+E_N = .45, and for x <= 1/2 l3/x+E_M(2-x) >= .175+.13125, so
 q >= .45r^2+.30625t^2+.7tr = .45-.2t+.05625t^2 > 0 (discriminant .04-.10125). s = 1: l2 = .3975, l3 > .1814, E_M > .046, q >= .3975r^2+.4319t^2+.7tr = .3975-.095t+.1294t^2 > 0.
 So W^_u >= 3/4 - 7/10 > 0; affine in s. QED

## 7. The block U with 1 <= n <= 5
**7.1 Lemma.** Let dl be real with theta >= 0, lam in [0,1], al in (0,1), psi >= 0, om >= 0 be given (here and in 8.1, nu^ and mu^ may be replaced throughout by any larger positive numbers; this is needed when one of them is 0); j = 2lam-1, f = 2/(1-al), theta = a+dl, and
 w_phi = b+h+jg-psi-om,   w_tr = a-h-jg-w_phi/2+psi+om,   w_M = psi - lam f e'Lam/c,   w_N = w_tr/n - psi - lam f e'.
 Assume these four are >= 0, psi >= lam g, and, if n >= 2, w_tr/nu^ >= theta. Let rho = (1/n) sum_U t_u. Define
 BL := sum_U [F_u + h p_u + g(e_u-o_u) - g]  (Form I).
 Then  V0 + (h+g)p_v + e' + BL >= D AA + BB/D - CC - lam n g |N(v)\U| - (2 lam g n^2/(al D^2)) |xi|^2,  where
 AA = b - dl x + (h+g)(1-x) + n w_phi(1+x/2)            in sign +,     AA = b - dl x + (a-b-h-g)(1-x) + n w_phi(1+x/2)   in sign -,
 BB = n^2 [ R (1-rho)^2 + Q rho^2 ] + n theta rho(1-rho),   R = w_N/nu^ + lam f e'(2-nu^),   Q = w_M/mu^ + lam f (e'Lam/c)(2-mu^),
 CC = n a - (1+jn) e' + 2 lam n g.
Proof. For u in U, g(e_u-o_u)-g is both = g p_u + e' - 2g - g k_u - 2g o_u and (5.2) >= -g p_u - e' + g k_u; take the first with weight lam, the second with 1-lam:
 sum_U[g(e_u-o_u)-g] >= jg sum p_u + jn e' - 2 lam n g - lam g sum_U k_u - 2 lam g sum_U o_u.
 sum_U k_u <= 2e(U) + n|N(v)\U|. By 5.3, 2 lam g sum o_u <= (2 lam g n^2/(al D^2))|xi|^2 + lam f[ e' N0 + (e'Lam/c) M0 ]. So BL is at least
 sum_U[(a-h-jg)N_uu + (b+h+jg)M_uu] + theta sum tr/D - na + jn e' - 2 lam n g - 2 lam g e(U) - lam f e'N0 - lam f(e'Lam/c)M0 - (the two last terms of the claim).
 Let NN = 1^T N[U]1, MM = 1^T M[U]1. Then: (1) MM - NN = 1^T X[U] 1 = sum p_u - 2e(U); (2) M_uu+N_uu/2 >= K; (3) p_u >= 0;
 (4) sum N_uu >= NN/n + Var/nu, Var = sum(t_u-rho)^2 (trace of (I-11^T/n) against N[U]-rr^T/nu); (5) NN >= n^2(1-rho)^2/nu, MM >= n^2rho^2/mu.
 Write (b+h+jg)M_uu + (a-h-jg)N_uu = w_phi(M_uu+N_uu/2) + om p_u + psi p_u + w_tr N_uu, and use (2),(3),(1),(4):
 >= n w_phi K + psi(MM - NN + 2e(U)) + w_tr(NN/n + Var/nu). The e(U)-terms are >= 0 as psi >= lam g. Collect MM (coefficient w_M after M0), NN (w_N after N0) and use (5).
 theta sum tr = n theta rho(1-rho) - theta Var, and the Var-coefficient w_tr/nu - theta/D is >= 0 (Var = 0 if n = 1). Finally V0 + (h+g)p_v = D[...] with p_v = +-D(1-x). QED
**7.2 Eliminating D and rho.** If R, Q >= 0, den := R+Q-theta/n > 0, num := 4n^2RQ - theta^2 > 0, AA > 0, CC > 0 and
 AA * num >= CC^2 * den,                                                                                                          (7.2)
 then D AA + BB/D >= CC for all D > 0 and all real rho. (min over rho of BB is num/(4 den); then AM-GM.) num/den is non-decreasing in R and in Q
 (its R-derivative is (2nQ-theta)^2/den^2), so R and Q may be replaced by lower bounds.
**7.3 Lemma (n <= 5) [CERTIFICATE, except n = 1 in R1].**
 (R1), (R2): for every s in [0,1], every admissible x and 1 <= n <= 5 there are multipliers as in 7.1 with dl in Dl(R1,x) resp. Dl(R2,x), lam n <= 3,
   2 lam g n^2 <= (19/50) al (b-dl), and (7.2). Hence, for D >= 19/50,  V0 + (h+g)p_v + e' + BL + (b-dl)|xi|^2/D >= -lam n g |N(v)\U| >= -3g|N(v)\U|.
 (R3): with lam = 0, dl = 0 and CC replaced by CC3 = n(a+e'): (7.2) holds, AA >= 1/2, and, with CC2 = CC3 - (20/21)x/s: CC2 <= 0 or (AA-1/2) num >= CC2^2 den.
   Hence S3 := V0 + h p_v + sum_U Cr_u >= (D/2 - (20/21)x/s)^+ for all D > 0.   [7.1 with lam = 0 and without the term -g per neighbour: CC3 = na + n e'.]
 *Hand proof for n = 1 in R1 (this contains the tight state K_2, P = I).* Take lam = 1, al = 3/10 (f = 20/7), dl = -1/20 (theta = .65), om = 0, psi = b+h+g, so w_phi = 0. Put y = h+g in [0,e0].
 w_tr = a-h-g+psi = 1, w_M = psi - f e'Lam/c >= .3 - .15 > 0, w_N = .7-y-f e' > 0, lam g n^2 budget: 2g <= .0028 < (19/50)(.3)(.35).
 AA = psi + x(1/20-y);  Q = psi;  R = [.7-y-f e'(1-x)^2]/x;  CC = a - 2e' + 2g, and 2psi - CC = 2b + 2e0 - a = 1/200 **for every h**.
 min BB = psi - (2y-1/20)^2/(4G), G = R+psi-theta = R-.35+y. As e0-y = e'(1-h/eta) >= .895e', f e' <= 3.2(e0-y), so xG >= .7-y-3.2(e0-y)(1-x)^2-(.35-y)x; this is concave in x, with
 values >= .53 at x = 0 and .35 at x = 1; so G >= .35/x and min BB >= psi - z2, z2 = (2y-1/20)^2 x/1.4. With z1 = x(1/20-y), 4(psi+z1)(psi-z2) >= (2psi-1/200)^2 follows from
 z1 - z2 - z1z2/psi >= -1/200 + 1/(160000 psi) (and 1/(160000 psi) < .000021). If y <= 1/20: z1 >= 0, z2 <= .0018, z1z2/psi <= .0003: left side >= -.0021. If y > 1/20: z1 >= -.0025, z2 <= .00217, z1z2 <= 0:
 left side >= -.00467. QED

## 8. The block U with n >= 6 (always crude cost)
**8.1 Lemma.** Let theta = a+dl, 0 <= w4 <= 3/10, W = 11/20 + w4/2, 0 <= psi <= W. Put rho = (1/n)sum_U t_u, E2 = (1/n)sum_U t_u^2, k = rho^2/E2 in (0,1], zeta_u = t_u^2/(n E2),
 loss = p+ sum_U (psi zeta_u + w4 - b)^+,
 PP = (W-psi)(1-2rho+E2)/nu^ + psi[E2/mu^ + (1-k)/nu^] + w4 E2/mu^ + theta(rho-E2),
 VA = b - dl x (sign +),  VA = b - dl x + (a-b-e0)(1-x) (sign -).  Then
 sum_U Cr_u + V0 + [(h+g)p_v + e'  in Form I;  h p_v in Form II] >= D{VA + [n(b-w4)-psi](1+x/2)} + {n PP + ex}/D - n(a+e0) + G - loss,
 where G = e0 in Form I, G = 0 in Form II, and ex = (3/2)psi (rho-E2)^2/(E2 nu^) if loss = 0, ex = 0 otherwise.
Proof. *h.* Form I: relative to h = 0 the left side changes by (n-1)h + (h+g)p_v + (h-g)sum_U p_u. In sign + this is >= 0. In sign - it is >= -(h+g)(1-x)D >= -e0(1-x)D by (0.2).
 Form II: sum_U Cr_u >= sum_U (F_u - e0) and h p_v >= -e0(1-x)D. So it remains to bound V0 (with the stated VA) + sum_U(F_u - e0) from below.
 *Test vector z = t_U* (entries > 0). Let Zh = tt^T/|t|^2, |t|^2 = nE2. (1) <Zh,M[U]> - <Zh,N[U]> = <Zh,X[U]> = sum zeta_u p_u - (2/|t|^2) sum_{edges uw in U} t_u t_w <= sum zeta_u p_u;
 (2) tr N[U] - <Zh,N[U]> >= (|r|^2 - (r.t)^2/|t|^2)/nu = (n - (sum t)^2/|t|^2)/nu = n(1-k)/nu; (3) <Zh,M[U]> >= |t|^2/mu = nE2/mu. Adding,
 sum N_uu(1-zeta_u) + sum zeta_u M_uu >= nE2/mu + n(1-k)/nu.   Multiply by psi. What is left at u is (a-psi(1-zeta_u))N_uu + (b-psi zeta_u)M_uu. Let gu = b-w4-psi zeta_u; sum gu = n(b-w4)-psi.
 If gu >= 0: it is >= gu K + w4 t_u^2/mu + (W-psi+(3/2)psi zeta_u) r_u^2/nu  [M+N/2 >= K; a-psi(1-zeta_u)-gu/2 = W-psi+(3/2)psi zeta_u].
 If gu < 0: M_uu <= N_uu + p+ gives (b-psi zeta_u)M = w4 M + gu M >= w4 t_u^2/mu + gu N + gu p+, and a-psi(1-zeta_u)+gu = 1-psi-w4 >= W-psi (as w4 <= 3/10), so it is >= gu K + w4t_u^2/mu + (W-psi)r_u^2/nu - |gu|p+.
 Sum over U: sum r_u^2 = n(1-2rho+E2); if loss = 0, (3/2)psi sum zeta_u r_u^2 >= (3/2)psi (sum t_u r_u)^2/(n|t|^2) = (3/2)psi(rho-E2)^2/E2 (Cauchy). Add theta sum t_u r_u = n theta(rho-E2). QED
**8.2 Reduction and certificate.**
 *(a) n.* For a fixed state (D, x, rho, E2) and fixed multipliers the lower bound of 8.1 is, apart from ex and loss, affine in n; ex does not depend on n, and loss is bounded in (b) by a number that does not
 depend on n >= 6. So it is >= 0 for all n >= 6 if  SL := D(b-w4)(1+x/2) + PP/D - (a+e0) >= 0 (slope) and the bound for n = 6 is >= 0.
 *(b) loss.* Let k1 <= k. For a set J of j vertices with Zj = sum_J zeta_u: sqrt(nk) = sum sqrt(zeta_u) <= sqrt(j Zj) + sqrt((n-j)(1-Zj)), i.e. arcsin sqrt(Zj) <= arcsin sqrt(1-k) + arcsin sqrt(j/n), and n = 6 is the
 worst n. So Zj <= Z(k1,j) for any number Z = Z(k1,j) <= 1 with Z = 1, or (6-j)Z >= j(1-Z) and [sqrt((6-j)Z) - sqrt(j(1-Z))]^2 >= 6(1-k1). Taking J = {u: psi zeta_u + w4 > b}:
 loss <= p+ max(0, max_{1<=j<=6} (psi Z(k1,j) - j(b-w4))).
 For j > 6 nothing larger occurs: Z(k1,6) = 1 and b - w4 >= 0.
 *(c) k.* For fixed x, rho and multipliers put V' = E2 - rho^2 >= 0. PP is an affine function of V' plus (psi/nu^)V'/(rho^2+V'), hence concave in V'; so on a k-interval [k1,k2], k1 > 0, its minimum is at an end point.
 On (0,k2], if the coefficient of E2, (W-psi)/nu^+(psi+w4)/mu^-theta, is >= 0, then PP >= its value with E2 = rho^2/k2 and 1-k replaced by 1-k2. At fixed k, PP is a quadratic in rho.
 *(d) x.* PP is non-increasing in x (for fixed rho, E2), so 1/nu^ or 1/mu^ is evaluated at the right end of the x-interval.
 **[CERTIFICATE]** For 0 < rho <= 5/2, 0 < k <= 1 there are multipliers with, for the lower bounds just described (A1 = (b-w4)(1+x/2), A6 = VA+[6(b-w4)-psi](1+x/2), B6 = 6PP+ex, C6 = 6(a+e0)-G+loss):
  R1 (x in [0,1]) and R2 (x in [1/2,1]), G = e0, dl in Dl:   4 A1 PP >= (a+e0)^2,  4 A6 B6 >= C6^2.                                        (slope and n = 6, all D > 0)
  R3 (x in [0,1/2]), G = 0, dl in Dl(R3,x):  the same two and  A6 > 1/2, 4(A6-1/2)B6 >= (C6-(10/21)x)^2, where C6-(10/21)x > 0 because C6 >= 4.515.        (all D > 0; minus the deficit D/2-(10/21)x)
  R3lo (x in [0,1/2]), G = 0, dl = 0, for D <= 3/4 only: with D1 = 3/4: PP >= D1^2 A1, D1A1+PP/D1 >= a+e0, B6 >= D1^2A6, D1A6+B6/D1 >= C6, D1(A6-1/2)+B6/D1 >= C6-(20/21)x.
   (D A + B/D is non-increasing on (0,D1] if B >= D1^2 A, so the value at D1 is the minimum.)
**8.3 The tail rho >= 5/2, by hand.** dl = 0, w4 = 1/10, psi = W = 3/5. loss <= p+ max_j(.6 - .2j) = .4p+ < 1.004. PP = .6(1-k)/nu^ + .7rho + (.7/mu^ - .7)E2 >= .7rho >= 1.75.
 A1 >= .2: 4A1PP >= 1.4 > .567. A6 >= .3+.6 = .9, C6 <= 4.515+1.004 < 5.52: 4(.9)(10.5) = 37.8 > 30.5. In sign - with x <= 1/2: 1/mu^ >= 2, PP >= 1.75+.7(6.25) > 6, A6-1/2 >= .3+.17+.6-.5 = .57,
 4(.57)(36) > 80 > 30.5; and at D1 = 3/4 all R3lo conditions hold (PP/D1 > 8; A1 <= .25, A6 <= .3+.3475+.75 < 1.4; B6/D1 >= 48). QED

## 9. Assembly: T >= 0
Always |xi|^2 >= 0 and b - dl > 0. "Others" means N(v)\U (types W and Z).
**R1, R2.** Form I.
 * D <= 19/50: dl = 0. Every neighbour is treated crudely and has Cr_u >= 0 (6.1); V0 + (h+g)p_v + e' >= bD > 0 (sign -: (a-b)(1-x)D - (h+g)(1-x)D >= 0). So T > 0.
 * D >= 19/50, n = 0: dl = 0; W: 6.3; Z: 6.2; same v-part. T > 0.
 * D >= 19/50, 1 <= n <= 5: take dl, lam, ... from 7.3. The others are treated crudely: each has Cr_u >= 3g (6.3 as dl in Dl; 6.2 as theta <= 9/10 and 1/20 > 3g) and is charged lam n g <= 3g for its at most n
   neighbours in U. **This is the only place where a neighbour outside U pays for a common neighbour.** The term 2 lam g n^2|xi|^2/(al D^2) is <= (b-dl)|xi|^2/D. So T >= 0.
 * n >= 6: dl from 8.2 or 8.3; U: 8.1; others crude, Cr_u >= 0. T >= 0.
**R3** (sign -, x <= 1/2; p_v <= 0, so d <= c + p_v <= c).
 * D <= 1/2: Form I, dl = 0, all neighbours crude: W: 6.5, Z: 6.2, both >= 0. n = 0: v-part > 0. 1 <= n <= 5: 7.3(R3): AA in 7.1 contains -(h+g)(1-x), so the bound S3 >= 0 is
   proved there with h p_v replaced by the smaller (h+g)p_v, which is what Form I needs (and e' >= 0). n >= 6: 8.2, R3lo (or 8.3); G = 0 <= e0 there.
 * D >= 1/2: Form II. Z and U crude. W by 5.3 with n = 1, al = 2/5: g(e_w-o_w) >= -g o_w, and sum_W g o_w <= (g d/(al D^2))|xi|^2 + sum_W (...) with g d <= e' (each z in S is counted at most d times).
   So T >= V0 + h p_v + sum_{Z,U} Cr_u + sum_W W^_w + [(b-dl) - e'/(al D)]|xi|^2/D. The last bracket is >= 0 if D >= e'/(al(b-dl)): true for dl = 0, D >= 1/2 (.0525/.12 = .4375) and for dl <= 1/8, D >= 3/4 (.0525/.07 = 3/4).
   Deficit of the W's: |W| <= d <= c, h c = eta = 1/2 and c = c0/s, so by 6.4  sum_W W^_w >= -c(hD - wx)^+ = -(D/2 - (200 w/21) x/s)^+, w = 1/10 (dl = 0) or 1/20.
   - n = 0, dl = 0: v-part D[b+(a-b-h)(1-x)] >= D(.6475-.3475x) > 0. If D >= 3 there is no deficit (6.6). If D <= 3: minus the deficit it is >= .1475D + x(20/21-.3475D). For D <= 2.74 the bracket
     is > 0; for 2.74 <= D <= 3 it is >= -.0902, so the value is >= .404-.046 > 0. T > 0.
   - 1 <= n <= 5, dl = 0: 7.3(R3): S3 >= (D/2-(20/21)x/s)^+ >= deficit. T >= 0.
   - n >= 6, D <= 3/4, dl = 0: 8.2 R3lo: bound >= 0 and >= D/2-(20/21)x >= the deficit's positive part. n >= 6, D >= 3/4: 8.2 R3 with dl in Dl(R3,x): bound >= 0 and >= D/2-(10/21)x. (For n > 6 add (n-6)SL >= 0.) rho >= 5/2: 8.3. T >= 0.
All cases are covered: T >= 0. With section 3 Theorem S holds, and by section 1 **LE(G) >= (7/5) tau(G)**. QED

## 10. Certificates: exact specification of the checks
All numbers are rationals written as strings. A box is a product of closed intervals. For each family: (1) the boxes cover the stated domain; (2) the inequality below holds at every point of the box (it is enough to
insert the indicated end points, because of the stated monotonicity).
**W (file certW.json).** Records {kind = [name, sign, dl, h, C, E_N, E_M, hD, w], x = [x-domain], boxes = [[x1,x2,t1,t2], l1, l4]}, null = infinite end. Domain: x-domain times all real t.
 | name | sign | h | C | E_N | E_M | hD | w | (dl; x-domain) |
 |---|---|---|---|---|---|---|---|---|
 | R1h0 | + | 0 | a+e0+1/100 | 0 | 0 | 0 | 0 | (-1/20;[0,1]), (1/5;[0,9/10]), (1/10;[9/10,1]) |
 | R1h1 | + | e0 | a+1/25 | 0 | 0 | 0 | 0 | the same three |
 | R2h0 | - | 0 | a+e0+3/200 | 0 | 0 | 0 | 0 | (-1/20;[1/2,1]), (1/10;[1/2,1]) |
 | R2h1 | - | e0 | a+3/1000 | 0 | 0 | 0 | 0 | the same two |
 | R3s0 | - | 0 | a | (5/3)e0 | (5/3)e0 | 0 | see right | (0;[1/10,1/2]) w=1/10, (1/8;[1/10,1/2]) w=1/20, (1/20;[1/20,1/10]) w=1/20 |
 | R3s1 | - | e0 | a | 0 | (5/3)kap e0 | e0 | see right | the same three |
 l2 = a-h-E_N-l1-l4, l3 = b+h-E_M-l1/2+l4. Check l1,l2,l3,l4 >= 0 and 4[l1(1+x1/2)+hD] min_{t in [t1,t2]} q(t) >= (C+w x2)^2, the minimum being > 0, with
 sign +: q = (l2/x2)(1-t)^2 + l3 t^2 + theta t(1-t);  sign -: q = (l2+E_N)(1-t)^2 + (l3/x2 + E_M(2-x2))t^2 + theta t(1-t).  (On an infinite interval the t^2-coefficient must be >= 0.)
**A (files certA_<region>_<n>*.json).** Records {box = [s1,s2,x1,x2], q = [dl,lam,al,psi,om]}. Domain [0,1] x (R1: [0,1]; R2: [1/2,1]; R3: [0,1/2]), n = 1..5. With h = s e0, e' = (1-s)e0, g = (e0^2/eta)s(1-s),
 e'Lam/c = e0(1-s)(1+kap s): check the hypotheses of 7.1 (nu^ = x2 in R1), dl in Dl(region) (dl = 0 in R3), lam n <= 3, 2 lam g n^2 <= (19/50)al(b-dl) when lam > 0, lam = 0 in R3, and (7.2) (R3: also the two further conditions in 7.3 with x/s >= x1/s2).
 Monotonicity: R1: R = w_N/x + lam f e'(2-x), Q = psi. R2, R3: R = w_tr/n - psi, Q = w_M/x + lam f (e'Lam/c)(2-x). Both decrease in x: use x2. For fixed g, AA is bilinear in (s,x) and affine in g; CC, w_phi, w_tr, w_N are affine in s and g:
 use all corners, with g ranging over the exact range of (e0^2/eta)s(1-s) on [s1,s2]; e'Lam/c is decreasing in s. (n = 1 in R1 is also proved by hand; its file is redundant.)
**C (files certC_<R1|R2|R3|R3lo>_*.json).** Records {box = [x1,x2,rho1,rho2,k1,k2], q = [dl,psi,w4]}. Domain x-range as in 8.2, rho in [0,5/2], k in [0,1]. Check 0 <= psi <= 11/20+w4/2, 0 <= w4 <= 3/10, dl in Dl, and the inequalities of 8.2 with:
 PP replaced by min over kk in {k1,k2} (only k2 if k1 = 0, with the coefficient condition of 8.2(c)) and over rho in [rho1,rho2] of the quadratic obtained from E2 = rho^2/kk and nu^ or mu^ = x2;
 A1 at x1; VA and the bracket term each by their minimum over x in {x1,x2}; loss from 8.2(b) with any k-value <= k1; ex = (3/2)psi gap^2/(k2 nu^) if loss = 0 and k1 > 0, gap = max(0, k1-rho2, rho1-k2)
 (as (rho-E2)^2/E2 = (k-rho)^2/k), otherwise 0; (10/21)x and (20/21)x at x1.
Box counts: W 1722 (16 lists), A 2071, C 14329. Generators: certW.py, certA.py, certC.py (floating-point search for multipliers, then rational rounding). Checker: verify.py (does not import the generators).

## 11. What has been tested, and what I am least sure of
Exact: verify.py (all families: coverage and inequalities). Floating point, evidence only: `lbtest.py` (480000 true instances (H,P), random multipliers): identity (4.4) to 1e-13; Lemmas 7.1, 8.1, the R3 estimate of
section 9, the norm bounds, 4.1 and the bound (b) of 8.2 never violated, with slack reaching 0 where equality is possible. `assemble.py` (over 3 million states visited by adversarial search from cliques, cliques with pendants, stars,
K_{m,m'}, multipartite, random graphs; c from c0 to 1000, mostly strictly between the end points of h): the assembled bound of section 9, with the certificate multipliers looked up, is always <= T and >= .0049.
`truth.py`: 10600 adversarial minimisations of T: minimum .005, at K_2 with P = I (the exact value 2e0-1/10).
Least sure, in this order: (1) the accounting of section 5 and the pairing of Form I / Form II with the cases in section 9 (two slips were made and corrected there while writing); (2) Lemma 7.1, the signs in (1)-(5) and the e(U), k_u terms;
(3) 8.1 for gu < 0; (4) 8.2(a),(b), the reduction to n = 6 with the loss term; (5) that section 10 describes exactly what is needed (the checker was written by the same author).
