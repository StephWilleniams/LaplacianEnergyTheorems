# EPS: LE(G) >= (4/3 + 2*10^-7) tau(G) for every finite graph  -- proof written 2026-12-29 (16:05-17:40 PT)

STATUS: a complete proof is written below (sections 1-8). It was produced in one sitting and has NOT been refereed.
Numerical checks of every identity and of most lemmas are listed in section 9 (evidence only). Points I am least sure of
are listed in section 10. Proved / numerical / unverified are kept separate.

**Theorem E.** With eps = 10^-7:  LE(G) >= (4/3 + 2 eps) tau(G) for every finite simple graph G.

Inputs used (all re-derived or re-checked here):
* REVIEW.md section 2 (refereed): Lemma 1, Lemma 2, Lemma 3, the set-up identity (2), and the three bounds (i),(ii),(iii).
* SHARP.md Theorem L1 (re-checked, proof is three lines: Ky Fan + spanning tree): LE(G) >= (4 - 2 dbar) tau(G).
  Used only for dbar < 1, where it gives LE >= 2 tau.
* SHARP.md S2.3 AV1 (induction frame) and S2.8 Step 1 (peeling): re-proved in sections 1-2 with the new parameters.

## 0. Parameters, and why they differ from the coordinator's suggestion
  eps = 10^-7,  eps' = 10 eps,  a = 2/3 + eps,  beta = 2/3 + 2 eps,  gamma = eps'/c   (c >= 1 real).
The suggestion was beta = a. With beta = a a neighbour u of v with p_u = -1 + w costs eps*w to first order, while its own slack
in Proposition 4 is only second order; I could not close that. With beta = a + eps the first-order cost of a neighbour is
eps(1 + 2 p_u), which is <= 0 for p_u <= -1/2, and neighbours with p_u > -1/2 have constant slack (Lemma N). K_2 with P = I then
needs a + 2 beta <= 2 + 2 gamma c, i.e. eps' >= (5/2) eps. K_c with P = -I has slack (the step there has T = 2/3 + ...).
The coordinator's main observation (beta free, base step = Proposition 4 itself, obstacle (A) of S2.8 disappears) is correct and is used.

## 1. Statement proved by induction
Notation as in REVIEW section 2: H graph, P = diag(p_u), X = P - A, M = X^+, N = X^- (PSD, MN = 0, M - N = X), Phi = tr M,
D_u = max(M_uu, N_uu). Class P_c = {(H,P): p_u >= d_H(u) - c for all u}; e_u := p_u - d_H(u) + c >= 0.

**Theorem S.** Let c >= 1 and a, beta, gamma as in section 0. For all (H,P) in P_c:
   Phi(P) >= a tau(H) + beta tr P - gamma sum_u e_u.                                                   (S)

**Theorem S implies Theorem E.** If dbar(G) < 1, Theorem L1 gives LE >= (4 - 2 dbar) tau >= 2 tau. If c := dbar(G) >= 1, take
P = D_G - cI: (G,P) is in P_c with e = 0, tr P = 0, and LE(G) = ||L - cI||_* = 2 tr(P - A)^+ - tr(P - A) = 2 Phi(P) >= 2a tau. QED

Constants used throughout (c >= 1, eps = 10^-7):
  p+ := (a + eps')/(1 - beta - gamma) <= (2/3 + 11 eps)/(1/3 - 12 eps) < 2.2;   p- := (a + eps')/(beta + gamma) < 1.1;
  kappa1 := (c + p+)/c <= 3.2;  kappa2 := (c + 2 p+)/c <= 5.4;  Lambda := c + 2 p+, so gamma*Lambda <= 5.4 eps' = 54 eps;
  C0 := eps(1 + 2 p+) + eps' kappa1 <= 37.4 eps;   C1 := C0 + 2 eps p+ <= 42 eps = 4.2*10^-6.

## 2. Induction frame (proof of Theorem S, by induction on |V(H)|; the empty graph is trivial)
Write RHS(H) for the right side of (S).

**2.1 Isolated vertex u.** By Lemma 1, Phi >= M_uu + tr(X[V-u])^+, and M_uu >= p_u^+. (H-u, P|) is in P_c with the same e_w,
tau(H-u) = tau(H). It suffices that p_u^+ >= beta p_u - gamma e_u: for p_u >= 0 because beta <= 1 and e_u >= 0; for p_u < 0
because the right side is negative.

**2.2 Peeling.** Suppose some vertex x (not isolated) has p_x >= p+ or p_x <= -p-. Delete x alone: Phi >= M_xx + tr(X[V-x])^+
(Lemma 1). (H-x, P|) is in P_c, e'_w = e_w + 1 for the d_x neighbours of x, tau(H) <= tau(H-x) + 1. By induction
   Phi - RHS(H) >= M_xx - a - beta p_x + gamma e_x - gamma d_x >= M_xx - a - beta p_x - gamma d_x.
(a) p_x >= p+: M_xx >= p_x and d_x <= c + p_x give >= p_x(1 - beta - gamma) - a - gamma c >= 0.
(b) p_x <= -p-: M_xx >= 0 and d_x <= c + p_x = c - |p_x| give >= (beta + gamma)|p_x| - a - gamma c >= 0.
So from now on: **no isolated vertices and -p- < p_u < p+ for all u.** Consequences: d_u <= c + p_u < c + p+ for all u, and by
Gershgorin ||X||_op <= max_u (|p_u| + d_u) <= c + 2 p+ = Lambda, hence lambda_max(M), lambda_max(N) <= Lambda.

**2.3 The step.** Let v minimise D_u over all vertices; D := D_v > 0, d := d_v >= 1, S := V - N[v], xi := M[S,v] = N[S,v],
mu = M_vv, nu = N_vv, t_u := -M_uv and N_uv = 1 - t_u for u ~ v; o_u := number of neighbours of u in S;
k_u := number of neighbours of u in N(v). By Lemma 3, induction for (H[S], P|) (in P_c, with
e'_w = e_w + |N(w) cap N(v)|, so sum_S e'_w = sum_S e_w + sum_{u~v} o_u) and tau(H) <= tau(H[S]) + d:
   Phi - RHS(H) >= T := sum_{u in N[v]} (M_uu - beta p_u + gamma e_u) + |xi|^2/D - a d - gamma sum_{u~v} o_u.
With T0 := sum_{N[v]} (M_uu - (2/3) p_u) + |xi|^2/D - (2/3) d (the quantity of Proposition 4):
   T = T0 - 2 eps p_v + gamma e_v + sum_{u~v} [ -eps(1 + 2 p_u) + gamma e_u - gamma o_u ].                    (2.3)
**It remains to prove T >= 0 (sections 3-8).**

## 3. Tools at the vertex v (all PROVED here; each is an exact identity or a Cauchy-Schwarz estimate)
For u ~ v put
   sigma1_u := M_uu - t_u^2/D >= 0,   sigma3_u := N_uu - (1 - t_u)^2/D >= 0      (Lemma 2 with S = {u}, D >= mu, nu),
   br_u := M_uu - (2/3)(1 + p_u) + (2/3) t_u(1 - t_u)/D,     s := sum_{u~v} t_u(1 - t_u) = mu nu + |xi|^2   (REVIEW (2)).
Minimality of D gives max(M_uu, N_uu) >= D for every u.

**(I1)** T0 = D/3 + (nu - mu)^+/3 + |xi|^2/(3D) + sum_{u~v} br_u.
Proof. The v-term of T0 plus |xi|^2/D is mu/3 + 2nu/3 + s/D - min(mu,nu) (as |xi|^2/D = s/D - min(mu,nu), because mu nu/D = min(mu,nu)).
Write s/D = (2/3)s/D + (1/3)(|xi|^2/D + min(mu,nu)); mu/3 + 2nu/3 - (2/3)min(mu,nu) = D/3 + (nu-mu)^+/3. The neighbour terms are
M_uu - (2/3)p_u - 2/3, and (2/3)s/D is distributed as (2/3)t_u(1-t_u)/D. QED
**(I1')** |xi|^2/D + (nu - mu)^+ >= s/D - D.  (If mu >= nu the left side is s/D - nu; if nu > mu it is s/D + nu - 2mu >= s/D - nu.)
**(I2)** br_u = (M_uu - 2)/3 + (2/3)(1 - t_u)/D + (2/3) sigma3_u
              = (M_uu - D)/3 + (D-1)^2/(3D) + (1 - 2 t_u)/(3D) + (2/3) sigma3_u.
Proof. p_u = M_uu - N_uu and N_uu = sigma3_u + (1-t_u)^2/D: br_u = M_uu/3 - 2/3 + (2/3)sigma3_u + (2/3)[(1-t_u)^2 + t_u(1-t_u)]/D. QED
**(I3)** br_u = (D-1)^2/(3D) + (sigma1_u + sigma3_u)/3 + (N_uu - D)/3.
Proof. Average the three expressions M_uu = sigma1 + t^2/D, M_uu = p_u + N_uu, M_uu = p_u + sigma3 + (1-t)^2/D with weights 1/3:
br_u = (sigma1 + sigma3 + N_uu)/3 + [t^2 + (1-t)^2 + 2t(1-t)]/(3D) - 2/3, and 1/(3D) - 2/3 = (D-1)^2/(3D) - D/3. QED
(I2), (I3) hold for every neighbour, whatever the sign of p_u.

**Lemma EDGE.** For every u ~ v:  o_u <= (3/D^2) sum_{x in S, x ~ u} xi_x^2 + 3 Lambda (sigma1_u + sigma3_u).
Proof. Let y := e_u - ((1-t_u)/D) e_v and y' := e_u + (t_u/D) e_v. Then
  y^T N y = N_uu - 2(1-t_u)^2/D + (1-t_u)^2 nu/D^2 <= sigma3_u,   y'^T M y' = M_uu - 2 t_u^2/D + t_u^2 mu/D^2 <= sigma1_u   (nu, mu <= D).
For x in S adjacent to u: (Ny)_x = N_ux - ((1-t_u)/D) xi_x, (My')_x = M_ux + (t_u/D) xi_x, and N_ux - M_ux = 1, so
  1 = xi_x/D + (Ny)_x - (My')_x,  hence  1 <= 3[ xi_x^2/D^2 + (Ny)_x^2 + (My')_x^2 ].
Sum over these x: sum_x (Ny)_x^2 <= |Ny|^2 = y^T N^2 y <= lambda_max(N) y^T N y <= Lambda sigma3_u; same for M. QED

**Lemma PAIR.** For distinct neighbours u, w of v:  X_uw = (t_u + t_w - 1)/D + theta with
|theta| <= sqrt(M_uu sigma1_w) + sqrt(N_uu sigma3_w).
Proof. With y, y' built from w as above: N_uw = (1-t_u)(1-t_w)/D + e_u^T N y and |e_u^T N y| <= sqrt(N_uu y^T N y);
M_uw = t_u t_w/D + e_u^T M y' and |e_u^T M y'| <= sqrt(M_uu y'^T M y'). Subtract. QED

**Lemma BLOCK.** Let B be a set of n >= 1 neighbours of v with M_uu >= D for all u in B. Put rho = (1/n) sum_B t_u,
V = sum_B (t_u - rho)^2, G_B := D/3 + sum_B br_u. For all w1, w2, w3 >= 0 with w1 + w2 + w3 = 1 and w2 + (1 - 1/n) w3 = 2/3:
  G_B >= D/3 - 2n/3 + w1 n D + (1/D)[ w2 (n(1-rho)^2 + V) + w3 (n rho^2 + V) + (2/3)(n rho(1-rho) - V) ] + w1 sum_B (M_uu - D).
Proof. Sigma := sum_B M_uu, p := sum_B p_u. As in REVIEW Step 4 (the proofs of (ii), (iii) there use only Lemma 2 and
tr((I - J/n)X[B]) = (1-1/n)p + 2e(B)/n; no sign condition): Sigma = nD + sum_B(M_uu - D); Sigma >= p + [n(1-rho)^2 + V]/D;
Sigma >= (1 - 1/n)p + [n rho^2 + V]/D. And G_B = D/3 + Sigma - (2/3)(n + p) + (2/3)[n rho(1-rho) - V]/D. Take the weighted
combination; p cancels exactly. QED
Special cases (direct substitution; the last term w1 sum_B(M_uu - D) >= 0 may be kept):
  (g0) weights ((n-1)/(3n), (n+1)/(3n), 1/3):  G_B >= [n(D-1)^2 + (rho-1)^2 + V/n]/(3D) + ((n-1)/(3n)) sum_B (M_uu - D);
  (gA) weights (1/3, 2/3, 0):                   G_B >= D/3 + n[(D-2)/3 + (2/3)(1-rho)/D];
  (gC) n >= 3, weights ((n-3)/(3(n-1)), 0, 2n/(3(n-1))):
        G_B >= D/3 + n(n-3)D/(3(n-1)) - 2n/3 + (2n/3)(rho + rho^2/(n-1))/D      (the V-coefficient (2/3)/(n-1) is >= 0);
  (g2) n = 2, weights (0, 1/3, 2/3):            G_B >= D/3 - 4/3 + (2 + 2 rho^2 + V)/(3D);
  (g1) n = 1, B = {u} (exact, from (I2) and sigma1): G_B = [(D-1)^2 + (1-t_u)^2]/(3D) + (2/3)sigma3_u + (1/3)sigma1_u.

## 4. Types of neighbours; Case A (|D - 1| >= 0.1)
Every neighbour u has exactly one type:
  type N: N_uu >= D;      type L: N_uu < D and t_u <= 0.45;      type B: N_uu < D and t_u > 0.45.
For types L and B: M_uu >= D (minimality), p_u = M_uu - N_uu > 0, and (1 - t_u)^2 <= D N_uu < D^2, so 1 - D < t_u < 1 + D.
Bounds: type N: br_u >= (D-1)^2/(3D) by (I3). Types L, B together form a set as in Lemma BLOCK.
Crude cost bounds (class and peeling): o_u <= d_u - 1 < c + p+, so gamma o_u <= eps' kappa1; eps(1 + 2 p_u) <= eps(1 + 2 p+);
p_v <= mu <= D and p_v < p+.

**Case A: |D - 1| >= 0.1.** Then (D-1)^2/(3D) >= 0.003 (for D <= 0.9: >= 0.01/2.7; for D >= 1.1 the function increases and equals 0.00303 at 1.1).
By (I1), (I3) for type N and (g0) for the set of all neighbours of types L, B (if it is empty, D/3 >= 0 is dropped):
T0 >= d (D-1)^2/(3D) >= 0.003 d. In (2.3) drop gamma e >= 0 terms: T >= 0.003 d - 2 eps p+ - d C0 >= d(0.003 - C1) > 0.

## 5. Case B (0.9 < D < 1.1): accounting
By (I1):  T0 = [D/3 + sum_{type B} br_u] + sum_{type N} br_u + sum_{type L} br_u + |xi|^2/(3D) + (nu-mu)^+/3.
Let n := number of type-B neighbours. From (2.3), dropping gamma e_v >= 0 and gamma e_u >= 0 for types N, L:
  T >= T0 - 2 eps p_v^+ - sum_{u~v} eps(1 + 2p_u)^+ - gamma sum_{types N, L} o_u + gamma sum_{type B} (e_u - o_u).    (5.1)

**5.1 The edge term of type-N neighbours, and (if n = 1) twice the edge term of the type-B neighbour.** Apply Lemma EDGE to each
type-N neighbour with factor gamma, and, when n = 1, to the type-B neighbour with factor 2 gamma. The xi-parts add up to at most
(3 gamma/D^2)(d + 1)|xi|^2 <= (6 gamma d/D^2)|xi|^2 <= |xi|^2/(6D), because 36 gamma d <= 36 eps' kappa1 <= 1152 eps < 0.9 < D.
So half of |xi|^2/(3D) pays all xi-parts; the other half, |xi|^2/(6D), and (nu-mu)^+/3 remain: by (I1')
   |xi|^2/(6D) + (nu-mu)^+/3 >= (1/6)(s/D - D)^+.                                                      (5.2)
The sigma-parts are 3 gamma Lambda(sigma1_u + sigma3_u) <= 162 eps (sigma1_u + sigma3_u) <= (sigma1_u + sigma3_u)/6 for type N, and
<= (sigma1_u + sigma3_u)/6 for the type-B vertex when n = 1 (6 gamma Lambda <= 324 eps < 1/6).

**5.2 Type N.** After 5.1 a type-N neighbour u retains, by (I3),
   R_u := (D-1)^2/(3D) + (sigma1_u + sigma3_u)/6 + (N_uu - D)/3  >= 0,
and still has to pay eps(1 + 2p_u)^+.
**Lemma N.** Let 0.9 < D < 1.1, u of type N, p_u < 2.8 and R_u < 0.002. Then |D-1| < 0.082, |t_u| < |D-1| + 0.012 < 0.094,
M_uu < 0.022, N_uu < D + 0.006, and p_u < -0.89.
Proof. sigma2 := N_uu - D < 0.006, sigma1 + sigma3 < 0.012, (D-1)^2 < 0.006 D < 0.0066. (1-t)^2 = D(N_uu - sigma3) = D(D + sigma2 - sigma3)
lies in (D^2 - 0.012 D, D^2 + 0.006 D), so |1-t| lies in (D - 0.012, D + 0.003) (square both ends; D > 0.012).
If t > 1: t > 1 + D - 0.012 and p_u = M_uu - N_uu >= t^2/D - D - 0.006 >= (0.988)^2/D + 2(0.988) - 0.006 > 0.9 + 1.97 > 2.8, excluded.
So t < 1, t in (1 - D - 0.003, 1 - D + 0.012), |t| < 0.094, M_uu = sigma1 + t^2/D < 0.012 + 0.0089/0.9 < 0.022, and
p_u < 0.022 - D < 0.022 - 0.918 < -0.89. QED
**Consequence.** Every type-N neighbour u has R_u >= 2 eps(1 + 2p_u)^+ (if p_u <= -1/2 the right side is 0; otherwise, as p_u < p+ < 2.8,
Lemma N gives R_u >= 0.002 >= 10.8 eps). So after paying its cost u retains at least R_u/2.

**5.3 Type L.** By (I2) and M_uu >= D: br_u >= (1 - 2t_u)/(3D) >= 0.1/3.3 > 0.03 >= 2 C0, and C0 bounds its whole cost
eps(1+2p_u) + gamma o_u (crude bound for o_u). So u pays its cost and retains at least br_u/2 >= 0.015.

**5.4 What is left to prove.** With Rest := sum_{type N} R_u/2 + sum_{type L} br_u/2 >= 0, (5.1)-(5.3) give
  if n = 0:  T >= D/3 - 2 eps p_v^+ + Rest >= 0.3 - 4.4 eps > 0.  **Done.**
  if n = 1 (type-B vertex u): T >= G_B - (sigma1_u + sigma3_u)/6 - 2 eps p_v^+ - eps(1 + 2p_u) + gamma(e_u + o_u) + Rest,   (5.3)
     (the edge term -gamma o_u of u was written as +gamma o_u - 2 gamma o_u and 2 gamma o_u was paid in 5.1);
  if n >= 2: T >= G_B + (1/6)(s/D - D)^+ - 2 eps p_v^+ - n C0 + Rest >= G_B + (1/6)(s/D - D)^+ + Rest - n C1.          (5.4)
     (type-B neighbours use the crude bounds; gamma e_u >= 0 dropped).

## 6. Case B, n = 1
Let u be the type-B neighbour. e_u + o_u = p_u + c - d_u + o_u = p_u + c - 1 - k_u (as d_u = 1 + o_u + k_u). By (g1), (5.3) reads
  T >= R_B - 2 eps p_v^+ - eps(1 + 2p_u) + gamma(p_u + c - 1) - gamma k_u + Rest,
  R_B := [(D-1)^2 + (1-t_u)^2]/(3D) + sigma3_u/2 + sigma1_u/6.
Here p_u > 0, c >= 1, so gamma(p_u + c - 1) >= 0; gamma k_u <= gamma(d - 1) <= eps' kappa1.
**(a) R_B >= 0.001.** T >= 0.001 - 4.4 eps - 5.4 eps - 32 eps > 0.
**(b) R_B < 0.001.** Then sigma3_u < 0.002, sigma1_u < 0.006, (D-1)^2 and (1-t_u)^2 are < 0.003 D < 0.0033, so |D-1|, |1-t_u| < 0.0575.
Hence N_uu = sigma3_u + (1-t_u)^2/D < 0.002 + 0.003 = 0.005; M_uu = sigma1_u + t_u^2/D < 0.006 + 1.0575^2/0.9425 < 1.2;
p_u = M_uu - N_uu >= D - 0.005 > 0.937 and p_u < 1.2; p_v^+ <= D < 1.06.
  gain: gamma(p_u + c - 1) >= eps'(1 - 0.063/c) >= 0.937 eps' = 9.37 eps;   costs: 2 eps p_v^+ + eps(1 + 2p_u) < 2.12 eps + 3.4 eps = 5.52 eps.
It remains to pay gamma k_u: gamma <= eps' = 10 eps for each common neighbour w of u and v. Such a w has type N or L.
 * type L: it retains >= 0.015 >= 10 eps.
 * type N: **Lemma K.** In case (b), every type-N common neighbour w of u and v has R_w >= 0.002.
   Then R_w - eps(1+2p_w)^+ - gamma >= 0.002 - 5.4 eps - 10 eps > 0 (use this instead of "retains R_w/2" for these w).
   Proof of Lemma K. X_wu = X_wv = -1 give M_wu = N_wu - 1 and M_wv = -t_w, so e_w^T M (e_u + e_v) = N_wu - 1 - t_w, and
     |1 + t_w| <= |N_wu| + |e_w^T M (e_u+e_v)| <= sqrt(N_ww N_uu) + sqrt(M_ww (M_uu + mu - 2 t_u)).
   M_uu + mu - 2t_u <= sigma1_u + t_u^2/D + D - 2t_u = sigma1_u + (t_u - D)^2/D < 0.006 + 0.115^2/0.9425 < 0.021.
   Suppose R_w < 0.002. p_w < p+ < 2.8, so Lemma N applies to w: |t_w| < 0.094, M_ww < 0.022, N_ww < 1.11. Then
   0.906 < |1 + t_w| <= sqrt(1.11 * 0.005) + sqrt(0.022 * 0.021) < 0.075 + 0.022, a contradiction. QED
So T >= 9.37 eps - 5.52 eps > 0 in case (b). **Done.**

## 7. Case B, n >= 2
By (5.4) it suffices to prove
   G_B + (1/6)(s/D - D)^+ + Rest >= eta n   with eta := 8*10^-6 >= C1 = 4.2*10^-6.                         (7.0)
Recall 0.9 < D < 1.1, and for u in B: M_uu >= D, 0.45 < t_u < 1 + D < 2.1; rho, V as in Lemma BLOCK. All of G_B, (s/D-D)^+, Rest are >= 0.

**7.1 n < 80.** If rho <= 0.9: (g0) gives G_B >= (rho-1)^2/(3D) >= 0.01/3.3 > 0.003 > 80 eta.
If rho > 0.9 and n = 2: (g2) gives G_B >= D/3 + 3.62/(3D) - 4/3; this is decreasing on (0.9, 1.1) (derivative 1/3 - 1.2067/D^2 < 0),
so >= 0.3667 + 1.0969 - 1.3334 > 0.13.
If rho > 0.9 and n >= 3: (gC) with D >= 0.9 in the first two terms and D <= 1.1 in the last:
G_B/n >= 0.3/n + 0.3(n-3)/(n-1) - 2/3 + (2/3)(0.9 + 0.81/(n-1))/1.1 = 0.1788 + 0.3/n - 0.1091/(n-1) >= 0.1788 - 0.0546 > 0.12.

**7.2 n >= 80, rho <= 0.47.** (gA): G_B >= n[D/3 + 1.06/(3D) - 2/3] >= n[(2/3)sqrt(1.06) - 2/3] > 0.0197 n.

**7.3 n >= 80, rho >= 0.53.** (gC): n(n-3)D/(3(n-1)) = nD/3 - 2nD/(3(n-1)) and 2n/(3(n-1)) <= 1, so
G_B >= n[D/3 + 2 rho/(3D) - 2/3] + D/3 - D + (2n/(3(n-1))) rho^2/D >= n[(2/3)sqrt(1.06) - 2/3] - 2D/3 >= 0.0197 n - 0.74 >= 0.01 n.

**7.4 n >= 80, 0.47 < rho < 0.53.** t(1-t) is concave, so on [0.45, 2.1] it lies above its chord:
t(1-t) >= 0.2475 - 1.55 (t - 0.45). Summing over B: sum_B t_u(1-t_u) >= n[0.2475 - 1.55 * 0.08] > 0.12 n.
Call def_w := (t_w(1-t_w))^- for a neighbour w not in B (types N, L) its *deficit*; then s >= 0.12 n - sum_{w not in B} def_w.
 (alpha) sum def_w <= 0.05 n. Then s >= 0.07 n and (1/6)(s/D - D) >= (0.07 n/1.1 - 1.1)/6 >= 0.0106 n - 0.184 >= 0.008 n.
 (beta) sum def_w > 0.05 n. Split the neighbours with def_w > 0 into four groups; one group has deficit sum > 0.0125 n.
   (b1) type L (necessarily t_w < 0, since t_w <= 0.45): |t_w| < D - 1 < 0.1, so def_w = |t_w|(1 + |t_w|) < 0.11, while w retains
        br_w/2 >= (1 - 2t_w)/(6D) >= 0.15 >= def_w.  If this group has deficit > 0.0125 n: Rest >= 0.0125 n.
   (b2) type N, t_w > 1. Claim: R_w >= 0.004 def_w; then R_w/2 >= 0.002 def_w and Rest >= 2.5*10^-5 n.
        Proof. t = 1 + tt, tt > 0, def = t(t-1). N_ww >= D, and p_w < 2.2 gives N_ww = M_ww - p_w > t^2/D - 2.2.
        sigma3_w = N_ww - tt^2/D: if tt <= 0.8, sigma3 >= D - tt^2/D >= 0.9 - 0.64/0.9 > 0.18; if tt > 0.8,
        sigma3 > (1 + 2tt)/D - 2.2 > 2.6/1.1 - 2.2 > 0.16. So R_w >= sigma3/6 > 0.026. If t < 3: def < 6 and R_w > 0.004 def.
        If t >= 3: R_w >= (N_ww - D)/3 > (t^2/1.1 - 3.3)/3 >= (0.909 - 0.367)t^2/3 > 0.18 t^2 > 0.004 def. QED
   (b3) type N, t_w = -tt < 0 with tt >= 2(D-1)^+. Claim: R_w >= 0.22 def_w; then Rest >= 0.11 * 0.0125 n > 10^-3 n.
        Proof. def = tt(1+tt). N_ww >= (1+tt)^2/D (sigma3 >= 0), so R_w >= (N_ww - D)/3 >= ((1+tt)^2 - D^2)/(3D).
        If D <= 1 this is >= tt(2+tt)/(3D) >= def/3. If D > 1: D <= 1 + tt/2 and (1+tt)^2 - (1+tt/2)^2 = tt + (3/4)tt^2 >= (3/4)def;
        divide by 3D <= 3.3. QED
   (b4) "bad": type N, -2(D-1) < t_w < 0 (so D > 1; put dl := D - 1 in (0, 0.1)). def_w < 2 dl(1 + 2 dl) < 2.4 dl.
        If this group has deficit > 0.0125 n it has more than 0.0125 n/(2.4 dl) > 0.052 n members.
        (b4-i) Every bad w has sigma1_w + sigma3_w >= 0.002. Then each retains R_w/2 >= 0.002/12 and Rest >= 0.052 n * 0.002/12 > 8.6*10^-6 n.
        (b4-ii) Some bad w has sigma1_w + sigma3_w < 0.002. Call u in B *heavy* if M_uu > 4. For u in B not heavy, Lemma PAIR gives
           X_uw = (t_u + t_w - 1)/D + theta, |theta| <= sqrt(4 sigma1_w) + sqrt(1.1 sigma3_w) <= sqrt(5.1 * 0.002) < 0.102
           (N_uu < D < 1.1; Cauchy-Schwarz). Since t_u > 0.45, t_w > -0.2 and D > 1: (t_u + t_w - 1)/D > -0.75, so X_uw > -0.86,
           hence X_uw = 0 and t_u = 1 - t_w - D theta > 1 - 1.1 * 0.102 > 0.88.
           So every u in B has t_u > 0.88 or is heavy (and t_u > 0.45). With h heavy vertices:
           0.53 n > n rho >= 0.45 h + 0.88 (n - h), so h > 0.81 n. By (g0) (keeping its last term; (n-1)/(3n) >= 1/6):
           G_B >= (1/6) sum_B (M_uu - D) >= (1/6) h (4 - 1.1) > 0.39 n.
In every sub-case (7.0) holds with eta = 8*10^-6. **Done.**

## 8. Conclusion
Sections 4-7 give T >= 0 at the min-D vertex in all cases, so Theorem S holds for every c >= 1, and Theorem E follows (section 1).
The constant eps = 10^-7 is dictated by sub-cases (b4-i) and (b2) of 7.4 and by 7.1 (0.003/80); no attempt was made to optimise.
List of smallness conditions on eps (eps' = 10 eps), all satisfied by eps = 10^-7:
  p+ < 2.2;  36 eps' kappa1 < 0.9;  6 * 5.4 eps' < 1/6;  10.8 eps <= 0.002;  2 C0 <= 0.03;  41.8 eps <= 0.001;  15.4 eps <= 0.002;
  10 eps <= 0.015;  5.52 < 9.37;  C1 <= 0.003;  C1 <= 8*10^-6.

## 9. Numerical checks (EVIDENCE only; scripts in /home/claude/eps/)
* `chk.py` (random graphs on 3-13 vertices, four kinds of P, 23000 instances, true M, N at the min-D vertex) and `chk2.py`
  (1200 structured instances: K_{m,m'} with p near 1/2, m up to 60, with cliques at p near -1 or a pendant vertex attached):
  identities (I1), (I2), (I3), (g1) hold to 1e-13; Lemma EDGE (76000 neighbour instances), its pointwise identity (1.4 million edges),
  Lemma PAIR (1.4 million pairs), (g0) with the slack term, (gA), (gC), (g2), the type-L bound, (I1'), Lemma N (820 instances in
  Case B), claim (b3), and inequality (7.0) (989 instances with n >= 2 in Case B; minimum of left side/n = 0.075): no violation.
* `scal.py` (2 million samples each): Lemma N as a scalar statement (max p = -0.92 when R < 0.002), 7.1 (min 0.0206), 7.2/7.3
  (min G_B/n = 0.018), (b2) (min R/def = 0.034), (b3) (min 0.29): consistent with the stated constants.
* `tvg.py` (true T at the min-D vertex, adversarial over P >= D - cI, all connected graphs on <= 5 vertices, c = 1.5, 3, 6,
  beta = a + eps, eps = 0.004, eps' = 0.02): minimum 0.0067 > 0. `tvbig2.py` (2442 structured instances, c up to 20,
  (eps, eps') = (10^-3, 10^-2) and (10^-7, 10^-6)): minimum of T at the min-D vertex 0.63.
* NOT exercised by any random instance (the configurations are rare): Lemma K, claim (b2) on true matrices, sub-case (b4-ii).
  These rest on the written proofs only.

## 10. What a referee should look at first
1. Section 2.3 and identity (2.3) (the induction frame with beta != a): short, but everything depends on it.
2. Lemma EDGE and its use in 5.1 (the budget: half of |xi|^2/(3D) for edges, the other half plus (nu-mu)^+/3 for (5.2)).
   The one-neighbourhood obstruction of SHARP S2.8 is removed exactly here.
3. Lemma BLOCK for a subset B chosen by (N_uu < D, t_u > 0.45) rather than by the sign of p_u: I claim REVIEW's (i)-(iii) need only
   M_uu >= D on B. Checked numerically, but it is a change to a refereed argument.
4. Section 7.4 (b4-ii): the use of Lemma PAIR with X_uw in {0,-1}, and the count h > 0.81 n.
5. Lemma K (section 6): never hit numerically.
6. All decimal constants were computed by hand; each was re-read once. An arithmetic slip would change eps, not the structure,
   unless it is in a strict comparison (Lemma N: 2.87 > 2.8; Lemma K: 0.097 < 0.906; 6(b): 5.52 < 9.37).
7. Theorem L1 is used only for dbar < 1.
Not done: no independent reading; no Lean; eps not optimised (the method's losses are in 7.1 and 7.4).
