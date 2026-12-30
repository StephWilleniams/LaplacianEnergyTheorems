# LE(G) >= [4k/(3k-2)] tau(G) for graphs of mean degree at most k (k = 4,...,13); in particular 8/5 for mean degree <= 4

STATUS 2026-12-29. Proof by hand except one finite family of scalar inequalities (section 5), certified by boxes. Certificates generated in interval arithmetic (cert3.cpp) and rechecked by a
separately written checker in exact integer arithmetic with outward rounding (check4.py). Written by one AI agent and refereed by another (REVIEW.md), which found no gap and proved the inequality of section 5 again with its own program. Its corrections are included. Not checked in Lean, and not read by a human expert.
The files named in section 5 are the author's certificates, which are not in this repository. The repository has the referee's smaller ones instead: see README.md.

**Theorem.** Let c in {4,...,13}, a = 2c/(3c-2), b = 2(c-1)/(3c-2). For every graph H and diagonal P = diag(p_u) with p_u >= d_H(u) - c for all u:  Phi(H,P) := tr(P-A)^+ >= a tau(H) + b tr P.   (S)
**Corollary.** If dbar(G) <= c then LE(G) >= 2a tau(G). (P = D - dbar I >= D - cI, tr P = 0, LE = 2 Phi.)  Values of 2a: c = 4: 8/5; 5: 20/13; 6: 3/2; 7: 28/19; 8: 16/11; 9: 36/25; 10: 10/7; 11: 44/31; 12: 24/17; 13: 52/37 > 7/5.
Constants used: a + 2b = 2, a(c-1) = bc, 1-b = a/2, 1/2 <= b < 1, a <= 4/5. (S) is an equality for K_c with P = -I and for K_2 with P = I.

## 1. Notation
X = P - A = M - N, M = X^+, N = X^-; mu = M_uu, nu = N_uu, p = mu - nu, D = max(mu,nu), m = min(mu,nu), G_u = mu - b p = (1-b)mu + b nu. For u ~ v: t = t_uv = -M_uv, so N_uv = 1-t.
2x2 minors: t^2 <= mu_u mu_v, (1-t)^2 <= nu_u nu_v.  (MN)_uu = 0: sum_{v~u} t(1-t) = mu nu + |xi_u|^2, xi_u = (M_uw) over non-neighbours w (there N_uw = M_uw).
Lemma 1: X = R - R' with R,R' PSD implies tr X^+ <= tr R. Hence Phi(H) >= sum_{u in W} mu_u + Phi(H-W) for every vertex set W.
Lemma 2: D Z[S] - zz^T is PSD if Z PSD, z = Z[S,v], D >= Z_vv, D > 0. Hence for non-isolated v, S = V - N[v]: Phi(H) >= Phi(H[S]) + sum_{N[v]} mu_u + |xi_v|^2/D_v. (As in REVIEW.md, Lemma 3.)

## 2. Induction on |V(H)|. The hypothesis p_u >= d_u - c passes to induced subgraphs with P restricted.
(i) Some x has G_x >= a: delete x. tau drops by at most 1, Phi(H) >= mu_x + Phi(H-x). Done. (Isolated x with G_x < a: mu_x >= p_x^+ >= b p_x and tau does not change. Done.)
(ii) A leaf v with neighbour u: delete both; tau drops by at most 1, and G_u + G_v >= 2(1-b) sqrt(mu_u mu_v) + 2b sqrt(nu_u nu_v) >= 2(1-b)|t| + 2b|1-t| >= 2(1-b) = a as b >= 1/2. Done.
(iii) Otherwise no vertex is isolated, all d_u >= 2 and all G_u < a. (p_u < 0 also gives d_u <= c + p_u, so d_u <= c-1.) Then m_u <= G_u < a; if p_u >= 0, (1-b)p_u <= G_u < a gives p_u < 2, so d_u <= c+1; if p_u < 0, |p_u| < a/b = c/(c-1).
 For each v let T_v = sum_{N[v]} G_u + |xi_v|^2/D_v - a d_v. By Lemma 2, induction and tau(H) <= tau(H[S]) + d_v, Phi(H) - a tau(H) - b tr P >= T_v. So it is enough that **sum_v T_v >= 0**.

## 3. The averaged inequality becomes a sum over edges
sum_v T_v = sum_u [ (d_u+1) G_u - a d_u + |xi_u|^2/D_u ].
(3.1) For any kappa_u in [0,1]: |xi_u|^2/D_u >= kappa_u [ sum_{v~u} t(1-t)/D_u - m_u ].
(3.2) THREE-POINT INEQUALITY. For every u, with B = N(u), d = |B|:  R_u := sum_{v~u} [ nu_v + p_v/d - t_uv^2/D_u ] >= 0.
 Proof. J = all-ones on B, rho = mean of t on B, V = sum (t-rho)^2. tr N[B] = tr((I-J/d)N[B]) + tr((J/d)M[B]) - tr((J/d)X[B]). Lemma 2 at u (with D_u): first term >= V/D_u, second >= d rho^2/D_u;
 third: tr((J/d)X[B]) = (1/d)(sum_B p_v - 2e(B)) <= (1/d) sum_B p_v. Add: V + d rho^2 = sum t^2. QED
So for lam_u >= 0: sum_v T_v >= sum_u [...] - sum_u lam_u R_u >= sum over edges uv of
 E = G_u(1+1/d_u) + G_v(1+1/d_v) - 2a - kappa_u m_u/d_u - kappa_v m_v/d_v + t(1-t)(kappa_u/D_u + kappa_v/D_v) - lam_u(nu_v + p_v/d_u - t^2/D_u) - lam_v(nu_u + p_u/d_v - t^2/D_v).
**Multipliers:** kappa = 1/(1+theta m), lam = max(0, A0 + B0 p), with (theta,A0,B0) = (7/10, 1/5, 6/25) for c = 4 and (3/5, 19/100, 23/100) for c = 5..13; the same for all degrees.
**Edge inequality (EI).** E >= 0 for all integers 2 <= d_u,d_v <= c+1 and all states with p >= d - c, G < a at both ends, t^2 <= mu_u mu_v, (1-t)^2 <= nu_u nu_v. This finishes (iii).

## 4. (EI) near the tight point (K_c,K_c): mu = 0, nu = 1, d = c-1, t = 0. By hand.
Assume p_u,p_v <= 0, lam_u = lam_v = 0, d_u,d_v <= c-1. Write p = -1+delta, nu = 1+m-delta, X = m_u+m_v, L = delta_u+delta_v. G > 0 and 1+1/d >= c/(c-1), and (c/(c-1))b = a, kappa <= 1 give
 G(1+1/d) - a - kappa m/d >= m - a delta.   [G = m + b(1-delta); (1+1/d)G - kappa m/d - a = (1+1/d)b(1-delta) - a + m + (1-kappa)m/d; and (1+1/d)b(1-delta) >= a(1-delta) as 1-delta = |p| >= 0.]
 (4a) -a/(1-a) <= t = -T <= 0 (automatic here, since |t| <= sqrt(mu_u mu_v) and all G < a): E >= X - aL - T(1+T)(1/nu_u+1/nu_v) and nu_u nu_v >= (1+T)^2, so E >= X - aL - T(2+X-L)/(1+T) = [X - 2T - L(a(1+T)-T)]/(1+T). AM-GM on the minors: X >= 2T, L <= X - 2T; and
  0 <= a(1+T)-T <= 1 on this range. So E >= 0 (if L <= 0 the last term helps).
 (4b) 0 <= t, m_u,m_v <= r = 3/50, d_u = d_v = c-1 (so delta >= 0 by p >= d-c): then t <= r, nu <= 1+r, and nu_u+nu_v >= 2(1-t) gives L <= X+2t. E >= X - aL + t(1-t)(kappa_u/nu_u+kappa_v/nu_v) >= (1-a)X + 2t[(1-r)/((1+r)(1+theta r)) - a] >= 0.

## 5. (EI) elsewhere: certificate
Variables (p_u,m_u,p_v,m_v,t), one family for each (d_u <= d_v, sign p_u, sign p_v), p in [max(d-c,-c/(c-1)),2], m in [0,a], |t| <= a+2. A binary tree of boxes; each leaf is one of
 I: some constraint (a minor, G < a, or (mu,nu) != 0) fails on the whole box;  H: section 4 applies;
 B y1 y2: rationals y1,y2 >= 0 with F := E - y1(mu_u mu_v - t^2) - y2(nu_u nu_v - (1-t)^2) >= 0 on the whole box (so E >= 0 where the minors are >= 0), shown by a mean-value form: variables in which F is monotone
 are moved to the end point, the others expanded one after another about the midpoint.
| c | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---|---|---|---|---|---|---|---|---|---|
| B leaves | 94323 | 114967 | 145677 | 186008 | 236723 | 294432 | 355378 | 430517 | 511704 | 605448 |
| infeasible | 31052 | 45756 | 64052 | 86328 | 112717 | 144033 | 177546 | 219403 | 265507 | 325236 |
| hand | 18 | 25 | 41 | 49 | 58 | 73 | 95 | 89 | 106 | 135 |
All ten trees were accepted in full by check4.py. The root box uses m <= 4/5 for every c.
Files: cert3.cpp (generator; DUMP=file writes the tree), m4.tree, certs/m*.tree, check4.py (checker), certs/chk*.txt (its output).
Command: python3 check4.py 4 7/10 1/5 6/25 3/50 m4.tree 0 1

## 6. Consistency tests (floating point)
chkM.py: 6328 random (H,P), c = 4..9: R_u >= 0, sum T_v >= sum E (to 1e-14), E >= 0 on all edges when all G_u < a.
