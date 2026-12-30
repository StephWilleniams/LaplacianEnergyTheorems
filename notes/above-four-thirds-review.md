# Referee report on EPS.md:  LE(G) >= (4/3 + 2*10^-7) tau(G)

2026-12-29. Scripts in /home/claude/review6/: `sym6.py` (identities, exact symbolic), `const6.py` (all numerical comparisons, exact
rationals), `adv6.py` (adversarial T), `hit6.py` (true matrices steered into Case B), `relax6b.py` (SDP relaxations reaching the untested lemmas).

## 0. Verdict
**The proof is correct. I found no error and no gap.** Every step was re-derived by hand; all identities and constants pass exact checks.
Four simplifications (section 2) remove the pigeonhole step, sub-case (b4-i)/(b4-ii) with "heavy" vertices, and half of the peeling, and
allow eps = 5*10^-6, i.e. **LE(G) >= (4/3 + 10^-5) tau(G)**. That version is in section 4. Its constants are in `const6.py`, but it is my own
text and has had no second reader.

| Item | Verdict |
|---|---|
| S0-1: S => Theorem E, dbar < 1, dbar = c | correct |
| Theorem L1 (SHARP 2.1) | correct, reproved in Lemma 4 |
| 2.1 isolated vertex, 2.2 peeling, Gershgorin, constants | correct; peeling (b) is unnecessary |
| 2.3 induction frame (AV1), identity (2.3) | correct, reproved |
| (I1), (I1'), (I2), (I3) | correct |
| Lemma EDGE, Lemma PAIR | correct |
| Lemma BLOCK and (g0), (gA), (gC), (g2), (g1) | correct for any B with M_uu >= D on B |
| Section 4, types and Case A | correct |
| 5.1 budget, Lemma N, 5.2-5.4 | correct, nothing spent twice |
| Section 6, (a), (b), Lemma K | correct |
| Section 7.1-7.4, (alpha), (b1), (b2), (b3), (b4-i) | correct |
| (b4-ii) | correct but partly vacuous: heavy vertices do not exist |

## 1. Details
**S => Theorem.** The c of S is a real number, fixed during the induction. For c = dbar >= 1, P = D_G - cI has e = 0 and tr P = 0; dbar = 1 is
covered by S, dbar < 1 by L1. Restriction to an induced subgraph lowers d_u and keeps p_u, so P_c is preserved.
**Peeling.** RHS(H) - RHS(H-x) <= a + beta p_x - gamma e_x + gamma d_x. The condition at p+ is affine in gamma, so gamma = 0 and gamma = eps' cover
all c >= 1. (b) is not needed: for p_u < 0, |p_u| + d_u <= |p_u| + c + p_u = c, so Gershgorin holds anyway, and p- is used nowhere else.
**Who is an outside neighbour.** S = V - N[v], so for x in S: X_xv = 0 and N_xv = M_xv = xi_x. For x in S, x ~ u: N_ux - M_ux = 1. Both are needed
in EDGE and both hold. d_u = 1 + o_u + k_u is exact.
**Degenerate cases.** D > 0 because v is not isolated. mu = 0 or nu = 0: mu nu/D = min(mu,nu) still holds. N_uu = 0 forces t_u = 1 and sigma3 = 0.
S empty: xi = 0, o_u = 0. d = 1: handled by n = 0, n = 1 or type N/L. No division by mu, nu, N_uu or M_uu occurs anywhere.
**EDGE.** y^T N y = sigma3 - (1-t)^2 (D-nu)/D^2 and y'^T M y' = sigma1 - t^2 (D-mu)/D^2, so the direction uses only mu, nu <= D.
**BLOCK.** (i) is the hypothesis. (ii) uses N_uu >= (1-t_u)^2/D, true for every neighbour. (iii) uses M[B] = X[B] + N[B],
tr((I-J/n)X[B]) = (1-1/n)p + 2e(B)/n >= (1-1/n)p for p of either sign, and Lemma 2. The sign of p_u is never used.
**Case split.** N_uu >= D / (N_uu < D, t <= 0.45) / (N_uu < D, t > 0.45) is a partition. |D-1| >= 0.1 is Case A, else 0.9 < D < 1.1. In Case B: n = 0, 1, >= 2;
rho <= 0.47, (0.47, 0.53), >= 0.53. In 7.4 a neighbour outside B with negative t(1-t) is of type L with t < 0, or type N with t > 1, or t < 0 with
|t| >= 2(D-1)^+, or t < 0 with |t| < 2(D-1). Complete, no overlap.
**|xi|^2 budget.** Of |xi|^2/D: 2/3 (as part of (2/3)s/D) sits inside the br_u; of the remaining 1/3, one half pays the edge terms and one half goes, with
(nu-mu)^+/3, into (5.2). D/3 is used once, in G_B (or in n = 0). For n >= 2 type-B edge costs are paid by the crude bound, so only type N draws on the first half.
For n = 1 the type-B edge term is paid twice over on purpose (factor 2 gamma <= budget (d+1) <= 2d). sigma: 1/3 available, 1/6 spent, 1/6 kept.
**Section 6(b).** gamma(p_u + c - 1) >= eps' min(1, p_u) >= 0.937 eps' for c >= 1: right direction. Each common neighbour w is charged gamma once, and its own R_w is used
for that and for eps(1+2p_w)^+ only.
**Lemma K.** Correct. M_wu = N_wu - 1 and M_wv = -t_w give 1 + t_w = N_wu - e_w^T M(e_u + e_v). Huge margin: an SDP relaxation (3 vertices, MN = 0 dropped)
gives min R_w = 0.998 when R_B <= 0.001, against the 0.002 claimed.
**(b4-ii).** Type B has M_uu = p_u + N_uu < 2.2 + 1.1 = 3.3 < 4, so h = 0 always and the case is a contradiction (t_u > 0.88 for all u in B, but rho < 0.53).
The author's count is valid but empty; this is why no test ever reached it.

**Constants (`const6.py`, exact, 0 failures).** 2.87 > 2.8: the left side is 2.8721 at the worst D (1.082). 0.097 < 0.906: true.
5.52 < 9.37: true. C1 = 41.8 eps < 8*10^-6; (b4-i) gives 8.67*10^-6, the tightest constant in the paper.

**Numerics (evidence only).**
* `adv6.py`, 16288 optimiser runs (K_n, K_{m,m}, stars, cliques with pendants/hubs, paths, cycles, random graphs; c from 1 to 200; every minimiser of D including ties;
  p <= 2.1), plus a scan of K_n with P = tI up to n = 60 and c = 1000.
  Minimum T = 15 eps at eps = 10^-7, 5*10^-6 and 2*10^-3, at a K_2-type vertex pair with p = 1: exactly the exact value 2 eps' - 5 eps for K_2, P = I. No negative value.
* At eps = 10^-2, eps' = 10^-1 the step FAILS: C_6, P = I, c = 1 has T = -0.0419. This does not touch the theorem, but it bounds what this choice (eps' = 10 eps) can reach.
* `relax6b.py` (grid of SDPs, no solver failures): (b2) min R/def = 0.048 (claim 0.004); (b3) 0.303 (claim 0.22); bad w with some t_u <= 0.88:
  sigma1+sigma3 >= 0.0043 (claim 0.002); with t_u <= 0.53: >= 0.026 (section 4 needs 1/80 = 0.0125).
  (An earlier script `relax6.py` with a free-form optimiser diverged on three of its five problems; ignore those rows.)
* `hit6.py`: 13363 true instances with n >= 2 in Case B (6637 with 0.47 < rho < 0.53), 90111 bad neighbours: (7.0)/n >= 0.075. No violation.
  Still NOT reached by true matrices: Lemma K (only 2 instances of 6(b), without a type-N common neighbour) and bad w together with small sigma.

## 2. Simplifications
1. Drop peeling (b) and p-.
2. In 7.4 replace the pigeonhole by a direct charge: use only lambda = 1/250 of (s/D - D) and show that each w outside B retains at least lambda def_w/D.
3. For bad w, one vertex u in B with t_u <= rho suffices, and M_uu < 3.2 always. No heavy vertices, no counting; threshold 1/80 instead of 0.002.
4. Split at n = 40 and rho = 4/5 instead of n = 80 and rho = 0.9.
I did not find a proof that avoids Lemmas EDGE and PAIR. A bad w (t_w near 1 - D, clique-like) has slack only quadratic in D - 1 but a linear deficit, so a one-neighbour estimate cannot work.

## 3. Not checked
* Section 4 has been checked by me and by `const6.py` only. No Lean here.
* REVIEW.md section 2 was taken as given (I re-read it and saw no problem). The rest of SHARP.md was not refereed.
* Sharpness, optimisation of eps, novelty and literature.

## 4. Clean self-contained proof, with a better constant

**Theorem.** LE(G) >= (4/3 + 1/100000) tau(G) for every finite simple graph G.

**Constants.** eps = 1/200000, eps' = 10 eps = 1/20000, a = 2/3 + eps, beta = 2/3 + 2 eps; c >= 1 real, gamma = eps'/c.
C0 = 181/10^6, C1 = 202/10^6, eta = 1/4000, lambda = 1/250. For real x: x^+ = max(x,0).

**Notation.** H finite simple graph, A adjacency matrix, d_u degree, tau vertex cover number, P = diag(p_u), X = P - A = M - N with M = X^+, N = X^-
(PSD, MN = 0), Phi = tr M, D_u = max(M_uu, N_uu). (H,P) in P_c means e_u := p_u - d_u + c >= 0 for all u.

### Part I. General lemmas
**Lemma 1.** If X = R - R', R and R' PSD, then tr X^+ <= tr R. (Project onto the range of M.) In particular Phi >= M_xx + tr(X[V-x])^+ for each vertex x.
**Lemma 2.** Z PSD, v not in S, z = Z[S,v], D > 0, D >= Z_vv: then D Z[S] - z z^T is PSD. (Cauchy-Schwarz.)
**Lemma 3.** v not isolated, S = V - N[v], xi = M[S,v], D = D_v. Then D > 0 and Phi >= tr(X[S])^+ + sum_{N[v]} M_uu + |xi|^2/D.
Proof. X[S] = (M[S] - xi xi^T/D) - (N[S] - xi xi^T/D), as N[S,v] = xi; use Lemmas 2 and 1. D = 0 would make row v of X zero. QED
**Lemma 4.** If the mean degree dbar < 1 then LE(G) >= 2 tau(G).
Proof. Let H_i be a component with n_i >= 2 vertices, T a spanning tree. tr L_T = 2(n_i - 1) is spread over n_i - 1 eigenvalues besides 0, so the k <= n_i - 1 largest sum to
>= 2k; L_{H_i} - L_T is PSD, so the same holds for L_{H_i} (Ky Fan). With k = tau(H_i) <= n_i - 1, summing over i, tau(G) eigenvalues of L_G have sum >= 2 tau(G).
LE(G) = 2 tr(L - dbar I)^+ >= 2(2 tau - dbar tau) >= 2 tau. QED

**Theorem S.** For c >= 1 and (H,P) in P_c: Phi(P) >= a tau(H) + beta tr P - gamma sum_u e_u =: RHS(H).
**S implies the Theorem.** dbar < 1: Lemma 4. Otherwise c = dbar, P = D_G - cI: e = 0, tr P = 0, X = L - cI, LE(G) = 2 Phi >= 2a tau. QED

### Part II. Induction frame (induction on the number of vertices, c fixed)
**Lemma 5 (isolated vertex).** If u is isolated and S holds for H - u, then S holds for H.
Proof. M_uu >= p_u^+ >= beta p_u - gamma e_u (for p_u >= 0 since 0 <= beta <= 1; for p_u < 0 the right side is <= 0). Lemma 1. QED
**Lemma 6 (peeling).** If p_x >= 21/10 for some x and S holds for H - x, then S holds for H.
Proof. e_w rises by 1 at the d_x neighbours of x; tau(H) <= tau(H-x) + 1; M_xx >= p_x; d_x <= c + p_x. So
Phi - RHS(H) >= p_x(1 - beta - gamma) - a - eps' >= (21/10)(1/3 - 12 eps) - 2/3 - 11 eps > 0. QED
From here on: **(R) no isolated vertex, and p_u < 21/10 for all u.**
**Lemma 7.** Under (R): d_u < c + 21/10, and 0 <= M, N <= Lambda I with Lambda = c + 21/5. Hence gamma d_u <= (31/10) eps', gamma Lambda <= (26/5) eps'.
Proof. d_u <= c + p_u. |p_u| + d_u <= c if p_u < 0 and <= c + 2p_u if p_u >= 0. Gershgorin. QED
**Set-up.** Let v minimise D_u; D = D_v, d = d_v >= 1, S, xi as above, mu = M_vv, nu = N_vv. For u ~ v:
 t_u = -M_uv (so N_uv = 1 - t_u), o_u = |N(u) cap S|, k_u = |N(u) cap N(v)|, d_u = 1 + o_u + k_u,
 sigma1_u = M_uu - t_u^2/D, sigma3_u = N_uu - (1-t_u)^2/D (both >= 0 by Lemma 2), br_u = M_uu - (2/3)(1 + p_u) + (2/3)t_u(1-t_u)/D,
 s = sum_{u~v} t_u(1-t_u) = mu nu + |xi|^2 (from (MN)_vv = 0). Minimality: max(M_uu, N_uu) >= D.
**Lemma 8 (the step).** If S holds for H[S], then Phi - RHS(H) >= T, where
 T = T0 - 2 eps p_v + gamma e_v + sum_{u~v} [ -eps(1 + 2p_u) + gamma e_u - gamma o_u ],  T0 = sum_{N[v]} (M_uu - (2/3)p_u) + |xi|^2/D - (2/3)d.
Proof. In H[S] the slack e_w becomes e_w + |N(w) cap N(v)|, total increase sum_{u~v} o_u; tau(H) <= tau(H[S]) + d; Lemma 3. QED
**So Theorem S follows from T >= 0 under (R).**

### Part III. Local lemmas (hypotheses: set-up above)
**Lemma 9.** T0 = D/3 + (nu-mu)^+/3 + |xi|^2/(3D) + sum_{u~v} br_u, and |xi|^2/D + (nu-mu)^+ >= s/D - D.
**Lemma 10.** For u ~ v:
 (i) br_u = (M_uu - D)/3 + (D-1)^2/(3D) + (1 - 2t_u)/(3D) + (2/3)sigma3_u;
 (ii) br_u = (D-1)^2/(3D) + (sigma1_u + sigma3_u)/3 + (N_uu - D)/3.
Proofs of 9, 10: substitution of p_u = M_uu - N_uu, |xi|^2 = s - mu nu, mu nu/D = min(mu,nu).
**Lemma 11 (EDGE; uses Lemma 7).** o_u <= (3/D^2) sum_{x in S, x~u} xi_x^2 + 3 Lambda (sigma1_u + sigma3_u).
Proof. y = e_u - ((1-t_u)/D)e_v, y' = e_u + (t_u/D)e_v satisfy y^T N y <= sigma3_u, y'^T M y' <= sigma1_u. For x in S, x ~ u: 1 = N_ux - M_ux = xi_x/D + (Ny)_x - (My')_x,
so 1 <= 3(xi_x^2/D^2 + (Ny)_x^2 + (My')_x^2). Sum, with |Ny|^2 <= Lambda y^T N y and |My'|^2 <= Lambda y'^T M y'. QED
**Lemma 12 (PAIR).** For distinct u, w ~ v: X_uw = (t_u + t_w - 1)/D + theta, theta^2 <= (M_uu + N_uu)(sigma1_w + sigma3_w).
Proof. With y, y' built from w: N_uw = (1-t_u)(1-t_w)/D + e_u^T N y, M_uw = t_u t_w/D + e_u^T M y'. |theta| <= sqrt(M_uu sigma1_w) + sqrt(N_uu sigma3_w); Cauchy-Schwarz. QED
**Lemma 13 (BLOCK).** B a set of n >= 1 neighbours of v with M_uu >= D on B; rho, V mean and total square deviation of t on B; G_B = D/3 + sum_B br_u. Then
 (g0) G_B >= [n(D-1)^2 + (rho-1)^2]/(3D);
 (gA) G_B >= n[D/3 + (2/3)(1-rho)/D - 2/3];
 (g2) n = 2: G_B >= D/3 - 4/3 + (2 + 2rho^2)/(3D);
 (gC) n >= 3: G_B >= D/3 + n(n-3)D/(3(n-1)) - 2n/3 + (2n/3)(rho + rho^2/(n-1))/D;
 (g1) n = 1, B = {u}: G_B = [(D-1)^2 + (1-t_u)^2]/(3D) + (2/3)sigma3_u + (1/3)sigma1_u.
Proof. With Sigma = sum_B M_uu, p = sum_B p_u: Sigma >= nD; Sigma >= p + [n(1-rho)^2 + V]/D; Sigma >= (1-1/n)p + [n rho^2 + V]/D (split M[B] by J/n and I - J/n,
M[B] = X[B] + N[B], tr((I-J/n)X[B]) >= (1-1/n)p, Lemma 2). Take these with weights ((n-1)/(3n), (n+1)/(3n), 1/3); (1/3, 2/3, 0); (0, 1/3, 2/3); ((n-3)/(3(n-1)), 0, 2n/(3(n-1)))
in G_B = D/3 + Sigma - (2/3)(n + p) + (2/3)[n rho(1-rho) - V]/D. The p-terms cancel; V has coefficient >= 0. (g1): Lemma 10(i). QED

**Types.** N: N_uu >= D. L: N_uu < D, t_u <= 9/20. B: N_uu < D, t_u > 9/20. For L and B: M_uu >= D, p_u > 0, |1 - t_u| < D, and M_uu = p_u + N_uu < 21/10 + D.
Always o_u < c + 21/10, so eps(1 + 2p_u) + gamma o_u <= C0 for each u ~ v, and 2 eps p_v <= C1 - C0.

**Lemma 14 (Case A).** If |D-1| >= 1/10 then T > 0.
Proof. (D-1)^2/(3D) >= 3/1000. By Lemmas 9, 10(ii) (type N) and (g0) (types L and B together) T0 >= 3d/1000, and T >= T0 - d C1. QED

**From here 9/10 < D < 11/10.** For type N put R_u = (D-1)^2/(3D) + (sigma1_u + sigma3_u)/6 + (N_uu - D)/3 >= 0.
**Lemma 15 (N).** If u has type N and R_u < 1/500, then |t_u| < 0.094, M_uu < 0.022, N_uu < D + 0.006, p_u < -0.89.
Proof. N_uu - D < 0.006, sigma1 + sigma3 < 0.012, (D-1)^2 < 0.0066, |D-1| < 0.082. (1-t)^2 = D(N_uu - sigma3) lies in (D^2 - 0.012D, D^2 + 0.006D), so |1-t| lies in (D - 0.012, D + 0.003).
If t > 1: p_u >= (D + 0.988)^2/D - D - 0.006 > 1.97 + 0.9 = 2.87 > 21/10, excluded. So t < 1, |t| < 0.082 + 0.012, M_uu = sigma1 + t^2/D < 0.022, p_u < 0.022 - 0.918. QED
Hence always R_u >= 2 eps(1 + 2p_u)^+ (either p_u < -1/2 or R_u >= 1/500 > 10.4 eps).
**Lemma 16 (accounting).** Let B be the set of type-B neighbours, n = |B|; r_u = R_u/2 (type N), r_u = br_u/2 (type L), Rest = sum of r_u over u ~ v outside B. Then r_u >= 0, r_u >= (1-2t_u)/(6D) >= 3/200 for type L, and
 n = 0: T >= D/3 - 2 eps p_v^+ + Rest > 0;
 n = 1: T >= G_B - (sigma1_u + sigma3_u)/6 - 2 eps p_v^+ - eps(1 + 2p_u) + gamma(e_u + o_u) + Rest;
 n >= 2: T >= G_B + (1/6)(s/D - D)^+ + Rest - n C1.
Proof. Apply Lemma 11 with factor gamma to each type-N neighbour and, if n = 1, factor 2 gamma to the type-B one. The xi-part is <= 3 gamma(d+1)|xi|^2/D^2 <= 6 gamma d |xi|^2/D^2 <= |xi|^2/(6D),
since 36 gamma d <= 36(31/10)eps' < 9/10. The sigma-parts are <= (sigma1 + sigma3)/6, since 6 gamma Lambda <= 6(26/5)eps' < 1/6. The other |xi|^2/(6D) and (nu-mu)^+/3 give (1/6)(s/D - D)^+ (Lemma 9).
Type N pays eps(1+2p_u)^+ from R_u/2 (Lemma 15). Type L: br_u >= (1-2t_u)/(3D) >= 3/100 >= 2 C0 (Lemma 10(i)). Type B, n >= 2: cost C0 each. QED

**Lemma 17 (n = 1).** T > 0.
Proof. B = {u}. e_u + o_u = p_u + c - 1 - k_u. With R_B = [(D-1)^2 + (1-t_u)^2]/(3D) + sigma3_u/2 + sigma1_u/6:
 T >= R_B - 2 eps p_v^+ - eps(1 + 2p_u) + gamma(p_u + c - 1) - gamma k_u + Rest.
(a) R_B >= 1/1000: the negative terms total at most (4.2 + 5.2 + 31) eps = 40.4 eps < 1/1000.
(b) R_B < 1/1000: |D-1|, |1-t_u| < 0.0575; sigma1_u < 0.006; N_uu < 0.005; 0.937 < p_u < 1.2; p_v^+ <= D < 1.06. Gain gamma(p_u + c - 1) >= 0.937 eps' = 9.37 eps; costs 2 eps p_v^+ + eps(1+2p_u) < 5.52 eps.
The k_u common neighbours w of u and v have type L or N and cost gamma <= 10 eps each. Type L: r_w >= 3/200. Type N: **R_w >= 1/500**, which covers eps(1+2p_w)^+ + gamma <= 15.2 eps.
Suppose R_w < 1/500. X_wu = X_wv = -1 gives 1 + t_w = N_wu - e_w^T M(e_u + e_v), so |1 + t_w| <= sqrt(N_ww N_uu) + sqrt(M_ww Q), Q = M_uu + mu - 2t_u <= sigma1_u + (t_u - D)^2/D < 0.021.
Lemma 15: 0.906 < |1 + t_w| < sqrt(1.11*0.005) + sqrt(0.022*0.021) < 0.097. Contradiction. QED

**Lemma 18 (deficits).** Let w ~ v be outside B, def_w = (t_w(1-t_w))^- > 0. Then r_w >= lambda def_w/D, except possibly when w is *bad*: type N, D > 1, -2(D-1) < t_w < 0. If w is bad and
sigma1_w + sigma3_w >= 1/80, the bound also holds.
Proof. lambda/D < 1/225.
 Type L: t_w < 0, |t_w| < D - 1 < 1/10, def < 0.11, r_w >= 1/(6D) > 0.15.
 Type N, t > 1: sigma3 = N_ww - (t-1)^2/D. If t <= 1.8, sigma3 >= D - 0.64/D > 0.18. If t > 1.8, N_ww = M_ww - p_w > t^2/D - 2.1 and sigma3 > (2t-1)/D - 2.1 > 0.18. So R_w > 0.03. If t <= 2: def <= 2 and
 r_w > 0.015 > 2/225. If t > 2: R_w >= (N_ww - D)/3 > (t^2/1.1 - 3.2)/3 > 0.036 t^2, r_w > 0.018 t^2 > def/225.
 Type N, t = -x, x >= 2(D-1)^+, x > 0: N_ww >= (1+x)^2/D, so R_w >= ((1+x)^2 - D^2)/(3D). If D <= 1 this is >= x(2+x)/3 >= def/3. If D > 1, D <= 1 + x/2 and R_w >= (3/4)(x + x^2)/3.3 > 0.22 def.
 Bad: def < 0.2*1.2 = 0.24 and D > 1, so lambda def/D < 0.00096 < (1/80)/12 <= r_w. QED
**Lemma 19 (bad vertices).** If w is bad and some u in B has t_u < 53/100, then sigma1_w + sigma3_w >= 1/80.
Proof. Otherwise Lemma 12 with M_uu + N_uu < (2.1 + 1.1) + 1.1 = 4.3 gives |theta| < 0.232. Since t_u > 0.45, t_w > -0.2, D > 1: X_uw > -0.75 - 0.232 > -1, so X_uw = 0 (it is 0 or -1),
and t_u = 1 - t_w - D theta > 1 - 1.1*0.232 > 0.74. Contradiction. QED

**Lemma 20 (n >= 2).** G_B + (1/6)(s/D - D)^+ + Rest >= eta n. Since eta > C1, T > 0.
Proof. (i) n < 40, rho <= 4/5: (g0) gives (1/25)/3.3 > 0.012 > 40 eta.
(ii) n = 2, rho > 4/5: (g2) gives >= D/3 + 3.28/(3D) - 4/3, decreasing for D < 1.1, hence > 0.027.
(iii) 3 <= n < 40, rho > 4/5: (gC) with D >= 0.9 in the terms increasing in D and D <= 1.1 in the last gives G_B/n >= 0.118 + 0.3/n - 0.2122/(n-1) > 1/10.
(iv) n >= 40, rho <= 47/100: (gA) and AM-GM give G_B >= n(2/3)(sqrt(1.06) - 1) > 0.0197 n.
(v) n >= 40, rho >= 53/100: (gC) gives G_B >= 0.0197 n - 2D/3 + (2/3)(0.53)^2/D >= 0.0197 n - 0.564 > 0.005 n.
(vi) n >= 40, 47/100 < rho < 53/100. On [0.45, 2.1], t(1-t) >= 0.2475 - 1.55(t - 0.45) (concavity), so sum_B t_u(1-t_u) > 0.12 n and s >= 0.12 n - sum_{w outside B} def_w.
Some u in B has t_u <= rho < 0.53, so by Lemmas 18, 19 every w outside B with def_w > 0 has r_w >= lambda def_w/D. As lambda <= 1/6,
 (1/6)(s/D - D)^+ + Rest >= lambda(0.12 n/D - D) >= lambda n (0.12/1.1 - 1.1/40) > 0.00032 n > eta n. QED

**Conclusion.** v always exists under (R); Lemmas 14, 16 (n = 0), 17, 20 give T >= 0. With Lemmas 5, 6, 8 the induction proves Theorem S, hence the Theorem. QED

### Notes for Lean
* The base case and every use of tau are as in the existing 4/3 formalisation. New spectral input: only |Ny|^2 <= Lambda y^T N y (N^2 <= Lambda N). Lambda I - X and Lambda I + X are diagonally dominant by Lemma 7;
  M, N <= Lambda I follow by testing on eigenvectors.
* Lemmas 9, 10, 13, 15, 18 are scalar statements (`field_simp; ring`, `nlinarith`). Avoid square roots: (iv) is equivalent to D^2 - 2.0591 D + 1.06 > 0 (discriminant < 0); in Lemma 17 use (x+y)^2 <= 2x^2 + 2y^2
  (0.0111 + 0.000924 < 0.906^2); Lemma 12 is already stated for theta^2.
* Lemma 4 (Ky Fan) is a separate small task. State constants as rationals: 0.0575 = 23/400, 0.082 = 41/500, 0.094 = 47/500, 0.232 = 29/125, 0.0197 = 197/10000.
