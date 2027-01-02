# CD3: best constant lambda* in LE(G) >= lambda* tau(G)

Session of 2026-12-29 (two agents; the first was stopped after 15 minutes, this file is by the second).
**Everything marked NEW below is unrefereed and was produced in about 75 minutes. An independent reviewer should check it line by line.**
Working directory `/home/claude/cd3/`. Nothing was posted, pushed or sent.

## 0. Status in one page

**Headline (NEW, UNREFEREED, CONDITIONAL): Theorem C (section 7) proves T_v >= 0 at every local minimiser of a, for
every graph, every degree, every sign pattern with p_u >= -1. Together with the earlier (unrefereed) Theorem A this gives
Conjecture CD in full, hence LE(G), QE(G) >= (4/3) tau(G) for all graphs, i.e. 4/3 <= lambda* <= 8/5.**
Until the reviewer has checked (i) section 7 of this file, (ii) the 40-line exact branch-and-bound `gnx.py`, and
(iii) Theorem A / Lemma B / Lemma 1 of the earlier session (which rest on the refereed step (C1)), the only
refereed-status bound remains **12/11 <= lambda* <= 8/5**. Nothing here bears on sharpness (whether lambda* = 8/5).

NEW results, in order of the file (each self-contained below):

* **Theorem R (section 2), one-parameter reformulation.** lambda <= lambda* iff for every c > 0 there is a real kappa with
  ||L_H - cI||_* + kappa * sum_{v in H}(d_v - c) >= lambda * tau(H) for all graphs H. Complete proof. kappa in (-1, 1].
  Depends on nothing unrefereed.
* **Corollary R9.** If lambda* = 8/5 then kappa(9) = -19/45 is forced, i.e. the single-graph inequality
  (I9) sum_i |mu_i(H) - 9| >= (8/5) tau(H) + (19/45)(2 m_H - 9 n_H) holds for every graph H, with equality for K_9 and
  GQ(2,4); a violator of (I9) would give lambda* < 8/5. (I9) holds on the 2703-graph catalogue (evidence; next slack 3.6).
* **Theorem B (section 3).** The special case of Theorem C with all relevant p >= 0, proved first and kept because its
  proof is shorter: hand proof for d >= 5, exact rational branch and bound (`rdx.py`) for d = 3, 4.
  Corollary B: CD for all W >= 0; LE = QE >= (4/3) tau for regular graphs. Superseded by Theorem C if that survives review.
* **Lemma N' and Theorem C (section 7).** General signs. Hand proof except for positive blocks of size 2, 3, 4, which are
  an exact rational branch and bound over a compact 3-dimensional box (`gnx.py`, about 1000 boxes each).
* Section 4 records what failed and the numerical route that led to Theorem C (4.2 is now superseded by section 7).

Numerical cross-checks of the whole chain (EVIDENCE): 18013 local a-minimisers on random graphs with mixed-sign P: no
violation of any step (`chk2.py`); Lemma 1 of Theorem A and the formula (F1) on 3000 random graphs (`chk3.py`); CD(ii)
itself by convex minimisation over P on all 202 graphs with an edge on <= 6 vertices: minimum slack 0.000000 (`chk3.py`).

## 1. Numerics inherited from the first agent, and exactly what they cover (EVIDENCE ONLY)

Files: `one.py`, `cls.py`, `k2a.out`, `k3a.out`, `cat.py`, `cat.pkl`, `lp.py`, `ls.py`, `ls10.out`, `ls13.out`.

1. `one.py`: LB_loc under the ansatz "N(v) independent, all d neighbours identical (m_u = -t, p_u = p)", closed form
   LB = c(mu-nu) + s/D - (2/3)d(1+p) + max((d-1)p^+ + E, d(D - p^-)), E = max(d t^2/mu, p + d(1-t)^2/nu), s = d t(1-t),
   minimised by 300 Nelder-Mead starts per d. Minima: d=2 0.103; d=3 0.0915 (mu~nu~0.85, m=-0.596, p_u=0.66);
   d=4 0.0555 (mu=nu=0.98, m=-0.6, p_u=0.82); d=6 0.108; d=10 0.45; d=30 2.05.
   Coverage: 4 real parameters per d; **independent neighbourhood only; one class only.**
2. `cls.py` (k2a.out, k3a.out): N(v) independent, k = 2 or 3 classes with class sizes d_i, the true SDP inner problem
   (CLARABEL), all sign patterns of the class p's, only 5 Nelder-Mead starts (600 evaluations) per size vector.
   Lowest: 0.0567 at sizes (1,3) (d=4). Sizes covered: k=2: (1,2),(2,2),(1,3),(2,3),(1,4),(3,3),(2,4),(1,5),(1,1);
   k=3: (1,1,1),(1,1,2),(1,2,2),(1,1,3). All minimisers had all p_u > 0. **Independent neighbourhood only; very few starts.**
3. `cat.pkl`: 2702 connected graphs, 2 <= n <= 64 (all connected atlas graphs n <= 7; K_n n<40; cycles; complete
   multipartite; complete bipartite; Kneser; Johnson; Paley q<=41; lattice; hypercubes; named cubic graphs; Clebsch;
   Shrikhande; GQ(2,4); circulants n<=24 with <=3 jumps; complements, line graphs, 2- and 3-fold blow-ups, joins of small
   atlas graphs with K_r / empty graphs). Entries (name, n, m, tau, Laplacian spectrum); tau by exact branch and bound.
   K_1 is not in the catalogue.
4. `lp.py` (rerun by me, output `lp.out`): for each c in {a/b : 1<=b<=6, a<40b} the best mixture of at most two catalogue
   graphs with average degree c (this is the full LP optimum over the catalogue, see Proposition R2 below).
   Result: **minimum 1.60000 at c = 9 (K_9 with GQ24, weights 27:9), and nowhere else below 1.68.** Next: c=53/6 1.6825
   (same pair), c=5 1.7333 (atlas52 + Circ20_2-5-6), c=4 1.7391 (atlas18 + Clebsch), c=18 1.7705, c=16 1.7778.
   Integer c from 1 to 30: all values between 1.60 (c=9) and 2.0; full table in lp.out.
5. `ls.py`: simulated annealing over graphs on n vertices; score = best two-type mixture with K_r (r<=40) or a connected
   atlas graph on 3..6 vertices. Only ls10.out (n=10, best 1.921, graph6 `ICL]RfohO` with K_4) and ls13.out (n=13, best
   1.948) exist; each ran a few minutes. **Barely started; no graph near 1.6 found.**

## 2. Task 2: the one-parameter reformulation (NEW, proved; depends on nothing unrefereed)

Conventions. Graphs are finite, simple, with at least one vertex; isolated vertices allowed. For a graph H:
n_H, m_H, tau_H = n_H - alpha(H), Laplacian eigenvalues mu_1..mu_n, dbar_H = 2m_H/n_H,
f_H(c) := ||L_H - cI||_* = sum_i |mu_i - c|,  g_H(c) := sum_v (d_v - c) = 2m_H - c n_H = tr(L_H - cI).
LE(H) = f_H(dbar_H). lambda* := inf{ LE(G)/tau(G) : tau(G) >= 1 }.
(R0) n, m, tau, f(c), g(c) are additive over disjoint unions (the Laplacian spectrum of a union is the union of spectra;
alpha is additive). f_H and g_H are continuous in c. f_H(c) >= |g_H(c)| (trace norm >= |trace|).
phi_H(c) := f_H(c) - lambda tau_H (lambda understood).

Call (c, lambda) **admissible** if there is kappa in R with
  (A)  f_H(c) + kappa g_H(c) >= lambda tau_H  for every graph H.
By (R0), (A) for connected H implies (A) for all H, so "every graph" may be replaced by "every connected graph".

**Theorem R.** Let lambda > 0.
(a) If (dbar_G, lambda) is admissible then LE(G) >= lambda tau(G).
(b) If lambda <= lambda*, then (c, lambda) is admissible for every real c > 0 (also c = 0, trivially).
Hence: lambda <= lambda*  <=>  (c, lambda) is admissible for every c > 0  <=>  for every rational c > 0.
(c) For c > 0 any kappa satisfying (A) has -1 < kappa <= 1. More precisely kappa <= 1 - lambda(n-1)/(n(1+theta)) where
n = floor(c) >= 1, theta = c - n; in particular kappa < 0 whenever c is an integer > lambda/(lambda - 1)
(so for every integer c >= 13, using lambda* >= 12/11, when lambda = lambda*).
(d) For fixed c the set of kappa satisfying (A) is a closed interval, and Lambda(c) := sup{lambda : (c,lambda) admissible}
is attained. lambda* = inf_{c>0} Lambda(c) = inf over rational c > 0 of Lambda(c).

Proof.
(a) Apply (A) to H = G with c = dbar_G: g_G(c) = 0, so LE(G) = f_G(c) >= lambda tau(G).

Pairwise criterion. Fix c > 0 and lambda. Split graphs by the sign of g_H(c). (A) for H reads:
 g_H = 0: phi_H >= 0;  g_H > 0: kappa >= -phi_H/g_H;  g_H < 0: kappa <= phi_H/|g_H|.
Both sign classes are non-empty: g_{K_1}(c) = -c < 0 and g_{K_n}(c) = n(n-1-c) > 0 for n > c+1. Therefore a real kappa
exists iff
 (P0) phi_H(c) >= 0 whenever g_H(c) = 0, and
 (P1) |g_{H'}| phi_H + g_H phi_{H'} >= 0 for every pair with g_H(c) > 0 > g_{H'}(c)
(P1 says sup of the lower bounds <= inf of the upper bounds; both sets are non-empty so both are finite, and the set of
admissible kappa is the closed interval between them. This is the first part of (d).)

(b) Let lambda <= lambda*, c > 0.
(P0): g_H(c) = 0 means dbar_H = c > 0, so H has an edge, tau_H >= 1, and phi_H(c) = LE(H) - lambda tau_H >= 0.
(P1), c rational, c = p/q: then q g_H = P and q g_{H'} = -Q with positive integers P, Q. Let G be the disjoint union of
Q copies of H and P copies of H'. By (R0) g_G(c) = (QP - PQ)/q = 0, so dbar_G = c, tau_G >= Q tau_H >= 1 (H has an edge
since g_H > 0), and LE(G) = f_G(c) = Q f_H(c) + P f_{H'}(c) >= lambda (Q tau_H + P tau_{H'}). So Q phi_H + P phi_{H'} >= 0;
dividing by q gives (P1).
(P1), c irrational: fix the pair H, H'. Take rationals c_k -> c. By continuity g_H(c_k) > 0 > g_{H'}(c_k) for large k,
so |g_{H'}(c_k)| phi_H(c_k) + g_H(c_k) phi_{H'}(c_k) >= 0 by the rational case; let k -> infinity (all four functions are
continuous in c). [Remark: for irrational c no integer mixture has average degree exactly c, since
a(2m - cn) + b(2m' - cn') = 0 with a, b > 0 would make c rational. This is why the limit is needed.]
c = 0: f_H(0) = g_H(0) = 2m_H and tau_H <= m_H, so kappa = lambda/2 - 1 works.
The equivalences: "admissible for all rational c > 0 => lambda <= lambda*" is (a), since dbar_G is a positive rational
whenever tau(G) >= 1.

(c) H = K_1: f = c, g = -c, tau = 0, so c(1 - kappa) >= 0, kappa <= 1. H = K_n with n > c+1: spectrum 0, n^(n-1), so
f = c + (n-1)(n-c), g = n(n-1-c) > 0, tau = n-1 and kappa >= [lambda(n-1) - c - (n-1)(n-c)]/(n(n-1-c)). This bound
exceeds -1 iff lambda(n-1) - c - (n-1)(n-c) > -n(n-1-c) iff lambda(n-1) > 2c, true for large n. So kappa > -1.
H = K_n with n = floor(c) >= 1, theta = c - n in [0,1): f = c + (n-1)(c-n), g = -n(1+theta) < 0, tau = n-1, so
kappa <= [n + theta + (n-1)(theta - lambda)]/(n(1+theta)) = 1 - lambda(n-1)/(n(1+theta)). For integer c (theta = 0):
kappa <= 1 - lambda(c-1)/c < 0 iff c > lambda/(lambda-1).
(d) Closed interval: shown above. Attainment: if lambda_k increases to Lambda(c) with witnesses kappa_k in [-1,1], a
subsequence converges and each inequality (A) passes to the limit. lambda* = inf Lambda(c): by (b) Lambda(c) >= lambda*
for all c > 0; by (a) LE(G)/tau(G) >= Lambda(dbar_G), so lambda* >= inf over rational c. QED

**Proposition R2 (two-type formula; this is what lp.py computes).** For c > 0,
 Lambda(c) = min( inf{ f_H(c)/tau_H : g_H(c) = 0 },
                  inf{ [|g_{H'}| f_H + g_H f_{H'}] / [|g_{H'}| tau_H + g_H tau_{H'}] : g_H(c) > 0 > g_{H'}(c) } ),
over connected H, H' (the denominators are positive). Proof: (P0), (P1) solved for lambda. QED
So Lambda(c) is the optimal value of the mixture problem with real weights and at most two connected components, and a
catalogue gives an upper bound Lambda_cat(c) >= Lambda(c) for every c. (K_1 is a legitimate partner H'; it is missing
from cat.pkl, which matters only for c < 1 or so; `k9.py` adds it.)

**Remark (same for QE).** Replace L by the signless Laplacian Q throughout; the proof is identical
(K_n has Q-spectrum 2n-2, (n-2)^(n-1), so the explicit bounds in (c) change).

**Corollary R9 (NEW).** Suppose lambda* = 8/5. Then kappa(9) = -19/45, i.e. for every graph H
 (I9)   sum_i |mu_i(H) - 9| - (19/45)(2 m_H - 9 n_H) >= (8/5) tau(H),
with equality for K_9 and for the collinearity graph of GQ(2,4). Conversely any H violating (I9) gives lambda* < 8/5.
Proof. c = 9, lambda = 8/5. K_9: f = 9, g = -9, tau = 8: 9 - 9 kappa >= 64/5, kappa <= -19/45. GQ(2,4): Laplacian spectrum
0, 9^20, 15^6, so f = 9 + 0 + 36 = 45, g = 270 - 243 = 27, tau = 27 - 6 = 21: 45 + 27 kappa >= 168/5, kappa >= -19/45. So
kappa = -19/45 is the only candidate and Theorem R(b) gives (I9). Converse: a violating H has g_H(9) != 0 or violates (P0);
pair it with K_9 or GQ(2,4) (whichever has the opposite sign of g) as in the proof of (b): the mixture has ratio < 8/5.
(The spectra and alpha = 6 of GQ(2,4) are the standard values quoted in the task; cat.pkl reproduces them numerically.) QED

Catalogue test of (I9) (`k9.py`, EVIDENCE ONLY): 0 violations among 2703 graphs (catalogue + K_1). Slack
[f - (19/45)g - (8/5)tau]: 0 for K_9 and GQ24, then 3.6 (K_10, K_{3,3,3,3}, K_{9,9}), 4.44, 6.04, 6.13 (Kneser(7,2)), ...
So on the catalogue the two extremal graphs are isolated: nothing else is close to tight at c = 9.
A direct search for violators of (I9) (minimise the slack over graphs with 9 to 30 vertices) is a much better-posed
search than ls.py and was NOT run.

**Two-type formula of the task, verified by hand.** t copies of K_c plus an N-vertex k-regular H with adjacency
eigenvalues theta_i, delta = k - c, t c = N delta (this is g = 0): f_{K_c}(c) = c, f_H(c) = sum |delta - theta_i|
= N delta + 2 sum (theta_i - delta)^+ (because sum (delta - theta_i) = N delta). So LE = 2N delta + 2 sum(theta_i - delta)^+
and tau = N delta (c-1)/c + N - alpha: LE/tau = 2[delta + (1/N) sum(theta_i - delta)^+]/[delta(c-1)/c + 1 - alpha/N]. Correct.
GQ(2,4): delta=1, sum(theta-1)^+ = 9: 2(4/3)/(5/3) = 8/5. Higman-Sims (N=100, k=22, spectrum 22, 2^77, -8^22, alpha=22
recalled from memory, not recomputed), delta=2, c=20: 2(2.2)/2.68 = 1.6418. McLaughlin / 162-vertex values not rechecked.

## 3. Task 3, nonnegative case: Theorem B (NEW)

### 3.1 Inputs (from the earlier session; all UNREFEREED unless stated)
X = P - A, M = X^+, N = X^-, a_u = 2 max(M_uu, N_uu). For a vertex v with neighbours N(v), d = |N(v)|:
mu = M_vv, nu = N_vv, D = max(mu, nu), p_v = mu - nu, m = M[N(v), v], n = N[N(v), v] = m + 1 (all-ones), Y = M[N(v)],
X_N = diag(p_u) - A[N(v)], s = -m.n.
(I1) (F1): T_v = c(p_v) + tr Y - (2/3) sum_{u~v} (1 + p_u) + s/D, c(p) = p^+/3 + (2/3)p^-. [checked here against the
     definition in Theorem A's file: T_v = sum_{N[v]}(M_uu - (2/3)p_u) + |xi|^2/D - (2/3)d and s/D = min(mu,nu) + |xi|^2/D,
     mu - (2/3)p_v - min(mu,nu) = c(p_v).]
(I2) s = mu nu + |xi_v|^2 >= mu nu (from (MN)_vv = 0).
(I3) Y >= m m^T/mu if mu > 0 (Schur complement in M >= 0); Y - X_N = N[N(v)] >= n n^T/nu if nu > 0; if nu = 0 then n = 0.
(I4) If a_u >= a_v then Y_uu >= D - p_u^-  (since max(M_uu, N_uu) = M_uu + p_u^-).
(I5) Theorem A + Lemma B (induction; uses refereed Step (C1)), Proposition C (a_v <= 1 at a global minimiser of a
     gives T_v >= 0), Theorem 1 (T_v >= 0 at every vertex of degree 2).
I1-I4 are elementary and were additionally sanity-checked numerically (`chk.py`, section 3.5).

### 3.2 Statistics and four trace bounds
Let e = (1,..,1)/sqrt(d), E = e e^T, t_u = -m_u, so n_u = 1 - t_u.
 a := |m|^2,  b := |n|^2,  rho := (1/d) sum_u t_u,  x := e.t = sqrt(d) rho,  y := e.n = sqrt(d)(1 - rho),
 V := |m|^2 - (e.m)^2 = |n|^2 - (e.n)^2 >= 0   (equal because n - m is parallel to e).
Identities: a + s = m.m - m.(m+1) = sum t_u = d rho, b + s = n.(n - m) = sum n_u = d(1 - rho). Hence
 (S)  a = d rho - s,  b = d(1-rho) - s,  x^2 = d rho^2,  V = d rho(1-rho) - s,  and 0 <= rho <= 1 when s >= 0.

**Lemma S (certificates).** Let Pi_1, Pi_2 be PSD d x d matrices and lam in R^d, lam >= 0, with Pi_1 + Pi_2 + diag(lam) = I.
Assume a_u >= a_v for u ~ v and mu, nu > 0. Then
 tr Y >= m^T Pi_1 m / mu + tr(Pi_2 X_N) + n^T Pi_2 n / nu + sum_u lam_u (D - p_u^-).
Proof. tr Y = tr(Pi_1 Y) + tr(Pi_2 Y) + sum lam_u Y_uu; tr(Pi_1 (Y - mm^T/mu)) >= 0 and
tr(Pi_2 (Y - X_N - nn^T/nu)) >= 0 as traces of products of PSD matrices (I3); and (I4). QED
(If nu = 0 the term n^T Pi_2 n/nu is read as 0; the proof is unchanged since n = 0.)

Write P := sum_{u~v} p_u and e_N := number of edges inside N(v). Four instances:
 (B1) Pi_1 = I:               tr Y >= a/mu.
 (B2) lam = 1:                tr Y >= d D - sum p_u^-.
 (B3) Pi_2 = I:               tr Y >= P + b/nu.
 (B4) Pi_1 = E, Pi_2 = I - E: tr Y >= x^2/mu + (1 - 1/d) P + 2 e_N/d + V/nu >= x^2/mu + (1 - 1/d) P + V/nu.
For (B4): tr((I - E) X_N) = P - (1/d) 1^T X_N 1 = P - (1/d)(P - 2 e_N). The graph on N(v) enters only through
2 e_N/d >= 0, which is dropped. (This works because I - E has nonpositive off-diagonal entries.)

### 3.3 Theorem B
**Theorem B.** Let G be a graph, P a real diagonal matrix, v a vertex of degree d >= 3 such that
(i) a_u >= a_v for every neighbour u; (ii) p_v >= 0 and p_u >= 0 for every neighbour u; (iii) mu = M_vv > 0.
If d >= 5 then T_v > 0. If d in {3, 4} and mu >= 1/2 then T_v > 0.

Proof. By (ii): D = mu >= nu, c(p_v) = (mu - nu)/3, all p_u^- = 0, and by (I1)
 T_v = (mu - nu)/3 + s/mu - (2/3)d - (2/3)P + tr Y,  with s >= mu nu >= 0 (I2).
Throughout, "q/nu >= q/mu for q >= 0" is used (0 < nu <= mu; if nu = 0 then b = V = 0 and the terms are absent).

Case 1: rho <= 1/2. Take (1/3)(B2) + (2/3)(B3): tr Y - (2/3)P >= d mu/3 + (2/3) b/nu >= d mu/3 + (2/3)(d(1-rho) - s)/mu by (S).
 T_v >= (mu - nu)/3 + s/(3 mu) + (d/(3mu)) [mu^2 - 2mu + 2(1 - rho)]
     >= mu/3 + (d/(3mu)) [(mu - 1)^2 + (1 - 2rho)] >= mu/3 > 0,
using s/(3mu) >= nu/3. (This case is valid for every d >= 1.)

Case 2: rho >= 1/2, d >= 5. Let k := 2d/(3(d-1)) and take the convex combination
 w_2 (B2) + (1/3)(B3) + (k/2)(B4),  w_2 := 2/3 - k/2 = (d-2)/(3(d-1)) >= 0;  weights sum to 1;
 coefficient of P: 1/3 + (k/2)(1 - 1/d) = 2/3. Hence
 tr Y - (2/3)P >= w_2 d mu + (1/3) b/nu + (k/2)(V/nu + x^2/mu) >= w_2 d mu + [(1/3) b + (k/2)(V + x^2)]/mu.
By (S), b = d(1-rho) - s and V + x^2 = a = d rho - s, and k/2 = d/(3(d-1)), so
 (1/3) b + (k/2) a = d/3 + d rho/(3(d-1)) - (1/3 + k/2) s.
Therefore
 T_v >= (mu - nu)/3 + w_2 s/mu - (2/3) d + w_2 d mu + d/(3mu) + d rho/(3(d-1) mu)      [1 - 1/3 - k/2 = w_2]
     >= mu (d-2)/(3(d-1)) - (2/3) d + d(d-2) mu/(3(d-1)) + d/(3mu) + d rho/(3(d-1)mu),
using w_2 s/mu >= w_2 nu and (mu - nu)/3 + w_2 nu = mu/3 - nu/(3(d-1)) >= mu (d-2)/(3(d-1)).
Multiply by 3(d-1)mu > 0 and put E_d := d(d-1), so (d-2)(d+1) = E_d - 2:
 3(d-1) mu T_v >= q(mu) := (E_d - 2) mu^2 - 2 E_d mu + E_d + d rho >= (E_d - 2) mu^2 - 2 E_d mu + E_d + d/2.
The last quadratic has positive leading coefficient and discriminant/4 = E_d^2 - (E_d - 2)(E_d + d/2)
= E_d (2 - d/2) + d, which is negative iff (d-1)(d/2 - 2) > 1, true for d >= 5 (d = 5: 4 * 0.5 = 2 > 1, and the left side
increases with d). So q > 0 and T_v > 0.
[With rho instead of 1/2 the same computation gives T_v > 0 whenever rho > 2(d-1)/((d-2)(d+1)); for d = 4 this is
rho > 0.6 and for d = 3 it is rho > 1 (never). So d = 3, 4 need more.]

Case 3: d in {3, 4}, mu >= 1/2. For any reals C <= tr Y, the bounds (B3), (B4) and k <= 1 (d >= 3) give, for every P,
 tr Y - (2/3)P >= (1/3) C + (2/3) b/nu   and   tr Y - (2/3)P >= (1 - k) C + k (V/nu + x^2/mu)   [k(1 - 1/d) = 2/3].
With C in {a/mu, d mu} from (B1), (B2):  T_v >= R_d(mu, nu, x, V) := (mu - nu)/3 + s/mu - (2/3)d + max(J_1, J_2, J_3, J_4),
 J_1 = d mu/3 + (2/3)(y^2 + V)/nu,           J_2 = (x^2 + V)/(3mu) + (2/3)(y^2 + V)/nu,
 J_3 = (1-k) d mu + k (V/nu + x^2/mu),        J_4 = (1-k)(x^2 + V)/mu + k (V/nu + x^2/mu),
where y = sqrt(d) - x, s = x y - V. Every term of R_d is nonincreasing in nu (numerators y^2 + V, V are >= 0), and
nu <= nu* := min(mu, s/mu) by (ii) and (I2). So T_v >= R_d(mu, nu*, x, V), a function of (mu, rho, V) on
 mu >= 1/2, 0 <= rho <= 1, 0 <= V <= d rho(1-rho)  (so V <= d/4).
For mu >= 2: R_d >= J_1 - (2/3)d >= d mu/3 - 2d/3 >= 0, and in fact T_v >= (mu-nu)/3 + s/mu + (that) > 0 unless
mu = 2, nu = mu, s = 0, impossible since s >= mu nu. For mu in [1/2, 2]: `rdx.py` certifies R_d(mu, nu*, x, V) >= 10^-6
for d = 3 and d = 4 by branch and bound in exact rational arithmetic (python Fractions, variables mu, rho, V; 653 boxes
for d = 3, 1127 for d = 4; also d = 5: 1645 boxes, as a cross-check of Case 2). On a box [mu_l, mu_h] x [rho_l, rho_h] x
[V_l, V_h] the lower bound used is
 mu_l/3 - nu_h/3 + max(s_l, 0)/mu_h - (2/3)d + max_i J_i^low,  nu_h = min(mu_h, s_h/mu_l),
 s_h = max_box d rho(1-rho) - V_l, s_l = min_box d rho(1-rho) - V_h, x^2 >= d rho_l^2, y^2 >= d(1 - rho_h)^2,
 each J_i^low obtained by inserting these one-sided bounds; boxes with s_h < 0 are infeasible and discarded.
The true minima (Nelder-Mead, evidence) are 0.0910 (d = 3), 0.0550 (d = 4), 0.0612 (d = 5), matching one.py. QED

**What the reviewer should check in Case 3:** the code `rdx.py` (40 lines) against the displayed box bound; that every
replaced quantity is replaced in the safe direction; the treatment of nu_h = 0.

### 3.4 Corollary B (conditional on (I5))
**Corollary B.** For every graph G and every real diagonal P with all p_u >= 0:
 tr(P - A)^+ >= (2/3) tau(G) + (2/3) tr P;  equivalently ||A - W||_* >= (4/3) tau(G) + (1/3) tr W for all diagonal W >= 0.
Proof. Run the induction of Theorem A inside the class {(G, P) : P >= 0}, which is closed under deleting vertices and
restricting P. Lemma B's reductions stay in the class (p_u >= 2 is peeled; p_u <= -1 does not occur; isolated vertices and
leaves are removed; components are treated separately). So G is connected with minimum degree >= 2 and P in [0,2)^V.
Let v minimise a over V. If a_v <= 1: T_v >= 0 by Proposition C. Otherwise mu = D > 1/2 (D = mu because p_v >= 0), and
T_v >= 0 by Theorem 1 if d_v = 2 and by Theorem B if d_v >= 3. Then Lemma 1 of Theorem A's file and the induction
hypothesis for G[V \ N[v]] (P restricted, still >= 0) and tau(G) <= tau(G - N[v]) + d_v give the claim.
||A - W||_* = 2 tr(W - A)^+ - tr W. QED

Consequences (same conditional status).
* W = 0: adjacency energy E(G) >= (4/3) tau(G) for every graph. [Not checked against the literature; known results of
  the type E >= 2 tau - 2 c(G) or E >= 2 * matching number may or may not already imply it.]
* k-regular G: L - dbar I = -A and Q - dbar I = A, so **LE(G) = QE(G) = E(G) >= (4/3) tau(G) for regular graphs.**
* General G with minimum degree delta: W = D - delta I >= 0 gives ||L - delta I||_* >= (4/3)tau + (1/3)(2m - n delta), and
  | ||L - dbar I||_* - ||L - delta I||_* | <= n(dbar - delta) = 2m - n delta, so LE >= (4/3) tau - (2/3)(2m - n delta).
  Weak unless G is nearly regular.
* Graph classes: Theorem B alone covers every degree d >= 3, so no degree restriction appears; the restriction is on the
  SIGN of W. If only d >= 5 (hand proof) were accepted and not the computer part, one would get Corollary B for graphs
  in which the chosen minimiser never has degree 3 or 4, which is not a natural class; d = 3, 4 are needed.

### 3.5 Numerical sanity check of the chain (EVIDENCE)
`chk.py 1 6000`: 6000 random graphs G(n,p), n in 5..12, three kinds of random P >= 0; every vertex of degree >= 3 that is
a local minimiser of a with mu > 1/2: 8214 cases, (B1)-(B4) never violated, min(T_v - R_d) = 0.0065 >= 0,
min R_d = 0.152, min T_v = 0.245. `tv.py 6 6 0`: all 76 connected graphs with min degree >= 2 on <= 6 vertices, P in (-1,2)^V
(both signs), 6 Nelder-Mead starts each: min over P of T at the a-minimiser was >= 0.237 (atlas127), min over P of
max_v T_v >= 0.297 (atlas105). So on real small graphs the margin is larger than LB_loc suggests.

## 4. Task 3, general signs: what is established and what is not

### 4.1 What failed (rigorous observations)
* Diagonal certificates only (Pi_1, Pi_2 diagonal), i.e. Y_uu >= max(t_u^2/mu, p_u + (1-t_u)^2/nu, D - p_u^-): fails. With
  mu = nu = 1, a neighbour with t_u = 1 (m_u = -1, n_u = 0), p_u = 1 contributes 1 - 4/3 + 0 = -1/3 and nothing to s, so the
  bound tends to -infinity with the number of such neighbours.
* Permutation-symmetric certificates {(B1)-(B4)} only, with mixed signs: fails. `fd.py` minimises the resulting bound
  F_d over (mu, nu, mean and variance of t, mean of p, sum of p^-): F_3 = -0.29, F_4 = -0.57, F_6 = -1.0, F_8 = -1.43, at
  "2/3 of the neighbours have p = -1, 1/3 have p = 2". (With all p_u >= 0 the same family is exactly Theorem B: `fd0.py`
  minima 0.091, 0.055, 0.061, 0.082, 0.106, 0.128 (d=12), 0.152 (d=30), 0.158 (d=50), 0.166 (d=1000), limit 1/6,
  consistent with Case 2: [d/2 - 2]/(3(d-1)) -> 1/6.)
* The earlier numerics assumed N(v) independent. `free.py` solves the relaxation in which the graph on N(v) is replaced
  by an arbitrary nonnegative weighted graph Z (dual to "Pi_2 has nonpositive off-diagonal entries"). From the same
  random start (d=3) the optimiser reached 0.209 with Z != 0 against 0.301 with Z = 0, so a non-independent
  neighbourhood CAN be worse than an independent one at a given (mu, nu, m, p); near the symmetric minimiser Z = 0 was
  optimal (0.0937 at d=3, 0.0700 at d=4; 56 and 29 starts). The Nelder-Mead searches there are weak; treat as inconclusive.

### 4.2 Numerical route for mixed signs (evidence only; SUPERSEDED by the proof in section 7)
Split N(v) into Pos = {p_u >= 0} (size n_+) and Neg = {p_u < 0} (size k). Block-diagonal certificates
Pi_i = Pi_i^+ (+) Pi_i^- are admissible in Lemma S, and if each block of Pi_2 is I or I - E_block the graph on N(v) again
only helps. So tr Y >= (best of (B1)-(B4) on the Pos block) + (best of (B1)-(B4) on the Neg block), with block statistics
(rho_+, V_+), (rho_-, V_-) (now rho_+- are arbitrary reals), (B2) reading n D - sum p^- on each block. This gives
 T_v >= c(mu - nu) + (s_+ + s_-)/D - (2/3)d
        + min_{0<=P<=2n_+} [max(a_+/mu, n_+ D, P + b_+/nu, (1-1/n_+)P + V_+/nu + x_+^2/mu) - (2/3)P]
        + min_{0<=P'<=k}   [max(a_-/mu, k D - P', -P' + b_-/nu, -(1-1/k)P' + V_-/nu + x_-^2/mu) + (2/3)P'],
subject to s_+ + s_- >= mu nu, -1 < mu - nu < 2, D > 1/2: an explicit function of (mu, nu, rho_+, omega_+, rho_-, omega_-)
for each (d, k). `blk.py` minimises it (differential evolution, 2 seeds, then Nelder-Mead). Minima found:
 d=3: k=0 0.0910, k=1 0.1123, k=2 0.1101, k=3 0.3333
 d=4: 0.0550, 0.0723, 0.0860, 0.0830, 0.3333
 d=5: 0.0612, 0.0540, 0.0637, 0.0715, 0.0666, 0.3333
 d=6: 0.0818, 0.0564, 0.0534, 0.0588, 0.0625, 0.0555, 0.3333
 d=8: 0.1056, 0.0669, 0.0611, 0.0568, 0.0529, 0.0535, 0.0519, 0.0417, 0.3333;  d=12: between 0.0278 (k=11) and 0.1275 (k=0), 0.3333 at k=12.
 When exactly one neighbour is nonnegative (k = d-1) the minimum found is 1/(3d) (d = 3,...,12).
All minimisers have mu = nu (p_v = 0), zero within-class variance, rho_- in [0.01, 0.26], rho_+ in [0.59, 0.86].
**If this 6-variable inequality is proved for all (d, k), Theorem A gives full Conjecture CD, hence LE, QE >= (4/3) tau
for all graphs, i.e. lambda* >= 4/3.** This is not proved. Suggested plan: (1) the P- and P'-minimisations are convex
1-D problems and can be replaced by a finite list of convex combinations as in Case 3 (e.g. Neg block:
(1/3)a_-/mu + (2/3)max(kD, b_-/nu) is P'-free); (2) hand proof for large d following Cases 1-2 with the pair
(rho_+, rho_-); (3) rational branch and bound for small d (6 variables, margins about 0.05; unbounded rho's need an a
priori bound first). Caveat: for n_+ in {1, 2} the Pos-block weight k = 2n/(3(n-1)) exceeds 1 or is undefined; those
blocks need their own combinations (blk.py handles them numerically by the exact 1-D minimisation).

### 4.3 What each piece would give
* Theorem B (done): CD on the cone W >= 0 (Corollary B).
* Section 4.2 for all (d, k): CD, lambda* >= 4/3, and CD cannot give more than 4/3.
* Section 4.2 only for d <= d_1: CD for graphs of maximum degree <= d_1 (the class is hereditary, and in the induction the
  chosen vertex has degree <= d_1).
* Section 4.2 only for d >= d_0: no clean graph class by itself (the a-minimiser may have small degree).

## 5. Task 4 (only touched)
* kappa(9) = -19/45 and inequality (I9): section 2. No dual certificate (proof of (I9)) was attempted.
* By Theorem R, proving lambda* = 8/5 is equivalent to exhibiting, for each c > 0, a kappa(c) and proving the
  single-graph inequality (A) with lambda = 8/5. The catalogue gives, for each c, an interval of kappa still allowed;
  this table was not computed (easy from lp.py: lower bounds from g > 0 graphs, upper bounds from g < 0 graphs).
* Sub-1.6 search: not extended. Suggested: local search minimising the (I9) slack directly, and the analogous slack for
  other c using the catalogue interval for kappa(c).

## 6. Files written in this session
lp.out (rerun), k9.py, tv.py, free.py (+ free3_*.out, free4_n.out, zero3_s1.out), fd.py, fd0.py, rd.py (float B&B and
R_d), rdx.py (exact rational B&B: the certificate for Theorem B, d = 3, 4), chk.py, blk.py (+ blkA.out, blkB.out).
Reproduce: `python3 rdx.py 3 4 5`; `python3 chk.py 1 6000`; `python3 k9.py`; `python3 blk.py 3`.

## 7. General signs: Lemma N' and Theorem C (NEW, UNREFEREED) -- the main claim of this file

Inputs used: only (I1)-(I4) of section 3.1 (elementary facts about M = X^+, N = X^-), i.e.
 T_v = c(p_v) + sum_{u~v} [ Y_uu - (2/3)(1 + p_u) ] + s/D,  s = sum_{u~v} t_u (1 - t_u) >= mu nu,  t_u := -M_uv,  N_uv = 1 - t_u,
 Y_uu = M_uu >= t_u^2/mu,   Y_uu - p_u = N_uu >= (1 - t_u)^2/nu,   and  Y_uu >= D - p_u^-  if a_u >= a_v,
 and for any set B of neighbours: Y[B] >= m_B m_B^T/mu,  Y[B] - X_N[B] >= n_B n_B^T/nu  (principal submatrices of (I3)).
Conventions: D = max(mu, nu) > 0 whenever v has a neighbour (if mu = nu = 0, row v of M and N vanishes, contradicting
X_uv = -1). If mu = 0 then all t_u = 0 and "t^2/mu" is read as 0; if nu = 0 then all t_u = 1 and "(1-t)^2/nu" is read as 0.
In both cases every inequality "q/mu >= q/D", "q/nu >= q/D" (q >= 0) used below remains true (as 0 >= 0).
Theorem 1, Proposition C and the minimum-degree reduction of the earlier session are NOT used.

### 7.1 Lemma N' (negative neighbours cost nothing)
**Lemma N'.** Let u ~ v with a_u >= a_v and -1 <= p_u < 0, and let w in [0, 1/3]. Then
 h_u(w) := Y_uu - (2/3)(1 + p_u) + (1 - w) t_u (1 - t_u)/D >= 0.
Proof. h_u(w) is affine in w, so w = 0 and w = 1/3 suffice. Write t = t_u, q = -p_u in (0, 1]. Since mu, nu <= D:
Y_uu >= t^2/D, Y_uu >= -q + (1-t)^2/D, Y_uu >= D - q, and any convex combination of these.

w = 0 (h = Y_uu - (2/3)(1 - q) + t(1-t)/D). Five bounds:
 (a) (1/3)(first) + (2/3)(third): h >= t^2/(3D) + (2/3)D - 2/3 + t(1-t)/D = t(3 - 2t)/(3D) + (2/3)(D - 1).
 (b) (1/3)(first) + (2/3)(second): h >= [t^2/3 + (2/3)(1-t)^2 + t(1-t)]/D - 2/3 = (2 - t)/(3D) - 2/3.
 (c) first: h >= [t^2 + t(1-t)]/D - 2/3 + (2/3)q >= t/D - 2/3.
 (d) third: h >= D - q - 2/3 + (2/3)q + t(1-t)/D >= D - 1 + t(1-t)/D          (q <= 1).
 (e) second: h >= -q/3 - 2/3 + [(1-t)^2 + t(1-t)]/D >= -1 + (1 - t)/D           (q <= 1).
 Coverage. t <= 0: if D <= 1 - t use (e); if D >= 1 - t = 1 + |t| then (d): D^2 - D - |t|(1+|t|) = (D - 1 - |t|)(D + |t|) >= 0.
 t >= 0, D < 1: if t <= 2 - 2D use (b); if t >= 2D/3 use (c); otherwise 2 - 2D < t < 2D/3 <= 2/3, and (a) needs
 t(3 - 2t) >= 2D(1 - D); t(3-2t) is increasing on [0, 3/4], so it is >= (2 - 2D)(4D - 1), and (2-2D)(4D-1) >= 2D(1-D)
 iff 4D - 1 >= D iff D >= 1/3, true because 2 - 2D < 2D/3 forces D > 3/4.
 t >= 0, D >= 1: if t <= 3/2, (a) has both terms >= 0. If t > 3/2 and t >= 2D/3 use (c). If 3/2 < t < 2D/3 (so D > 9/4):
 (a) needs 2t^2 - 3t <= 2D(D-1); 2t^2 - 3t < 2t^2 < 8D^2/9 <= 2D^2 - 2D iff D >= 9/5. True.

w = 1/3 (g = Y_uu - (2/3)(1 - q) + (2/3) t(1-t)/D). The same five combinations give
 (a') g >= t(2 - t)/(3D) + (2/3)(D - 1);          (b') g >= [(t - 1)^2 + 1]/(3D) - 2/3;
 (c') g >= (t^2 + 2t)/(3D) - 2/3;                 (d') g >= D - 1 + (2/3) t(1-t)/D;
 (e') g >= -1 + (1 - t)(1 - t/3)/D.
 [(b'): t^2/3 + (2/3)(1-t)^2 + (2/3)t(1-t) = t^2/3 + (2/3)(1-t) = ((t-1)^2 + 1)/3. (c'): t^2 + (2/3)t(1-t) = (t^2+2t)/3.
  (e'): (1-t)^2 + (2/3)t(1-t) = (1-t)(1 - t/3).]
 Coverage. t <= 0: if D <= (1-t)(1-t/3) use (e'); otherwise D > (1+|t|)(1+|t|/3) >= 1 + |t| and (d') holds because
 D(D-1) >= (1+|t|)|t| >= (2/3)|t|(1+|t|).
 t >= 0, D <= 1: for 1 - D <= t <= 1 + D, (a'): t(2-t) = 1 - (t-1)^2 >= 1 - D^2 >= 2D(1-D) (as 1 + D >= 2D). For
 0 <= t < 1 - D, (b'): (t-1)^2 + 1 > D^2 + 1 >= 2D. For t > 1 + D, (c'): t^2 + 2t > 2 >= 2D.
 t >= 0, D > 1: for t <= 2, (a') has both terms >= 0. For t > 2: if t^2 + 2t >= 2D use (c'); otherwise (a') needs
 t^2 - 2t <= 2D(D-1), and t^2 - 2t < 2D - 4t < 2D - 8 <= 2D^2 - 2D (as D^2 - 2D + 4 > 0). QED
(Grid check `lemN.py`, w = 0: minimum 0.000000, attained on D = 1 - t, p = -1; so the lemma is tight.)

### 7.2 Reduction to the nonnegative block
Let v be a vertex with at least one neighbour, a_u >= a_v for all u ~ v, and p_u >= -1 for all u ~ v with p_u < 0.
Let Pos = {u ~ v : p_u >= 0}, n = |Pos|, Neg the other neighbours. Block statistics on Pos:
 rho := (1/n) sum_Pos t_u,  a := sum_Pos t_u^2,  b := sum_Pos (1-t_u)^2,  V := a - n rho^2 >= 0,  s_+ := sum_Pos t_u(1-t_u),
so that  a + s_+ = n rho,  b + s_+ = n(1 - rho),  a = n rho^2 + V,  b = n(1-rho)^2 + V,  s_+ = n rho(1-rho) - V.     (S+)
(rho is now an arbitrary real number and s_+ may be negative.)
For w in [0, 1/3]:
 T_v = c(p_v) + w s/D + sum_Neg h_u(w) + sum_Pos [ Y_uu - (2/3)(1+p_u) + (1-w) t_u(1-t_u)/D ]
     >= c(p_v) + w min(mu, nu) + (1-w) s_+/D - (2/3) n + Psi,     Psi := tr Y[Pos] - (2/3) P^+,  P^+ := sum_Pos p_u,
by Lemma N' and s >= mu nu (so s/D >= min(mu, nu)). Moreover c(p_v) + w min(mu,nu) >= w D:
if mu >= nu: (mu - nu)/3 + w nu - w mu = (mu - nu)(1/3 - w) >= 0; if nu > mu: (2/3)(nu - mu) + w mu - w nu = (nu-mu)(2/3 - w) >= 0.
Hence
 (R)   T_v >= w D + (1 - w) s_+/D - (2/3) n + Psi      for every w in [0, 1/3].
If n = 0 this reads T_v >= w D >= 0 and we are done. Let n >= 1.

Block trace bounds (Lemma S on the block Pos, with E the normalised all-ones matrix of the block; all p_u^- = 0 on Pos;
mu, nu <= D):
 (B1) tr Y[Pos] >= a/mu >= a/D;      (B2) tr Y[Pos] >= n D;      (B3) tr Y[Pos] >= P^+ + b/nu >= P^+ + b/D;
 (B4) tr Y[Pos] >= (e.m)^2/mu + (1 - 1/n) P^+ + 2 e(Pos)/n + V/nu >= (1 - 1/n) P^+ + a/D     (n rho^2 + V = a).
Convex combinations in which the coefficient of P^+ equals 2/3 give P^+-free lower bounds for Psi. With
k := 2n/(3(n-1)) and w_2 := (n-2)/(3(n-1)) = 2/3 - k/2 for n >= 2:
 K1 = (1/3)(B2) + (2/3)(B3):              Psi >= n D/3 + (2/3) b/D                              (n >= 1)
 K2 = (1/3)(B1) + (2/3)(B3):              Psi >= a/(3D) + (2/3) b/D                             (n >= 1)
 K5 = w_2 (B2) + (1/3)(B3) + (k/2)(B4):   Psi >= w_2 n D + b/(3D) + (k/2) a/D                   (n >= 2; 1/3 + (k/2)(1-1/n) = 2/3)
 K5' = w_2 (B1) + (1/3)(B3) + (k/2)(B4):  Psi >= (2/3) a/D + b/(3D)                             (n >= 2; w_2 + k/2 = 2/3)
 K3 = (1-k)(B2) + k (B4):                 Psi >= (1-k) n D + k a/D                              (n >= 3, so k <= 1; k(1-1/n) = 2/3)
 K7 = (1-k)(B1) + k (B4):                 Psi >= a/D                                            (n >= 3)

### 7.3 Theorem C
**Theorem C.** Let G be a graph, P a real diagonal matrix and v a non-isolated vertex with a_u >= a_v for every
neighbour u, and p_u >= -1 for every neighbour u. Then T_v >= 0.
(No assumption on p_v, on the degree of v, on the size of D, or on the graph induced on N(v).)

Proof. By 7.2 it remains to show that for n >= 1 some admissible pair (w, K) makes the right side of (R) nonnegative.
(alpha) rho <= 1/2, any n >= 1: w = 1/3 and K1. By (S+), (2/3)s_+ + (2/3) b = (2/3) n (1 - rho), so
 T_v >= D/3 + n D/3 + (2/3) n(1-rho)/D - (2/3) n = D/3 + (n/(3D)) [ (D-1)^2 + 1 - 2 rho ] > 0.
(gamma) any n >= 1, any rho: w = 1/3 and K2. (2/3) s_+ + (2/3) b + a/3 = (2/3) n(1-rho) + (n rho^2 + V)/3, so
 T_v >= D/3 + [ n((rho-1)^2 + 1) + V ]/(3D) - (2/3) n >= (2/3) sqrt( n((rho-1)^2+1) + V ) - (2/3) n      (AM-GM),
 which is >= 0 whenever n((rho-1)^2 + 1) + V >= n^2. In particular:
 * n = 1: always. (Equality iff rho = 1, V = 0, D = 1; this is the K_2 equality case p = (1,1).)
 * any n: T_v >= 0 if |rho - 1| >= sqrt(n-1), or V >= n(n-1); and since the bracket is >= n,
   T_v >= D/3 + n/(3D) - (2/3)n >= 0 if D >= 2n or D <= 1/2.
(beta) n >= 5, rho >= 1/2: w = w_2 (in [0,1/3]) and K5. The coefficient of s_+ is (1 - w_2) - (1/3 + k/2) = 0, and by (S+)
 b/3 + (k/2) a = n/3 + n rho/(3(n-1)) - (1/3 + k/2) s_+   [k/2 = n/(3(n-1))]. So
 T_v >= w_2 D - (2/3) n + w_2 n D + [ n/3 + n rho/(3(n-1)) ]/D.
 Multiplying by 3(n-1) D > 0:  3(n-1) D T_v >= (n-2)(n+1) D^2 - 2n(n-1) D + n(n-1) + n rho
 >= (E - 2) D^2 - 2 E D + E + n/2 with E := n(n-1). Discriminant/4 = E^2 - (E-2)(E + n/2) = E(2 - n/2) + n < 0 iff
 (n-1)(n/2 - 2) > 1, true for n >= 5. So T_v > 0.
(delta) n in {2, 3, 4}. By (alpha) and (gamma) we may assume 1/2 <= rho <= 1 + sqrt(n-1), 0 <= V <= n(n-1),
 1/2 <= D <= 2n. On this compact box, with rho_max = 2, 2.43, 2.74 >= 1 + sqrt(n-1) for n = 2, 3, 4, define
 G_n(D, rho, V) := max over w in {0, 1/3, w_2} and K in {K1, K2, K5, K5'} (and K3, K7 if n >= 3) of
                   w D + (1-w) s_+/D + K - (2/3) n.
 Each candidate has the form A D + [ n(c_2 rho^2 + c_1 rho + c_0) + c_V V ]/D - (2/3) n with, for K = beta n D + (al_a a + al_b b)/D:
 A = w + beta n, c_2 = c_V = al_a + al_b - (1-w), c_1 = (1-w) - 2 al_b, c_0 = al_b      [from (S+)].
 `gnx.py` proves G_n >= 10^-6 on the whole box by branch and bound in exact rational arithmetic (python Fractions):
 on a sub-box the numerator is bounded below by the exact minimum of the quadratic in rho over [rho_l, rho_h] plus
 c_V V_l or c_V V_h according to the sign of c_V; then A D + Num/D >= A D_l + Num_low/D_h if Num_low >= 0 and
 >= A D_l + Num_low/D_l otherwise. Output: n = 2: 1187 boxes; n = 3: 981 boxes; n = 4: 1013 boxes; all accepted.
 (Nelder-Mead minima of G_n with one extra candidate, evidence: 0.0190 at D = 1.081, rho = 0.780 (n=2);
 0.0378 at D = 1.063, rho = 0.670 (n=3).)                                                              QED

**Corollary C (conditional on Theorem A, Lemma B(a),(b), Lemma 1, Lemma 2 of the earlier session; (C1) is refereed).**
Conjecture CD holds: ||A - W||_* >= (4/3) tau(G) + (1/3) tr W for every graph and every real diagonal W. Hence
LE(G) >= (4/3) tau(G) and QE(G) >= (4/3) tau(G) for every graph, and **4/3 <= lambda* <= 8/5**.
Proof. Induction on the number of vertices for form (ii), tr(P - A)^+ >= (2/3)tau + (2/3)tr P (n = 0 trivial).
Lemma B(a) removes a vertex with p_u >= 2 or p_u <= -1, and Lemma B(c, first sentence) an isolated vertex; each step
passes to a smaller graph with P restricted. (Leaves, connectivity and minimum degree 2 need no treatment here.)
So all p_u lie in (-1, 2) and no vertex is isolated. Let v minimise a_u over V. Theorem C gives T_v >= 0. Then, as in
the proof of Theorem A: Lemma 1 gives tr(P-A)^+ >= tr(X[S(v)])^+ + sum_{N[v]} M_uu + |xi_v|^2/D_v; the induction
hypothesis on G[S(v)] with P restricted gives tr(X[S(v)])^+ >= (2/3)tau(G[S(v)]) + (2/3) sum_{S(v)} p_u; so
tr(P-A)^+ >= (2/3)[tau(G[S(v)]) + d_v] + (2/3) tr P + T_v, and tau(G) <= tau(G[S(v)]) + d_v.
Then ||A - W||_* = 2 tr(W - A)^+ - tr W. LE: L - dbar I = -(A - W) with W = D - dbar I, tr W = 0.
QE: Q - dbar I = A - W with W = dbar I - D, tr W = 0. QED

What the reviewer should attack first.
1. (R) in 7.2: the splitting of s/D between the Lagrange term w s/D and the per-vertex terms, and c(p_v) + w min >= wD.
2. Lemma N': the five bounds and the coverage of the (t, D) plane for w = 0 and w = 1/3.
3. (B4) on a block: Pi_2 = I - E has nonpositive off-diagonal entries, so edges inside Pos only help.
4. `gnx.py`: the table (A, c_2, c_1, c_0, c_V) for each candidate; the direction of every one-sided bound.
5. That Theorem A's induction really only needs "some v with T_v >= 0" for all (G, P) with P in (-1,2)^V (read h75).
6. Equality cases as a consistency test: K_2 with P = (1,1) gives T_v = 0 (n = 1, rho = 1, D = 1) and CD is tight for
   K_a + (a/2)K_2 with a suitable W; the proof must not give a strict inequality there. (alpha) and (beta) are strict,
   (gamma) with n = 1 is not, consistent with this.

Numerical evidence for section 7 (not part of the proof): `chk2.py 3 8000`: 18013 local a-minimisers (degrees 1..11,
P in (-1,2)^V of four random types incl. P proportional to D - dbar I): 0 violations of T_v >= G >= 0 or of Lemma N';
min T_v = 0.00000; min G by block size n: 0 (n=0,1), 0.0205 (n=2), 0.0583 (n=3), 0.0901 (n=4), 0.1295 (n=5).
`chk3.py 6`: Lemma 1 slack >= -1.3e-14 on 3000 random graphs x all vertices; |T_def - T_(F1)| <= 1.2e-14;
min_P [tr(P-A)^+ - (2/3)tr P] - (2/3)tau >= 0.000000 on all 202 atlas graphs with an edge, n <= 6 (Powell, 4 starts).

## 8. What remains open, and suggestions
* Review of section 7 and of the earlier Theorem A chain. If it stands: lambda* in [4/3, 8/5].
* CD cannot give more than 4/3 (extremal K_a + (a/2)K_2 for CD). To go beyond 4/3 for LE one must use W = D - dbar I
  specifically; Theorem R is the natural framework: for each c prove (A) with an explicit kappa(c).
* Sharpness conjecture lambda* = 8/5: equivalent (Theorem R) to (A) with lambda = 8/5 for every c; at c = 9 it is (I9).
  A search for violators of (I9) on 9..30 vertices was not run and is the most direct test.
* Files added after section 6: lemN.py, gn.py, gnb.py (float B&B), gnx.py (EXACT B&B, the certificate for (delta)),
  chk2.py, chk3.py, blk.py outputs blkA..D.out. Reproduce: `python3 gnx.py 2 3 4` (seconds).
* Adversarial test of Theorem C (`adv.py`, seeds 1 and 2, 95 s each, EVIDENCE): 443 random graphs on 3..8 vertices,
  3 Nelder-Mead starts each, minimising over P in (-1,2)^V the smallest T_v among local a-minimisers: infimum found
  0.00000000 (attained where a component is K_2 with p = (1,1)); no negative value.
* Session end 12:35 PT (sandbox clock). Not done: search for violators of (I9); kappa(c) interval table; any attempt at
  constants above 4/3; literature check of E(G) >= (4/3) tau(G).
