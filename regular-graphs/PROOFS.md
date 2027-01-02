STATUS: lambda* = 8/5 is NOT settled. No counterexample found. Proved: strong restrictions on counterexamples that are disjoint unions of regular graphs; GQ(2,4) is the minimum of an infinite explicit family. Unrefereed.

# UPPER: is 8/5 the sharp constant in LE(G) >= lambda tau(G)?

Labels. PROVED: full argument here. CITED: uses a published or colleagues' theorem, named at the spot. COMPUTED: numerical minimisation on a grid. SEARCH: heuristic, evidence only.
Notation. L Laplacian, A adjacency, tau = n - alpha, c = mean degree of the whole graph, x^+ = max(x,0), J all-ones. For a k-regular component H on N vertices:
delta = k - c, a = alpha(H)/N, s = s(H,delta) = tr(A_H - delta I)^+ / N, t = average over vertices v of the mean degree of the graph induced on N(v).

What rests on citations: section 3 (components of degree exactly c) and 3e use [E]; section 4 with delta = 1, N >= 30 uses [C]; 3e also uses [R2]. Everything else marked PROVED is self-contained.
 [E]  E(G) = ||A||_* >= 2 tau(G) for every graph: H. Kumar, S. Pragada, "Energy and independence number", arXiv 2607.19817, Thm 1.2 (statement checked through the arXiv page; proof not checked). SHARP S2.4 has its own (unrefereed) argument.
 [C]  A connected regular graph with least eigenvalue >= -2 is a line graph, a cocktail party graph, or exceptional with at most 28 vertices: Cvetkovic, Rowlinson, Simic, Spectral Generalizations of Line Graphs (2004), Prop. 1.1.9 and Thm 4.1.5
      (going back to Cameron-Goethals-Seidel-Shult 1976 and Bussemaker-Cvetkovic-Seidel); as quoted in arXiv 2107.05837, Lemmas 2.5, 2.6. The book itself was not consulted.
 [R2] CD3 Prop. R2 (colleagues, unrefereed): for a fixed centre two component types suffice.

## 1. Theorem K (PROVED)
**Theorem K.** H k-regular on N vertices, delta >= 0 real. If s <= 1/2 then   k (1-s)(1-2s) <= delta (delta+s)(delta+2s).      (K)
Equality at (k,delta,s) = (5,1,1/4) Clebsch, (10,1,1/3) GQ(2,4), (22,2,1/5) Higman-Sims, (30,2,1/4) GQ(3,9), (56,2,1/3) McL 2nd subconstituent, (112,2,2/5) McLaughlin.

*Setup.* s is continuous and non-increasing in delta, so let delta > 0 (delta = 0 is the limit). F = (A-delta I)^+, M = (delta I-A)^+: both PSD, M = delta I - A + F, (A - delta I)F = F^2.
Write phi_u = F_uu, f = F_uv (u != v). Then sum_u phi_u = sN, |f| <= sqrt(phi_u phi_v), M_uu = delta + phi_u, M_uv = f - 1 if u ~ v and f if not.
Diagonal of AF = F^2 + delta F:   sum_{v~u} F_uv = sum_v F_uv^2 + delta phi_u   for every u.      (1)
Put D = delta + s, w_u = sqrt(D/(delta+phi_u)).
*Sum.* By the Schur product theorem 0 <= sum_{u,v} w_u w_v M_uv^3. Add (1) times w_u^2 phi_u, summed over u (it adds 0). Terms:
 - u != v not adjacent: w_u w_v f^3 - (1/2)(w_u^2 phi_u + w_v^2 phi_v) f^2 <= 0, since w_u w_v |f| <= w_u w_v sqrt(phi_u phi_v) <= (1/2)(w_u^2 phi_u + w_v^2 phi_v).
 - u = v: w_u^2 [(delta+phi_u)^3 - phi_u^3 - delta phi_u^2] = w_u^2 delta (delta+phi_u)(delta+2phi_u) = D delta (delta + 2 phi_u). Total N D delta (delta+2s).
 - u ~ v: -E(u,v), with E(u,v) = w_u w_v (1-f)^3 - (1/2)(w_u^2 phi_u + w_v^2 phi_v) f(1-f).
Hence sum over ordered adjacent pairs of E(u,v) <= N delta (delta+s)(delta+2s).      (2)
**Lemma.** With h(s) = (1-s)(1-2s), B = 3 - 4s + h(s)/D and 0 <= s <= 1/2:  E(u,v) >= h(s) - B((phi_u+phi_v)/2 - s).
By regularity sum_{u~v}((phi_u+phi_v)/2 - s) = k(sum phi_u - sN) = 0, so the left side of (2) is >= N k h(s). QED.
*Proof of the Lemma.* Let p = phi_u, q = phi_v. Note B >= 3-4s >= 1 and h >= 0.
 (i) f >= 1. By AM-GM E >= w_u w_v [f * f(f-1) - (f-1)^3] >= 0. Also (p+q)/2 >= sqrt(pq) >= f >= 1, so the right side is <= (1-s)(1-2s) - (3-4s)(1-s) <= 0.
 (ii) f < 0. Setting f = 0 lowers both terms of E. So assume 0 <= f <= 1.
 (iii) Reduction to p = q. Let P = sqrt((delta+p)(delta+q)), S = p+q+2delta >= 2P. Then w_u w_v = D/P and w_u^2 p + w_v^2 q = D(2 - delta S/P^2), so
   E - RHS = D(1-f)^3/P - D f(1-f) + D delta f(1-f) S/(2P^2) + B S/2 + const, non-decreasing in S for fixed P, f. At S = 2P we have p = q = P - delta,
   and the constraint f^2 <= pq = P^2 - delta S + delta^2 <= (P-delta)^2 still holds. So assume p = q, 0 <= f <= min(p,1), E = (D/(delta+p)) [(1-f)^3 - p f(1-f)].
 (iv) p <= p1 := (5-sqrt13)/2 = 0.697...: the bracket has f-derivative -3(1-f)^2 + p(2f-1); it is <= 0 for f <= 1/2, and on [1/2,p] increasing in f with end value -p^2+5p-3 <= 0. So f = p is the minimum and
   E >= D(1-p)(1-2p)/(delta+p) = D[2p - 3 - 2delta + (1+delta)(1+2delta)/(delta+p)], convex in p, whose tangent at p = s is exactly the RHS.
 (v) p >= p1 (> s): E >= -(p/4) D/(delta+p) >= -p/4. Need (3-4s)(p-s) - h(s) - p/4 >= 0. It increases in p; at p1 it equals (11/4)p1 - 1 - 4 p1 s + 2s^2, decreasing on [0,1/2], with value (11-3 sqrt13)/8 = 0.0229 > 0 at s = 1/2. QED
Numerical checks: `edgeineq.py` (Lemma), `verifyK.py` (44159 cases on regular graphs, min slack 0, equalities exact).

**General form of (2) (PROVED, same steps).** Any graph, any real c, p_u = d_u - c, F = (cI-L)^+, phi = diag F: with w_u^2 = 1/(p_u+phi_u) (assume p_u+phi_u > 0 for all u),
   sum_{u~v ordered} E(u,v) <= sum_u p_u (p_u + 2 phi_u).  Not exploited; it may help the lower-bound side. (`krein.py` tests the version w = 1 on 1500 random graphs.)

## 2. Bound (T) (PROVED)
**(T)** H k-regular, delta > 0, s <= 1:   0 <= t <= T(k,delta,s) := delta + k s - k (1-s)^2/(delta+s).
Proof. For b >= 0, 0 <= tr (A+bI)^2 M. Here tr (A+b)^2(delta - A) = N[delta k + delta b^2 - k t - 2bk] (tr A = 0, tr A^2 = Nk, tr A^3 = Nkt), and
tr (A+b)^2 F <= (k+b)^2 tr F, because eigenvalues of A in the support of F lie in (delta,k]. So k t <= delta k + k^2 s + b^2(delta+s) - 2bk(1-s); take b = k(1-s)/(delta+s). QED

## 3. Disjoint unions of regular graphs
**Proposition 3 (PROVED, using [E] only for components of degree exactly c).** Let G be a disjoint union of regular graphs with INTEGER mean degree c >= 1. If LE(G) < (8/5) tau(G), some component H of degree k = c + delta, delta >= 1, violates
      delta/4 + delta/c + (5/4) s + a >= 1.                                             (U)
Proof. kappa = 1 - 8(c-1)/(5c). Since sum over components of (2m_i - c n_i) = 0, LE - (8/5)tau = sum_i V_i, V_i = sum|mu - c| + kappa(2m_i - c n_i) - (8/5)tau_i.
 Degree c - e, e >= 1, on n vertices: sum|mu - c| >= e n, so V >= e n (1-kappa) - (8/5)tau >= (8/5) n [e(c-1)/c - (c-e)/(c-e+1)] >= 0, using alpha >= n/(deg+1).
 Degree c: V = E(H) - (8/5)tau >= 0 by [E]. Degree c+delta: sum|mu-c| = 2N(delta+s) - N delta, and V >= 0 is exactly (U). QED   (Equality at K_c and at GQ(2,4), c = 9.)

**3a (PROVED). delta >= 3 never violates (U).** delta >= 4 is clear. delta = 3: if s >= 1/5, 3/4 + 1/4 suffices. If s < 1/5: g(s) = (1-s)^2/(3+s) - s is convex, g(1/5) = 0, g'(1/5) = -25/16, so g(s) >= (25/16)(1/5 - s);
 T >= 0 says k g(s) <= 3, hence 1/5 - s <= 48/(25k) and (5/4)s >= 1/4 - 12/(5k), while 3/c > 12/(5k). QED
**3b (PROVED; finite check exact).** delta = 2: a violation needs 11 <= k <= 78 and a < 1/2 - 2/c - (5/4)s_min(k), where s_min is the least s allowed by (K) and T >= 0. This threshold is at most 3/20 (at k = 22); e.g. 13/112 at k = 30.
 (For k >= 112, s_min >= 2/5 since (K)'s bound increases with k, so the threshold is negative; 3 <= k < 400 checked in rationals, `exactlist.py`; the condition used is a >= 1/(k+1).)
**3c (PROVED; finite check exact).** delta = 1: a violation needs a < 3/4 - 1/c - (5/4)s_min(k) <= 0.22257 for every k (maximum at k = 9; exactly 2/9 at k = 10, which is alpha/N of GQ(2,4)). (For k >= 30, s_min >= .4239 gives < .2201; k < 60 in rationals.)
**So a counterexample that is a union of regular graphs with integer mean degree c has a component of degree c+1 with alpha/N < .2226, or of degree c+2 with 9 <= c <= 76 and alpha/N < .15.** For delta = 1, k is not bounded.
**3d (COMPUTED, step .01 in delta, k <= 160; uses [E], [R2]).** Non-integer c: the necessary conditions fail except for delta in about [.19, 1.3] or [1.95, 2.15] (`nonint.py`).
 Ingredient (PROVED from [E]): tr(-eps I - A)^+ >= (1-eps) tau for 0 <= eps <= 1, since the number n_- of negative eigenvalues is <= tau (Cvetkovic) and tr(-A)^+ = E/2 >= tau.
**3e (inequalities as above + [E] + [R2]; the final minimisation is COMPUTED on a grid, step .01 in delta, k <= 120 and samples to 10^4).** LE >= 1.4699 tau for all disjoint unions of regular graphs, any c (`regconst.py`; weakest at k = 19, c = 18). Only alpha >= N/(k+1) is used.

## 4. Second eigenvalue at most delta, integer c
Let H be k-regular with second adjacency eigenvalue <= delta (so H is connected), x = c/N. Then F = xJ, s = x, M = delta I - A + xJ >= 0. (K) for x < 1/2 reads
   N x(1-x)(1-2x) <= (delta+x)^3 - delta(1-x)^3 - (delta+1)x^3      (equality at (N,k) = (27,10), (112,30)).
**Independence bounds (PROVED).** (A) Let I be an independent j-set and W, |W| = n, a set of common non-neighbours. The Schur complement of M_II = delta I + xJ in M gives a PSD matrix on W with entries delta + x_j, x_j - 1 (edges), x_j (non-edges), x_j = delta x/(delta + jx);
 testing with 1: W has mean degree <= delta + n x_j. (B) Same for subsets of N(v) with I inside N(v), using the Gram matrix of {v} and I. Greedy choice of a minimum-degree vertex, starting from v with t_v <= T, gives an explicit lower bound for alpha
 (first step of (A): the non-neighbours of v have mean degree k - k(k-1-t_v)/(N-1-k)). It returns 6 for (27,10), so GQ(2,4)'s alpha comes for free.
**4a. delta = 1: no violation of (U), equality at GQ(2,4) (PROVED given [C]).**
 N <= 29: no (N,k) passes the four conditions (exact enumeration, `exactlist.py`; [C] not needed). N >= 30, G' = complement of H, least eigenvalue >= -2, degree k' = N-c-2:
 - G' connected. Cocktail party gives H = nK_2, k = 1, excluded. Line graph L(B): an edge uv of B has deg u + deg v = k'+2, so L(B) has a clique of size >= k'/2+1, alpha(H) >= (N-c)/2. Violation gives (3/4)x + 1/c < 1/4, so 1 - 3x > 4/c. But T >= 0 reads k(1-3x) <= 1+x < 4/3, impossible as k > c.
 - G' disconnected. K := k'+2 = N - c. Violation forces x < 3/5, so K > 2N/5; and a < (5/4)K/N - 1/2 - 1/c. The smallest component has K-1 <= n <= N/2 vertices, so K <= N/2+1 and a < 1/8 + 5/(4N) - 1/c < 1/8 (c < 3N/5).
   In H it induces an r-regular graph with r = n+1-K < n/5+1 and second eigenvalue <= 1. r = 0: a >= (K-1)/N > 1/8. r = 1: perfect matching, a >= (1/2)(2/5). r >= 2: it is connected with x_i = (r-1)/n < 1/5, and (T) gives r(1-3x_i) <= 1+x_i, r < 3; so it is a cycle, a >= n/(3N) >= 2/15. All contradict a < 1/8. QED
**4b. delta = 2 (PROVED, exact enumeration): a violation has (N,k) among 25 pairs, with alpha in the stated range:**
 alpha = 13: (104,26),(105,26). alpha = 12: (97,24). alpha in {11,12}: (108,29),(110,30),(111,30),(112,30),(112,31),(115,32),(119,34).
 alpha = 11: (103,28),(104,28),(106,29),(108,30),(109,30),(110,31),(112,32),(113,32),(114,32),(116,33),(117,34),(118,34),(120,35),(122,36),(124,37).
 The enumeration k < 130, N <= 320 is complete: (U) forces c >= 5 and x < 2/5; T >= 0 then forces x >= 1/10 (k >= 7: (1-x)^2/(2+x) - x <= 2/7), and the cubic bound gives N <= 275 on [1/10, 2/5].
 Remark: such an H also gives N equiangular lines at angle arccos(1/5) (5I + J - I - 2A >= 0 when k <= N/2+2). Not used.

## 5. GQ(2,4) is the minimum of an infinite family (PROVED)
**H_m (m >= 2).** Vertices: 9 cells of a 3x3 grid, and pairs (sigma,i), sigma in S_3, i in {1..m}; N = 6m+9. Cells adjacent iff same row or column. (sigma,i) ~ cell p iff p lies on the permutation sigma.
(sigma,i) ~ (sigma',j) iff sigma != sigma' and [equal parity and i != j, or opposite parity and i = j]. Regular, k = 2m+4; c = 2m+3 = N/3; delta = 1. H_3 = GQ(2,4) (isomorphism checked by computer).
**Spectrum of A:** 2m+4, 2m-5, 1^(5m+4), (-5)^(m-1), (-(m+2))^4.
 Vectors with sum 0 in every fibre: block [[I-J, J],[J, I-J]] (3x3 blocks), eigenvalues 1^5, -5, each m-1 times. Fibre-constant vectors and grid: parity-antisymmetric: 2(m-1)-3 = 2m-5. Constants: matrix of trace 2m+5 with eigenvalue 2m+4, so also 1.
 The other four fibre-constant vectors (value -(m-1)) couple with coupling^2 = 3m to the grid eigenvalue -2 (4 dims): trace -(m+1), determinant -(m+2), eigenvalues 1 and -(m+2). The grid eigenvalue 1 (4 dims) is uncoupled.
**alpha(H_m) = max(6, m+3) for m >= 2.** Lower: a fibre and a disjoint permutation (m+3); all six fibres, index 1 on even and 2 on odd (6). Upper: if two fibres of equal parity are used, each contributes one vertex, all with one index.
 If some fibre sigma has >= 2 vertices, the other fibres of its parity are empty and opposite fibres avoid its indices. With 0,1,2,3 opposite fibres used, the fibre part is <= m, m, m+1, m+2 and at most 3,2,2,0 cells can be added: <= m+3.
 If every fibre has <= 1 vertex, with (e,o) used fibres of the two parities, fibre part e+o and addable cells give <= 6 ((3,3): 6; (3,o),(e,3): no cells; (2,2): 1 cell free; (2,1): 2; (2,0),(1,1): <= 3, 2; (1,0),(0,0): 3).
**Ratio with K_c:** for m >= 3, S = tr(A-1)^+ = 4m-3 and LE/tau = (20m+12)/(11m+12), increasing in m from 8/5 (m = 3): 23/14, 112/67, 22/13, 152/89, ... -> 20/11. m = 2: 56/33.
 Exact checks for m <= 7 in `family.py`. For m >= 4 the second eigenvalue exceeds 1, so H_m lies outside the setting of section 4.

## 6. Searches (SEARCH: evidence only). Exact alpha, ratio against the best clique partner. One core.
Validation. `sa.c` (general annealer): GQ(2,4) recovered from random starts 3/3 (regular), 5/6 (degrees free, edge count fixed); Clebsch 5/5; it misses H_5 (n = 39) and, with free degrees at n = 24, GQ(2,4) minus a line.
`smq.c` (graphs invariant under S_m on r fibres of size m, plus f core vertices, times a cyclic group) recovers H_4..H_7 (n <= 51). `sym.c` (semiregular abelian group): GQ(2,4) recovered, Higman-Sims NOT recovered in a 60 s test (GQ(3,9) neither).
Discarded after failed validation: a version minimising over all c at once (`sa2.c`), free edge count (mode 1), narrow degree windows in `smq`.
| search | coverage | best below / after 8/5 |
|---|---|---|
| a. general and regular, integer c (`grid2.py`, `grid3.py`) | 346 cells (n,c,edges), c = 5..15, n <= 42, 15-20 s each | 8/5 only at GQ(2,4); next 1.6772 (n = 33) |
| b. long runs, regular, about 4 min each | (n,k) = (33,12),(30,11),(36,13),(39,14) | 23/14 = H_4; 1.6709; 1.7581; 1.8500 |
| c. fibred (`scanq.py`) | 1313 cells: 330 of 734 shapes (random order), n = 18..63, c/n about .27,.31,.335,.37 | 8/5 at GQ(2,4); 1.6410 (GQ minus a line); 1.6607 (n = 30, irregular); 32/19 (n = 36, irregular) |
| d. regular, non-integer c (`grid4.py`) | 259 cells, k = 4..12, delta in {.25,.35,.45,.85,.9,1.1,1.2}, n <= 40, 4 s each | best 1.7735 |
Nothing below 8/5. Every regular or irregular near-miss of a-c with ratio < 1.70 has mean excess between .5 and 1.2 over an integer c. The best near-misses were recomputed with separate code (`recheck.py`, `family.py`, `exactcheck.py`).
NOT covered: n > 63; the 25 pairs of 4b (n = 97..124); irregular graphs with little symmetry beyond n = 42.

## 7. What a counterexample must look like
* Union of regular graphs, integer c: a component of degree c+1 with alpha/N < .2226, or of degree c+2 with 9 <= c <= 76, alpha/N < .15 (tables from (K),(T)). Never degree >= c+3.
* If that component has second eigenvalue <= delta: delta = 2 and one of 25 pairs (N,k), alpha 11..13.  Otherwise it has several eigenvalues above delta, as H_4 does (12 and 3).
* Example of how tight this is: (N,k) = (33,12), alpha = 7: violation iff S = tr(A-1)^+ < 11.8; Theorem K forces S > 11.61; H_4 has S = 13.
* Union of regular graphs, non-integer c: delta in about [.19,1.3] or [1.95,2.15] (computed). Irregular graphs: no restriction proved here.
Large c, all graphs: HEURISTIC only. A two-scale limit (dense blow-up plus sparse corrections) suggests liminf Lambda(c) = 12/7 (attained in the limit by two parts of size c, each a perfect matching, fully joined, with K_c's). Not proved.

## 8. Next step
1. Stability in Theorem K. Equality needs F_uv in {0, phi} constant on edges, i.e. disjoint copies of graphs with one eigenvalue above delta. A quantitative version (connected H with a second eigenvalue above delta has a definite loss) would shrink the delta = 1 window, where k is still unbounded.
2. Eliminate the 25 pairs: every pair falls if the bound of 4(A),(B) is improved by 2, and 18 of them if it is improved by 1; the classification of equiangular lines at 1/5 is an unused tool.
