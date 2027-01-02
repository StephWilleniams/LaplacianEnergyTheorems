# OPEN_B: novelty, sharpness, extensions, and LE >= 2 tau

2026-12-29. "Proved" = written proof below, checked by its author only (no second reader, no Lean). "Evidence" = floating point.
Notation: G has n vertices, m edges, dbar = 2m/n; tau = n - alpha; tau_f = nu_f = fractional vertex cover / matching number; ||.|| = trace norm;
W real diagonal; W0 = diag(d_u - dbar). LE = ||A - W0||, QE = ||A + W0||.
**(T)** ||A - W|| >= (4/3) tau + (1/3) tr W (REVIEW.md section 2). Scripts: checks_util.py, checks.py, checks3.py, qe.py, qe2.py, exact.py.

## 1. Novelty

**I found no statement equal to, equivalent to, or stronger than (T), nor any lower bound c*tau (c > 0) for LE or QE of all graphs.**
This is a search result, not a proof of novelty.

| Work | What it has | Relation to (T) |
|---|---|---|
| Kumar, Pragada, *Energy and independence number*, arXiv:2607.19817 (22 Jul 2026) | E >= 2 tau; PSD splitting, Schur complement on G - N[v], average over v, induction | **Must cite: same strategy** (delete N[v], Schur complement). Zero diagonal only. (T) with W=0 is weaker than theirs |
| Mojallal, *Extremal graphs for the energy-independence number inequality*, arXiv:2608.04367 (5 Aug 2026) | equality cases of E >= 2 tau | cite; abstract read only |
| Samanta, Deepshikha, Das, *Energy of signed graphs and the vertex cover number*, arXiv:2610.24146 (16 Oct 2026) | E(signed) >= 2 tau, equality cases; fails for gain graphs (triangle with gains i: 2 sqrt 3 < 4) | must cite for section 3; zero diagonal |
| Abiad, Coutinho, Juliano, Reijnders, *A graph energy conjecture through the lenses of semidefinite programming*, arXiv:2509.05814 (6 Sep 2025) | E >= 2(n - chi_f(complement)); Lemma 3.2: E(M) >= sum y_i E(Q_i^T M Q_i) for **any** symmetric M | cite; read in full. Lemma 3.2 applied to edges already gives Lemma 1 below for real matrices |
| Akbari, Kucukcifci, Saveh, Yazici, *A lower bound for the energy of graphs in terms of the vertex cover number*, Discrete Math. 348(11) (2025) 114582, doi:10.1016/j.disc.2025.114582 | partial results on E vs tau | cite; paywalled, full text not read |
| Wang, Ma, *Bounds of graph energy in terms of vertex cover number*, LAA 517 (2017) 207-216, doi:10.1016/j.laa.2016.12.015 | E >= 2 tau - 2c, c = number of odd cycles | cite; abstract read |
| Cazenave, *Lemmas and Conjectures in Spectral Graph Theory*, arXiv:2611.03879v2 (Dec 2026) | LE >= 2(n - alpha) (N2b), **connected** graphs, listed open; author did not find it in the literature | must cite; relevant pages read |
| Ke, Zenodo doi:10.5281/zenodo.25621230 (v2.0.0, 25 Dec 2026) | counterexamples to N2b (n = 20) and signless analogue (n = 19) | must cite; abstract and README list only counterexamples, no positive bound |
| Das, Mojallal, Gutman, *On Laplacian energy in terms of graph invariants*, Appl. Math. Comput. 268 (2015) 83-92 | vertex cover number appears only in **upper** bounds for LE | cite as closest classical paper; abstract page read |
| Gutman, Zhou, *Laplacian energy of a graph*, LAA 414 (2006) 29-37, doi:10.1016/j.laa.2005.09.008 | definition of LE | cite |
| Abreu, Cardoso, Gutman, Martins, Robbiano, *Bounds for the signless Laplacian energy*, LAA 435 (2011) 2365-2374, doi:10.1016/j.laa.2010.10.021 | QE and its relation to E, LE | cite; check for LE + QE >= 2E, which I expect is known |

Also relevant: Samanta arXiv:2507.00798; So-Robbiano-Abreu-Gutman (Ky Fan), LAA 432 (2010), doi:10.1016/j.laa.2009.01.006; Day-So, LAA 428 (2008),
doi:10.1016/j.laa.2007.11.009; Merris, LAA 199 (1994) 381-389. A_alpha-energy papers arXiv:2610.24517 and 2603.23920 were read: no tau bound.
Google DeepMind released a Lean formalisation of arXiv:2610.24146 (2 Dec 2026).
Volume/page data for LAA 414, 428, 432, 435 are from memory, matched to OpenAlex on title, authors and DOI; the rest is from OpenAlex/arXiv.

**Not checked:** MathSciNet and zbMATH; full texts of paywalled papers; non-English sources; Zenodo pages (fetch limit), including Gebendorfer,
*Uniform energy-independence separation for imperfect graphs* (10.5281/zenodo.22882713; title suggests adjacency energy only). Preprints of the last weeks may be missed.

## 2. Sharpness: the full region (proved)

**Lemma 1.** Let H be Hermitian with zero diagonal and |h_uv| = 1 on edges, 0 off edges. For every real diagonal W, ||H - W|| >= 2 tau_f(G).
For general weights, ||H - W|| >= 2 nu_f(|h|), nu_f(|h|) = max sum |h_e| x_e over fractional matchings x.
Proof. An optimal x can be taken half-integral: single edges and odd cycles with x = 1/2. Let U be the partial permutation matrix swapping the ends of the
single edges and rotating each odd cycle, entries multiplied by the phases of h. Then ||U||_op <= 1, diag U = 0 and
<U,H> = 2 sum_single |h_e| + sum_cycles |h_e| = 2 nu_f(|h|). So ||H - W|| >= Re<U, H - W> = 2 nu_f(|h|). QED

**Lemma 2.** If G has an edge then 2 tau_f >= tau + 1. Proof. Take a half-integral optimal cover with a ones and b halves; 2 tau_f = 2a + b. If b = 0, tau <= a and a >= 1.
If b >= 1, all ones and halves minus one half-vertex x is still a cover (a neighbour of x cannot have value 0), so tau <= a + b - 1. QED

**Theorem 3.** ||A - W|| >= lambda tau(G) + kappa tr W holds for all graphs G and all real diagonal W **iff |kappa| <= 1 and lambda <= min(1 + kappa, 2 - 2 kappa)**.
The region is the set below the triangle with vertices (lambda,kappa) = (0,-1), (4/3,1/3), (0,1); its only non-trivial corner is (T).
Proof. *Necessity.* G = K_1, W = +-w: |kappa| <= 1. G = K_2, W = I: norm 2, tau 1, trace 2, so lambda <= 2 - 2 kappa.
G = K_a, W = -I: A + I = J has norm a, tau = a-1, trace -a, so lambda (a-1) <= (1 + kappa) a for all a; a -> infinity gives lambda <= 1 + kappa.
*Sufficiency.* (0,+-1) is |tr Y| <= ||Y||; (4/3,1/3) is (T). Valid pairs form a convex set, closed under decreasing lambda since tau >= 0. The convex hull's upper
boundary is lambda = 1 + kappa on [-1,1/3] and lambda = 2 - 2 kappa on [1/3,1]. QED

**Corollary 4.** Over traceless W the best constant is exactly 4/3. K_a + (a/2)K_2 (a even), W = -I on K_a, +I on the rest: norm 2a, tau = 3a/2 - 1, ratio 4a/(3a-2) -> 4/3.
This does not decide the best constant for LE or QE, where W is tied to the degrees.

**Theorem 5 (equality in (T)).** Equality holds iff G is a disjoint union of K_2's with W = 1 on them and isolated vertices with W = 0.
**Hence LE > (4/3) tau and QE > (4/3) tau for every graph with an edge.**
Proof. "If" is direct. Conversely use the proof of (T), P = W. An isolated u needs max(p_u,0) = (2/3)p_u, so p_u = 0, and equality for G - u. With no isolated vertex, equality needs T_v = 0 at
the chosen v and equality for G[S]. If no neighbour has p_u >= 0, T_v > 0. So B is non-empty, and the refinement forces D = 1, rho = 1, V = 0, i.e. t_u = 1 on B.
Bound (ii) tight: N_uu = 0 on B and Sigma = p. If n = |B| >= 2, (i) tight gives Sigma = n, but (iii) gives Sigma >= (n-1) + n > n. So n = 1, B = {u}; (iii) tight: M_uu = t_u^2 = 1 = p_u.
A neighbour w with p_w < 0 needs all three averaged bounds tight: M_ww = t^2 = 1 + p_w = p_w + (1-t)^2, so t in {0,2}; t = 2 gives p_w = 3, impossible; so t = 0. Step 1 tight: nu <= mu = D = 1 and
s = min(mu,nu) = nu, xi = 0. As s = sum t(1-t) = 0, nu = 0. But N_wv = 1 - t = 1 with N_vv = 0 contradicts N PSD. So d(v) = 1, mu = 1, nu = 0, p_v = 1, N_uu = N_vv = 0,
M[{u,v}] = [[1,-1],[-1,1]]. Then M(e_u + e_v) = 0, so for x outside {u,v} M_xu = -M_xv = 0; also N_xu = 0; hence x is not adjacent to u. {u,v} is a K_2 component with W = I. Induct on G[S]. QED

## 3. Extensions

**Theorem 6 (natural generality of the proof).** Let H be Hermitian with zero diagonal, |h_uv| = 1 on edges of G, and suppose **every triangle has gain with non-negative real part**:
Re(h_uv h_vw h_wu) >= 0. Then ||H - W|| >= (4/3) tau(G) + (1/3) tr W for every real diagonal W. By Theorem 3 the constants cannot be improved on this class.
Proof. X = P - H, M = X^+, N = X^-. The hypothesis passes to induced subgraphs. At the chosen v conjugate by a diagonal unitary so that h_uv = 1 for all u ~ v (norms, P, D_u unchanged). Put M_uv = -t_u, t_u complex; N_uv = 1 - t_u.
(MN)_vv = 0 gives sum conj(t_u)(1 - t_u) = mu nu + |xi|^2, so s = sum (Re t_u - |t_u|^2). Lemmas 1-3 of REVIEW hold for Hermitian matrices.
Step 3: |t|^2 + |1-t|^2 + 2(Re t - |t|^2) = 1, unchanged. Step 4: (i), (ii) unchanged with |1-t_u|^2. In (iii), 1*M[B]1 >= |sum t_u|^2/D and
 tr((I - J/n) X[B]) = (1 - 1/n) p + (1/n) sum_{u != w in B} h_uw.
After the gauge h_uw is the gain of the triangle through v, u, w, so the last sum is 2 sum over edges uw in B of Re(gain) >= 0. **This is the only place where a sign is used.**
With V = sum |t_u - rho|^2 the brace is again [n + |rho - 1|^2 + V/n]/3, as |1-rho|^2 + |rho|^2 + 2(Re rho - |rho|^2) = 1. QED

Consequences (proved):
* Signed graphs with all triangles positive, and all triangle-free signed or complex unit gain graphs: (T) holds.
* **Oriented graphs, H = iS (S skew-symmetric):** triangle gains are +-i, so (T) holds; applied to -H too: ||iS - W|| >= (4/3) tau + (1/3)|tr W|. Same |tr W| form for any triangle-free gain graph.
* Weights: with real weights in [1, 1 + 2/Delta] (T) still holds. The same algebra gives the brace >= (n/3)[hbar^2 - sum_B (h_u - hbar)^2] (use the weighted t(h-t), minimise over h-t); with
  x = h - 1 in [0, 2/Delta], sum(h-hbar)^2 <= sum x^2 <= 2 xbar <= hbar^2 - 1. Step 3 gives (h^2 + D^2 - 2D)/(3D) >= 0, and edges inside B only help. For all weights >= 1: evidence only (60 random graphs on 3-6 vertices, no violation). In general Lemma 1 is the clean weighted statement: replace 2 tau by 2 nu_f(|h|).

**Theorem 7 (signed graphs, gain graphs: complete answer).** For all signed graphs, and for all complex unit gain graphs, ||H - W|| >= lambda tau + kappa tr W holds for all W iff **|kappa| <= 1 and lambda <= 1 - |kappa|**. So (T) is false for general signed graphs, and the best constant over traceless W is 1.
Proof. Necessity: K_1; K_a with W = -I; -K_a with W = +I (norm a). Sufficiency: (0,+-1) trivial, (1,0) from Lemmas 1, 2; convexity. For traceless W: K_a with W = -I together with -K_a with W = I has ratio 2a/(2a-2) -> 1. QED
Example: -K_4, W = I: norm 4, (T) would need 16/3.
**Signed Laplacian energy** ||D - A_sigma - dbar I|| >= 2 tau_f >= tau + 1, and constant 1 is best: b copies of -K_{b+2} with b+2 copies of K_b have dbar = b and ratio 2b(b+2)/(2b^2+2b-2) -> 1. So signs destroy 4/3, although E >= 2 tau survives them.

**||L - cI|| and ||Q - cI||, every real c (proved).** With s = 2m - cn:
 ||L - cI|| >= max{ (4/3) tau + s/3, |s|, 2 tau_f },   ||Q - cI|| >= max{ (4/3) tau - s/3, |s|, 2 tau_f }.
So both are >= tau + 1 for every c (G with an edge), with equality for L at K_a, c = a. More generally ||A - W|| >= 2 tau_f >= tau + 1 for every W.
**A_alpha-energy**: >= (4/3)(1 - alpha) tau, 0 <= alpha < 1 (A_alpha - 2 alpha m/n I = (1-alpha)(A - W), tr W = 0).

**Normalised Laplacian.** No bound c*tau is possible: K_{a,a} has ||NL - I|| = 2, tau = a. True replacements (no isolated vertices): ||NL - cI|| >= 2 nu_f(1/sqrt(d_u d_v)) (Lemma 1), and
||NL - cI|| >= (1/Delta)[(4/3) tau + (1-c) 2m/3], since A - (1-c)Deg = -Deg^{1/2}(NL - cI)Deg^{1/2}. At c = 1, Kumar-Pragada gives 2 tau/Delta.

Evidence: minimising ||H|| over unit gains on K_a gives ratio to 2(a-1) of 0.866, 0.915, 0.905, 0.926 for a = 3,4,5,6. The best c in E >= c tau for unit gain graphs is open; Lemma 1 gives E >= tau + 1.

## 4. Which graphs satisfy LE >= 2 tau?

**(a) LE + QE >= 4 tau for every graph; so LE >= 2 tau or QE >= 2 tau always.** Proof. (A - W0) + (A + W0) = 2A, so LE + QE >= 2E >= 4 tau (Kumar-Pragada). The same for ||A-W|| + ||A+W||, any W. **LE and QE can never both fail on one graph.**
**(b) Konig-Egervary graphs (tau = nu), including bipartite graphs:** ||A - W|| >= 2 tau for **every** W. Lemma 1: 2 tau_f >= 2 nu = 2 tau. (tau_f = tau iff tau = nu: an odd cycle in an optimal fractional matching would, by complementary slackness, need y_u + y_v = 1 along it with y integral.) Here the exact region is lambda <= 2 - 2|kappa|.
**(c) Regular graphs:** LE = QE = E >= 2 tau (Kumar-Pragada).
**(d) Clique partitions.** If V splits into q cliques C_i with |C_i| = a_i and mean degree b_i (degrees in G), then LE >= 2[(n - q) + q dbar - sum b_i], QE >= 2[(n - q) - q dbar + sum b_i].
Proof: 2 tr Y^+ >= 2 sum x_i^T Y x_i with x_i = 1_{C_i}/sqrt(a_i). So if q = alpha (possible in every perfect graph): LE >= 2 tau when the average of the b_i is <= dbar, QE >= 2 tau when it is >= dbar.
**If V splits into alpha cliques of equal size, LE and QE are both >= 2 tau.**
**(e) Disjoint unions of cliques:** LE >= 2 tau. b_i = a_i - 1 has mean n/q - 1 <= sum a_i(a_i-1)/n = dbar (Cauchy-Schwarz); use (d).
**(f) dbar >= tau, in particular complete multipartite graphs:** the eigenvalue 0 gives LE >= 2 dbar. For parts n_i with maximum alpha, dbar = n - sum n_i^2/n >= n - alpha.
**(g) Threshold graphs** (hence complete split graphs). Let f = omega - 1 >= 1. The least-degree vertex of a maximum clique K has no neighbour outside K (nested neighbourhoods), so tau = f, and vertices outside K have degree <= f. By Merris, S_f(L) = sum_v min(d_v,f) = m + f(f+1)/2.
So LE/2 >= m(1 - 2f/n) + f(f+1)/2. If 2f <= n this is >= f. If 2f > n, use m <= f(2n-f-1)/2: the value is >= (f/n)[(n-f)^2 + f] >= f. QED

**QE fails much earlier than LE (new small examples).**
* **K_4 + 2K_2 (8 vertices, disconnected): QE = 8, tau = 5, ratio exactly 8/5.** dbar = 2; Q(K_4) has spectrum 6,2,2,2, Q(K_2) has 2,0; |q - 2| sums to 4 + 2 + 2.
* **Smallest failure of all: K_3 + K_2 (5 vertices): QE = 28/5 < 6 = 2 tau.** dbar = 8/5; Q(K_3) has 4,1,1 and Q(K_2) has 2,0; |q - 8/5| sums to 18/5 + 2. Also K_4 + K_2: QE = 22/3 < 8.
  Enumeration of all graphs on <= 7 vertices (floating point): exactly five have QE < 2 tau, all disconnected, none on <= 4 vertices; none has LE < 2 tau.
* **Connected, 13 vertices, 21 edges: QE = 17.858986... < 18 = 2 tau** (alpha = 4), certified by exact rational root isolation (exact.py). Ke's connected signless example has 19 vertices. graph6 ``L?DE?oX`DGCAMW``: K_5 on {3,4,7,8,12} joined by the bridge 2-12 to the 8-vertex graph with edges
  0-6, 0-9, 0-10, 1-5, 1-6, 2-10, 2-11, 5-9, 5-10, 9-11. Its LE is 23.877. Annealing (evidence) found no connected QE failure for n = 8..12 and no connected LE failure for n = 8..14.
* Among mixtures of two clique sizes below 40, the least QE ratio is 8/5 (exact arithmetic, clique sizes 2 and 4).

## 5. Checks and gaps
checks.py: minimised slack in (T) for oriented, triangle-free gain and Re >= 0 gain graphs never below 0; signed failure and the ratio -> 1 family confirmed. checks3.py: (a), (b), (e), (f), (g), Lemmas 1-2 on all graphs with <= 7 vertices; (d) on 4287 random cases: no violation.
Open: best constants for LE and for QE (now 4/3 < ratio; upper value 8/5 attained for QE by K_4 + 2K_2); (T) for all weights >= 1; best c for unit gain energy; LE >= 2 tau for split graphs, chordal graphs and cographs (split: true for <= 7 vertices only); smallest connected QE failure.
