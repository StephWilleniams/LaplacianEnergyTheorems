STATUS 2026-12-30. Sections 1-5 and 7: proofs by hand, with a small finite check in Lemma 5.1. Section 6: proof by hand plus a certificate checked in exact arithmetic.
Written by one AI agent and refereed by another (REVIEW.md). The referee found a false step in the proof of Theorem E and repaired it; the repaired proof is given here. A second referee, a different model, found a step without proof in Lemma 5.1 and supplied the argument (REVIEW2.md, which also covers `bounded-max-degree/`). The first referee also made the finite check in Lemma 5.1 exact (`check_unicyclic.py`), and asked for a fuller description of the certificate files, which is now in 6.5. Not checked in Lean, and not read by a human expert.
In this repository `chkT.py` is `check.py`, `chkF.py` is `check_fast.py`, `myF.cpp` is `check_independent.cpp`, `dcheck.py` is `check_unicyclic.py`, `small.py` is `check_examples.py` and `cert/` is `certificates/`. The search programs and the other test scripts are not included.

# LE versus 2 tau on graph classes

## 0. Conventions
Graphs are finite and simple. H has n vertices, degrees d_v, Laplacian L, vertex cover number tau, independence number alpha = n - tau, z = z(H) := sum d_v = 2|E|. X^+, X^- are the positive and negative parts, X = X^+ - X^-, ||X||_* = tr X^+ + tr X^-.
For real c >= 0:  Phi(H,c) = tr(L-cI)^+,  N(H,c) = tr(cI-L)^+,  g(H,c) = tr(L-cI) = z - cn.   So Phi = g + N.   All of Phi, N, g, tau, alpha, n, z are additive over connected components.
LE(G) = ||L - dbar I||_* where dbar = z/n.
**(P1) Principle.** Let G be a disjoint union of graphs H_i, c = dbar(G), and a, b real with Phi(H_i,c) >= a tau(H_i) + b g(H_i,c) for all i. Then LE(G) >= 2a tau(G).  [tr(L-cI) = 0, so LE = 2 Phi(G,c) = 2 sum Phi(H_i,c), and sum g(H_i,c) = 0.]
**(P2)** tr Z^+ = max{ tr(YZ) : 0 <= Y <= I }. Hence tr Z^+ >= tr Z - v^T Z v for a unit vector v, and tr Z^+ >= sum tr Z[V_i]^+, ||Z||_* >= sum ||Z[V_i]||_* for a partition of the index set.
**(P3)** L is PSD with one eigenvalue 0 per component; so N(H,c) >= c for non-empty H.  All eigenvalues of L are <= n.
**(P4)** If c <= 1 and H is any graph, Phi(H,c) >= tau(H).  [Known (Theorem L1 of notes/exact-constant.md). Short proof: H connected, n >= 2, T a spanning tree. For k <= n-1 the k largest eigenvalues of L_H have sum >= that of L_T (L_H - L_T is PSD) >= 2k, since the n-1 largest
 eigenvalues of L_T have sum 2(n-1) and the mean of the k largest is non-increasing in k. With k = tau <= n-1: Phi >= (2-c) tau >= tau.]

**Definition.** For c > 0 let m = ceil(c) and beta = 1 - 1/m. W(H,c) := Phi(H,c) - tau(H) - beta g(H,c). The class **W** consists of all graphs H with W(H,c) >= 0 for every real c > 0.
By (P1), **every disjoint union of graphs in W satisfies LE >= 2 tau.** (W is additive, so W contains disjoint unions.) K_n is in W, with W(K_n,n) = 0. By (P4) only c > 1 matters.

## 1. Theorem A: trivially perfect graphs
A trivially perfect (quasi-threshold) graph is one without induced P_4 and C_4; equivalently a chordal cograph; equivalently the comparability graph of a rooted forest F on V: u ~ v iff one is a proper ancestor of the other. Threshold graphs, complete graphs and disjoint unions of them are examples.
**Theorem A.** Every trivially perfect graph is in W. Hence LE(G) >= 2 tau(G) for every trivially perfect graph, connected or not. (Equality for disjoint unions of copies of K_n.)
*Data.* dep(v) = number of proper ancestors, ch(v) = number of children, leaf: ch = 0, internal: ch >= 1. d_v = (number of ancestors) + (number of proper descendants).
 alpha = number of leaves (the leaves are independent; the root-leaf paths are cliques covering V), so tau = number of internal vertices.
 *Spectrum of L*: 0 once per root; d_v + 1 once for every internal v; dep(v) + 1 with multiplicity ch(v) - 1 for every internal v. [Induction. One vertex: {0}. A tree with root r is K_1 v H', H' given by the forest F - r, |H'| = n-1. The spectrum of K_1 v H' is {0, n} together with
 1 + lambda, lambda running over the spectrum of H' with one 0 removed. n = d_r + 1, and the ch(r) zeros of H' leave ch(r) - 1 values 1 = dep(r)+1. All depths and degrees of H' grow by 1.]
*Proof.* Let c > 0. With phi(x) := (x+1)^+ - 1 - beta x,
   W = sum_{v internal} phi(d_v - c) - beta sum_{leaves l} (dep(l) - c) + sum_{v internal} (ch(v)-1)(dep(v)+1-c)^+.                       (1.1)
 phi(x) = x/m for x >= -1; for x <= -1 phi(x) = beta|x| - 1 >= -1/m. So phi(x) >= -min(1,|x|)/m for x < 0.
 *Step 1: we may assume that all leaves have depth < c.* Let l be a leaf of depth k >= c (> 0). Delete l. Every ancestor v of l has d_v >= k >= c, so d_v - c >= 0 before and >= -1 after the deletion, where phi is linear with slope 1/m. Let u be the parent of l.
  If ch(u) >= 2:  W(F) - W(F-l) = k/m - beta(k-c) + (k-c) = k/m + (k-c)/m >= 0.
  If ch(u) = 1: u becomes a leaf of depth k-1, and d_u = k. W(F) - W(F-l) = (k-1)/m + (k-c)/m - beta(k-c) + beta(k-1-c) = (2k - c - m)/m >= 0, because k >= c and (k integer) k >= m.
 *Step 2.* All leaves have depth < c. Assign to every internal v a leaf l(v) below it. If d_v < c then phi(d_v - c) >= -min(1, c-d_v)/m >= -min(1, c-k)/m where k = dep(l(v)) <= d_v. A leaf of depth k is assigned to at most k internal vertices, and k <= m-1.
  Its own term in (1.1) is beta(c-k) >= ((m-1)/m) min(1,c-k) >= k min(1,c-k)/m. All other terms of (1.1) are >= 0. So W >= 0. QED

## 2. Theorem B: split graphs
**Theorem B.** Every split graph is in W. Hence LE(G) >= 2 tau(G) if every component of G is a split graph or a trivially perfect graph, and in particular for every split graph.
*Proof.* Let V = K u I, K a clique, I independent, with k = |K| as large as possible. Then no i in I is adjacent to all of K, so d_i <= k-1 for i in I. If H has no edge, W = beta c n >= 0. Otherwise k >= 2. Let c > 1 (P4). Let E = sum_I d_i be the number of K-I edges.
 K is a vertex cover, so tau <= k. If some v in K has no neighbour in I, then K - v is a cover and tau <= k-1 (**case I**). Otherwise E >= k (**case II**). g = k(k-1-c) + 2E - c|I|.
 *Bound (a).* Put S = sum_K (d_v - c) = k(k-1-c) + E. By (P2) with the partition K, {i}, and v = 1_K/sqrt k: tr (L-cI)[K]^+ >= S - (S - k(k-1))/k = (1-1/k) S + k - 1. So, with psi(x) := x^+ - beta x >= 0 (psi(x) = beta|x| for x <= 0),
   W >= k - 1 - tau + (1/m - 1/k) S + sum_I psi(d_i - c).                                                                          (2.1)
 *Bound (b).* From N >= c, Phi >= g + c, so W >= c - tau + g/m.                                                                       (2.2)
 **Case I.** If c <= k-1: m <= k-1 and S >= E >= 0, so W >= 0 by (2.1). If k-1 < c <= k: m = k and W >= 0 by (2.1). If c > k: m >= k+1, d_i <= k-1 < c, and sum_I psi(d_i-c) = beta sum_I (c-d_i) >= beta (c-k+1)|I| >= beta (c-k+1) E/(k-1). As c-k+1 > m-k,
   W - (k-1-tau) >= -((m-k)/(km)) (E - k(c+1-k)) + ((m-1)/m)(c-k+1) E/(k-1) >= ((m-k)/m) { E [ (m-1)/(k-1) - 1/k ] + (c-k+1) } >= 0.                 (2.3)
 **Case II, c > k.** By (2.3) with E >= k and c-k+1 >= 1: W >= -1 + ((m-k)/m) { k(m-1)/(k-1) - 1 + 1 } >= -1 + k(m-1)/(m(k-1)) >= 0, since m-k >= 1 and k(m-1) - m(k-1) = m-k >= 0.
 **Case II, c <= k-1.** Let s = sum_I (c-d_i)^+ >= 0; then E - c|I| = sum_I (d_i - c) >= -s. From (2.2), m W >= m(c-k) + k(k-1-c) + E + (E - c|I|) >= (k-m)(k-c) - k + E - s [as m(c-k)+k(k-1-c) = (k-m)(k-c) - k].
  From (2.1) with sum_I psi >= beta s:  m k W >= -mk + (k-m)(k(k-1-c) + E) + k(m-1)s.
  Let Q = (k-m)(k-c) >= 1. If s <= Q + E - k the first bound gives W >= 0. Otherwise s > Q + E - k >= Q, and with (k-m)(k-1-c) = Q - (k-m) the second gives
  m k W >= -mk + kQ - k(k-m) + (k-m)E + k(m-1)(Q+E-k) = kmQ - k^2 + (k-m)E + k(m-1)(E-k), which is increasing in E, so >= its value at E = k, namely kmQ - k^2 + k(k-m) = km(Q-1) >= 0.
 **Case II, k-1 < c <= k.** Then m = k and d_i < c on I. With s = sum_I (c-d_i) = c|I| - E, (2.1) and (2.2) read  W >= -1 + (1-1/k)s  and  W >= -1 + (E-s)/k.  So W >= 0 unless s < k/(k-1) and E < k+s.
  Since E >= k > d_i, |I| >= 2; and s > (k-1)|I| - E (or s = sum (k-d_i) >= |I| >= 2 >= k/(k-1) if c = k). For k >= 3 the exceptions have E <= k+1 (as k+s < k+3/2), so s > (k-1)|I| - k - 1.
  k >= 5: s > k-3 >= 2 > k/(k-1), no exception. k = 4: |I| >= 3 gives s > 4; |I| = 2, E = 4 gives s > 2; only |I| = 2, E = 5 remains. k = 3: |I| >= 3 gives s > 2; |I| = 2 and E in {3,4} remain. As every vertex of K has a neighbour in I and d_i <= k-1, these are three graphs
   G1: K_4 on 1234, i ~ 1,2,3, j ~ 3,4.  Laplacian characteristic polynomial x(x-6)(x-5)(x^3-11x^2+37x-37), eigenvalues include 6, 5 and one > 5.4.
   G2: K_3 on 123, i ~ 1,2, j ~ 3.       x(x-4)(x^3-8x^2+18x-10): 4 and one > 4.4.
   G3: K_3 on 123, i ~ 1,2, j ~ 2,3.     x(x-5)(x-3)(x^2-6x+7): 5, 3+sqrt2 > 4.4, 3.
  W >= 0 for c in [k-1,k]:  G1 (g = 22-6c, tau = 4, beta = 3/4): Phi >= 16.4-3c >= 20.5-4.5c for c >= 3.  G2 (g = 12-5c, tau = 3, beta = 2/3): Phi >= 8.4-2c >= 11-10c/3 for c >= 2.  G3 (g = 14-5c, tau = 3): Phi >= 12.4-3c >= 37/3-10c/3 for c >= 0.
  k = 2: d_i <= 1, H is a forest, hence bipartite, and beta = 1/2: tau = nu (matching number, Koenig), and pinching to the edges of a maximum matching gives ||L-cI||_* >= 2 nu, because ||[[p,-1],[-1,q]]||_* >= 2 |off-diagonal| = 2. So 2Phi - g = ||L-cI||_* >= 2 tau, i.e. W >= 0. QED

*Remark (used again below).* **(2.4)** For every bipartite H, and every H with tau = nu, and every c: Phi(H,c) >= tau + g/2.

## 3. Chordal graphs: 2 tau fails
**Theorem 3.** There are proper interval graphs (so chordal, perfect, claw-free, and also distance-hereditary graphs) with LE < 2 tau.
Let H be obtained from the path P_5 by replacing its vertices by cliques of sizes 900, 1140, 13, 1140, 900 (consecutive cliques completely joined), and G = 500 H + 48139 K_2000. Then LE(G) < 2 tau(G) - 962.
*Proof.* n(H) = 4093. alpha(H) = 3 (cliques 1+2, 3, 4+5 cover; one vertex from each of 1, 3, 5), tau(H) = 4090. Degrees 2039, 2052, 2292 on 1800, 2280, 13 vertices. With c = 2000: g(H,c) = 1800*39 + 2280*52 + 13*292 = 192556, and 500*192556 = 48139*2000 = -48139 g(K_2000,c). So dbar(G) = c and LE(G) = 2 N(G,c).
 Laplacian spectrum of H. Vectors supported on one clique with sum 0: eigenvalues 2040, 2053, 2293, all > c. Vectors constant on the cliques, antisymmetric (x1,x2,0,-x2,-x1): the matrix [[1140,-1140],[-900,913]], characteristic polynomial f(x) = x^2 - 2053x + 14820. Symmetric (x1,x2,x3,x2,x1): 0 and the
 roots of h(y) = y^2 - 4333y + 4666020 [trace 1140 + 913 + 2280, sum of principal 2-minors 14820 + 1140*2280 + (913*2280 - 13*2280)... = 1140(13 + 2*2040)].
 h(2000) = 20 > 0 and 2000 < 4333/2, so both roots of h are > c. f(7.24) = 8.6976 > 0 and f(8) < 0, so the roots of f are > 7.24 and > 2000. Hence N(H,c) = 2000 + (2000 - lambda) with lambda > 7.24, N(H,c) < 3992.76. N(K_2000,c) = 2000.
 LE(G)/2 - tau(G) = 500 (N(H,c) - 4090) + 48139 (2000 - 1999) < -48620 + 48139 = -481. QED
So LE/tau < 2 - 9.7e-6 here. The effect is tiny and needs c of the order 1000 (in this family c >= about 920, numerical); no graph whose components are chordal with at most 10 vertices is a counterexample (exhaustive, floating point).
**So LE >= 2 tau fails for interval, proper interval, chordal and claw-free chordal graphs, although it holds for split and for trivially perfect graphs.**

## 4. Cographs: the best constant is 12/7
**Theorem C.** LE(G) >= (12/7) tau(G) for every cograph G (connected or not), and 12/7 is best possible for cographs.
*Sharpness.* For even s let H_s = (s/2)K_2 v (s/2)K_2 (join; i.e. K_{s,s} plus a perfect matching in each side) and G_s = H_s u 2K_s. H_s is (s+1)-regular on 2s vertices with Laplacian spectrum 0, 2s, and s, s+2 with multiplicities s-2, s. dbar = s, Phi(H_s,s) = s + 2s = 3s, Phi(K_s,s) = 0,
 so LE(G_s) = 6s; tau(G_s) = 3s/2 + 2(s-1) = 7s/2 - 2; ratio 12/(7 - 4/s) -> 12/7. (s = 4: exactly 2; s = 6: 36/19 = 1.8947, a cograph counterexample to 2 tau on 24 vertices.)
*Reduction.* All Laplacian eigenvalues of a cograph are integers (union, and join: see (4.1)). So for fixed H the functions Phi, N of c are linear on every interval [j,j+1], j integer. We prove, for all cographs H,
   **(C1)** 7N(H,c) + g(H,c) >= 6 tau(H) - eta_c n(H) for every integer c >= 0, with eta_0 = 2, eta_1 = 1, eta_2 = 1/3, eta_c = 0 for c >= 3;
   **(C2)** 7N(H,c) + 3g(H,c) >= 6 tau(H) for c = 0, 1, 2, 3.
 By linearity 7N + g >= 6 tau for all real c >= 3, and 7N + 3g >= 6 tau for all real c in [0,3]. As N = Phi - g this reads Phi >= (6/7)tau + (6/7)g, resp. Phi >= (6/7)tau + (4/7)g, and (P1) gives LE >= (12/7) tau.
*Tools.*
 **(T) Turan.** z + y alpha >= x n for (x,y) = (2,2), (4,6), (5/2,3), (3/2,3/2), for every graph. [Turan's theorem for the complement: z >= sum q_i(q_i - 1) for some integers q_1..q_alpha >= 1 with sum n; and q(q-1) + y - xq = (q-1)(q-2), (q-2)(q-3), (q-3/2)(q-2), (q-1)(q-3/2), all >= 0 at integers.]
 **(E)** For every graph on n vertices and 0 <= c <= n:  7N + g + 7(n-c) >= 6n.
   [N >= c, and N >= tr(cI-L) = cn - z. If z >= (n-1)c: 7c + z - cn + 7n - 7c >= 7n - c >= 6n. If z < (n-1)c: 6(cn-z) + 7(n-c) > 6c + 7n - 7c >= 6n.]
 **(J)** Let H = H_1 v H_2 (join), n_1 <= n_2, n = n_1 + n_2, alpha = max(alpha_1,alpha_2), tau = n - alpha <= n_1 + tau_2, z = 2n_1n_2 + z_1 + z_2. The spectrum of L_H is 0, n, n_2 + lambda (lambda in spec L_1 minus one 0), n_1 + lambda (lambda in spec L_2 minus one 0).    (4.1)
   With c_1 = c - n_2, c_2 = c - n_1 (c_1 <= c_2):  c >= n: N = cn - z.   c < n, c_1 >= 0: N = (n-c) + N(H_1,c_1) + N(H_2,c_2).   c_1 < 0 <= c_2: N = n_1 + N(H_2,c_2).   c_2 < 0: N = c.
   Always g(H,c) = g(H_1,c_1) + g(H_2,c_2), also for negative c_i (g(H_i,c_i) = z_i - c_i n_i).
   A connected cograph with n >= 2 is a join of two smaller cographs. (C1), (C2), (C3) below are additive over components except for constants, and hold for K_1 (N = c, g = -c).
 **(C3)** For every cograph H with n >= 1 and c in {0,1,2}:  7N + g + 3 alpha >= (5/2) n + (7/2) c.
   c = 0: (T). For c = 1, 2 it suffices to treat connected H (add up; one of the terms (7/2)c is enough). K_1: 6c + 3 >= 5/2 + 7c/2. Let H = H_1 v H_2.
   c = 1: N = 1. 7 + z - n + 3 alpha >= 7 - n + 2n_1n_2 + sum(z_i + (3/2)alpha_i) >= 7 + n/2 + 2n_1n_2, and 7 + n/2 + 2n_1n_2 - (5/2)n - 7/2 = 2(n_1-1)(n_2-1) + 3/2 > 0.
   c = 2: K_2: N = 2: 14 + 2 - 4 + 3 = 15 >= 12. n_1 = 1, n_2 >= 2: N = 1 + N(H_2,1), g = z_2 - 2, alpha = alpha_2: left side = 5 + n_2 + [7N(H_2,1) + z_2 - n_2 + 3alpha_2] >= 5 + n_2 + (5/2)n_2 + 7/2 >= (5/2)(n_2+1) + 7.
     n_1 >= 2: N = 2: 14 + z - 2n + 3alpha >= 14 + 2n_1n_2 - n/2, and 14 + 2n_1n_2 - n/2 - (5/2)n - 7 = 2(n_1-3/2)(n_2-3/2) + 5/2 > 0.
*Proof of (C1)*, induction on n. Let H = H_1 v H_2 be connected, F := 7N + g - 6 tau. "Extra" means z_1 + 6(alpha - alpha_2) >= 0.
 **c = 0.** N = 0 and z + 6alpha >= 4n (T).
 **c = 1.** N = 1; to show z + 6alpha >= 6n - 7. n_1 = 1: 2n_2 + z_2 + 6alpha_2 >= 6n_2 = 6n - 6. n_1 = 2: 4n_2 + (z_2 + 6alpha_2) + extra >= 8n_2 + extra >= 6n_2 + 5 if n_2 >= 3; n_2 = 2: needed 17; H_2 = 2K_1 gives z_2 + 6alpha_2 = 12, total >= 20; H_2 = K_2: 8 + 8 + extra, extra >= 2.
   n_1 >= 3: 2n_1n_2 + sum(z_i + 3alpha_i) >= 2n_1n_2 + (5/2)n, and 2n_1n_2 - (7/2)n + 7 = 2(n_1-7/4)(n_2-7/4) + 7/8 > 0.
 **c = 2.** To show F >= -n/3. K_2: F = 6. n_1 = 1, n_2 >= 2: N = 1 + N(H_2,1), tau = 1 + tau_2, F = 7 + 7N(H_2,1) + z_2 - 2 - 6 - 6tau_2 = -1 + [7N(H_2,1) + g(H_2,1) + n_2 - 6tau_2] >= -1 by (C1) for H_2, c = 1.
   n_1 = 2: N = 2, F = 14 + 4n_2 + z_1 + z_2 - 8(n_2+2) + 6alpha = -2 + (z_2 + 6alpha_2 - 4n_2) + extra >= -2 >= -n/3 if n >= 6. n_2 = 2: H_2 = 2K_1: z_2 + 6alpha_2 - 4n_2 = 4; H_2 = K_2: extra >= 2. n_2 = 3: H_1 = K_2: extra >= 2; H_1 = 2K_1: alpha_2 = 1: extra = 6; alpha_2 = 2: z_2 >= 2, bracket >= 2; alpha_2 = 3: bracket 6. So F >= 0.
   n_1 >= 3: N = 2, F >= 14 + 2n_1n_2 + (5/2)n - 8n = 2(n_1-11/4)(n_2-11/4) - 9/8 >= -1 >= -n/3.
 **c >= 3.** To show F >= 0.
  (i) n <= c: F = 6(cn - z) - 6tau >= 6n - 6tau >= 0, as z <= n(n-1) <= (c-1)n.
  (ii) n_1 <= n_2 <= c < n. Then 0 <= c_1 <= c_2, n_i - c_i = n - c > 0 and 7N + g = 7(n-c) + h_1 + h_2, h_i := 7N(H_i,c_i) + g(H_i,c_i).
     If c_2 >= 3: h_2 >= 6tau_2 by induction, and h_1 + 7(n_1 - c_1) >= 6n_1 by (E). Sum >= 6(n_1 + tau_2) >= 6tau.
     If c_2 <= 2: (C3) for both, and 6alpha >= 3alpha_1 + 3alpha_2: 7N + g + 6alpha >= 7(n-c) + (5/2)n + (7/2)(c_1+c_2) = 7n - 7c + (5/2)n + 7c - (7/2)n = 6n.
  (iii) n_1 <= c < n_2. 7N + g = 7n_1 + z_1 + n_1(n_2 - c) + h_2.  If c_2 >= 3: h_2 >= 6tau_2, done.
     If c_2 <= 2 and n_1 >= 4: (C3) for H_2 at c_2, (T) for H_1: 7N + g + 6alpha - 6n >= 7n_1 + (5/2)n_1 + n_1(n_2-c) + (5/2)n_2 + (7/2)c_2 - 6n = (7/2)(n_1 + c_2 - n_2) + n_1(n_2-c) = (n_1 - 7/2)(n_2 - c) > 0.
     If c_2 <= 2 and n_1 <= 3: (C1) for H_2 at c_2:  F >= n_1(1 + n_2 - c) - eta_{c_2} n_2 + extra. As c = n_1 + c_2 >= 3 and n_2 >= c+1:
       (n_1,c_2) = (1,2): n_2 - 2 - n_2/3 > 0 (n_2 >= 4).  (2,1): 2(n_2-2) - n_2 >= 0 (n_2 >= 4).  (2,2): 2(n_2-3) - n_2/3 > 0 (n_2 >= 5).  (3,1): 3(n_2-3) - n_2 > 0 (n_2 >= 5).  (3,2): 3(n_2-4) - n_2/3 > 0 (n_2 >= 6).
       (3,0), c = 3, n_2 >= 4: directly F = 3(n_2-2) + z_1 + z_2 - 6n_2 + 6alpha = n_2 - 6 + (z_2 + 6alpha_2 - 4n_2) + extra. n_2 >= 6: fine. n_2 = 4, 5 need 2, 1 more. H_1 not 3K_1: z_1 >= 2. H_1 = 3K_1 and alpha_2 <= 2: extra >= 6.
         H_1 = 3K_1 and alpha_2 >= 3: n_2 = 4: bracket >= 18 - 16; n_2 = 5, alpha_2 = 3: z_2 >= 4 (Turan), bracket >= 2; alpha_2 >= 4: bracket >= 4.
  (iv) c < n_1 <= n_2: N = c. Put n_i = c + u_i, u_i >= 1. F >= 7c + 2n_1n_2 - cn + (5/2)n - 6n = (c - 7/2)(u_1+u_2) + 2u_1u_2 >= -(u_1+u_2)/2 + 2u_1u_2 > 0.   QED (C1)
*Proof of (C2)*, by induction for connected H = H_1 v H_2; to show 7N + 3z + 6alpha >= (6 + 3c) n.  Note 3z_2 + 6alpha_2 >= 6n_2 (T).
 c = 0: |E| >= tau (one end of every edge gives a cover), so 3z >= 6 tau.
 c = 1: N = 1, needed 9n - 7 from 3z + 6alpha. n_1 = 1: 6n_2 + 6n_2 = 12n_2 >= 9n_2 + 2. n_1 >= 2: 6n_1n_2 + 6n_2 >= 6n + 3n.
 c = 2: K_2: 14 + 6 + 6 >= 24. n_1 = 1, n_2 >= 2: N = 1 + N(H_2,1) >= 2: 14 + 6n_2 + 6n_2 >= 12n_2 + 12. n_1 >= 2: N >= 2; n_1 = 2: 14 + 12n_2 + 6n_2 >= 12n_2 + 24; n_1 >= 3: 18n_2 + 6n_2 >= 12n.
 c = 3: K_2: N = 4: 28 + 6 + 6 >= 30. P_3: N = 5: 35 + 12 + 12 >= 45. K_3: 21 + 18 + 6 = 45. Now n >= 4.  n_1 = 1, n_2 >= 3: N = 1 + N(H_2,2), and (C2) for H_2, c = 2 reads 7N(H_2,2) + 3z_2 + 6alpha_2 >= 12n_2: total >= 7 + 6n_2 + 12n_2 >= 15n_2 + 15.
   n_1 = n_2 = 2: N = 1 + N(H_1,1) + N(H_2,1), N(K_2,1) = 1, N(2K_1,1) = 2. H_1 = K_2: 21 + 24 + 6 + 12 = 63 >= 60. H_1 = 2K_1: 28 + 24 + 12 = 64 >= 60.   n_1 = 2, n_2 >= 3: N = 2 + N(H_2,1) >= 3: 21 + 12n_2 + 6n_2 >= 15n_2 + 30.
   n_1 = 3: N >= 3: 21 + 18n_2 + 6n_2 >= 15n_2 + 45. n_1 >= 4: 24n_2 + 6n_2 >= 15n.   QED
**Corollary (perfect graphs).** The best constant for perfect graphs lies in [28/19, 12/7] (lower bound: the theorem for all graphs in `all-graphs/`; upper bound: cographs are perfect).

## 5. Graphs with few cycles
### 5.1 Theorem D (at most one cycle per component): exact constant
Let c* = (5-sqrt5)/2 = 1.38197 and lambda_0 = (43 sqrt5 - 15)/41 = 1.979291.
**Theorem D.** Let every component of G contain at most one cycle.
 (i) If no component is a C_5, then LE(G) >= 2 tau(G).   (ii) In general LE(G) > lambda_0 tau(G) if G has an edge, and lambda_0 is best possible: it is the limit for unions of copies of C_5 and K_2 with mean degree -> c*.
**Lemma 5.1.** Let H be connected with at most one cycle, H != C_5, and 1 < c <= 2. Then Phi(H,c) >= tau + g/2, i.e. ||L-cI||_* >= 2 tau.
*Proof.* If tau = nu this is (2.4). Otherwise H is not bipartite, so its only cycle C has odd length n_0 = 2k+1. Let F = H - V(C), a forest. We show that tau(H) = k+1+tau(F). [This argument was supplied by the second referee, REVIEW2.md; the first version gave no reason for tau(H) <= k+1+tau(F), which can fail when tau = nu.]
  1. For u in C, H-u is a forest, so tau(H) <= 1 + tau(H-u) = 1 + nu(H-u) <= 1 + nu(H). As tau(H) >= nu(H)+1, equality holds: tau(H) = nu(H)+1, and every u in C is missed by some maximum matching.
  2. Let M be a maximum matching with the fewest C-F edges, and suppose that uw is in M with u in C, w in F. Let M' be a maximum matching that misses u. The component of M delta M' at u is a path that starts with uw. It stays in the component of F that contains w, which is joined to the rest of H only by uw,
     and it has even length because M and M' are maximum. Switching M along it gives a maximum matching with fewer C-F edges, a contradiction.
  3. So M consists of a matching of C and one of F, nu(H) = k + nu(F), and tau(H) = k + 1 + tau(F).
 By pinching, and the pinching proof of (2.4) for F (which works for any diagonal), it is enough that ||X[C]||_* >= n_0 + 1, where X = L - cI. X[C] = delta I + diag(z) - A(C_{n_0}), delta = 2-c in [0,1), z_u = d_u - 2 >= 0 integers.
 * Some z_u >= 2: pinch to {u} and the k edges of a perfect matching of C - u: >= 2 + 2k.
 * n_0 = 3: Y = X[C] = diag(p) - (J - I) with p >= 0, so tr Y^- >= -(1/3)1^T Y 1 = 2 - tr Y/3 and ||Y||_* = tr Y + 2 tr Y^- >= 4 + tr Y/3 >= 4.
 * z = 0 (then H = C). n_0 = 7: the eigenvalues are delta - theta, theta = 2, 1.2470 (twice), -0.4450 (twice), -1.8019 (twice); for delta in [0,1] the norm is increasing in delta (4 eigenvalues theta below delta, 3 above), so >= its value 8.98 at 0.
   n_0 >= 9: with E the mean over the eigenvalues theta of C_{n_0}: E theta = E theta^3 = 0, E theta^2 = 2, E theta^4 = 6. Hoelder: E|theta-delta| >= (2+d)^{3/2} (6+12d+d^2)^{-1/2}, d = delta^2. (2+d)^3 - (5/4)(6+12d+d^2) = 1/2 - 3d + (19/4)d^2 + d^3 > 0 (discriminant 9 - 9.5 < 0). So the norm is >= sqrt(1.25) n_0 > (10/9) n_0 >= n_0 + 1.
 * z != 0, z in {0,1}^{n_0}. n_0 = 5, 7: finite check: the norm is an n_0-Lipschitz function of delta; on the grid delta = i/400 the minimum over the 7, resp. 17, patterns up to symmetry exceeds n_0+1 by 0.123, resp. 1.318, while the grid error is at most 0.009. The referee's `dcheck.py` proves the same margins in exact arithmetic for every delta in [0,1].
   n_0 >= 9: choose u with z_u = 1; C - u is a path with an even number >= 8 of vertices; split it into a P_8 and edges: norm >= (1+delta) + ||X[P_8]||_* + (n_0 - 9). Finite check as before: ||delta I + diag(z) - A(P_8)||_* >= 9 - delta + 0.5 for all z in {0,1}^8, delta in [0,1]. QED
 (The finite checks concern 7 + 17 + 136 one-parameter families with margins >= 0.12, 1.3, 0.5.)
*Proof of the Theorem.* The mean degree c of G is <= 2 (each component has at most as many edges as vertices). c <= 1: (P4). (i) c in (1,2]: Lemma 5.1 and (P1) with a = 1, b = 1/2 (K_1: Phi = 0 >= -c/2).
 (ii) For C_5: tau = 3, g = 10 - 5c, eigenvalues 0, c* (twice), 5-c* (twice). Let eps = 1 - lambda_0/2 = 0.0103546. If c <= 4/3: Phi(C_5,c) >= 2(c*-c) + 2(5-c*-c) = 10-4c >= 3 + g/2, and LE >= 2 tau as in (i).
  Let 4/3 < c <= 2, a = 1-eps, b = 1/2 - eps/(2c-2) (> 0). We show Phi >= a tau + b g for every component H.
  K_1: 0 >= -bc. H with Phi >= tau + g/2 (all H != C_5): need eps tau + eps g/(2c-2) >= 0. If H has a cycle, g = (2-c)n >= 0. If H is a tree on n >= 2 vertices, g = 2(n-1) - cn and tau(2c-2) + g >= 2c - 2 - 2 + (2-c)n >= 2c-4+2(2-c) = 0.
  C_5: Phi - a tau - b g = Phi - 3 - g/2 + eps(3 + 5(2-c)/(2c-2)).  For c <= c*: = 2 - (3/2)c + eps(3 + 5(2-c)/(2c-2)) =: q_1(c), decreasing in c.  For c >= c*: Phi >= 2(5-c*-c) and the value is >= 2 - 2c* + c/2 + eps(3 + 5(2-c)/(2c-2)) =: q_2(c).
   q_1(c*) = q_2(c*) = 2 - (3/2)c* + eps(3 + 5(2-c*)/(2c*-2)) = 0 (this defines eps: 2 - 3c*/2 = -(7-3sqrt5)/4 = -0.0729490, bracket = (17+5sqrt5)/4 = 7.0450850). q_2 is convex, q_2'(c*) = 1/2 - (5/2)eps/(c*-1)^2 = 0.322 > 0. So q_1 >= 0 on (4/3,c*], q_2 >= 0 on [c*,2].
  Hence LE >= 2a tau = lambda_0 tau. Equality would need a C_5 component and c = c*, which is irrational; so the inequality is strict (if there is no C_5, (i)). In x K_2 + y C_5 with x/y -> 5(1+sqrt5)/4 we have c -> c* and LE/tau -> (5+4sqrt5)/((17+5sqrt5)/4) = lambda_0. QED

### 5.2 Theorem E (connected sparse graphs)
**Theorem E.** Let G be connected with n >= 3 vertices and n - 1 + gam edges. Then LE(G) >= 2 tau(G) + (kap/10) n - 6 gam - 2, kap = sqrt5 - 2 = 0.23607, and the last term -2 can be replaced by +2 if gam >= 1.
 In particular LE(G) > 2 tau(G) for every connected graph with cyclomatic number gam >= 1 and n >= 255 gam: for each fixed gam only finitely many connected graphs can violate LE >= 2 tau. (Trees: always true.)
*Proof.* *Trees.* Let T be a tree on n >= 3 vertices with l leaves; claim: ||L_T - 2I||_* >= 2 tau(T) + kap max(l, n/2 - 4l + 7) >= 2 tau(T) + kap (n+14)/10.
  Put p_v = d_v - 2 >= -1. (a) Pinch L_T - 2I = P - A to the edges of a maximum matching and the unmatched vertices. An edge uv gives sqrt((p_u-p_v)^2+4) if p_u p_v <= 0 and p_u + p_v if p_u, p_v >= 1; it is >= 2 always, an unmatched v gives |p_v|. Every leaf lies in its own block (n >= 3), and a block containing a leaf has excess
   >= sqrt5 - 2 (matched: p_u = -1, p_v >= 0) or 1 (unmatched). Total >= 2 nu + kap l, nu = tau.
  (b) [Repaired by the referee. The first version used tau(T) <= tau(R) + 2 #P_4 after removing P_4's, which is false for T = P_6.] A *run* is a component of the subgraph induced by the vertices of degree 2; it is a path. There are at most l - 2 vertices of degree >= 3, so at least n - 2l + 2 vertices of degree 2, in at most 2l - 3 runs (edges of the tree with the degree-2 vertices suppressed).
   Let M be a maximum matching. Two unmatched vertices in one run would give an augmenting path, so each run has at most one. From a run with a vertices drop the end vertices that M matches outside the run (at most 2). What is left is a path P_r with r >= a - 2, on which M has floor(r/2) edges.
   Pinch L_T - 2I to these paths (block -A(P_r)), the other edges of M and the other unmatched vertices. We need ||A(P_r)||_* >= 2 floor(r/2) + kap (r-2)/2 for all r >= 0. For r <= 2 this is trivial, and for r = 3 the norm is 2 sqrt2.
   For even r >= 4: 2/sin(pi/(2r+2)) - 2 >= 4(r+1)/pi - 2 >= r + kap (r-1)/2. For odd r >= 5 pinch off one end vertex and use this for r - 1, which gives (r-1) + kap (r-2)/2.
   So the runs have total excess >= (kap/2)[n - 2l + 2 - 4(2l-3)] = (kap/2)(n - 10l + 14). No leaf lies in a run and different leaves lie in different blocks, so the excess kap l from (a) can be added. Total >= 2 tau(T) + kap (n/2 - 4l + 7).
  Finally max(l, n/2 - 4l + 7) >= (n+14)/10 >= n/10.
 *General G.* dbar = 2 + 2(gam-1)/n. Let T be a spanning tree. L_G - L_T is a sum of gam Laplacians of single edges, of trace norm 2 each; ||(dbar-2)I||_* = 2|gam-1|; tau(G) <= tau(T) + gam. So LE(G) >= ||L_T - 2I||_* - 2gam - 2|gam-1| >= 2 tau(G) + kap n/10 - 4 gam - 2|gam-1|. QED

## 6. Triangle-free graphs (computer-assisted, exact arithmetic)
**Theorem F.** (i) For every triangle-free graph H and every real diagonal P = diag(p_u):  tr(P-A)^+ >= (4/5) tau(H) + (2/5) tr P. Hence LE(G) >= (8/5) tau(G) and QE(G) >= (8/5) tau(G) for every triangle-free G (QE: signless Laplacian).
 (ii) If H is triangle-free and p_u >= d_u - 4 for all u:  tr(P-A)^+ >= (6/7) tau + (3/7) tr P. Hence **LE(G) >= (12/7) tau(G) for triangle-free G of mean degree <= 4**, in particular for planar triangle-free graphs.
[LE: P = D - dbar I, trace 0, LE = 2 tr(P-A)^+; in (ii) dbar <= 4 gives p_u >= d_u - 4. QE: Q - dbar I = -((dbar I - D) - A), so QE = ||P - A||_* with P = dbar I - D of trace 0.]
*Constants.* a = 2b in (0,1): (a,b) = (4/5,2/5), resp. (6/7,3/7). PM := a/(1-b), PN := a/b = 2.
### 6.1 Notation
X = P-A = M-N, M = X^+, N = X^-, MN = 0. mu_u = M_uu, nu_u = N_uu, p = mu-nu, D = max(mu,nu), m = min(mu,nu), G = mu - bp = (1-b)mu + b nu. Edge uv: t = -M_uv, N_uv = 1-t. Non-adjacent u != w: M_uw = N_uw. |xi_u|^2 = sum of M_uw^2 over non-neighbours w != u. x_u = 1/d_u.
 Minors: t^2 <= mu_u mu_v, (1-t)^2 <= nu_u nu_v. (MN)_uu = 0: sum_{v~u} t(1-t) = D_u m_u + |xi_u|^2. Deleting N[v] (v not isolated): tr X^+ >= tr X[V-N[v]]^+ + sum_{N[v]} mu_u + |xi_v|^2/D_v. [bounded-degree/PROOF.md, Lemmas 1-3 and (1.1).]
### 6.2 Induction on |V|
 (Both hypotheses pass to induced subgraphs.) *Isolated x:* mu_x = p_x^+ >= b p_x. *Peeling:* if G_x >= a delete x. *Leaf v with neighbour u:* delete both; G_u + G_v >= 2(1-b)|t| + 2b|1-t| >= 2b = a. So assume all d_u >= 2 and G_u < a. Then mu < a/(1-b), nu < a/b, so -PN < p < PM, |t| < PM, |1-t| < PN;
 and m <= a - (1-b)p (p >= 0), m <= a - b|p| (p <= 0).
 By 6.1, tau(H) <= tau(H-N[v]) + d_v and induction, tr X^+ - a tau - b tr P >= T_v := sum_{u in N[v]} G_u + |xi_v|^2/D_v - a d_v. It is enough to find weights w_v > 0 with sum_v w_v T_v >= 0.
### 6.3 Inequalities at a vertex u
 B = N(u), d = |B|. **B is independent**, so M[B] - N[B] = diag(p_v): M[B] and N[B] have the same off-diagonal part K. t = (t_uv), 1-t vectors on B. M[B] - tt^T/D_u and N[B] - (1-t)(1-t)^T/D_u are PSD (also with mu_u, nu_u for D_u if positive).
 (K) sum t(1-t)/D_u - m_u = |xi_u|^2/D_u >= 0.
 (R) sum_v [nu_v + p_v x - t^2/D_u] >= 0;  (Q) sum_v [mu_v - p_v x - (1-t)^2/D_u] >= 0. [J/d and I - J/d as in bounded-degree/PROOF.md section 3; e(B) = 0.]
 (R') p_u <= 0, any s: sum_v [ m_u(nu_v + p_v x) - m_u t^2/D_u - (|p_u|/D_u)(2st - s^2) ] >= 0.   (Q') p_u >= 0, any s: sum_v [ m_u(mu_v - p_v x) - m_u(1-t)^2/D_u - (p_u/D_u)(2s(1-t) - s^2) ] >= 0.
   [(R') is in bounded-degree/PROOF.md. (Q') is its mirror image: if nu_u = 0 all t = 1. Otherwise, rho = mean of 1-t, V its variance sum: sum mu_v = tr M[B] >= V/mu_u + tr((J/d)N[B]) + x sum p_v >= V/mu_u + d rho^2/nu_u + x sum p_v; multiply by nu_u = m_u and use d rho^2 >= sum (2s(1-t) - s^2).]
 (X1) sum_v (t^2/D_u - nu_v)^+ <= PM;  (X2) sum_v ((1-t)^2/D_u - mu_v)^+ <= PN. [Apply (R), (Q) to the subset B' of B on which the bracket is positive, instead of B: they hold for every non-empty subset, with x = 1/|B'|. Then use p_v < PM, -p_v < PN.]
 **(Y1) new.** For every real vector y on B:  nu_u >= sum_v [ 2 y_v (1-t_v) - y_v^2 (nu_v + (d-1)mu_v) ].   **(Y2)**  mu_u >= sum_v [ 2 z_v t_v - z_v^2 (mu_v + (d-1)nu_v) ].
   [M[B] PSD gives y^T M[B] y <= (sum |y_v| sqrt(mu_v))^2 <= d sum mu_v y_v^2, so y^T K y <= (d-1) sum mu_v y_v^2 and y^T N[B] y <= sum (nu_v + (d-1)mu_v) y_v^2. N[B + u] PSD, test vector (1,-y): 0 <= nu_u - 2 sum y_v(1-t_v) + y^T N[B] y. (Y2): exchange M and N; M_uv = -t_v, test vector (1,z).]
   Since y is an arbitrary vector, y_v may be chosen as any function of the states of u and v, the degree and t.
### 6.4 The edge inequality
 Multipliers are functions of the class of (d,p,m) of a vertex: w > 0, 0 <= k <= w, l, q, r, L, M, Y, Z >= 0, s. With w_v|xi_v|^2/D_v >= k_v|xi_v|^2/D_v, summing 6.3 over all vertices gives sum_v w_v T_v >= sum_{edges} [e(u;v) + e(v;u)], where
  e(u;v) = w_u[G_u x_u + G_v - a] + k_u[t(1-t)/D_u - m_u x_u] - l_u[(R) summand] - q_u[(Q) summand] - r_u[(R') or (Q') summand, by the sign of p_u]
           + L_u[(t^2/D_u - nu_v)^+ - PM x_u] + M_u[((1-t)^2/D_u - mu_v)^+ - PN x_u] + Y_u[ eta1 - nu_u x_u ] + Z_u[ eta2 - mu_u x_u ],
  eta1 = max(0, sup_y {2y(1-t) - y^2(nu_v+(d_u-1)mu_v)}), eta2 likewise. So the theorem follows from **(EI)** e(u;v) + e(v;u) >= 0 for all pairs of admissible states.
### 6.5 Certificate
 `cert/tf4.txt`, `cert/tfall.txt`: line 1: a b PM PN and the range [-1, PM] of t; then per cell: list of degrees (0 stands for infinity), p-interval, m-interval, k0 k1 l0 l1 l2 q0 q1 q2 r0 r1 s L M Y Z w  (k = k0+k1p, l = l0+l1p+l2m, q likewise, r = r0+r1p).
 Degrees: (ii) d <= 5, since d - 4 <= p < 3/2. (i) d = 2, 3, {4,5,6}, {7..12} individually, and [13,infinity): there Y = Z = 0, the edge expression is affine in x_u and in x_v, so the end points x = 1/13 and x = 0 suffice.
 Line 2 of a .txt file is the number of cells, and each cell starts with the length of its degree list. In a tree file, `R i d j e` starts the root for cell i with degree d and cell j with degree e; `S k` halves coordinate k = 0..4 of (p_u,m_u,p_v,m_v,t), and the lower half comes first; `L` is a leaf.
 A leaf lists y1..y6, then theta for (L,M,Y,Z) of e(u;v), then theta for e(v;u), then y, z of e(u;v), then y, z of e(v;u). The y1..y6 and theta are in units of 1/4096, and the last four numbers are in units of 1/256. (R') or (Q') is chosen by the sign of p on the cell.
 Tree files: bisection of the box (p_u,m_u,p_v,m_v,t); at a leaf: y1..y6 >= 0, theta_1..theta_8 in [0,1], y, z for each direction. (.)^+ and eta are bounded below by theta times the expression inside, for the given y, z. Leaf test: all 243 Bernstein coefficients of
   D_uD_v(e(u;v)+e(v;u))_lower - (y1 + y5 D_uD_v)(mu_u mu_v - t^2) - (y2 + y6 D_uD_v)(nu_u nu_v - (1-t)^2) - y3(a-G_u) - y4(a-G_v)
 are >= 0; this polynomial has degree <= 2 in each of the five variables (k has no m-slope and w, L, M, Y, Z are constant on cells for this reason).
 Checkers: `chkT.py` (fractions) and `chkF.py` (integers; same tiling and coverage tests, taken from chkT.py). Results:
   (ii) tf4: 15 cells, 120 roots, 13886 leaves: both checkers pass.   (i) tfall: 30 cells, 3081 roots, 66622 leaves (files tfall_a..d.tree): chkF.py passes, coverage complete. The referee's `myF.cpp`, written from the text, accepts both.   QED
 Tests (`test_T.py`, floating point): on true matrices for random triangle-free graphs all inequalities of 6.3 hold, sum w T >= sum of edge terms, and the edge terms are >= 0.015, resp. 0.02. A changed multiplier makes the checker fail.
### 6.6 Remark
 (Y2) with z >= 0 holds for EVERY graph: M[B] = N[B] + diag(p) - A[B] and z^T A[B] z >= 0. So mu_u >= sum_v (t_uv^+)^2/(mu_v + (d_u-1)nu_v) in general. (Y1) holds in general with lambda_max(A[N(u)]) added to the denominator. These are not used in the earlier certificates and may improve them.
 What limits (i),(ii): for all real P the constant a cannot exceed about .983 (C_5 with P = .618 I; numerical). The linear programme becomes infeasible for (ii) between a = 6/7 and 7/8 with these families.

## 7. Examples (exact, by hand from the spectra)
 * Line graphs, claw-free graphs: L(K_5) (6-regular, 10 vertices, alpha = 2, Laplacian 0, 5^4, 8^5) + 2 K_5, dbar = 5: LE = 2*5*3 = 30, tau = 8 + 8 = 16, ratio **15/8**. L(K_{p,p}) with K_p gives exactly 2 for every p.
 * Any class containing C_5 and K_2 (planar, outerplanar, triangle-free, girth >= 5, cacti, line graphs ...): lambda_0 = 1.97929 (Theorem D).
 * K_4-free: 3 H + 5 K_3, H the 9-vertex graph HCrb`qi (Laplacian 0, 2, 3^4, 6^3; alpha = 3; 16 edges), dbar = 3: LE = 54, tau = 28, ratio 27/14 = 1.9286.
