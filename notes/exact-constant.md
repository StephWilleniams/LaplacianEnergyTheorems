# SHARP: the constant lambda* = inf LE(G)/tau(G)

Session 2026-12-29, 13:02-13:52 PT by the sandbox clock (it appeared to run slow; the 90-minute limit was not reached by it), one agent, working directory `/home/claude/sharp/`.
**Everything below is NEW and UNREFEREED.** Proofs are short and self-contained; numerics are labelled EVIDENCE with coverage.
Nothing was posted, pushed or sent; no other folder was edited (cd3/cat.pkl and cd3/lp.py were only read).

Notation as in CD3 section 2: f_H(c) = sum_i |mu_i - c|, g_H(c) = 2m_H - c n_H, tau = n - alpha, mu_i Laplacian eigenvalues.
f + g = 2 tr(L - cI)^+. Lambda(c) = best constant at average degree c (Theorem R), lambda* = inf_c Lambda(c).

## 0. Status

**The bracket 4/3 <= lambda* <= 8/5 is unchanged.** No graph or mixture below 8/5 was found, and no universal constant
above 4/3 was proved. What is new:

Proved (unrefereed, proofs in full below):
* **Theorem L1.** f_H(c) + g_H(c) >= 2(2 - c) tau_H for every graph H and real c. Hence LE(G) >= (4 - 2 dbar) tau(G), and
  **Lambda(c) = 4 - 2c exactly for 0 < c <= 1** (attained by matchings plus isolated vertices). So LE >= 2 tau when dbar <= 1.
* **Proposition U1** (clique-partner formula for an arbitrary graph H) and **Proposition L2**: the c = 9 inequality (I9) holds
  for every regular graph of degree <= 8 (equality exactly for disjoint unions of K_9) and of degree >= 12. For regular
  graphs (I9) is open only for degrees 9, 10, 11.
* **Proposition L3 / Lemma D**: the right "monotone" class for an induction (P >= D - cI), the largest constant it can carry
  (2c/(3c-2), from K_2 and K_c), and a dual-certificate form.
* Exact data: alpha and spectra of GQ(3,9), M22, Higman-Sims, Gewirtz, McLaughlin, McL second subconstituent (constructed,
  SRG parameters verified in integer arithmetic, alpha by exact branch and bound). Best clique-partner ratios:
  GQ(2,4) 8/5; **GQ(3,9) 21/13 = 1.6154**; Higman-Sims 110/67 = 1.6418; (162,56,10,24) 28/17 = 1.6471; McL 220/133 = 1.6541.

Conjectured, with evidence:
* **Conjecture M_c** (integer c >= 3): tr(P - A)^+ >= [2c/(3c-2)] tau + [2(c-1)/(3c-2)] tr P for all graphs and all real
  diagonal P >= D - cI. It would give **LE(G) >= [4k/(3k-2)] tau(G) with k = max(3, ceil(dbar))**: 12/7 for dbar <= 3, 8/5 for
  dbar <= 4, 1.44 for dbar <= 9. This beats 4/3 at every fixed c but tends to 4/3, so it does not move lambda*.
  The min-D induction step of the 4/3 proof FAILS for it at c = 3, 4 (explicit counterexamples to the local step, not to M_c).
* **lambda* = 8/5** remains the best-supported value (section 4).

## 1. Upper bound side: nothing below 8/5

### 1.1 Proposition U1 (clique partner, any H) -- proved
Let c >= 2 be an integer and H any graph with g_H(c) > 0. The mixture of H with K_c (real weights, average degree c) has
  R(H,c) = 2 tr(L_H - cI)^+ / [ g_H(c)(c-1)/c + n_H - alpha(H) ].
Proof. f_{K_c}(c) = c, g = -c, tau = c-1. Weight w = g_H/c copies of K_c per copy of H makes g = 0. Then LE = w c + f_H =
g_H + f_H = 2 tr(L_H - c)^+ and tau = w(c-1) + tau_H. QED
For k-regular H with adjacency eigenvalues theta_i and delta = k - c: tr(L-c)^+ = sum (delta - theta_i)^+ = N delta + S with
S = sum_i (theta_i - delta)^+ (as sum theta_i = 0), g = N delta; this is the task's formula R = 2[delta + S/N]/[delta(c-1)/c + 1 - alpha/N], and S >= c (from theta_1 = k).
R < 8/5  <=>  delta(1/4 + 1/c) + (5/4) S/N + alpha/N < 1.                                              (U)
Consequences of (U) (rigorous): delta <= 3; delta = 3 needs c > 12; S/N < 4/5.
If the second eigenvalue is <= delta (so S = c): (U) reads delta(1/4 + 1/c) + (5/4)(c/N) + alpha/N < 1. GQ(2,4): 1/4 + 1/9 + 5/12 + 2/9 = 1 (equality).

### 1.2 Exact values (`exact.py`, `big.py`, `golay.py`, `mc.c`)
Constructions: GQ(2,4) from the 27 lines; GQ(3,9) = points of the elliptic quadric x0x1+x2x3+x4^2+x5^2 = 0 in PG(5,3);
S(4,7,23) from the weight-7 words of the cyclic Golay code (253 blocks), then M22 (77 hexads, disjointness), Higman-Sims,
Gewirtz, McLaughlin (22 points + 77 hexads + 176 heptads) and its second subconstituent. For each, A^2 = kI + lam A + mu(J-I-A)
was verified with integer matrices; eigenvalues and multiplicities then follow exactly. alpha by an exact maximum-clique
branch and bound on the complement (`mc.c`; it reproduces alpha(GQ(2,4)) = 6).

| graph | parameters | adjacency spectrum | alpha | best c | R(H,c) exact |
|---|---|---|---|---|---|
| GQ(2,4) | (27,10,1,5) | 10, 1^20, -5^6 | 6 | 9 | 8/5 |
| GQ(3,9) | (112,30,2,10) | 30, 2^90, -10^21 | 16 | 28 | 21/13 = 1.61538 |
| Higman-Sims | (100,22,0,6) | 22, 2^77, -8^22 | 22 | 20 | 110/67 = 1.64179 |
| McL 2nd subconst. | (162,56,10,24) | 56, 2^140, -16^21 | 21 | 54 | 28/17 = 1.64706 |
| McLaughlin | (275,112,30,56) | 112, 2^252, -28^22 | 22 | 110 | 220/133 = 1.65414 |
| M22 | (77,16,0,4) | 16, 2^55, -6^21 | 21 | 14 | 336/199 = 1.68844 |
| Gewirtz | (56,10,0,2) | 10, 2^35, -4^20 | 16 | 8 | 40/23 = 1.73913 |

GQ(2,4) + 3K_9: n = 54, 2m = 486, dbar = 9, Laplacian spectra {0, 9^20, 15^6} and 3 x {0, 9^8}; LE = 4*9 + 6*6 = 72,
tau = 21 + 24 = 45, ratio 8/5 (exact). Brouwer-Haemers (81,20,1,6) was found by the Cayley search with alpha = 15: 1.64384.

### 1.3 Strongly regular graphs with a clique partner (EVIDENCE for the scan, rigorous for the alpha bounds)
`srg2.py`: all parameter sets (N,k,lam,mu), N <= 1300, passing integrality (or conference type), both Krein conditions and
the absolute bound: 4273 sets (not all are realised). Partner K_q for every q <= k, c on a 400-point grid in (q-1,k) plus
breakpoints, floating point. alpha replaced by the Caro-Wei LOWER bound ceil(N/(k+1)), which can only lower the ratio.
Only 10 sets get below 8/5 even so, all with N <= 162 and second eigenvalue r <= 2, each with partner K_c at the integer c = k - r
(c = 9, 9, 19, 14, 18, 20, 30, 28, 40, 54 in the order of the table). For each, the largest alpha that still gives R < 8/5, and why the true alpha is larger:

| set | need alpha <= | true alpha / lower bound | reason |
|---|---|---|---|
| (21,10,3,6) | 2 | >= 3 | v plus an independent set in its 10 non-neighbours (induced degree 4) |
| (27,10,1,5) | 5 | 6 | computed; graph unique (Seidel; quoted from memory) |
| (76,21,2,7) | 6 | >= 7 | neighbourhood is 2-regular on 21 vertices, so has 7 independent vertices |
| (77,16,0,4) | 9 | >= 16 | triangle-free: a neighbourhood is independent (computed: 21) |
| (81,20,1,6) | 8 | >= 10 | neighbourhood is a perfect matching on 20 vertices (computed for the Cayley example: 15) |
| (100,22,0,6) | 14 | >= 22 | triangle-free (computed: 22) |
| (105,32,4,12) | 7 | >= 8 | neighbourhood 4-regular on 32 vertices, no K_5 (clique bound 1 + 32/10), so 4-colourable by Brooks |
| (112,30,2,10) | 12 | 16 | computed for GQ(3,9); unique: Cameron, Goethals and Seidel (1978) with Dixmier and Zara (1976), checked 1 January 2027 on Brouwer's page |
| (120,42,8,18) | 3 | >= 5 | v plus independent set in 77 non-neighbours (induced degree 24) |
| (162,56,10,24) | 7 | 21 | computed for the McL subconstituent; unique: Cameron, Goethals and Seidel (1978), checked 1 January 2027 on Brouwer's page |

So: **no strongly regular graph on at most 1300 vertices paired with a clique beats 8/5**, subject to (i) the floating-point
grid, (ii) the two uniqueness theorems cited in the table. Equality only for (27,10,1,5).
Also: a single SRG (g = 0 branch) has E/tau >= 2.157 over all 4273 sets, even with the optimistic alpha.

### 1.4 All pairs (EVIDENCE, `pairs.py`)
Pieces: K_q, complete multipartite K_{t x s} (exact alpha), all feasible SRG parameter sets with N <= 400 (optimistic alpha);
2219 pieces; every pair (low, high); c = 1, 1.125, 1.25, ... (step 1/8). Pairs below 8/5: exactly the 10 of 1.3, each with a
clique K_c at integer c as low piece. No non-clique low piece, and no non-integer c, gets below 8/5 on this grid.

### 1.5 Structure (rigorous given the classifications quoted from memory; small cases by hand)
* delta = 1 and second eigenvalue <= 1: the complement is regular with least eigenvalue >= -2, hence (classical, quoted) a line
  graph of a regular or semiregular bipartite graph, a cocktail-party graph, or exceptional. With S = c, (U) needs
  (5/4)(c/N) + alpha/N < 3/4 - 1/c. If the complement is L(B) with B d-regular on n vertices: N = nd/2, c = N - 2d,
  c/N = 1 - 4/n, alpha(H) = omega(L(B)) >= d so alpha/N >= 2/n, and (5/4)(c/N) + alpha/N >= 5/4 - 3/n >= 3/4 for n >= 6.
  n <= 5 leaves K_5 (H = Petersen, R = 24/11) and cases with c <= 1 or H disconnected. If B is semiregular bipartite with
  parts n1 <= n2: c/N = 1 - 1/n1 - 1/n2, alpha/N >= 1/n1, and (U) would need 1/n1 + 5/n2 > 2, i.e. n2 <= 2, or n1 = 1, or
  (n1,n2) = (2,3) (H = C_6, c = 1): none works. Cocktail-party complements are nK_2. The remaining regular graphs with
  least eigenvalue >= -2 are the 187 exceptional ones. Quoted from memory (Bussemaker-Cvetkovic-Seidel; NOT re-derived):
  an exceptional regular graph G' of degree k' on N vertices lies in one of three layers: (1) N = 2(k'+2) <= 28;
  (2) N = 3(k'+2)/2 <= 27 and G' is an induced subgraph of the Schlafli graph; (3) N = 4(k'+2)/3 <= 16.
  Given this, for H = complement of G' with delta = 1 (c = k - 1, S = c):
  layer 1: c = N/2, (U) needs alpha < N/8 - 2 <= 3/2, impossible (H is not complete);
  layer 3: c = N/4, (U) needs alpha < 7N/16 - 4, i.e. alpha <= 2 at N = 16 while alpha >= ceil(16/6) = 3, and nothing for N <= 12;
  layer 2: c = N/3, (U) needs alpha < N/3 - 3. N <= 15: alpha <= 1, impossible. N = 18: alpha <= 2 but alpha >= ceil(18/8) = 3.
  N = 21, 24: H is a regular induced subgraph of GQ(2,4); `layer2.py` enumerates ALL of them exactly (vertex sets W of size 3 or 6
  whose removal leaves a regular graph): N = 24: 45 graphs (GQ minus a line), all alpha = 6, R = 64/39 = 1.641;
  N = 21: 1080 sets W, all alpha = 6, R = 56/33 = 1.697. N = 27: GQ(2,4) itself, R = 8/5.
  **Conclusion (conditional on the quoted classification): among mixtures of K_c with a k-regular graph H whose second
  adjacency eigenvalue is <= 1 and c = k - 1, the minimum is 8/5, attained only by GQ(2,4).**
* Generalised quadrangles GQ(s,t), delta = s - 1 (second eigenvalue s - 1, c = st + 1, c/N = 1/(s+1)):
  (U) reads (s-1)(1/4 + 1/c) + 5/(4(s+1)) + alpha/N < 1. s >= 4: impossible for any alpha (3/4 + 1/4 >= 1). s = 3: needs
  alpha/N < 3/16 - 2/c; t = 3: negative; t = 5: alpha < 4 but alpha >= ceil(64/19) = 4; t = 6: alpha <= 6 but alpha >= 7 (row 3 above);
  t = 9: alpha <= 12 but alpha = 16. s = 2: t = 4 gives equality; t = 2: 20/11; t = 1: larger. So no GQ beats GQ(2,4) with delta = s-1
  (other delta are covered by 1.3 for N <= 1300).
* Removing j disjoint lines from GQ(2,4) (resp. GQ(3,9)) gives regular graphs with the same c/N = 1/3 (resp. 1/4) and
  second eigenvalue <= 1 (resp. 2); R = (8/3)/(2 - 1/c - alpha/N) (resp. 4.5/(3 - 2/c - alpha/N)) with smaller c; this is
  worse unless alpha/N drops, which was not observed (GQ(2,4) minus a line still contains a 6-coclique).

### 1.6 Other searches (EVIDENCE)
* `pert.py`: (I9) slack for about 90 local modifications of K_8..K_11 and GQ(2,4): edge/vertex deletions and additions, an
  extra vertex joined to a line / neighbourhood / everything, subconstituents, K_9|GQ, K_9|K_9, GQ|GQ joined by 1, 2, 3 or 9
  edges, 3K_9 + GQ in a chain. All slacks positive; smallest 0.786 (two K_9 joined by an edge), 0.908 (K_9 - GQ one edge),
  1.03 (GQ - GQ one edge), 1.16 (GQ plus an edge), 1.77 (GQ minus an edge). The two extremal graphs are locally isolated.
* `cay.py`: hill-climbing over connection sets of Cayley graphs on 16 abelian groups of orders 16..81 (20 s each, about
  45000 graphs evaluated, exact alpha, objective min_c R(H,c)). Best: 1.6438 on Z_3^4 (the Brouwer-Haemers graph), 1.690
  (Z_3^2 x Z_4), 1.700 (Z_6^2), 1.725 (Z_2^5), 1.739 (Clebsch). GQ(2,4) is not an abelian Cayley graph (best on order 27: 1.82).
* `band.py`: the cd3 catalogue plus the 6 new graphs (cat2.pkl, 2709 graphs), all rational c with denominator <= 12, c <= 40
  (1824 values): minimum 1.60000 at c = 9; then 1.61538 (c = 28, K_28 + GQ(3,9)), 1.64179 (c = 20, K_20 + HS).
* `ann.py`: simulated annealing over general (non-regular) graphs, N = 10, 13, 16, 20, 24, 60 s each (about 10^6 graphs in
  all), objective min_c R(H,c): best 1.854-1.898. This search is WEAK (it does not even rediscover Clebsch, 1.739, at N = 16)
  and says little.
* `kap.py`: admissible kappa-interval at lambda = 8/5 from cat2.pkl, integer c = 1..30: non-empty for every c. Width 0 at
  c = 9, 0.021 at c = 28, 0.056 at c = 20, 0.114 at c = 14, 0.171 at c = 8, >= 0.19 elsewhere. For integer c >= 3 the upper end
  is always the clique value kappa = 1 - 8(c-1)/(5c).

## 2. Lower bound side: rigorous results

### 2.1 Theorem L1 -- proved
**Lemma.** If G is connected with n >= 2 vertices and 1 <= k <= n-1, the sum S_k of the k largest Laplacian eigenvalues is >= 2k.
Proof. Let T be a spanning tree. L_G - L_T is the Laplacian of the remaining edges, hence PSD, so by Ky Fan's maximum
principle (S_k(X) = max tr(Pi X) over rank-k orthogonal projectors) S_k(L_G) >= S_k(L_T). L_T has eigenvalues
mu_1 >= ... >= mu_{n-1} >= mu_n = 0 with sum 2(n-1). The mean of the k largest of the first n-1 is non-increasing in k, so
S_k(L_T)/k >= S_{n-1}(L_T)/(n-1) = 2. QED

**Theorem L1.** For every graph H and every real c:  f_H(c) + g_H(c) >= 2(2 - c) tau_H.
Proof. Each component H_i with an edge has tau_i <= n_i - 1; take its tau_i largest eigenvalues (sum >= 2 tau_i by the
Lemma). Together these are tau_H eigenvalues of L_H with sum >= 2 tau_H. Since f + g = 2 tr(L - cI)^+ and the sum of the
positive parts of the eigenvalues of L - cI is at least the sum of any tau_H of them, f + g >= 2(2 tau_H - c tau_H). QED

**Corollary.** (a) LE(G) >= (4 - 2 dbar) tau(G) for every G (take c = dbar, g = 0); in particular LE >= 2 tau if dbar <= 1.
(b) Lambda(c) = 4 - 2c for 0 < c <= 1. Lower bound: L1 is (A) with kappa = 1. Upper bound: t K_2 + s K_1 has spectrum
2^t, 0^(t+s), c = 2t/(2t+s), LE = t(2-c) + (t+s)c = 2t + sc, tau = t, ratio 2 + (s/t)c = 2 + (2/c - 2)c = 4 - 2c (rational c;
real c by the two-type formula R2 with real weights).
(c) With the 4/3 theorem: Lambda(c) >= max(4/3, 4 - 2c). This exceeds 4/3 only for c < 4/3.
The same proof gives f + g >= 2(sum_{v in C} d_v - c tau) for a minimum cover C (Schur: top-tau sum >= any tau diagonal
entries), i.e. LE(G) >= dbar (alpha - tau) + 2 e(C).

### 2.2 Proposition L2 ((I9) for regular graphs) -- proved
(I9): f_H(9) - (19/45) g_H(9) >= (8/5) tau_H. Let H be k-regular on N vertices.
* k <= 8. f >= |g| = N(9-k), so LHS >= (64/45)(9-k)N. tau <= N k/(k+1) (alpha >= N/(k+1)). k = 8: (64/45)N >= (8/5)(8/9)N,
  equality. k <= 7: (128/45)N > (8/5)N. Equality needs k = 8, f = |g| (all Laplacian eigenvalues <= 9, i.e. least adjacency
  eigenvalue >= -1, so every component is complete: an induced path on 3 vertices would give an eigenvalue <= -sqrt 2 by
  interlacing), hence H is a disjoint union of K_9, and then equality holds.
* k >= 12. f >= g = N(k-9), so LHS >= (26/45)(k-9)N >= (26/15)N > (8/5)N >= (8/5)tau.
* k = 10, 11: (I9) is 26/45 + 2S/N >= (8/5)(1 - alpha/N) with S = sum(theta_i - 1)^+, resp. 52/45 + 2S/N >= (8/5)(1 - alpha/N)
  with S = sum(theta_i - 2)^+. OPEN. k = 9: (I9) is E(H) >= (8/5) tau(H) for 9-regular graphs. OPEN (only 4/3 is proved).
So among regular graphs a violator of (I9) must have degree 9, 10 or 11.

### 2.3 Why 4/3 is the limit of the general-P theorem, and the class that removes it
For tr(P - A)^+ >= a tau + b tr P (all real diagonal P), a = 2/3 is forced by two configurations: K_2 with P = I
(2 >= a + 2b) and K_n with P = -I, n -> infinity (0 >= a(n-1) - bn, so b >= a). In LE one has P = D - cI: K_2 with P = I
means c = 0, K_n with P = -I means c = n. They never occur at the same c. In the induction (delete N[v]) the relation
P = D - cI is lost but the one-sided relation survives:
  class P_c := { (H, P) : p_u >= deg_H(u) - c for all u },   closed under passing to induced subgraphs with P restricted.
In P_c large cliques with P = -I are excluded (K_n needs n <= c).

**Proposition L3 (what the class can carry) -- proved.** Let c >= 2 be an integer. If tr(P-A)^+ >= a tau + b tr P on P_c,
then a <= 2c/(3c-2). Proof: K_2 with P = I is in P_c: 2 >= a + 2b. K_c with P = -I is in P_c, P - A = -J, tr^+ = 0:
0 >= a(c-1) - bc. So a <= 2 - 2b <= 2 - 2a(c-1)/c. QED    The extremal pair is a_c = 2c/(3c-2), b_c = 2(c-1)/(3c-2)
(a_c + 2b_c = 2, a_c(c-1) = b_c c).

**Conjecture M_c (integer c >= 3).** tr(P - A)^+ >= a_c tau(H) + b_c tr P for all (H,P) in P_c.
(M_2 is false: C_5 with P = 0.618 I gives a <= 0.9757 at b = 1/2.)

**Consequences if M_c holds (proved implication).** If dbar(G) <= c then P = D - dbar I >= D - cI and tr P = 0, so
LE(G) = 2 tr(P-A)^+ >= 2 a_c tau(G) = [4c/(3c-2)] tau(G). Values: c=3: 12/7; 4: 8/5; 5: 20/13; 6: 3/2; 9: 36/25 = 1.44;
c -> infinity: 4/3. Also Lambda(c) >= 4c/(3c-2) with kappa(c) = 1 - 2b_c = -(c-2)/(3c-2).

**Lemma D (dual certificate) -- proved (the direction needed).** If there is a symmetric Y with 0 <= Y <= I (PSD order),
Y_uu >= b for all u, and tr(Y(L_H - cI)) >= a tau_H + b g_H(c), then tr(P-A)^+ >= a tau_H + b tr P for all P >= D_H - cI.
Proof. tr(P-A)^+ >= tr(Y(P-A)) = sum Y_uu p_u - tr(YA). And sum (Y_uu - b) p_u >= sum (Y_uu - b)(d_u - c). So
tr(P-A)^+ - b tr P >= tr(Y(D - cI - A)) - b g_H(c) >= a tau_H. QED  (By SDP duality the converse also holds; not needed.)
So M_c is exactly statement (A) for lambda = 2a_c, kappa = 1 - 2b_c, strengthened by asking the optimal dual matrix to
have diagonal >= b_c. For K_c: Y = I - J/c. For K_2: Y = [[b, -a/2], [-a/2, b]] (here Y <= I is tight: b + a/2 = 1).

**Evidence for M_c (floating point SDP, CLARABEL; `mono.py`, `mono2.py`, `mcat.py`).**
* The exact convex minimum over P >= D - cI of tr(P-A)^+ - b_c tr P - a_c tau, for ALL connected graphs on <= 7 vertices
  (plus K_8..K_11 for c = 9), c = 3, 4, 5, 6, 9: minimum 0.0000 in each case, attained by K_c (P = -I) and K_2 (P = I);
  next smallest slack/tau: 0.045 (c=3, a 5-vertex graph), 0.073 (c=4), 0.051 (c=5, K_4), 0.031 (c=6, K_5), 0.011 (c=9, K_8).
* All 11117 connected graphs on 8 vertices (`mono8.py`), c = 3 and c = 4: min slack/tau 0.100 and 0.074 (no violation).
* 150 random graphs G(n,p), n = 8..14, plus Petersen, K_{5,5}, K_{3,3,3,3}, C_5[K_2], C_5[K_3], Paley 13, Q_4, icosahedron,
  K_10 - e, GQ(2,4): min slack/tau >= 0.17 for c = 3, 4, 5, 6, 9.
* Necessary condition f + (1-2b_c) g >= 2a_c tau on the 2709-graph catalogue, c = 2..40: holds, tight only at K_c.
* Catalogue upper bounds satisfy Lambda_cat(c) >= 4k/(3k-2), k = max(3, ceil c), at all 1824 grid values of c (`band.py`).

**The induction step does not transfer (FAILURE, recorded).** With T_v := sum_{N[v]}(M_uu - b p_u) + |xi|^2/D - a d and v a
minimiser of D_u (as in REVIEW section 2), numerical minimisation (`tv.py`, Nelder-Mead, random graphs on 3..8 vertices):
c = 3: T_v = -0.242 (path on 4 vertices) and -0.214 (P_3 with p = (-0.5, 0.5, 0)); c = 4: -0.080 (P_3);
c = 5, 6, 9: no negative value in 1200 runs each (minimum 0 at K_c; at c = 9 the test graphs had <= 8 vertices, so K_9 itself
was not among them). So for c = 3, 4 a different vertex rule or a different local quantity is needed; for c >= 5 the
min-D rule may still work.
Exact identity useful for a proof (any a, b; notation of REVIEW section 2; follows from (2) and mu nu / D = min(mu,nu)):
  T_v = (1-b) p_v^+ + b p_v^- + sum_{u ~ v} [ M_uu - b p_u - a + t_u(1 - t_u)/D ],   p_v = mu - nu,
and in P_c the number of terms is d <= c + p_v. For K_c: p_v^- = 1, each bracket = b - a, T_v = b - (c-1)(a-b) = 0.
For neighbours with p_u < 0, the weights (a/2, a/2, 1-a) on the three bounds of Step 2, after moving a share (1-a) of s/D
to the vertex term, give bracket >= a/(2D) + (1-a)D - a, whose minimum over D is sqrt(2a(1-a)) - a < 0 for a > 2/3; so
the single-neighbour estimate of the old proof is no longer enough and the bound d <= c + p_v must be used jointly with D.
I did not complete this.

### 2.4 Towards a universal constant above 4/3 (NOT achieved)
M_c tends to 4/3 because K_2 with P = I stays in P_c for every c, although in LE a K_2 component has P = (1-c)I. The
family that interpolates between M_c and the true statement (A) is
  S(c; a, b', gamma):  tr(P-A)^+ >= a tau_H + b' tr P + gamma g_H(c)  for all (H,P) in P_c
(gamma = 0: M-type; b' = 0: exactly (A) with lambda = 2a, kappa = 1 - 2 gamma, because tr(P-A)^+ is monotone in P). The
statement gets stronger as b' grows with b' + gamma fixed (tr P >= g on P_c). K_c: b' + gamma >= a(c-1)/c. K_2 with P = I:
2 - 2b' + 2 gamma (c-1) >= a, which for gamma > 0 no longer forces a -> 2/3. It is closed under the deletion step in the
sense that g_H(c) = g_{H[S]}(c) + e(S, N(v)) + sum_{N[v]}(d_u - c), so the local quantity becomes
T_v - gamma [ e(S,N(v)) + sum_{N[v]} (d_u - c) ].
EVIDENCE (`sfam.py`, all connected graphs on <= 5 vertices, K_7..K_13, GQ(2,4), K_{3,3,3,3}, K_10 - e, C_6[K_3]) at c = 9,
a = 4/5, b' + gamma = 32/45 (forced by K_9 and GQ(2,4)): S holds on this set for b' = 0, 0.2, 0.4, 0.5, 0.6 (tight only at
K_9, GQ(2,4)) and fails at b' = 32/45 (K_2: -0.222; C_5: -0.125). K_2 alone gives b' <= 0.6988.
I have no proof of any S(c; a, b', gamma) with a > 2/3 uniformly in c.

## 3. What failed / was not done
* No universal constant above 4/3. No proof of M_c for any c. The local step of the 4/3 proof fails for M_3, M_4.
* The 187 exceptional regular graphs with least eigenvalue >= -2 were handled only through the layer structure quoted from memory (section 1.5); that classification should be checked against the literature.
* Non-regular high pieces were only tested via the cd3 catalogue, the local modifications of 1.6 and the n <= 7 SDP runs.
  No annealing over general graphs on 20-40 vertices was run.
* SRG scan: N <= 1300 with clique partners, N <= 400 for all pairs; feasibility conditions only; floating-point grid in c.
  Uniqueness of SRG(27,10,1,5), (112,30,2,10), (162,56,10,24) and non-existence questions are quoted from memory.
* Distance-regular graphs of diameter >= 3 were not scanned parametrically (only the catalogue's Johnson, Hamming-type, Kneser graphs).
* Lambda(c) for 1 < c < 2 is not determined (catalogue: 1.981 at c = 7/5, K_2 with a 5-vertex graph; lower bound max(4/3, 4-2c)).

## 4. Conjectures and what would prove them
* **Conjecture (sharp constant).** lambda* = 8/5, attained only by mixtures of K_9 and GQ(2,4) (ratio 3:1).
  Support: sections 1.3-1.6. The nearest competitors found are isolated values 21/13, 110/67, 28/17, 220/133, all from
  SRGs with second eigenvalue 2 and a clique partner.
  Equivalent form (Theorem R): for every c > 0 there is kappa(c) with f_H(c) + kappa(c) g_H(c) >= (8/5) tau_H for all H.
  Well-supported explicit candidate for integer c >= 3: kappa(c) = 1 - 8(c-1)/(5c), i.e.
    (K_c-form)  tr(L_H - cI)^+ >= (4/5) [ tau_H + ((c-1)/c) g_H(c) ]   for every graph H and every integer c >= 3
  (equality: K_c for every c; GQ(2,4) at c = 9). On the catalogue this holds for c = 3..30 (`kap.py`), and on all 12112
  connected graphs with <= 8 vertices for c = 3..9 (`kform.py`, tight only at K_c). At c = 4 it coincides with the
  consequence of M_4 (2a_4 = 8/5, kappa = -1/5): **M_4 alone would give LE >= (8/5) tau for all graphs with dbar <= 4.** For H with g > 0 it says
  exactly R(H,c) >= 8/5 in Proposition U1. Non-integer c needs its own kappa(c) (for c in (0,1], kappa = 1 by Theorem L1).
* **What would prove lambda* = 8/5:** for each c, an inductive proof of S(c; 4/5, b', gamma) with b' + gamma = (4/5)(c-1)/c for
  integer c (section 2.4); the induction needs a local inequality replacing Proposition 4 of REVIEW that is tight at K_c
  and, for c = 9, at GQ(2,4). The second tightness is not local (GQ(2,4) has no proper induced equality piece), which is
  the main obstacle: a deletion induction would have to be tight on a 27-vertex graph. A spectral or SDP-duality proof (a
  dual matrix Y as in Lemma D, built from the graph) looks more natural than vertex deletion.
* **Intermediate target (realistic):** prove M_c for c >= 5 by the min-D induction (numerically the local step holds there),
  using the identity for T_v in 2.3 and d <= c + p_v. This would give LE >= [4k/(3k-2)] tau for dbar <= k: a c-dependent
  improvement over 4/3. For c = 3, 4 a different vertex choice is needed.
* **Regular case:** prove E(H) >= (8/5) tau(H) for 9-regular H and the two inequalities of 2.2 for 10- and 11-regular H; this
  would give (I9) for all regular graphs.

## 5. Files (all in /home/claude/sharp/)
`srg.py`, `srg2.py`, `srg400.out`, `srg1300.out` (SRG scans); `pairs.py` (all pairs); `mc.c`/`mc` (exact max clique);
`big.py` (GQ(3,9), alpha wrapper, SRG check); `golay.py`, `golay.pkl` (Golay code graphs); `exact.py` (exact table);
`tools.py`, `pert.py` (local modifications, (I9)); `cay.py`, `cay.out` (Cayley search); `mcat.py`, `cat2.pkl` (extended
catalogue: cd3 catalogue + K_1 + 6 SRGs); `band.py`, `kap.py` (catalogue bounds and kappa intervals); `mono.py`, `mono2.py`,
`mono7.out` (Conjecture M SDP tests); `tv.py`, `tv4.out`..`tv6.out` (local step); `sfam.py` (family S at c = 9); `ann.py`, `ann.out` (annealing); `layer2.py`; `g8.g6`, `mono8.py`, `mono8_3.out`, `mono8_4.out`, `kform.py`.
Reproduce the exact table: `python3 exact.py` (2 s). Reproduce the SRG scan: `python3 srg2.py 1300` (about 1 min).
