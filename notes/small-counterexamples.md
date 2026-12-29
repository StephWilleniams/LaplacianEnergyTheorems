# Open questions A: small counterexamples and connected graphs

2026-12-29. Labels: **[P]** proved by hand here; **[X]** exact computer check (integer characteristic polynomial, rational root
isolation, exact alpha); **[C]** complete enumeration in double precision (threshold 1e-7); **[N]** floating-point evidence or heuristic search only.
c = number of components, dbar = 2m/n. "Ratio" is LE/tau or QE/tau.

## Results

| Question | Before | Now | Status |
|---|---|---|---|
| connected, LE < 2 tau | 20 vertices | **18**: K_6 bridged to K_{6,6} plus one edge in each part | [P] and [X] |
| connected, QE < 2 tau | 19 vertices | **13**: K_5 bridged to an 8-vertex graph | [X]; with the earlier <= 11 scan the minimum is 12 or 13 |
| disconnected, LE | 15 | **11**: C_5 + 3K_2; the minimum | graph [X]; minimality [C] |
| disconnected, QE | 5 (K_3+K_2) | 5 is the minimum | [X], [C] |
| connected inf LE/tau | < 1.6692 | **<= 812/495 = 1.64041** (1.63672 in floating point), 1064 vertices | [P], value [N] |
| all graphs, inf QE/tau | 8/5 (as quoted for "overall") | **<= 312/199 = 1.56784**: 13 GQ(2,4) + 27 K_13 | [P] from the spectra |
| connected inf QE/tau | none quoted | about 1.6763 (3 McL + 14 K_116, 2449 vertices) | [N] |
| is inf over connected = inf over all? | open | true if near-optimal graphs with dbar -> infinity exist (Theorem 1); otherwise open | [P] / open |

## 1. Smallest connected counterexamples

### LE, 18 vertices: hand proof [P]
G = K_6 and H = K_{6,6} plus one edge inside each part, joined by one bridge from a vertex of H not on an added edge.
n = 18, m = 15 + 38 + 1 = 54, dbar = 6. alpha(H) = 5, alpha(G) = 6, tau = 12.
K_6 has Laplacian eigenvalues 0, 6^5; K_{6,6} has 0, 6^10, 12. Adding edges never lowers an eigenvalue, so all but the two smallest
eigenvalues of G are >= 6 = dbar. The deviations from dbar sum to 0, hence LE = 2[(6-0) + (6-mu_2)] = 24 - 2 mu_2 < 24 = 2 tau, as mu_2 > 0. QED
Exact: LE = 23.613624..., mu_2 the least root of x^3 - 20x^2 + 97x - 18. g6: `Q~~wO??????G?~?~?^_Fy?~?B{?`

The same proof covers K_a bridged to K_{s x m} plus one edge per part when a = 2(s+1) = m(s-1), so s-1 divides 4:
(s,m,a) = (2,6,6), (3,4,8), (5,3,12), i.e. n = 18, 20, 27. LE = 4a - 2 mu_2 against 2 tau = 4a. The known 20-vertex graph is the middle case.
A second 18-vertex example has a larger gap: LE = 27.468286 < 28 [X], g6 `QTm|y@??PAGF?QOLgBI@t?\k@y_`.

### QE, 13 vertices [X]
K_5 bridged to the 8-vertex graph with edges 03 05 14 16 25 26 27 36 37 47 (bridge at vertex 0). m = 21, alpha = 4, 2 tau = 18, QE = 17.858986...
Q-polynomial: (x-3)^3 (x^2-4x+2)^2 (x^6-25x^5+244x^4-1184x^3+2977x^2-3585x+1516). g6 `L@RSt?@?G@_F?N`.
Also exact: n = 14, 19.364597 < 20, ``MSpq`S??G@_V?N?N_``; n = 15, 20.693109 < 22, `N@hNCjW???_BGF?F_Bw`; n = 17, 24.897171 < 26, `P~~~w???H??D?W?T_N?Bg?Ec`.

### Can they be smaller?
* Given (not rerun): no connected violation on <= 11 vertices. So the LE minimum is in 12..18 and the QE minimum is 12 or 13.
* [C] One bridge, any two connected blocks, all bridge positions. QE: none at n = 12 with both blocks of size >= 2.
  LE: none for n = 12 (blocks >= 2), 13 (>= 4), 14 (>= 5), 15 (>= 6), 16 (>= 7); none for any 10-vertex block bridged to K_3..K_8 (n = 13..18).
* [N] Simulated annealing over all connected graphs (edge flips, moves, switches; clique, multipartite, disconnected-violator and random starts).
  Smallest LE - 2 tau found: n = 14: 0; 15: 0.2123; 16: 0; 17: 0.1990. The zeros include K_n and other alpha = 2 ties.
  QE, n = 12: 0 (about 16 million evaluations in total). It found the n = 18 violators only in some runs, so it is not a proof of absence.
* Heuristic reason [P for the inequality]: LE = 2 tr(dbar - L)^+ >= 2(2 dbar - mu_2), so a violation needs tau > 2 dbar - mu_2.
  The hand proof balances this exactly, and its divisibility condition has no solution below n = 18. Other mechanisms are not excluded.
Not covered: n = 12 with a pendant vertex or no bridge; n = 17 with blocks 8+9 or a non-clique block on >= 10 vertices; several bridges beyond annealing.

## 2. Smallest disconnected counterexample
* C_5 + 3K_2: n = 11, m = 8, dbar = 16/11, alpha = 5, tau = 6. Eigenvalues above dbar: (5+sqrt5)/2 (twice) and
  2 (three times). LE = 2[2((5+sqrt5)/2 - 16/11) + 3(2 - 16/11)] = 10 + 2 sqrt5 + 12 - 160/11 = 11.926681 < 12. [P], [X]
* **Isolated vertices never help [P].** Adding one keeps tau and lowers dbar, and LE = 2 tr(L - dbar)^+ does not decrease; same for QE.
* [C] All disconnected graphs without isolated vertices on n <= 12 vertices enumerated (none has a component above 10 vertices): disc.cpp needs a component of size >= n-7, small.cpp covers the rest. LE: no violation for
  n <= 10, exactly one at n = 11. QE: none at n = 4, first at n = 5 (K_3+K_2, 5.6 < 6). With the connected scan, 11 is the smallest LE counterexample of any kind.
* Others for LE: n = 13 (-0.189), 14 (-0.286), 15 (-0.533). For n = 13, 14, 15 the enumeration omits components of 11 or more vertices.

## 3. Connected versus all graphs

**Theorem 1 [P].** Let G have c components and m > 0, and let G' be G plus any c-1 edges making it connected. Then
 LE(G') <= LE(G) + 4(c-1) <= (1 + 2/dbar) LE(G),  tau(G') >= tau(G),
so LE(G')/tau(G') <= (1 + 2/dbar(G)) LE(G)/tau(G).
Proof. Let X = L - dbar I, so LE(G) = 2 tr X^+. The added Laplacian E is PSD with trace 2(c-1), and X' = X + E - delta I <= X + E, delta >= 0. Hence
tr X'^+ <= tr(X+E)^+ <= tr X^+ + tr E. Each component has eigenvalue 0, so LE(G) = 2 tr X^- >= 2c dbar, i.e. c <= LE(G)/(2 dbar). QED

**Corollary [P].** inf over connected graphs <= liminf of LE/tau as dbar -> infinity. The two infima agree if the overall infimum
is approached by graphs with dbar -> infinity (or by connected graphs). If they differ, every minimising sequence has bounded mean degree.
Regular graphs: G -> G[tK_1] multiplies LE and tau by t and dbar by t, with the same components, so the connected infimum is at most the infimum over all regular graphs.

**QE version [P].** QE(G') <= QE(G) + 4(c-1) as before. If QE <= 2 tau and dbar > 1 then c <= 20 tau/dbar, so the ratio rises by at most 80/dbar.
Proof of the count. A component on n_i <= dbar/4 vertices has all Q-eigenvalues < dbar/2, so it adds at least dbar/2 to QE: at most 4 tau/dbar of these. The others number at
most 4n/dbar. And n <= 4 tau: for a minimum cover C, QE >= sum|d_u - dbar| >= 2 sum_C (d_u - dbar) >= n dbar - 2 tau dbar, which exceeds 2 tau if tau < n/4. QED

**New bound [P]: 812/495.** Take 3 copies of the GQ(3,9) collinearity graph (112 vertices, degree 30, Laplacian 0, 28^90, 40^21), 26 copies of K_28 (0, 28^27), and 28 bridges.
n = 1064, 2m = 3*3360 + 26*756 + 56 = 29792, dbar = 28 exactly. All but 29 eigenvalues stay >= 28, so LE < 2*29*28 = 1624.
alpha(GQ(3,9)) = 16, so alpha <= 3*16 + 26 = 74 and tau >= 990. Ratio < 1624/990 = 812/495. With all bridges at distinct vertices of one K_28: 1.63672 [N].
A smaller one: 1 GQ(3,9) + 9 K_28 + 9 bridges, 364 vertices, dbar < 28: ratio 1.64688 [N].
Checked exactly: the identity (A-2)(A+10) = 10J, and alpha = 16 by exhaustive search (fixing a non-collinear pair, using transitivity on such pairs, i.e. Witt's theorem).
Mechanism: one extra K_28 lowers n*dbar enough to absorb 14 bridges, so the loss is of relative order 1/dbar, not a constant per component.

**Is the connected infimum equal to 8/5 or below? Not settled.** The best mixtures have small dbar (9), where Theorem 1 is weak, and the evidence is that large dbar pushes the ratio to 2:
* Strongly regular H (degree k, second eigenvalue r) with cliques K_{k-r}: disconnected ratio 1.6 (GQ(2,4)), 1.6154 (GQ(3,9)), 1.6418 (Higman-Sims), 1.6471 (162 vertices), 1.6541 (McL), 1.7049 (GQ(4,16) with alpha <= 65).
* For this family ratio >= 2 - (2/(r+1))(1 - (k-r)/n) [P]. This tends to 2 as r grows. For fixed r and k -> infinity, (k-r)/n -> 1 by
  Neumaier's theorem on the smallest eigenvalue (quoted from memory, sketch only). So the family should have finitely many members below any 2 - eps.
* For dbar of order n, blocks reduce the question to whether adjacency energy satisfies E(A) >= 2 tau. No violation among connected graphs on <= 10 vertices [C] or a list of 131264 regular graphs on <= 14 [N]. If true, that regime also gives 2.
So the infima agree only if something other than these large-degree families approaches the overall infimum, or if connected graphs of small dbar do. A strict inequality looks plausible; I have no proof.

**QE mixtures [P from the spectra].** H strongly regular with cliques K_{k+r+2} and dbar = k+r: all but the top eigenvalue of each component are <= dbar.
13 GQ(2,4) + 27 K_13: n = 702, dbar = 11, QE = 2(27*13 + 13*9) = 936, tau = 13*21 + 27*12 = 597, ratio 312/199. (1 GQ(2,4) + 2 K_13, 53 vertices, already gives 1.59497 [N].)
Hence the best possible constants for LE and QE may differ; the proved lower bound 4/3 is unaffected.
For QE added edges push eigenvalues up, away from dbar, so bridges cost about 3 each. Best connected found 1.6763 [N] (alpha(McL) = 22 checked by exhaustive search, assuming rank 3).

## Scripts (all in /home/claude/openA)
disc.cpp and small.cpp (disconnected enumeration), pairs.cpp, sa.cpp, sa2.cpp (annealing), bridge.cpp, bridge10.cpp, cl10.cpp (one-bridge enumeration), exact.py (exact verification),
gq39.py, alpha112.cpp, mix.py (LE mixtures), mixq.py, mcl.py (QE mixtures), srg.py, adjE.cpp. common.h is shared; needs nauty (`nauty-geng`, installed by apt).
