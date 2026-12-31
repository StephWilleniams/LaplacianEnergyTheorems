# Connected graphs and LE(G) against tau(G)

STATUS 2026-12-30. Written by one AI agent and refereed by another (REVIEW.md), which found no error and repeated large parts of the search with its own programs. Not checked in Lean, and not read by a human expert.
Theorem A is a floating-point computation, not a proof: its rounding error was measured and not bounded. The counts of graphs that survive each filter depend on the program (the referee's stricter bounds keep fewer). The programs are in `search/`, the referee's in `repeat/`, and the logs in `logs/`.

Labels. **[P]** proved here by hand. **[X]** exact computation. **[C]** complete enumeration by computer in floating point, with an error margin
(not interval arithmetic, not formally verified). **[N]** numerical.

Notation. G graph on n vertices, m edges, d = 2m/n, L Laplacian, X = L - dI, LE(G) = ||X||_* (sum of |eigenvalues|), alpha independence number,
tau = n - alpha. Z[S] is a principal submatrix, G[S] an induced subgraph. A *violator* is a graph with LE < 2 tau.

# Part A. No connected violator on 14 or fewer vertices

**Theorem A [C].** Among all graphs (connected or not) on at most 14 vertices, up to isomorphism the violators are: one on 11 vertices (C_5 + 3K_2),
none on 12, two on 13 (C_5 + 4K_2, and the 8+5 graph `L~?GWWJB_J_^{?`), one on 14 (`M`K?GGC?_A_T?[o??`). All are disconnected.
So the smallest connected violator has 15, 16, 17 or 18 vertices.

For n <= 10 this uses the earlier enumerations (paper, Section 5, connected; notes/small-counterexamples.md, disconnected, where isolated vertices are shown not to help).
They were not repeated here. n = 11 to 14 are new and use sections A1 to A5.

## A1. Deletion lemma [P]
**Lemma 1.** Let X be a real symmetric n x n matrix. For every k <= n there is a chain S_k < S_(k+1) < ... < S_n = {1..n}, |S_i| = i, with
||X[S_i]||_* <= (i/n) ||X||_* for each i.
*Proof.* Let X = M - N, M, N the positive and negative parts, |X| = M + N, so tr |X| = ||X||_*. Some v has |X|_vv >= ||X||_*/n. With S = V - v,
X[S] = M[S] - N[S] with both terms PSD, so by the triangle inequality ||X[S]||_* <= tr M[S] + tr N[S] = ||X||_* - |X|_vv <= (1 - 1/n)||X||_*.
Repeat with X[S], of order n-1; the factors multiply to (n-1)/n * (n-2)/(n-1) * ... * i/(i+1) = i/n. QED

**Lemma 2.** If LE(G) < 2 tau(G), there is a chain as above with, for every i,
   ||X[S_i]||_* < 2i (1 - alpha(G[S_i])/n).                                            (1)
*Proof.* Lemma 1 and 2 tau(G) = 2(n - alpha(G)) <= 2(n - alpha(G[S_i])). QED

## A2. What (1) says about G[S] alone [P]
Let H = G[S], |S| = k, j = n - k, m_H = e(H), e_u = number of neighbours of u outside S, y = number of edges of G outside S. Then
   X[S] = L_H + diag(e) - d I,   d = (2/n)(m_H + sum e_u + y),   0 <= e_u <= j,   0 <= y <= j(j-1)/2.
Let T(H) = 2k(1 - alpha(H)/n). Two necessary conditions for H to occur in a chain of a violator on n vertices:

**(F) free test.** f(H) := min over real diagonal W of ||A_H - W||_* satisfies f(H) < T(H). (X[S] is minus such a matrix.)
**(L) labelled test.** g(H) := min over real e in [0,j]^S, y in [0, j(j-1)/2] of ||L_H + diag(e) - dI||_* satisfies g(H) < T(H).

T(H) for a given k increases with n, so (F) for n implies (F) for every larger n.

**Lemma 3 (lower bounds from any contraction).** Let U be symmetric with ||U|| <= 1.
(a) f(H) >= tr(U A_H) / (1 + max_i |U_ii|).
(b) With t = (2/n) tr U and g_i = U_ii - t:
   g(H) >= tr(U L_H) - t m_H + sum_i min(0, j g_i) + min(0, -t j(j-1)/2).
*Proof.* ||Z||_* >= tr(UZ) for every contraction U. (a) U' = (U - diag U)/(1 + max|U_ii|) is a contraction with zero diagonal, so
||A_H - W||_* >= tr(U'A_H) for every W, and A_H has zero diagonal. (b) tr U(L_H + diag e - dI) = tr(U L_H) - t m_H + sum e_i g_i - t y; minimise the last two terms over the box. QED

**A graph is discarded only if a lower bound of Lemma 3 is >= T(H) + 0.01.** The bound holds for every contraction U, so the quality of the search for U
affects only how many graphs survive, never correctness.

## A3. The climb
Fix the target n. Let C_k be the set of isomorphism classes of graphs H on k vertices that pass the tests.
* Level 11: generate all graphs on 11 vertices, test with (F), then with (L).
* Level k to k+1 < n: for each H in the list, add a vertex with every neighbourhood N, test with (L) at level k+1, canonise and remove duplicates.
* Last level k+1 = n: compute LE - 2 tau directly.

**Lemma 4 [P].** If no discard is wrong, every violator on n vertices is found.
*Proof.* Take its chain (Lemma 2). G[S_11] is generated, and passes (F) and (L), which depend only on the isomorphism class. If G[S_i] is in the list then G[S_(i+1)] is one of its
one-vertex extensions, and passes. Finally G = G[S_n] is computed. QED
*Neighbourhoods up to twins.* Vertices h, i of H are twins if they have the same neighbours apart from each other. Exchanging twins is an automorphism, being twins is an equivalence relation,
and so N may be assumed to meet each twin class in an initial segment: the program skips N if it contains i but not the largest twin h < i. All other N are tried.
Disconnected H are kept at all levels, because the chain of a connected graph may pass through them.

## A4. What was enumerated [C]
Level 11, generated by `geng 11` (nauty 2.8.8) in 2000 parts: **1,018,997,864 graphs, of which 1,006,700,565 connected**, the known numbers of graphs and connected graphs on 11 vertices.
Test (F) with n = 15 (hence valid for every target n <= 15) leaves 35,154,053.
*n = 11.* A violator satisfies f(H) <= LE(H) < 22(1 - alpha/11) <= 22(1 - alpha/15), so it is among these; LE - 2 tau was computed for all of them. One violator, C_5 + 3K_2. The connected minimum is 0 (K_11).

| target n | after (F), level 11 | after (L), level 11 | level 12 classes | level 13 classes | last-level children | violators | min over connected |
|---|---|---|---|---|---|---|---|
| 12 | 12,997,805 | 1,232 | - | - | 930,876 | 0 | 0 |
| 13 | 15,131,766 | 45,540 | 5,004 | - | 7,329,977 | 2, disconnected | 0 |
| 14 | 20,316,047 | 662,877 | 260,393 | 21,201 | 53,981,710 | 1, disconnected | 0 |
| 15 | 31,821,156 | 5,511,397 | not run | | | | |

The connected graphs with |LE - 2 tau| < 1e-6 were recomputed exactly (`ties.py`, integer characteristic polynomials): **all are exact ties LE = 2 tau, and all are regular.**
n = 12, seven: K_12, K_{6,6}, K_{4,4,4}, K_{3,3,3,3}, the cocktail party graph 6K_2 complement, and two others, `K}mCB|MR`leu` (6-regular, alpha = 4, Laplacian spectrum 0, 4, 6^8, 10^2) and `K~~{ACbCwV_~` (6-regular, alpha = 2, spectrum 0, 2, 6^5, 8^5).
n = 13, one: K_13. n = 14, four: K_14, K_{7,7}, the cocktail party graph, `M~~~{@@GWb`N@^?~_` (7-regular, alpha = 2, spectrum 0, 2, 7^6, 9^6). The next smallest connected values are 0.14998 (n = 12), 0.28241 (n = 13),
0.11543 (n = 14, `M~{?GKF@wN~?@~}@?`): the final level lists every value below 0.3 (n = 12), 0.4 (n = 13, 14). These listings are *not* complete lists of near-violators,
since the tests only promise to keep violators.
Every part of every level was logged with its number of parents; the sums are 662,877 (80 parts) and 260,393 (60 parts), so no part was cut short.

## A5. Floating point: why no violator is lost
All tests run in 32-bit floats, 16 graphs at a time, by Jacobi rotations.
1. *No convergence is assumed in the tests.* The program forms U = Q diag(s) Q^T, where Q is the computed product of rotations and s_k = l_k/sqrt(l_k^2 + eps^2), |s_k| <= 1. If Q were exactly orthogonal, U would be a
   contraction, and tr(U Z) = sum s_k (Q^T Z Q)_kk exactly, whether or not Q^T Z Q is diagonal. So stopping after 4 or 5 sweeps is harmless; only rounding matters.
2. *Rounding, measured.* `audit.cpp` rebuilds U in double precision from the float Q and s, divides by 1 + ||Q^TQ - I|| (bounded by row sums), so that it is a contraction, and evaluates Lemma 3 in double precision.
   Over 25,088,000 bounds (k = 11, 12, 13; random, clique + multipartite and noisy two-block graphs; the parameters of the real runs) the largest defect ||Q^TQ - I|| was 5.8e-6, and the float bound exceeded the double one by at most
   1.6e-4. The margin is 0.01, about 60 times larger. (This is a measurement and not a bound.)
   This is a measurement plus a crude estimate, not a proof by interval arithmetic.
3. *Last level.* If Jacobi has not converged, the sum of |diagonal entries| is at most the trace norm (pinching), so the float value is too small, and the graph is kept. Every graph with float value below the printing threshold (0.3 or 0.4, at n = 11: 0.05) + 1e-3
   is recomputed in double precision; a violator would have to be wrong by more than 0.3 (0.05 at n = 11) to be missed.
4. *A value near 0.* A violator with LE - 2 tau in (-1e-6, 0) would be printed as a tie. For n = 12, 13, 14 all connected ties were recomputed exactly and are true ties. For n = 11 the threshold was -1e-9 in double precision and the smallest connected value found is 0 at K_11 in the only part (of 2000) with a minimum below 1e-6.
5. alpha is computed exactly (integers).
6. Memory or disk errors are not excluded; the logs' totals agree.

## A6. Checks
* Counts: both level-11 totals equal the known numbers.
* *End-to-end test.* The same program with T(H) replaced by T(H) + (k/n) DEL finds all graphs with LE < 2 tau + DEL, by the same proof. Started from all graphs on 6 vertices it was compared with brute force over all graphs:
  n = 9, DEL = 0.5, 1, 1.999: 10, 27, 221 classes; n = 10, DEL = 0.5, 1: 18, 59 classes. The lists are identical. (With DEL = 2 the two lists differ in two graphs that have LE = 2 tau + 2 up to 1e-14, an exact tie.)
* Known violators: C_5 + 3K_2, the 8+5 graph at n = 13 (-0.189299597), and the one at n = 14 (-0.285714286) of the earlier enumeration were all found. C_5 + 4K_2 (-0.143248660) had been omitted there only because it has 8 vertices outside its largest component.
* *Level-11 filters* (`plumb.py`). For every graph in the last-level listings (44, 33 and 102 graphs on 12, 13, 14 vertices), every 11-vertex subset was tested against (1) in double precision. The subsets that satisfy (1) form 29, 36 and 243 isomorphism classes;
  all of them are in the lists left by phase1, phase2 and labf, none missing. (These graphs were themselves found from the lists, so this is a consistency check on all their subsets, not an independent sample.)
* `chain.py`: on four violators (two connected ones with 18 vertices), deleting the vertex with the largest |X|_vv satisfies (1) at every size down to 5, slack at least 0.69.
* The tests are not vacuous or too strong at the last level either: K_12, K_13, K_14 (equality) all appear.

## A7. How to rerun
Needs nauty (`nauty-geng`, `nauty-labelg`), g++ and a CPU with AVX-512. In a copy of this folder without the result files:
```
g++ -O3 -march=native -o phase1 phase1.cpp; mkdir l11; ./phase1 0 2000 2000 l11 1e9      # about 2.5 h on one core; resumable: skips finished parts
g++ -O3 -march=native -o phase2 phase2.cpp; ./phase2 0 2000 1e9                        # n = 11 result in p2.log; lists f11_nNN.bin. Resumes from p2.pos
g++ -O3 -march=native -o labf labf.cpp;  ./labf 14 f11_n14.bin L11_14.bin; python3 b2g.py L11_14.bin L11_14.g6     # same for 12, 13
for k in 11 12 13; do g++ -O3 -march=native -DKK=$k -o climb$k climb.cpp; done
./climb11 12 0.3 < L11_12.g6                                                            # n = 12
./climb11 13 < L11_13.g6 | nauty-labelg -q | sort -u > L12_13.g6; ./climb12 13 0.4 < L12_13.g6            # n = 13
split -n l/80 -d -a 2 L11_14.g6 p14_; bash run14.sh 1e9; cat o_p14_* | sort -u > L12_14.g6                # n = 14, about 55 min
split -n l/60 -d -a 2 L12_14.g6 q14_; bash run14b.sh 1e9; cat o_q14_* | sort -u > L13_14.g6; ./climb13 14 0.4 < L13_14.g6      # about 45 min
```
In run14.sh and run14b.sh replace 1e9 by an integer number of seconds. Change the folder name at the top of both.
n = 15 would continue from L11_15.g6 with climb11, climb12, climb13, climb14. Rough estimate 10 to 20 hours; not run.

# Part B. The cost of joining components
lambda* = inf LE/tau over all graphs with an edge, lambda_conn = the same over connected graphs. Write phi_H(d) = tr(dI - L_H)^+. As the deviations from the mean sum to 0, LE(G) = 2 phi_G(d(G)).

## B1. Absorption [P]
**Proposition 5.** Let H_1, ..., H_r be connected graphs (n_i vertices, m_i edges, cover number tau_i), d > 0, and p_i >= 0 real, not all p_i tau_i zero.
(a) If sum p_i (2m_i - d n_i) <= 0 then lambda* <= 2 sum p_i phi_i(d) / sum p_i tau_i. Conversely lambda* is the infimum of these quotients.
(b) If sum p_i (2m_i - d n_i + 2) <= 0 then lambda_conn <= 2 sum p_i phi_i(d) / sum p_i tau_i.
*Proof.* (b) It suffices to treat rational p_i: the constraints are linear inequalities, and if only irrational solutions exist near the given one we may replace d by d + eps (which makes the constraint strict, as sum p_i n_i > 0), take rational p_i, and let eps -> 0, phi_i being continuous.
Clearing denominators, take p_i copies of H_i and join them by any tree of bridges to G'. Its mean degree d' satisfies d' n = sum p_i 2m_i + 2(sum p_i - 1) < dn, so d' < d. Then LE(G')/2 = tr(d' - L')^+ <= tr(d - L')^+ <= tr(d - L_0)^+ = sum p_i phi_i(d),
because Z -> tr Z^+ is monotone in the Loewner order and L' >= L_0. Also tau(G') >= sum p_i tau_i. (a) Same without bridges. The converse: a graph G satisfies (a) with its own components and d = d(G), with quotient LE/tau. QED
So the two problems differ only by the "+2" per component: the bridges are paid for by components of mean degree below d (cliques).
*Values.* H with K_d, where H is strongly regular of degree k = d + r and second eigenvalue r (phi = d for H and for K_d):
| H | d | bound (b) | disjoint value |
|---|---|---|---|
| GQ(3,9) | 28 | 2352/1433 = 1.64131 | 21/13 = 1.61538 |
| 162 vertices, degree 56 | 54 | 20412/12305 = 1.6588 | 1.6471 |
| McLaughlin | 110 | 12100/7291 = 1.6596 | 1.6541 |
| Higman-Sims | 20 | 4400/2621 = 1.6787 | 1.6418 |
| GQ(2,4) | 9 | 648/379 = 1.70976 | 8/5 |

## B2. Best connected example [X]
**Proposition 6.** Take a hub K_28, and join each of its 28 vertices by one bridge to one vertex of a further component: 3 collinearity graphs of GQ(3,9) and 25 copies of K_28. The graph has n = 1064, m = 14896, mean degree exactly 28, alpha = 74, tau = 990 and
   LE = 1620.348053853..., LE/tau = 1.636715205912...   (< 1.636716).
LE = 2 sum (28 - x) over the 29 eigenvalues x < 28, which are 0; the two roots 0.0109716566, 0.9974079067 of x^5 - 100x^4 + 3327x^3 - 37980x^2 + 35051x - 380; the root 0.0083513201 of x^3 - 70x^2 + 1198x - 10, twice; and the root 15 - 4 sqrt 14 = 0.0333704529 of x^2 - 30x + 1, 24 times.
*Proof.* GQ(3,9) is strongly regular (112,30,2,10), Laplacian eigenvalues 0, 28^90, 40^21. The partition into hub ends, arm ends, their neighbours and the rest is equitable, and the symmetry between equal arms splits the space into: the trivial sector (7 x 7),
two copies of the sector of vectors summing to zero over the 3 GQ arms (4 x 4), 24 copies of that for the clique arms (3 x 3), and vectors supported in one arm, orthogonal to all cells, with eigenvalues 28 and 40. `best.py` factorises the characteristic polynomials
and isolates the roots in rational arithmetic. alpha: bridges form a tree of components, and going outwards from the hub each component has a maximum independent set avoiding its single end towards the hub (GQ(3,9) is vertex-transitive with alpha = 16 < 112), so alpha = 3*16 + 26. QED
alpha(GQ(3,9)) = 16 is an exhaustive search [X] that uses the transitivity of the group on non-collinear pairs (Witt).
This improves 812/495 = 1.64040. A scan [N] over tree types, clique sizes and numbers of copies for the five H above (`join.py`) found nothing better.

## B3. Joining without absorption costs a definite amount [P]
**Proposition 7.** Let G be N copies of GQ(2,4) + 3K_9 (LE = 72N, tau = 45N) and G' = G plus any 4N - 1 edges making it connected. Then tau(G') = 45N and LE(G') > (72 + 104/27) N, so LE/tau > 2048/1215 = 1.6855.
*Proof.* Let E be the Laplacian of the b = 4N-1 bridges and d' = 9 + s, s = 2b/(54N) < 4/27. LE(G') = 2 tr(L + E - d')^+ >= 2 tr P(L + E - d') for every orthogonal projection P. In each component C pick a bridge end u in C, and let z_C be the normalised projection of e_u to the
9-eigenspace of L_C, extended by zero; z_C(u)^2 is the diagonal entry of that eigenprojection, 20/27 for GQ(2,4) and 8/9 for K_9 (vertex-transitivity). Let P project onto the 15-eigenspace of L (dimension 6N) and the 4N orthogonal vectors z_C; rank 10N.
tr P(L - 9) = 36N. The bridge at u goes to another component, where z_C = 0, so tr PE >= sum_C z_C^T E z_C >= sum_C z_C(u)^2 = N(20/27 + 24/9) = 92N/27. Finally s tr P < 40N/27. Total: tr > 36N + 52N/27.
tau: as in B2 (6 < 27 and 1 < 9), alpha(G') = 9N. QED
So the disjoint optimum itself cannot be made connected cheaply by bridges. Rebalanced mixtures do better: 2 GQ(2,4) + 8 K_9 on a hub K_9 (126 vertices, mean degree 9) has ratio 1.66772 [N], the best of a scan.

## B4. What this says about lambda_conn against lambda*
* [P] 36/25 <= lambda* <= lambda_conn < 1.636716.
* [P, uses large-degree/PROOF.md] A sequence of graphs with LE/tau below 12/7 - eps has bounded mean degree. Theorem 1 of notes/small-counterexamples.md joins components at relative cost 2/d, so it proves lambda_conn = lambda* only if lambda* is approached as d -> infinity;
  since lambda* <= 8/5 < 12/7, that never happens. **That route to equality is closed.** Equality would need connected graphs, or graphs with o(n) components, of bounded mean degree with ratio tending to lambda*.
* [open] Whether lambda_conn > lambda*. A proof seems to need a stability version of the sharp bound for all graphs, which is itself unknown. If lambda* = 8/5 with only unions of GQ(2,4) and K_9 near-optimal, Proposition 7 indicates strict inequality, but it covers only tree bridges added to the balanced union.

## B5. Mean degree below 2 [P]
A connected graph with mean degree < 2 is a tree, so it is bipartite, tau equals the matching number, and LE >= 2 tau (paper, Section 6). Without connectivity this fails: C_5 + 3K_2 has mean degree 16/11.

## B6. Local search on a joined union [N]
`ls63.cpp`: annealing on connected 63-vertex graphs from GQ(2,4) + 4K_9 with a tree of bridges (ratio 1.669128; edge flips, moves and switches, so edges may be deleted and joins need not be bridges; exact alpha).
Three runs, about 40,000 evaluations in all, found nothing better than the start. This is a short search and weak evidence.

# Part C. Connected graphs on 15 to 18 vertices [N]
The exhaustive n = 15 step was not run, by decision of the user. **15, 16 and 17 remain open.**
* Annealing (`sas.cpp`, log `sas.log`), 1.2e9 evaluations. Smallest LE - 2 tau found: n = 15: 0.2123; n = 16: 0.2462; n = 17: 0.4818 (same three best values in all three runs, seeds 1, 2, 3); n = 18: -0.5317 (known, found with both seeds), and five other values below 0.
  Limits: graphs with alpha <= 2 were penalised by 1.5. The search missed exact ties (value 0) that exist, such as K_{5,5,5}, K_{8,8} and K_{4,4,4,4}, and an earlier annealer reports 0.1990 at n = 17. So it does not find true minima, and is only weak evidence that there is no violator.
* Neighbourhoods of the known violators: seven 18-vertex graphs with value below -0.014; delete any 2 vertices (271 classes), add one vertex in every way (3.1 million graphs on 17 vertices): no connected graph with LE - 2 tau < 1. Delete any 3 (831 classes), add one in every way
  (5.4 million graphs on 16 vertices): none connected below 1. As a control, delete 1 and add 1 at 18 vertices recovers the known violators (connected minimum -0.531713663).
* Connected graphs with m = n (mean degree 2) on 15, 16, 17 vertices, all of them: LE - 2 tau >= 1e-6 [C, double precision].

# What a referee should check first
1. Lemma 2 and the box in A2 (ranges of e and y, and the formula for d): the whole of Part A rests on them. Then the sign handling in Lemma 3(b) against `lab.h`.
2. A5 item 2: the rounding error is measured, not proved. An independent program (any other lower bound for (F) and (L), or double precision) run on the level-11 lists would settle it. The most valuable single repeat is n = 12, which is short once level 11 exists.
3. The level-11 filter `phase1.cpp`: it is the step that discards most graphs (1,018,997,864 to 35,154,053), and the end-to-end test of A6 covers `climb.cpp` but not `phase1.cpp`, `phase2.cpp` or `labf.cpp`; for those the evidence is Lemma 3, the audit of the bound routines, the subset check `plumb.py` and the recovery of all known violators.
4. B2: the quotient matrices in `best.py`, and alpha(GQ(3,9)) = 16.
5. B1: the argument for irrational weights, and the monotonicity step.
