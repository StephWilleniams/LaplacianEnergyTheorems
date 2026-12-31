# REVIEW14: referee report on /home/claude/s2/PROOF_S2.md (2026-12-30)

Independent AI referee. I read every line of sections 0-7 and recomputed it by hand. All code here is my own; the author's checkers and generators were never opened.
"Exact" = integer/rational arithmetic, "float" = double precision.

## 1. Verdicts
| claim | verdict |
|---|---|
| A trivially perfect, LE >= 2tau | **correct** |
| B split, and unions of split and trivially perfect | **correct** |
| Chordal counterexample | **correct**; LE - 2tau = -966.2666... |
| C cographs 12/7, best possible | **correct** |
| D at most one cycle per component, lambda_0 | **correct**; the floating-point finite check is now replaced by an exact one (section 4) |
| E connected, n >= 255 gam | **the written proof has a false step; fixable, same constant** (section 3) |
| F (i) 8/5, (ii) 12/7 for dbar <= 4 | **correct** (computer-assisted); certificates accepted by my own exact checker; format under-specified (section 5) |
| (Y1) triangle-free; (Y2+) every graph; (Y1) with lambda_max term | **correct** |

## 2. What was checked by hand
**C.** Integer c suffices: cograph Laplacian spectra are integral, so N and g are linear on [j,j+1]; (C1) at integers >= 3 and (C2) at 0..3 cover all real c >= 0. Join formula (4.1), all three ranges of c_1, c_2, (T), (E), and additivity (including K_1 and the constant (7/2)c in (C3)) are right.
 All small cases recomputed: (C1) c=1 n_2=2; c=2 n_1=2, n_2=2,3; c>=3 (iii) with (n_1,c_2) = (1,2),(2,1),(2,2),(3,1),(3,2),(3,0); (C2) c=3 with K_2, P_3, K_3, n_1=n_2=2. (2,1) at n_2=4 and K_3 at c=3 are equalities, not errors.
 Sharp example: spectrum, dbar = s, LE = 6s, tau = 7s/2-2 all right.
**B.** (2.1)-(2.3), both parts of case II c <= k-1 (value km(Q-1) at E=k), and k-1 < c <= k. The exceptional list is complete: E <= k+1 and |I| = 2 leave exactly G1, G2, G3. Their polynomials, tau and z were recomputed exactly; the linear inequalities hold on [k-1,k]. k = 2 is a forest: fine.
**A.** Spectrum induction, (1.1), both deletion steps, the assignment count k <= m-1: fine.
**D.** Reduction tau(H) = k+1+tau(F); Hoelder step (discriminant 9-9.5 < 0; sqrt(1.25) > 10/9); eps, q_1, q_2, convexity, limit x/y, strictness (c* irrational): fine. Pattern counts 7+17+136 = 160 are right.
**F.** Independence of N(u) is used in M[B]-N[B] = diag(p), i.e. e(B)=0 in (R),(Q),(R'),(Q'),(Y1),(Y2); each was re-derived, including mu_u = 0 or nu_u = 0.
 (X1),(X2): (R),(Q) do hold for every non-empty subset B' with x = 1/|B'|, since only PSD-ness of principal blocks is used. The empty B' is trivial.
 Peeling: G_u+G_v >= min(2b,2(1-b)) = a for a leaf; isolated vertices fine; D_v > 0 for non-isolated v; both hypotheses are hereditary. w_v > 0 and sum w_v T_v >= 0 give one v with T_v >= 0, which is all the induction needs.
 No bound on P is assumed in (i): vertices with G >= a are peeled, and this forces -2 < p < PM for the rest. So arbitrary real P (hence QE) is allowed.
 Degrees >= 13: with Y=Z=0, e(u;v) is affine in x_u and does not involve x_v; the admissible states do not depend on the degree. So the four corners x in {1/13,0}^2 suffice, and all are among the roots.
 (ii): p_u = d_u - dbar >= d_u-4 for every REAL dbar <= 4; p < 3/2 gives d <= 5. Planar triangle-free has dbar < 4.
**(Y2+), full proof for every graph.** B = N(u), d = |B|, z >= 0 on B. Off-diagonal parts satisfy K_M = K_N - A[B]. N[B] PSD gives z^T N[B] z <= (sum z_v sqrt(nu_v))^2 <= d sum nu_v z_v^2, so z^T K_N z <= (d-1) sum nu_v z_v^2.
 As z^T A[B] z >= 0, z^T M[B] z <= sum (mu_v+(d-1)nu_v) z_v^2. M[B+u] PSD with test vector (1,z) and M_uv = -t_v: 0 <= mu_u - 2 sum z_v t_v + z^T M[B] z. Put z_v = t_v^+/(mu_v+(d-1)nu_v) (0 if the denominator vanishes; then mu_v = 0 and t_v = 0):
 **mu_u >= sum_{v~u} (t_uv^+)^2/(mu_v+(d_u-1)nu_v).** QED

## 3. Theorem E: the gap and a repair
**False step** (5.2(b)): "tau(T) <= tau(R) + 2 #P_4". Counterexample T = P_6: the only P_4 made of degree-2 vertices is the middle one, R = 2K_1, tau(R) = 0, but tau(P_6) = 3 > 2. Edges leaving the ends of a P_4 are not covered.
**Repair.** Let T be a tree on n >= 3 vertices with l leaves, M a maximum matching. A *run* is a component of the subgraph induced by the degree-2 vertices. Two unmatched vertices in one run would give an augmenting path, so each run has at most one.
 From a run with a vertices drop the end vertices that M matches outside the run (at most 2). What is left is a path P_r, r >= a-2, on which M has floor(r/2) edges. Pinch L_T-2I to these P_r (block -A(P_r)), the other edges of M, and the other unmatched vertices.
 * ||A(P_r)||_* >= 2 floor(r/2) + kap(r-2)/2 for all r >= 0. r <= 2 trivial; r = 3: 2 sqrt2. Even r >= 4: 2/sin(pi/(2r+2)) - 2 >= 4(r+1)/pi - 2 >= r + kap(r-2)/2. Odd r >= 5: pinch off one end vertex and use r-1.
 * Leaves lie in no run and in different blocks; each such block has excess >= kap, as in the author's (a).
 * There are at least n-2l+2 degree-2 vertices in at most 2l-3 runs, so the runs give excess >= (kap/2)[n-2l+2-4(2l-3)] = (kap/2)(n-10l+14).
 Both excesses add up: ||L_T-2I||_* >= 2tau(T) + kap max(l, n/2-4l+7) >= 2tau(T) + kap (n+14)/10. QED
 The author's tree claim (with n/10) and Theorem E follow unchanged. 6/(kap/10) = 254.16, so 255 gam is right; in fact n >= 255 gam - 98 is enough.
 Float test: all 13186 trees on 3..15 vertices and 2961 trees with long runs: author's inequality and the repaired one both hold. So the statement was true, only its proof was wrong.

## 4. Finite check of Lemma 5.1, exact (`dcheck.py`)
 Y(delta) = delta I + diag(z) - A is affine in delta. For a rational symmetric S, ||Y||_* >= tr(YS)/||S|| and ||S||^2 <= 1+||S^2-I||_F. On each of 40 delta-intervals S is a rounded sign matrix; all inequalities are then evaluated in exact rationals at both interval ends, which covers EVERY delta in [0,1].
 | family | patterns | exact lower margin |
 |---|---|---|
 | C_5, z != 0, target 6 | 7 | 0.1230 |
 | C_7, z != 0, target 8 | 17 | 1.3183 |
 | P_8, target 9-delta | 136 | 0.5175 |
 | C_7, z = 0, target 8 | 1 | 0.9878 |

## 5. Theorem F: independent checker (`myF.cpp`)
 Written from the text; 768-bit integers with overflow guard; F evaluated at the 3^5 grid, 243 Bernstein coefficients per leaf. It also checks: constants, a = 2b, one sign of p per cell, w > 0, 0 <= k <= w, l,q,r >= 0 at cell corners, L,M,Y,Z >= 0, Y = Z = 0 for d >= 13, coverage in (d,p,m), all roots present once, complete trees.
 | file | cells | roots | leaves | result |
 |---|---|---|---|---|
 | tf4 (ii) | 15 | 120/120 | 13886 | ACCEPT (30 s) |
 | tfall a-d (i) | 30 | 3081/3081 | 66622 | ACCEPT |
 Mutations rejected: two changed multipliers, one missing root.
 `truthF.py` (float, true matrices M, N; 1551 for (ii), 652 for (i), peeled triangle-free graphs): (R),(Q),(R'),(Q'),(X1),(X2),(Y1),(Y2) hold up to 3e-14; sum w T >= sum of edge terms; every edge term >= 0.0115 (ii), 0.0228 (i).
 **Not specified in the text; must be added to 6.5** (I had to infer it from the files):
 1. y1..y6 and theta are in units of 1/4096, but the last four numbers y,z are in units of 1/256. With 1/4096 the first leaf fails.
 2. Leaf order: y1..y6; theta for (L,M,Y,Z) of e(u;v), then of e(v;u); then y,z of e(u;v), then y,z of e(v;u).
 3. Lines `R cell d cell' d'`, `S k` with k = 0..4 for p_u,m_u,p_v,m_v,t, lower half first; line 2 of the .txt is the number of cells; each cell starts with the length of its degree list.
 4. (R') or (Q') is chosen by the sign of p on the CELL, not "by the sign of p_u": at p_u = 0 the two differ, both are valid, but only the cell's choice is certified.
 These are documentation gaps. Soundness is not affected: any reading with y >= 0 and theta in [0,1] that passes is a proof.

## 6. Numerical attack (own code)
 * Connected cographs, n <= 14 (320220 graphs; 218751 at n = 14), exact, all integers c: minima of (C1),(C2),(C3),(E) are 0. Plus 2398 random cographs (up to 1500 vertices): never negative. These are the per-component inequalities, so they cover all unions.
 * Connected trivially perfect graphs, n <= 16 (376463) + 20000 random larger, exact, all real c: min W = 0.
 * All connected graphs n <= 10 (float, all breakpoints): split and chordal: W >= 0 up to 7e-15 (confirms the remark that chordal components on <= 10 vertices give no counterexample).
   At most one cycle, n <= 13: Lemma 5.1 holds. Triangle-free, n <= 12 (1144061 at n = 12): both (F) inequalities hold for P = D - cI.
 * F(i) for real P is a convex problem; minimised over P for all triangle-free n <= 7 and Petersen, C_9, C_11, Mycielski, Heawood, Clebsch, Hoffman-Singleton and others: smallest value/tau = 0.8015 (K_2, infimum 4/5), so (a,b) = (4/5,2/5) is tight at K_2.
 * Random mixtures: cographs of order <= 7, split/trivially perfect, triangle-free: min 2.000; cographs with H_s: 1.739 > 12/7; at most one cycle: 1.9837; C_5/K_2 near the limit: 1.9792913 (lambda_0 = 1.9792908).
 * Chordal: charpoly of the quotient x(x^2-4333x+4666020)(x^2-2053x+14820); roots isolated in rationals to 1e-12; exactly two eigenvalues < 2000 (0 and 7.24426663...); N = 3992.7557333...; tau(G) = 98274861; dbar = 2000 exactly.
 * Section 7: the 9-vertex graph has spectrum 0,2,3^4,6^3, alpha 3, 16 edges, is K_4-free: right. L(K_5) example recomputed by hand: right.

## 7. Clean statements for a paper
 1. If every component of G is a split graph or a trivially perfect graph, then LE(G) >= 2tau(G). Equality for sK_n.
 2. LE(G) >= (12/7)tau(G) for every cograph G; 12/7 cannot be increased.
 3. LE >= 2tau fails for proper interval graphs: G = 500 H + 48139 K_2000 has 2tau(G) - LE(G) = 966.26...
 4. If every component has at most one cycle, LE(G) >= 2tau(G) unless some component is C_5; in general LE(G) > [(43 sqrt5-15)/41] tau(G) (G with an edge), and the constant is best possible.
 5. G connected, n >= 3 vertices, n-1+gam edges, gam >= 1: LE(G) >= 2tau(G) + (sqrt5-2)(n+14)/10 - 6gam + 2; so LE(G) > 2tau(G) if n >= 255 gam.
 6. (computer-assisted) G triangle-free: LE(G), QE(G) >= (8/5)tau(G); if also dbar(G) <= 4, LE(G) >= (12/7)tau(G). Equivalent form of (i): for every triangle-free H there is Y with 0 <= Y <= I, all Y_uu = 2/5 and -tr(YA) >= (4/5)tau(H) (duality; a remark of mine).

## 8. Literature (brief search only)
 I found none of A-F in print. Closest:
 * [Improved bound of graph energy in terms of vertex cover number](https://arxiv.org/abs/2507.00798): the ADJACENCY energy is >= 2tau for bipartite, split (so threshold) and cycle-clique graphs. Cite as the adjacency analogue of B and D; it does not treat LE.
 * [On Laplacian energy in terms of graph invariants](https://pure.skku.edu/en/publications/on-laplacian-energy-in-terms-of-graph-invariants/): by its abstract, UPPER bounds on LE using the vertex cover number. Full text not read; worth checking.
 * [The Spectral Theory of Threshold Graphs: A Survey](https://arxiv.org/abs/2610.22838): threshold graphs with smallest and largest LE; no vertex-cover bound found. Threshold graphs are a special case of both A and B.
 * [Spectral threshold dominance](https://arxiv.org/abs/1604.07867) and [A maximum matching based refinement of Brouwer's conjecture](https://arxiv.org/abs/2609.12673): upper bounds on eigenvalue sums, not this question.
 The papers were read through page summaries, not in full.

## 9. Not checked
 * The corollary's lower bound 36/25 for perfect graphs (rests on another theorem, taken as given).
 * The remarks on infeasibility of the linear programme, and "c >= about 920" for the chordal family.
 * My checker was not itself formally verified; it relies on clang's _BitInt. No Lean.
 * The bounded-degree Lemmas 1-3, (R), (Q), (R') were re-derived from that file's proofs; the rest of that file was not refereed.
 * Exhaustive tests in float have no rigorous error bound; they are evidence only. Theorem F was not tested on unpeeled mixtures beyond order 7.

## 10. Files
 myF.cpp, truthF.py (F); dcheck.py (D); trees.py (E); small.py (chordal, G1-G3, section 7); cogmy.cpp (A, C); small2.cpp (small graphs); mix.py (mixtures, real P); LOG.md.
