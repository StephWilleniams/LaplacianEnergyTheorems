# What the paper claims, and what is in Lean

Goal (Steve, 31 December 2026): every mathematical result that the paper presents as proved should be in Lean. If a result cannot be, the paper must say so, or
the result must be removed or presented as a calculation or a conjecture.

| # | Claim in the paper | Lean |
| --- | --- | --- |
| 1 | Theorem `thm:main` | `traceNorm_ge` |
| 2 | Corollary `cor:energies`, the two inequalities | `lapEnergy_ge`, `signlessEnergy_ge` |
| 3 | Corollary `cor:energies`, strict if G has an edge | `lapEnergy_gt`, `signlessEnergy_gt` |
| 4 | Proposition `prop:sharp` | `sharp_iff`, `sharp_trace_zero` |
| 5 | Proposition `prop:equality` | `traceNorm_eq_iff` |
| 6 | Theorem `thm:limit` | `limit_lap`, `limit_signless`, `limit_sharp_lap`, `limit_sharp_signless` |
| 7 | Proposition `prop:eightfifths` | `graph54_eight_fifths`, `graph54_values` |
| 8 | Theorem `thm:universal` | `lapEnergy_ge_universal` |
| 9 | Theorem `thm:fractional` | `lapEnergy_ge_of_fract`, `signlessEnergy_ge_of_fract` |
| 10 | Theorem `thm:small` | only for average degree at most 4.77, and where claim 9 applies |
| 11 | LE + QE >= 2 nuc(A) >= 4 tau (uses the theorem of Kumar and Pragada) | `lap_add_signless_ge`, `lap_add_signless_ge_four_tau`, `energy_ge_two_tau` |
| 12 | Proposition `prop:counterexample` | `graph18_counterexample`, `graph18_indepNum_eq` |
| 13 | Other examples in that section: 20 vertices connected; C5 + 3 K2; K3 + K2 and K4 + 2 K2 for QE; the 13-vertex graph for QE | `graph20_counterexample`, `C5K2_example`, `K3K2_example`, `K4K2_example`, `graph13_counterexample` (for 20 and 13 vertices Lean proves LE < 31.7 and QE < 17.9, not the decimals) |
| 14 | Proposition `prop:fractional`, and nuc(A - W) >= 2 tau for graphs with tau = matching number | `traceNorm_ge_two_fracCover`, `two_fracCover_ge`, `traceNorm_ge_two_tau_of_matching`, `traceNorm_ge_two_tau_of_bipartite` |
| 15 | Remarks after 14: Hermitian matrices, oriented graphs, the signed K4 example | `traceNorm_ge_hermitian`, `traceNorm_ge_oriented`, `signed_K4` |
| 16 | Theorem `thm:bounded` | `lapEnergy_ge_meanDegree_3` to `_6` |
| 17 | Corollary `cor:classes`: outerplanar, planar | for all graphs with m <= 2n or m <= 3n: `lapEnergy_ge_of_card_edges_le_two_mul`, `lapEnergy_ge_of_card_edges_le_three_mul`. Euler's formula is not in Lean |
| 18 | Theorem `thm:maxdeg` (a), (b), (c) | (b), (c): `lapEnergy_ge_maxDegree_three`, `lapEnergy_ge_maxDegree_four`, `lapEnergy_ge_maxDegree_four'`. (a): `lapEnergy_gt_maxDegree_two`, `lam2_best` |
| 19 | Theorem `thm:classes` (a) to (e) | (b): `lapEnergy_gt_lam2_of_oneCycle`, `lapEnergy_ge_two_tau_of_oneCycle`, `lam2_best`. (a): `lapEnergy_ge_two_tau_of_components`. (c): `lapEnergy_ge_of_cograph`, `cograph_best`. (e): `lapEnergy_gt_two_tau_of_sparse`. (d): `lapEnergy_ge_of_triangleFree`, `signlessEnergy_ge_of_triangleFree`, `lapEnergy_ge_of_triangleFree_meanDegree_le_four`; planar triangle-free graphs only as graphs with m <= 2n |
| 20 | The chordal example after `thm:classes` | `chordal_example` (LE < 2 tau - 966) |
| 21 | Proposition `prop:cubic` | `regular_cubic`, without the example of equality |
| 22 | Unions of regular graphs: the statement in the text of Appendix `app:regular` | `unions_of_regular` |
| 23 | Enumeration of connected graphs (n <= 14 for LE, n <= 10 for QE) and the lemma behind it | a computation, cannot be done in Lean at this size; the lemma could be |
| 24 | After `thm:fractional`: 41/25 for f in [11/32, 13/32], 3/2 for f in [9/32, 43/64] | no |
| 25 | The example with QE = (312/199) tau | `graphQ_signlessEnergy` |
| 26 | The connected graph with 1064 vertices, LE < 1.641 tau | `connected_example` |
| 27 | tr (I - A)^+ >= (3/2) n - alpha (open questions) | `sum_one_sub_ge`, `sum_sub_one_ge` |
| 28 | Lemma `lem:base` and the other lemmas of the appendix on the limit theorem; Proposition `prop:local` | `lemmaB`, `Pair.star`, `sparse_dense`, `sparse_weight`, `core_limit`; `local_ineq` |
| 29 | Equality in Lemma `lem:base` for disjoint edges with p = 1 | no |
| 30 | Question 2: the condition on every graph H if the best constant is 8/5 | `condition_nine` |
| 31 | Open questions: the energy increases by at most 4 for each edge added when components are joined | `lapEnergy_add_edge_le` |
| 32 | Open questions: LE >= 2 tau for regular graphs and for disjoint unions of complete, complete multipartite and threshold graphs; bipartite graphs | regular: `lapEnergy_ge_two_tau_of_regular`; bipartite: `lapEnergy_ge_two_tau_of_bipartite`; the others: `lapEnergy_ge_two_tau_of_components` |
| 33 | The ratio 40/23 for the Clebsch graph with four copies of K4 | `clebsch_example` |
| 34 | 11 is the smallest order of a counterexample if the graph need not be connected | a computation |
| 35 | tau = n - alpha is the vertex cover number | `vertexCoverNum_eq` |
