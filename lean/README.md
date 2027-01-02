# Lean proofs

Lean 4.36.0 with Mathlib. No `sorry`, no `native_decide`, and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

| File | Main theorems (all in the namespace `LapEnergy`) |
| --- | --- |
| `FourThirds.lean` | `traceNorm_ge`, `lapEnergy_ge`, `signlessEnergy_ge`: the bound 4/3 |
| `Sharp.lean` | `sharp_iff`, `sharp_trace_zero`: 4/3 is best possible for general diagonal matrices |
| `Graph18.lean` | `graph18_counterexample`: a connected graph with 18 vertices and Laplacian energy below 2 tau |
| `Graph54.lean` | `graph54_eight_fifths`: a graph with Laplacian energy exactly (8/5) tau |
| `Fractional.lean` | `lapEnergy_ge_of_fract`, `signlessEnergy_ge_of_fract`, and the inequality `posPart_ge_of_fract` for general weights behind them: the bound 8/5 when the mean degree has fractional part in [9/32, 1/2] (for the signless energy, [1/2, 23/32]) |
| `Universal.lean` | `lapEnergy_ge_universal`: the bound 28/19 for every graph |
| `Limit.lean` | `limit_lap`, `limit_signless`: for every eps > 0 the bound 12/7 - eps holds when the mean degree is large enough |
| `LimitSharp.lean` | `limit_sharp_lap`, `limit_sharp_signless`: 12/7 is best possible for large mean degree |
| `Bounded.lean` | `lapEnergy_ge_meanDegree_n` for n = 4 to 13: the bound 4n/(3n-2) when the mean degree is at most 4.77, 5.86, 6.90, 7.93, ... For n = 7 to 13 `Universal.lean` is at least as strong |
| `BoundedThree.lean` | `lapEnergy_ge_meanDegree_3`: the bound 12/7 when the mean degree is at most 3.59 |
| `MaxDegree.lean` | `lapEnergy_ge_maxDegree_three`, `lapEnergy_ge_maxDegree_four`, `lapEnergy_ge_maxDegree_four'`: maximum degree 3 and 4. The `Md` files contain the checker, its soundness and the certificates |
| `FewCycles.lean`, `FewCyclesSharp.lean` | `lapEnergy_gt_lam2_of_oneCycle`, `lapEnergy_ge_two_tau_of_oneCycle`: graphs whose components have at most one cycle. `lapEnergy_gt_maxDegree_two`, `lam2_best`: the best constant for maximum degree 2. The `Cyc` files contain the proof and its certificates |
| `ClassesA.lean`, `Multipartite.lean` | `lapEnergy_ge_two_tau_of_components`: LE >= 2 tau if every component is a split, trivially perfect or complete multipartite graph |
| `ClassesC.lean` | `lapEnergy_ge_of_cograph`, `cograph_best`: the best constant for cographs is 12/7 |
| `SparseConn.lean` | `lapEnergy_gt_two_tau_of_sparse`: LE > 2 tau for connected graphs with few cycles |
| `TriangleFree.lean` | `lapEnergy_ge_of_triangleFree`, `signlessEnergy_ge_of_triangleFree`: 8/5 for triangle-free graphs, and 12/7 if the mean degree is at most 4. The `Tf` files and `TriFree/` contain the proof and the certificates (80508 boxes), written by `generators/trianglefree.py` |
| `SmallDegree.lean` | `lapEnergy_ge_small_meanDegree`: the bound 8/5 when the mean degree is at most 5.9 or in [6.04, 6.82], [7.07, 7.77], [8.09, 8.74], [9.1, 9.71], [10.11, 10.68]. The `El` files contain the proof, and `Elem/` the certificates, written by `generators/elem.py` |
| `FractionalConst.lean` | the constants 41/25 and 3/2 for other fractional parts. The `Fc` files contain the proof, and `FracC/` the certificates |
| `FracCoverEq.lean` | `fracCoverNum_eq_tau_of_matching`: tau_f = tau if the vertex cover number equals the matching number |
| `BaseEquality.lean`, `Examples3.lean` | cases of equality and further examples in the text |
| `SparseGraphs.lean` | the bounds 8/5 and 3/2 for graphs with at most 2n and 3n edges, which include all outerplanar and planar graphs (that fact is not proved, because Mathlib does not define them) |
| `Equality.lean` | `lapEnergy_gt`, `signlessEnergy_gt`: 4/3 is strict if there is an edge. `traceNorm_eq_iff`: the equality case |
| `KumarPragada.lean` | `energy_ge_two_tau`: the theorem of Kumar and Pragada on the ordinary graph energy. `lap_add_signless_ge_four_tau`: LE + QE >= 4 tau |
| `FracCover.lean` | `traceNorm_ge_two_fracCover`, `two_fracCover_ge`: the bound by the fractional vertex cover number, and LE >= 2 tau for bipartite graphs |
| `UnionsRegular.lean` | `unions_of_regular`: a union of regular graphs with integer mean degree and LE < (8/5) tau has a component with a small independence number |
| `Regular.lean` | `regular_cubic`: an inequality for the eigenvalues of regular graphs |
| `Examples1.lean`, `Examples2.lean` | the examples in the paper with their exact energies or bounds for them, and the condition that every graph must satisfy if the best constant is 8/5 |
| `Chordal.lean` | `chordal_example`: a chordal graph with LE < 2 tau |
| `Connected1064.lean` | `connected_example`: a connected graph with LE < 1.641 tau. `GQ39Data`, `GQ39Defs`, `GQ39Rows` and `GQ39` treat the collinearity graph of GQ(3,9) |
| `Hermitian.lean` | `traceNorm_ge_hermitian`, `traceNorm_ge_oriented`: the main theorem for Hermitian matrices |
| `VertexBonus.lean` | `sum_one_sub_ge`: tr (I - A)^+ >= (3/2) n - alpha. `lapEnergy_ge_two_tau_of_regular` |
| `BaseLemma2.lean` | `lemmaB`: a bound for tau for every graph and every real diagonal matrix, used for `Limit` |

Everywhere `card V - indepNum` is the vertex cover number tau. `VertexCover.lean` proves that it equals Mathlib's `vertexCoverNum`.

`COVERAGE.md` lists every claim of the paper and says whether it is in Lean.

Claude Fable 5.2 and Claude Opus 5.6 independently compared the statements and definitions with the paper in three rounds. On 31 December 2026 they looked at `FourThirds`, `Sharp`, `Graph18`, `Graph54`, `Universal`, `Fractional`, `Limit`, `LimitSharp`, `BaseLemma2`, `Bounded` and `BoundedThree`, on 1 January 2027 at the other files that existed then, and later that day at `SmallDegree`, `FractionalConst`, `BaseEquality`, `Examples3` and `FracCoverEq`. Their reports are in `audit/`. `StatementCheck.lean`, `StatementCheck2.lean` and `StatementCheck3.lean` were written by the Fable agents. The first file is described here, and the others are similar:
it defines the quantities again, shows that they agree with those used here, and restates the theorems in those terms.

`lake exe cache get` fetches Mathlib. Then `lake build` checks everything and takes between three and four hours on one core, most of it for the certificates in `Strips/`, `Roots/`, `TriFree/`, `Elem/` and `FracC/`. Several files are built at
the same time on a machine with more cores; with 16 GB of memory or less, use `LEAN_NUM_THREADS=1 lake build`.

## Small mean degree

`BdEdge`, `BdCert4` to `BdCert13`, `BdSound`, `BdReal`, `BdCore` and `BdInd` prove `Bounded`. The data are the certificates in `../bounded-degree/certificates`, converted by `generators/bounded.py`.
`BdSound.lean` is written by `generators/bounded_sound.py`. The `Bds` files and `BoundedThree` treat the case n = 3, which needs one more inequality.

## The limit theorem

No computer calculation is involved. `BaseLemma` and `BaseLemma2` prove `lemmaB`. `LimDense`, `LimWeight` and `LimSpec` find sets of vertices that span few edges and have large weight, and
`LimCore` and `Limit` combine the two. The argument follows `../large-degree/PROOF.md`, but uses one fixed weight in place of the random set and the minimax theorem.

## How the proofs with computer checks are organised

- `Kron`, `KronSound`: polynomial arithmetic that the kernel can run quickly, and the proof that a successful test means that a polynomial is
  nonnegative on a box.
- `MatrixFacts`: the lemmas about matrices.
- `Edge2`, `Check2`, `Cert2`, `Sound2`, `Edge2Real`: the inequality for an edge, the checker, and its soundness.
- `Frac`, `Frac2`: the sum over edges and the induction for `Fractional`.
- `Edge3`, `Check3`, `Cert3`, `Sound3`, `Sound3b`, `Edge3Real`, `Edge3EI`: the inequality for an edge, the checker and its soundness for `Universal`.
- `Univ1` to `Univ4`: the matrix inequalities, the lost edges, the small cases and the induction for `Universal`.
- `Roots/`, `RootData`, `RootsAll`: generated data for `Universal`, with 7658 boxes and 29858 tests. It is the certificate in `../all-graphs`.
- `Strips/`: generated data for `Fractional`, with 47949 boxes, each checked by the kernel.

The data in `Strips/` are not the certificates in `../fractional-part/certificates`. They prove the same inequality with rounded multipliers and were made by the programs
in `generators/`. Run those programs inside that folder. `make_roots.py` writes `Roots/`, `RootData.lean` and `RootsAll.lean`. The generators do not have to be trusted: a mistake in them can only make Lean reject the data.

`LowDegree.lean` and `LoopEnergy.lean` were added after the third round, on the evening of 1 January 2027. `StatementCheck4.lean` restates them with the definitions of the second audit. The same agent wrote both, so these two statements have not been audited independently.
