# Second audit round (Fable): Lean statements and definitions against the paper

1 January 2027. Auditor: Claude Fable 5.2, working alone. I did not read any other report of this round.

**Result.** No Lean statement in the second-round files says something different from the claim in the paper. Of the 45 rows of the
table below, 32 are exact, 3 are equivalent, 4 are stronger than the claim and 6 are weaker, and the weaker ones are all of the kind that
the repository already discloses (no planarity, decimals replaced by bounds). All project definitions agree with the standard ones; for each I
gave my own definition and let Lean prove the equivalence. All explicit graphs are the graphs that the paper describes. The problems I found
are in the texts: the paper's account of which definitions are the project's own is out of date, the lists of what is not in Lean are
incomplete, and a name clash stops any file from importing all the theorems at once (section 6).

## 1. What was audited, and how

- **State.** Commit `73a406e`. While I worked, someone else changed the working tree: `lean/Sharp.lean` and `lean/lakefile.toml` were
  modified, and `BaseEquality.lean`, `FractionalConst.lean`, `FcEdge/FcSound/FcReal/FcL1/FcL2.lean`, `FracC/` and three generators were
  added (claims 24 and 29 of `COVERAGE.md`). **These new files are not covered by this audit.** The 21 files I was given are unchanged from
  the commit. `paper/main.tex`, `README.md`, `lean/README.md`, `lean/COVERAGE.md` and `companion/index.html` were read as committed.
- **Files.** `Equality`, `KumarPragada`, `FracCover`, `SparseGraphs`, `Regular`, `UnionsRegular` (with `RegularUnion`), `Examples1`,
  `Examples2`, `VertexBonus`, `VertexCover`, `Chordal`, `Hermitian`, `Connected1064` (with `GQ39Data`, `GQ39Defs`, `GQ39`), `MaxDegree`,
  `FewCycles`, `FewCyclesSharp` (with `CycGraph`), `ClassesA`, `ClassesC`, `Multipartite`, `SparseConn`, `TriangleFree`.
- **Statements.** I judged every statement from the output of `#check` on the compiled files in `/tmp/lk` (file `sig.out`), not from the
  source text, so hidden `variable` hypotheses and implicit arguments are visible. None is hidden: the only class arguments are
  `Fintype V`, `DecidableEq V`, `DecidableRel G.Adj`, and `Nonempty V` in `regular_cubic`. The project uses no `notation`, no `macro` outside
  two tactic macros in `Sound3`, no `axiom`, no `sorry`, no `native_decide`, no `implemented_by`.
- **Restatement.** `StatementCheck2.lean` (984 lines, outside the repository) defines everything again and lets Lean derive my versions from
  the project's. It compiles with Lean 4.36.0 against the files in `/tmp/lk` with no error and no warning, and all 63 `#print axioms` lines
  show only `propext`, `Classical.choice`, `Quot.sound`. Peak memory 0.9 GB, about 100 seconds.
- **Graphs.** `Dump.lean` lets Lean evaluate the adjacency of every explicit graph (`#eval`), and `check_graphs.py` builds each graph again
  from the description in the paper, compares the edge lists, and computes n, m, alpha, tau, LE and QE. 68 checks, all passed
  (`check_graphs.out`). The script imports nothing from the repository.

What I did not do: I did not rebuild the project with Lake (I used the compiled files, as instructed), and I did not check the proofs in
`graph-classes/`, `bounded-max-degree/` and the other folders of written proofs.

## 2. Table of statements

tau is `|V| - indepNum`, which `VertexCover.lean` proves to be the vertex cover number. LE and QE are the project's `lapEnergy` and
`signlessEnergy` (audited in round 1). `nuc(X)` is the sum of the absolute values of the eigenvalues. "My version" names the theorem in
`StatementCheck2.lean`, namespace `Audit2`.

| # | Claim in the paper | Lean statement in ordinary mathematics | Verdict | Remark; my version |
| --- | --- | --- | --- | --- |
| 1 | Cor. `cor:energies`: both inequalities strict if G has an edge | `lapEnergy_gt`, `signlessEnergy_gt`: G ≠ ⊥ implies (4/3) tau < LE, and the same for QE | exact | `lapE_strict`, `sigE_strict`, with "there are u, v adjacent" |
| 2 | Prop. `prop:equality` | `traceNorm_eq_iff`: nuc(A - W) = (4/3) tau + (1/3) tr W iff every vertex has degree at most 1 and w_u = deg u | equivalent | degree form of "copies of K2 with W = I and isolated vertices with W = 0"; `equality_iff` proves it in that form |
| 3 | Kumar and Pragada, nuc(A) ≥ 2 tau | `energy_ge_two_tau` | exact | `KP` |
| 4 | Prop. `prop:sum`: LE + QE ≥ 2 nuc(A) ≥ 4 tau | `lap_add_signless_ge`, `lap_add_signless_ge_four_tau` | exact | `sum_ge`, `sum_ge_four_tau` |
| 5 | Prop. `prop:fractional`, first inequality: nuc(A - W) ≥ 2 tau_f if G has an edge | `traceNorm_ge_two_fracCover`: for every G and every real w | stronger | Lean does not need the edge. `frac_one`, with tau_f defined without the bound x ≤ 1 |
| 6 | Prop. `prop:fractional`, second inequality: 2 tau_f ≥ tau + 1 if G has an edge | `two_fracCover_ge` (G ≠ ⊥); `traceNorm_ge_tau_add_one` | exact | `frac_two`, `frac_three` |
| 7 | "If the vertex cover number equals the matching number ... nuc(A - W) ≥ 2 tau for every W", and so LE ≥ 2 tau | `traceNorm_ge_two_tau_of_matching`, `lapEnergy_ge_two_tau_of_matching`: if a matching M (Mathlib `Subgraph.IsMatching`) covers at least 2 tau vertices | equivalent | a matching never has more than tau edges, so the hypothesis says tau = matching number. The intermediate claim "then tau_f = tau" is not a Lean theorem. `matching_tn`, `matching_lapE`, with a matching given by a set and an involution |
| 8 | "as it does for bipartite graphs"; LE ≥ 2 tau for bipartite graphs | `traceNorm_ge_two_tau_of_bipartite`, `lapEnergy_ge_two_tau_of_bipartite` (Mathlib `IsBipartite` = 2-colourable) | exact | proved directly, not through König's theorem. `bipartite_tn`, `bipartite_lapE` |
| 9 | Hermitian matrices, after Prop. `prop:fractional` | `traceNorm_ge_hermitian`: H Hermitian, H_uv = 0 off the edges (also on the diagonal), |H_uv| = 1 on the edges, Re(H_uv H_vw H_wu) ≥ 0 on triangles; then nuc(H - W) ≥ (4/3) tau + (1/3) tr W | exact | `hermitian` |
| 10 | Oriented graphs, H = iS | `traceNorm_ge_oriented`: S real, skew, 0 off the edges, ±1 on the edges | exact | `oriented`, with the orientation given as a relation |
| 11 | Signed K4: nuc(H - W) = 4, whereas (1) would require 16/3 | `signed_K4` | exact | `exSignedK4` |
| 12 | Cor. `cor:classes` (a) outerplanar, 8/5 | `lapEnergy_ge_of_card_edges_le_two_mul`: m ≤ 2n implies (8/5) tau ≤ LE | weaker | planarity is not in Lean. Disclosed in the proof of the corollary, in the table of the paper and in both READMEs. `edges_two` |
| 13 | Cor. `cor:classes` (b) planar, 3/2 | `lapEnergy_ge_of_card_edges_le_three_mul`: m ≤ 3n | weaker | as row 12. `edges_three` |
| 14 | Thm. `thm:maxdeg` (a): max degree ≤ 2 and an edge, LE > lambda_2 tau | `lapEnergy_gt_maxDegree_two` | exact | `lam2` is (43√5 - 15)/41, the same formula. `maxdeg_two` |
| 15 | (a): lambda_2 is best possible | `lam2_best`: for every eps > 0 a graph of max degree ≤ 2 with an edge and LE < (lambda_2 + eps) tau | exact | the witnesses are unions of C5 and K2, as the paper says. `lam_best` (adds tau > 0) |
| 16 | (b): max degree ≤ 3, LE ≥ (11/6) tau | `lapEnergy_ge_maxDegree_three` | stronger | no edge needed (trivial case) |
| 17 | (c): max degree ≤ 4, LE ≥ (12/7) tau | `lapEnergy_ge_maxDegree_four'` | stronger | as row 16 |
| 18 | (c): LE ≥ (7/4) tau unless the average degree is between 2.93 and 3.05 | `lapEnergy_ge_maxDegree_four`: if the average is ≤ 2.93 or ≥ 3.05 | equivalent | Lean includes the two end points. `maxdeg_four'` |
| 19 | Thm. `thm:classes` (a): every component split, trivially perfect or complete multipartite | `lapEnergy_ge_two_tau_of_components` | exact | `classes_a`, with my definitions on the induced subgraph of each component |
| 20 | (b): at most one cycle in each component and an edge, LE > lambda_2 tau; best possible | `lapEnergy_gt_lam2_of_oneCycle`; `lam2_best` with `oneCycle_of_degree_le_two` | exact | `classes_b` |
| 21 | (b): and no component is a 5-cycle, LE ≥ 2 tau | `lapEnergy_ge_two_tau_of_oneCycle`: no component K with K ≅ C5 | exact | `classes_b'`, with "an induced 5-cycle whose vertices have no other neighbours" |
| 22 | (c): cographs, 12/7, best possible | `lapEnergy_ge_of_cograph`, `cograph_best` | exact | `classes_c`, `cograph_best'` |
| 23 | (d): triangle-free, LE and QE ≥ (8/5) tau | `lapEnergy_ge_of_triangleFree`, `signlessEnergy_ge_of_triangleFree` (`CliqueFree 3`) | exact | `classes_d` |
| 24 | (d): and average degree ≤ 4, LE ≥ (12/7) tau | `lapEnergy_ge_of_triangleFree_meanDegree_le_four` | exact | `classes_d'` |
| 25 | (d): "this includes all planar triangle-free graphs" | `lapEnergy_ge_of_triangleFree_edges_le`: m ≤ 2n | weaker | Euler's formula is not in Lean. Disclosed |
| 26 | (e): connected, n - 1 + g edges, g ≥ 1, n ≥ 255 g, LE > 2 tau | `lapEnergy_gt_two_tau_of_sparse`: m + 1 = n + g | exact | `classes_e` |
| 27 | Chordal example: chordal, average degree 2000, tau = 98274861, LE ≈ 2 tau - 966.3 | `chordal_example`: chordal, average degree 2000, tau = 98274861, LE < 2 tau - 966 | weaker | Lean has the upper bound only, so "less than 2 by only about 10^-5" is not in Lean. The script gives 2 tau - LE = 966.267. `exChordal` |
| 28 | Prop. `prop:cubic` | `regular_cubic` | exact | the example of equality is not in Lean (row 21 of `COVERAGE.md` says so, the paper does not). `cubic` |
| 29 | App. `app:regular`: unions of regular graphs | `unions_of_regular` | exact | "every component regular" is "the degree is constant on each component". `unions` |
| 30 | Prop. `prop:counterexample`: alpha = 6, tau = 12 | `graph18_indepNum_eq` | exact | `ex18` |
| 31 | Prop. `prop:eightfifths`: 54 vertices, LE = 72, tau = 45 | `graph54_values`: n = 54, alpha = 9, LE = 72 | exact | `ex54` |
| 32 | 20 vertices: connected, LE ≈ 31.66, 2 tau = 32 | `graph20_counterexample`: connected, tau = 16, LE < 31.7 | weaker | decimal replaced by a bound, as `COVERAGE.md` says. Script: LE = 31.6589. `ex20` |
| 33 | C5 + 3 K2: LE = 82/11 + 2√5 ≈ 11.93, 2 tau = 12 | `C5K2_example` | exact | `exC5K2` also proves 11.92 < LE < 11.93 |
| 34 | K3 + K2: QE = 28/5, 2 tau = 6 | `K3K2_example` | exact | `exK3K2` |
| 35 | K4 + 2 K2: QE = 8 = (8/5) tau | `K4K2_example` | exact | `exK4K2` |
| 36 | 13 vertices, 21 edges: connected, QE ≈ 17.859, 2 tau = 18 | `graph13_counterexample`: connected, 21 edges, tau = 9, QE < 17.9 | weaker | as row 32. Script: QE = 17.85899. `ex13` |
| 37 | Question 7: QE = (312/199) tau | `graphQ_signlessEnergy`: QE = 936, tau = 597 | exact | `exQ` |
| 38 | Clebsch graph and four K4: ratio 40/23, average degree 4 | `clebsch_example` | exact | `exClebsch`; `clebsch_srg` proves that the graph is strongly regular (16, 5, 0, 2) |
| 39 | Question 2: the condition with 19/45 | `condition_nine` | exact | `nine` |
| 40 | Question 5: the energy increases by at most 4 for each edge added | `lapEnergy_add_edge_le`: for any two non-adjacent vertices | stronger | not only when components are joined. `add_edge` |
| 41 | Question 5: connected, 1064 vertices, LE < 1.641 tau | `connected_example`: connected, n = 1064, tau ≥ 990, LE ≤ 1624, LE < 1.641 tau | exact | "slightly above (8/5) tau" is not in Lean. Script: LE = 1620.348, tau = 990, ratio 1.63672, as the README says. `ex1064` |
| 42 | Question 3: tr(I - A)^+ ≥ (3/2) n - alpha, and the form with max(lambda_i - 1, 0) | `sum_one_sub_ge`, `sum_sub_one_ge` | exact | `bonus`, `bonus'` |
| 43 | Question 8: LE ≥ 2 tau for regular graphs | `lapEnergy_ge_two_tau_of_regular` | exact | `regular_two_tau` |
| 44 | Question 8: "It fails for some cographs" | follows from `cograph_best` | exact | not a named theorem; `cograph_fails` derives it |
| 45 | tau = n - alpha is the vertex cover number | `card_sub_indepNum_isLeast`, `vertexCoverNum_eq` | exact | `tau_eq`, `vertexCoverNum_eq_tauN` |

The lemmas of the limit appendix that the paper names in brackets (`Pair.star`, `sparse_dense`, `sparse_weight`, `core_limit`) and
`local_ineq` were compared in round 1. I read them again: they agree with Lemma `lem:star`, Lemmas `lem:dense` and `lem:weight`, and
Propositions `prop:core` and `prop:local`. `Pair.star` is stated for any D ≥ max(mu_v, nu_v), which is more general, and `ordE` counts
ordered pairs, which explains the factor 2.

Checks that apply to all rows: no quantifier is in the wrong order; all inequalities point from the multiple of tau to the energy; strict
inequalities are strict where the paper's are (rows 1, 14, 20, 26); no hypothesis is unsatisfiable; tau is a difference of real numbers, so
there is no truncated subtraction, and row 26 avoids subtraction of natural numbers by writing m + 1 = n + g; the decimals 2.93, 3.05,
0.2226, 0.15, 1.641 are exact rationals in Lean; for the graph without vertices the average degree is 0/0 = 0 and every statement is true
or has a false hypothesis; graphs without edges satisfy the non-strict statements trivially and are excluded from the strict ones.

## 3. The project's definitions

For each definition, `StatementCheck2.lean` contains mine and a proof that the two agree (`Audit2`), and test cases (`Sanity2`).

| Project definition | Standard meaning | Agreement proved | Test cases proved |
| --- | --- | --- | --- |
| `IsSplitGraph H`: a set K that is a clique with independent complement | the same | `split_iff` (partition into K and I) | K_n and the graph without edges are split; P4 is split; **C5 is not split** |
| `IsCograph H`: no embedding `pathGraph 4 ↪g H` (induced) | no induced P4 | `cograph_iff` (four named vertices) | P4 and **C5 are not cographs**; C4 is a cograph |
| `IsTriviallyPerfect H`: cograph and no `cycleGraph 4 ↪g H` | no induced P4 or C4 | `trivPerfect_iff` | **K_n is trivially perfect**; P3 is; C4 is not |
| `IsChordal G`: for all n ≥ 4 no `cycleGraph n ↪g G` | no induced cycle of length ≥ 4 | `chordal_iff` (injective f on Fin n, adjacent iff consecutive, n - 1 and 0 consecutive); `cycle_adj` describes Mathlib's `cycleGraph n` for n ≥ 2 | **C4**, C5 and every C_n with n ≥ 4 are not chordal; K_n is chordal; **every split graph and every trivially perfect graph is chordal** (the paper says this; it was not in Lean) |
| `OneCycle G`: any two cycles (closed walks with `IsCycle`) in the same component have the same set of edges | at most one cycle in each component | `oneCycle_iff` ("the same subgraph") | forests have it, so **every path** has it; every cycle C_n, n ≥ 3; K4 does not |
| `IsFracCover`, `fracCoverNum`: weights in [0, 1], sum ≥ 1 on every edge; infimum of the total | the paper's definition | `tauF_isLeast`, `tauF_eq`: the same number as the minimum over all non-negative covers, without x ≤ 1 | tau_f(K2) = 1, tau_f(K3) = 3/2 |
| "every component regular" in `unions_of_regular`: for every component there is k with deg v = k on it | the same | `unions`: "vertices that can be reached from each other have the same degree"; the conclusion says that every independent set inside the component has fewer than 0.2226 (or 0.15) times its vertices | |
| `Hm.Phase`, `traceNorm_ge_hermitian` | see row 9 | `hermitian` | |
| oriented graph: a real skew matrix S with entries ±1 on the edges | skew adjacency matrix of an orientation | `oriented`, from a relation "directed from u to v" | |
| `lam2` = (43√5 - 15)/41 | the paper's formula | `rfl` | 1.97929 < lam2 < 1.9793 |
| `copies ι G`, `G ⊕g H` (Mathlib) | disjoint unions | by reading; used by the script | |
| Mathlib `IsCompleteMultipartite`, `CliqueFree 3`, `IsBipartite`, `Connected`, `IsRegularOfDegree` | standard | `completeMultipartite_iff`, `triangleFree_iff`, `bipartite_of` | C4 is complete multipartite |

I did not prove that `OneCycle` is equivalent to "every component has at most as many edges as vertices". The project proves one
direction for the whole graph (`OneCycle.card_edges_le`). The definition itself is a direct translation of the words, so I see no risk.

### The explicit graphs (`check_graphs.py`)

| Graph | Result |
| --- | --- |
| `graph18`, `graph20`, `graph13` | edge lists equal to the descriptions in the paper; n, m, alpha, connectivity as stated; LE = 23.6136, LE = 31.6589, QE = 17.85899 |
| `C5.G`, `K3 + K2`, `K4 + 2 K2`, `C5 + 3 K2` | as stated |
| `clebsch` | srg(16, 5, 0, 2), isomorphic to the halved 5-cube; alpha = 5; with four K4: LE = 40, tau = 23 |
| `gq24` (27 lines) | srg(27, 10, 1, 5), isomorphic to the collinearity graph of the elliptic quadric in PG(5, 2), that is GQ(2,4); alpha = 6; `graph54` and `graphQ` as stated |
| `gq39` | the list `pts` is exactly the set of the 112 points of x_0² + … + x_5² = 0 in PG(5, 3), each once; adjacency is orthogonality; srg(112, 30, 2, 10); 280 maximal cliques of 4 points, 10 through each point, and the axiom of a generalised quadrangle holds. So it is the collinearity graph of GQ(3,9). alpha = 16 |
| `graph1064` | without the 28 bridges: three copies of GQ(3,9) and 26 copies of K28; the bridges start at the 28 vertices of one K28 and end in the 28 other components, one each; connected; average degree 28; LE = 1620.348, alpha = 74, tau = 990, ratio 1.63672 |
| `pathOfCliques`, `graphChordal` | cliques of sizes 900, 1140, 13, 1140, 900, consecutive ones joined completely; n = 98324500, average degree 2000, tau = 98274861, 2 tau - LE = 966.267 |
| `twoSides r`, `cogEx r` | K_{2r,2r} with a perfect matching in each side, and two K_{2r}: the example of Theorem `thm:limit`; no induced P4; LE = 12r |
| `c5k2 x y` | the smallest ratio for x < 200, y < 1000 is 1.97929102, and lambda_2 = 1.97929081 |

Lean does not prove that `pts` is the whole quadric or that `gq39` and `gq24` come from generalised quadrangles. It proves the numbers that
the theorems need (degrees, common neighbours, alpha ≤ 16). The paper says this for the 27 lines and not for GQ(3,9).

## 4. Sentences about Lean in the texts

I checked every sentence about Lean in `paper/main.tex` (with `limit-proof.tex`), `README.md`, `lean/README.md`, `lean/COVERAGE.md` and
`companion/index.html`. All theorem names in the table of the paper, in both READMEs and in `COVERAGE.md` exist and have the stated
content. The numbers of boxes (80508 for triangle-free graphs: 13886 + 66622 leaves in `TriFree/`) are right. The companion page says
nothing about the second-round results, and what it says is right. The sentences that need a change are in section 6.

## 5. Verdicts that are not "exact" or "equivalent"

- **Weaker, disclosed:** rows 12, 13, 25 (edge counts in place of planarity; Euler's formula is not in Lean).
- **Weaker, disclosed only in `COVERAGE.md`:** rows 27, 32, 36 (LE < 2 tau - 966, LE < 31.7, QE < 17.9 in place of the decimals). In
  rows 27 and 41 the paper also says how close the ratio is to 2 and to 8/5; Lean has only the upper bounds.
- **Stronger:** rows 5, 16, 17, 40.
- **No mismatch.**

## 6. Problems, most serious first

**1. The paper's description of the definitions is out of date (section "What Lean checks").** It says: "The graphs, the Laplacian, the
independence number and the eigenvalues are Mathlib's own definitions. The signless Laplacian and the two energies are defined in the first
file, and the two particular graphs in their own files." Since then the project has added its own definitions of five graph classes, of the
fractional vertex cover number, of lambda_2 and of about twelve explicit graphs. The paper tells the reader that the definitions must be
checked by hand, so this list should be complete. Proposed wording:

> The Laplacian, the independence number, the eigenvalues, and the notions of bipartite, triangle-free, complete multipartite and connected
> graphs are Mathlib's own definitions. The project defines the signless Laplacian and the two energies (`FourThirds`), split graphs,
> cographs and trivially perfect graphs (`ClassesA`), chordal graphs (`Chordal`), graphs with at most one cycle in each component
> (`CycGraph`), the fractional vertex cover number (`FracCover`), the constant $\lambda_2$ (`FewCycles`), disjoint unions of copies
> (`Union`), and every explicit graph. The graphs with 27 and with 112 vertices are defined by the lines on a cubic surface and by the
> points of a quadric over the field with three elements. Lean proves the properties of these two graphs that we use, but not that they
> are the collinearity graphs of $GQ(2,4)$ and $GQ(3,9)$; an independent script confirms this.

**2. The list "The following are not in Lean" is incomplete, and `COVERAGE.md` misses some claims.** The paper presents the following as
facts, and none is a Lean theorem at commit `73a406e`:

| Claim | Where | In `COVERAGE.md` | My check |
| --- | --- | --- | --- |
| Equality in Lemma `lem:base` for disjoint edges with p = 1 | limit appendix | row 29, "no" | true for K2; `BaseEquality.lean` is being added |
| Equality in Prop. `prop:cubic` for GQ(2,4) with delta = 1 | App. `app:regular` | row 21 | true numerically (s = 1/3) |
| "Equality holds for K2 and for the collinearity graph of GQ(2,4), both with P = I" | Question 3 | missing | true numerically (36 = 36; 2 = 2) |
| The ratios for the conjectured constants: K3 with the Wagner graph tends to 16√15 - 60; four K3 with C12(2,3) gives 15/8 | after Thm. `thm:maxdeg` | missing | 1.96773 and 1.875, numerically |
| "split graphs and trivially perfect graphs are both chordal" | after Thm. `thm:classes` | missing | proved in `StatementCheck2.lean` |
| "then tau_f = tau" | after Prop. `prop:fractional`, in a section that says "The results in this section are also proved in Lean" | missing | only the consequence is in Lean |
| LE = 6s and tau = (7/2)s - 2 for the example after Thm. `thm:limit` | section 2 | missing (Lean proves only that 12/7 is best possible) | true numerically for s = 4, 6 |
| The decimals 23.61, 31.66, 17.859, 966.3, and "slightly above 8/5", "by only about 10^-5" | sections 4, 7, App. C | row 13 for two of them | all correct numerically |

Proposed sentence for the paper, after the present list:

> Also not in Lean are Euler's formula, the cases of equality mentioned after Lemma~\ref{lem:base}, after Proposition~\ref{prop:cubic} and
> in Question~\ref{q:bonus}, and the ratios quoted for the conjectured constants after Theorem~\ref{thm:maxdeg}. Where the text gives a
> decimal value of an energy, Lean proves a bound: $\LE<24$, $\LE<31.7$, $\QE<17.9$, $\LE<2\tau-966$ and $\LE<1.641\,\tau$.

Proposed new rows for `COVERAGE.md`: "Question 3: equality for K2 and GQ(2,4) with P = I | no"; "After `thm:maxdeg`: the ratios 16√15 - 60
and 15/8 | no, a calculation"; "After `thm:classes`: split and trivially perfect graphs are chordal | no (proved in the audit file)";
"After `prop:fractional`: tau_f = tau if tau is the matching number | only the consequence, `traceNorm_ge_two_tau_of_matching`"; "After
`thm:limit`: LE = 6s, tau = (7/2)s - 2 | only `limit_sharp_lap`"; and in its rows 20 and 26 (the chordal example and the graph with 1064 vertices) "upper bound only".

**3. A file cannot import all theorems: `Sharp.lean` and `Union.lean` both declare `LapEnergy.indepNum_top`.** At commit `73a406e`,
`import Sharp` together with `import Union` (or anything that imports `Examples1`, `Chordal`, `Connected1064`, `VertexBonus`,
`TriangleFree`, `UnionsRegular`) fails: "environment already contains 'LapEnergy.indepNum_top' from Sharp". Each file builds alone, so
`lake build` passes, but `StatementCheck.lean`, which imports `Sharp`, cannot be extended by the second-round theorems. The working tree
already renames the lemma in `Sharp.lean` to `indepNum_top_fin` (not committed, not mine). After that change my file can be appended to
`StatementCheck.lean`; until then it has to be a module of its own. Please rebuild and commit the rename.

**4. "These examples have been checked in Lean. The smallest connected counterexample for the signless Laplacian energy therefore has
between 11 and 13 vertices."** The lower bound 11 comes from the floating-point search, not from Lean, and for the 13-vertex graph Lean
proves QE < 17.9, not the decimal. Proposed wording:

> These three examples have been checked in Lean (for the last one, Lean proves $\QE<17.9$). Together with the floating-point search
> above, this shows that the smallest connected counterexample for the signless Laplacian energy has between $11$ and $13$ vertices.

**5. The sentences about the audits do not give their scope.** Paper: "Two AI agents ... compared the Lean statements and definitions with
this paper ... They found no statement that says something different from what we claim." `lean/README.md` has the same sentence without
the list of files (the paper has it only in a to-do note). Proposed wording, once the other report of this round is in:

> The statements and definitions were compared with this paper in two rounds, each by two AI agents that used different models and did not
> see each other's work: on 31 December 2026 for the files `FourThirds` to `BoundedThree`, and on 1 January 2027 for all other files
> present at that time. [Result of the second round.] Files added later (`BaseEquality`, `FractionalConst`) have not been audited.

**6. `README.md` is behind the Lean files.** (a) "A connected 13-vertex graph with signless Laplacian energy below 2 tau | Exact
arithmetic" should be "Lean: `LapEnergy.graph13_counterexample`". (b) "The best constant is 2 for split graphs ... All three are proved
in Lean": Lean proves the bound; that 2 cannot be improved (K2) is not a theorem of the project. Either write "the constant is at least 2
for split graphs, and K2 shows that it is best possible", or add the one-line lemma (`Sanity2.K2_tight` in my file). (c) The entry for
`lean/` in "What is here" does not mention the classes, maximum degree, the other matrices or the examples.

**7. The table in the paper names one theorem for results with several parts.** `thm:classes` (b) has `lapEnergy_gt_lam2_of_oneCycle`
but not `lapEnergy_ge_two_tau_of_oneCycle`; (d) has the Laplacian 8/5 but not `signlessEnergy_ge_of_triangleFree` and
`lapEnergy_ge_of_triangleFree_meanDegree_le_four`; `prop:fractional` has `traceNorm_ge_two_fracCover` but not `two_fracCover_ge`;
`thm:maxdeg` (c) lacks `lapEnergy_ge_maxDegree_four'`. Add the names, or write "and others, see `COVERAGE.md`".

**8. Appendix C, first sentence:** "Theorem bounded, Corollary classes, Theorem maxdeg and Theorem classes have been checked in Lean."
Proposed: "... have been checked in Lean, Corollary~\ref{cor:classes} and the planar case of Theorem~\ref{thm:classes}~(d) for graphs
with at most $2n$ or $3n$ edges, without Euler's formula. The chordal example and the ratio $\tfrac{40}{23}$ are also checked."

**9. `COVERAGE.md`, row 32** refers to "disjoint unions of complete, complete multipartite and threshold graphs" in the open questions.
The paper no longer says this there (Question 8 refers to Theorem `thm:classes`). Reword the row or delete that part.

**10. Small points.** (a) `FewCycles.lean`, comment on `lam2`: "= 1.9793..." should be "= 1.97929..." (the value is 1.979291; the paper's
"≈ 1.9793" is right as a rounded value). (b) `BaseLemma2.lean`, comment on `lemmaB`: "Equality holds for disjoint edges with p = 1" is
stated without proof at this commit. (c) For anyone who extends `StatementCheck.lean`: a statement whose conclusion is a bare inequality
for `lapEnergy graphChordal` cannot be closed by `exact` or `assumption`, because Lean then unfolds the order on the real numbers and with
it a sum over 98324500 eigenvalues ("maximum recursion depth"). `generalize lapEnergy graphChordal = x` first avoids this. It is a
property of the tool and not of the statement.

**11. Not audited.** `BaseEquality.lean` (`lemmaB_eq`) and `FractionalConst.lean` (`lapEnergy_ge_41_25_of_fract`,
`lapEnergy_ge_3_2_of_fract`, and two statements for QE) appeared while I worked. When they are committed, rows 24 and 29 of
`COVERAGE.md` and the sentence "These two statements were checked in exact arithmetic but not in Lean" will change, and their statements
need the same comparison.

## 7. Files in this folder

| File | Contents |
| --- | --- |
| `REPORT.md` | this report |
| `StatementCheck2.lean` | my definitions, the proofs that the project's definitions agree with them, the test cases, and the restated theorems |
| `sc2.out` | output of its compilation: 63 lines of axioms, nothing else |
| `Sig.lean`, `sig.out` | `#check` of every audited theorem in the compiled project |
| `Dump.lean`, `dump.out` | the explicit graphs as Lean evaluates them |
| `check_graphs.py`, `check_graphs.out` | the independent check of the graphs (needs numpy and networkx, about 7 minutes) |
| `run.sh`, `mrun.sh` | how the Lean files were compiled (`./run.sh StatementCheck2.lean`); `mrun.sh` also reports peak memory |
| `SC2a.lean`, `SC2b.lean`, `Scratch*.lean`, `build/` | working files, can be deleted |

To add `StatementCheck2.lean` to the project: copy it to `lean/`, and add `"StatementCheck2"` to `roots` and `globs` in
`lean/lakefile.toml`. It uses the universe name `uA` and the namespaces `Audit2` and `Sanity2`, which do not occur in
`StatementCheck.lean`.
