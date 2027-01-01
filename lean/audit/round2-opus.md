# Second audit of the Lean statements (Claude Opus 5.6, 1 January 2027)

Repository at commit 73a406e, not edited.

## Result

**No mismatch in any Lean statement.** Every theorem named in `COVERAGE.md` or `lean/README.md` for the files of this round is exact or equivalent to the claim, or stronger. The weaker ones are weaker only in ways that the texts mostly admit
(Euler's formula, decimals, equality cases). The project's own definitions agree with the standard ones, and the explicit graphs are the graphs that the paper describes.

The problems are in the prose: the scope of the audits is stated too widely, the lists of what is or is not in Lean are out of date in several places, and parts of Section `sec:dev` cannot be confirmed from the repository or disagree with it.

## Method

- Types of 71 named theorems and 2 definitions printed from the compiled files (`work/types.out`), plus `sharp_iff` and `sharp_trace_zero` (`work/sharp.lean`), and read with definitions unfolded to Mathlib.
- Definitions: all 1252 non-empty graphs on at most 7 vertices, a transcription of each Lean definition against an independent recogniser (`work/defs.py`), and small cases proved in Lean (`work/deftest.lean`).
- Explicit graphs rebuilt by `work/graphs.py`, in floating point except for combinatorial quantities.
- **Axioms:** each of the 73 named theorems depends on `propext`, `Classical.choice`, `Quot.sound` only.
- **Compiled = repository:** all `.lean` files, `lakefile.toml`, manifest and toolchain file are byte-identical with `/tmp/lk` (only `README.md` differs; `COVERAGE.md`, `audit/` and `generators/bounded.py` are missing there). In a copy with the repository's sources,
  `lake build --no-build --rehash` reports all 18870 targets up to date. As a control, changing 255 to 254 in `SparseConn.lean` made it fail.
- **Search:** no `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `native_decide`, `sorry`, `csimp`, `notation`, `elab` or `syntax`. Two tactic macros in `Sound3.lean`, used only inside proofs. Options set are resource limits and linters. Every `variable` line before a named theorem
  adds only `Fintype`, `DecidableEq`, `DecidableRel` and the graph.
- `leanchecker` accepted 16 modules: Equality, KumarPragada, FracCover, SparseGraphs, Regular, UnionsRegular, RegularUnion, Union, Examples1, Examples2, VertexBonus, VertexCover, Chordal, Hermitian, GQ39, GQ39Defs. Not rechecked this way: GQ39Rows (stopped), Connected1064, MaxDegree, FewCycles, FewCyclesSharp,
  ClassesA, ClassesC, Multipartite, SparseConn, TriangleFree and the certificate modules.
  Each run showed about 6 to 7 GB of resident memory, which includes the mapped Mathlib files. This is above the limit of 4 GB that I was given, so I stopped there.

## Conventions

n = card V, tau = n - alpha in the reals, c = 2m/n in the reals (0 for n = 0). LE = sum |mu_i - c| over the eigenvalues of D - A, QE the same for D + A, nuc(X) = sum of |eigenvalues| of a Hermitian X. The hypothesis `IsHermitian` always holds. With no vertices all quantities are 0 and every theorem is true there.
`lam2` = (43 sqrt5 - 15)/41.

## Table

| Claim (COVERAGE row) | Lean statement in ordinary mathematics | Verdict | Remark |
| --- | --- | --- | --- |
| 3, strictness | `lapEnergy_gt`, `signlessEnergy_gt`: G not empty of edges gives (4/3) tau < LE, QE | exact | |
| 5, `prop:equality` | `traceNorm_eq_iff`: equality iff every vertex has degree <= 1 and w_u = deg u | equivalent | degree <= 1 means copies of K_2 and isolated vertices |
| 11, `prop:sum` | `lap_add_signless_ge`: 2 nuc(A) <= LE + QE. `energy_ge_two_tau`: 2 tau <= nuc(A). `lap_add_signless_ge_four_tau` | exact | |
| 14, `prop:fractional` | `traceNorm_ge_two_fracCover`: 2 tau_f <= nuc(A - W), all G, W. `two_fracCover_ge`: G with an edge gives tau + 1 <= 2 tau_f | exact (first part stronger) | tau_f is an infimum over covers with values in [0,1] |
| 14, tau = matching number | `traceNorm_ge_two_tau_of_matching`: a matching M with 2 tau <= (number of matched vertices) gives 2 tau <= nuc(A - W) | equivalent | "matching number" is not named in Lean |
| 14, 32, bipartite | `traceNorm_ge_two_tau_of_bipartite`, `lapEnergy_ge_two_tau_of_bipartite`: 2-colourable G | exact | |
| 15, Hermitian | `traceNorm_ge_hermitian`: H = 0 off the edges, modulus 1 on them, Re(H_uv H_vw H_wu) >= 0 on triangles | exact | |
| 15, oriented | `traceNorm_ge_oriented`: H = iS, S real skew, entries 1 or -1 on the edges | exact | |
| 15, signed K4 | `signed_K4`: nuc(-A(K_4) - I) = 4, right side 16/3 | exact | |
| 17, `cor:classes` | m <= 2n gives (8/5) tau <= LE; m <= 3n gives (3/2) tau <= LE | weaker than (a), (b) as stated, stronger as inequalities | planarity and Euler's formula are not in Lean; the proof and COVERAGE say so, but see problem 4 |
| 18, `thm:maxdeg` (a) | `lapEnergy_gt_maxDegree_two`: degrees <= 2 and an edge give lam2 tau < LE. `lam2_best`: for every eps > 0 such a graph has LE < (lam2 + eps) tau | exact | |
| 18 (b) | `lapEnergy_ge_maxDegree_three`: 11/6 | stronger | no edge needed |
| 18 (c) | `lapEnergy_ge_maxDegree_four'`: 12/7. `lapEnergy_ge_maxDegree_four`: 7/4 if c <= 2.93 or c >= 3.05 | exact | |
| 19 (a) | `lapEnergy_ge_two_tau_of_components`: every component split, trivially perfect or complete multipartite gives 2 tau <= LE | stronger | no edge needed; the kinds may be mixed |
| 19 (b) | `lapEnergy_gt_lam2_of_oneCycle`, `lapEnergy_ge_two_tau_of_oneCycle` (no component isomorphic to C_5) | exact | sharpness follows from `lam2_best` with `oneCycle_of_degree_le_two`; I checked this in Lean |
| 19 (c) | `lapEnergy_ge_of_cograph`: 12/7. `cograph_best`: for every eps > 0 a cograph with tau > 0 and LE < (12/7 + eps) tau | exact | |
| 19 (d) | `lapEnergy_ge_of_triangleFree`, `signlessEnergy_ge_of_triangleFree`: 8/5. `..._meanDegree_le_four`: 12/7 if c <= 4 | exact | the sentence on planar graphs is not in Lean |
| 19 (e) | `lapEnergy_gt_two_tau_of_sparse`: G connected, g >= 1, m + 1 = n + g, 255 g <= n give 2 tau < LE | exact | |
| 20, chordal example | `chordal_example`: chordal, c = 2000, tau = 98274861, LE < 2 tau - 966 | weaker in the decimals | paper: about 2 tau - 966.3. Recomputed: 2 tau - 966.2666 |
| 21, `prop:cubic` | `regular_cubic`: for a non-empty k-regular graph, delta >= 0, s = (1/n) sum max(lambda_i - delta, 0) <= 1/2, the inequality | exact | the equality remark for GQ(2,4) is not in Lean; numerically true |
| 22, unions of regular graphs | `unions_of_regular`: every component regular, c a natural number, LE < (8/5) tau give a component of degree c+1 with alpha < 0.2226 n_H, or of degree c+2 with alpha < 0.15 n_H and 9 <= c <= 76 | exact | no example of the hypothesis is known, which is the point of the statement |
| 12, `graph18_indepNum_eq` | alpha(graph18) = 6, so tau = 12 | exact | with `graph18_counterexample` this gives all of `prop:counterexample` |
| 7, `graph54_values` | 54 vertices, alpha = 9, LE = 72 | exact | |
| 30, Question 2 | `condition_nine`: if (8/5) tau <= LE for all graphs, the inequality holds for every H | exact | |
| 25, QE = (312/199) tau | `graphQ_signlessEnergy`: QE = 936, tau = 597 | exact | |
| 33, Clebsch | `clebsch_example`: c = 4, LE = 40, tau = 23 | exact | that this is the smallest ratio found is a search |
| 13, C5 + 3 K2 | `C5K2_example`: LE = 82/11 + 2 sqrt5 < 12, tau = 6 | exact | |
| 13, K3 + K2 and K4 + 2 K2 | `K3K2_example`: QE = 28/5, tau = 3. `K4K2_example`: QE = 8, tau = 5 | exact | |
| 13, 20 vertices | `graph20_counterexample`: connected, tau = 16, LE < 31.7 | weaker in the decimals | paper: about 31.66. Recomputed: 31.6589 |
| 13, 13 vertices | `graph13_counterexample`: connected, 21 edges, tau = 9, QE < 17.9 | weaker in the decimals | paper: about 17.859. Recomputed: 17.858986 |
| 31 | `lapEnergy_add_edge_le`: adding any missing edge raises LE by at most 4 | stronger | |
| 27 | `sum_one_sub_ge`: (3/2) n - alpha <= sum max(1 - lambda_i, 0). `sum_sub_one_ge`: n/2 - alpha <= sum max(lambda_i - 1, 0) | exact | |
| 32, regular | `lapEnergy_ge_two_tau_of_regular` | exact | |
| 35 | `vertexCoverNum_eq`: Mathlib's `vertexCoverNum` = n - alpha | exact | the subtraction in N is not truncated, as alpha <= n |
| 26 | `connected_example`: connected, 1064 vertices, tau >= 990, LE <= 1624, LE < 1.641 tau | exact | recomputed: LE = 1620.348, LE/990 = 1.636715 |
| 28 | `local_ineq`, `Pair.star`, `sparse_dense`, `sparse_weight`, `core_limit` | equivalent | `ordE` counts ordered pairs, hence the factor 2. `local_ineq` assumes D > 0, which the paper derives |

The theorems of the first round were printed again and read briefly. I saw nothing new.

## Definitions

| Definition | Verdict |
| --- | --- |
| `IsChordal`: no induced cycle of length >= 4 | standard; agrees with a perfect-elimination test on all 1252 graphs |
| `IsSplitGraph`: a clique whose complement is independent | standard; agrees with the degree-sequence test |
| `IsCograph`: no induced P_4. `IsTriviallyPerfect`: also no induced C_4 | standard; agree with the recursive definitions |
| complete multipartite: Mathlib's `IsCompleteMultipartite` (non-adjacency is transitive) | standard; includes edgeless graphs |
| `OneCycle`: two cycles in the same component have the same edges | equivalent to m <= n in every component |
| `fracCoverNum` | agrees with the linear programme, and 2 tau_f with the matching number of the bipartite double cover |
| `lam2` | 1.97929081 |
| `copies`, `pathOfCliques`, `signlessLap` | as described |

In Lean: C_4 and C_7 are not chordal and K_n is; P_4 and C_5 are not cographs and C_4 is; C_4 is not trivially perfect; P_4 is split and C_4 is not; K_4 fails `OneCycle`.

## Explicit graphs

- 18 and 20 vertices: isomorphic to the graphs built from the paper's words, with the bridge at a vertex on no added edge. 13 vertices: the paper's edge list.
- 27 lines: isomorphic to the collinearity graph of the elliptic quadric in PG(5,2), and satisfies the axioms of GQ(2,4). Adjacency spectrum 10, 1 (20 times), -5 (6 times), alpha = 6.
- `gq39`: the 112 points are all isotropic points of x_0^2 + ... + x_5^2 in PG(5,3). It satisfies the axioms of GQ(3,9). Spectrum 30, 2 (90 times), -10 (21 times).
- 1064 vertices: 14896 edges, mean degree 28, connected. The 28 bridges go from the 28 vertices of one K_28 to the 28 other components.
- Clebsch: strongly regular (16, 5, 0, 2).
- Chordal: n = 98324500, mean degree 2000, tau = 98274861.

## Problems, most serious first

**1. The scope of the audits is overstated (paper, "What Lean checks"; `lean/README.md`).** Both say without limit that two agents compared the Lean statements and definitions with the paper. That first round covered eleven files. In the paper the limit stands only in a `\todo` note, which disappears with `\showtodosfalse`.
The sentence "They found no statement that says something different from what we claim" also hides a finding: both reports say that `graph18_counterexample` was slightly weaker than `prop:counterexample`. This was repaired later by `graph18_indepNum_eq`.
> On 31 December 2026 two AI agents, which used different models and did not see each other's work, compared the statements and definitions in the files FourThirds, Sharp, Graph18, Graph54, Universal, Fractional, Limit, LimitSharp, BaseLemma2, Bounded and BoundedThree with this paper. They found one statement that was slightly weaker than our claim (the value tau = 12 in Proposition `prop:counterexample` was missing), and we added it. The remaining files were audited in a second round, which [state the outcome].

**2. Several statements in Section `sec:dev` have no support in the repository.** The conversations are not published, so a reader cannot check them. I could not confirm:
 - the first request, the refusal and the "two false starts";
 - 17 December as the date of the 20-vertex example, and that it was checked in Lean that day. No such file from that time is in the repository (`Examples2.lean` was added on 31 December; an earlier audit asked for this too);
 - that LE >= (12/11) tau and the statement of the main theorem came on 18 December. `notes/four-thirds-first-proof.md` mentions 12/11 without a date;
 - the eleven-day pause. (That Ke's work was found on 29 December fits the notes of that day, which already discuss it, but no file says when it was found);
 - that a first attempt at 1.44 was withdrawn "because of a mistake in the cost of lost edges". The only trace is "This repairs the earlier flaw" in `superseded/36-25/REVIEW.md`, and that sentence is about the extreme degrees;
 - the "four plans" of 30 December, and who asked for what on that day;
 - that the agent that wrote the Lean proofs "found no error in the written proofs";
 - the time limits and when they were removed (`notes/exact-constant.md` mentions one 90-minute limit);
 - the recovery of proofs from the text of the first conversation.

 The paper should say so:
> This is an outline of the working conversations, which are not published. The dates and events before 29 December, and the requests of the author, rest on those conversations and cannot be checked from the repository.

**3. Use of AI: the token counts and part of the division of work.**
 - None of the five token counts is in the repository. Add: "These numbers come from the conversations and are not recorded in the repository", or remove them.
 - "Claude Opus to review the proofs" is incomplete. Fable 5.2 refereed `all-graphs` (`REVIEW.md`), wrote the second report on `graph-classes` (`REVIEW2.md`), is named as a reviewer of `fractional-part`, and wrote one of the audits. "Write the Lean file" should be plural.
> ... and Claude Opus to review most of the proofs, find the short proof, prove Theorems ..., and write the Lean files. Claude Fable 5.2 also refereed Theorem `thm:universal` and the results of Appendix `app:classes`, and did one of the two audits of the Lean statements.

**4. Appendix `app:classes`, first sentence: too strong.** It says that Corollary `cor:classes` and Theorem `thm:classes` have been checked in Lean. The step to outerplanar, planar and planar triangle-free graphs has not.
> ... have been checked in Lean, except for the steps that use Euler's formula.

**5. Paper, "The following are not in Lean" is incomplete, and the next sentence is not quite true.** Missing from the list: Euler's formula; equality in Proposition `prop:cubic` and in Lemma `lem:base`; the equality cases in Question 3; the examples with ratios 15/8 and 16 sqrt15 - 60 in Appendix `app:classes`;
the exact values LE = 6s and tau = (7/2)s - 2 after Theorem `thm:limit`; the decimals. "The files Examples1, Examples2, Chordal and Connected1064 contain the other examples in the text" is false for the examples just named.
> Also not in Lean are Euler's formula, the remarks on equality after Proposition `prop:cubic` and Lemma `lem:base` and in Question 3, the two examples for maximum degree 3 and 4 in Appendix `app:classes`, and the decimal values of energies, for which Lean proves bounds. The files ... contain most of the other examples.

**6. `COVERAGE.md` misses results that the paper presents as facts.**
 - For maximum degree 3 the limit 16 sqrt15 - 60 of unions of K_3 and the Wagner graph, and for maximum degree 4 the ratio 15/8 of 4 K_3 + C_12(2,3). Both are right numerically (1.967734 for 13 K_3 + 5 Wagner graphs; LE = 30, tau = 16). Status: reviewed, not in Lean.
 - H + 2 K_s with LE = 6s and tau = (7/2)s - 2 exactly. Checked for s = 2, 4, 6.
 - Equality in Question 3 for K_2 and GQ(2,4) with P = I. Checked: 2 = 2 and 36 = 36.
 - Every graph with LE < 2 tau has nuc(A) > LE (one line from `energy_ge_two_tau`).
 - Lemmas `lem:min`, `lem:cs`, `lem:delete`. Row 28 names only `prop:local`.
 - The experiments: 2703 graphs, 21/13, annealing, 1.52, 5.25. Mark them as computations.

 Row 32 is out of date: the paper no longer speaks of complete and threshold graphs there.

**7. `README.md` is out of date or too strong in four places.**
 - "A connected 13-vertex graph ... Exact arithmetic": it is in Lean. Use "Lean: `LapEnergy.graph13_counterexample`".
 - "The best constant is 2 for split graphs ... All three are proved in Lean": Lean proves the bound 2, but no named theorem says that 2 is best possible. Add: "(that 2 cannot be improved is seen from complete graphs and is not stated in Lean)".
 - The `lean/` row under "What is here" omits the equality case, the theorem of Kumar and Pragada, the fractional cover bound, maximum degree, the graph classes and the 1064-vertex graph. Add "and most of the other results of the paper".
 - "prints the axioms used by each theorem": not for `graph18_indepNum_eq`, `graph54_values`, `K3K2_example`, `lap_add_signless_ge`, `local_ineq`, `traceNorm_ge_two_tau_of_bipartite`, `traceNorm_ge_two_tau_of_matching`, `vertexCoverNum_eq`. Use "most theorems" or add the lines.

**8. Paper, "What Lean checks": the paragraph on definitions is out of date.** It speaks of "the two particular graphs in their own files" and does not say that the graph classes are our own definitions.
> The signless Laplacian, the two energies, the fractional cover number, the explicit graphs, and the notions of chordal, split, trivially perfect and cograph and of "at most one cycle in each component" are our own definitions.

**9. Paper, table in "What Lean checks".** Some rows name only part of what is needed: `prop:fractional` also needs `two_fracCover_ge`; `prop:sum` also `energy_ge_two_tau`; Theorem `thm:maxdeg` (c) also `lapEnergy_ge_maxDegree_four'`; Theorem `thm:classes` (b) also `lapEnergy_ge_two_tau_of_oneCycle`; (d) also `signlessEnergy_ge_of_triangleFree` and
`lapEnergy_ge_of_triangleFree_meanDegree_le_four`. Add the names.

**10. Section `sec:dev`, sentences that disagree with the repository.**
 - "We did not use a repository until the end": the first commit is of 29 December, 12:58. Most of the results, and all Lean files except the first, came later. Use "We did not use a repository until 29 December".
 - "the reviews found two mistakes that had to be repaired": the second was a missing argument, not a mistake (`REVIEW2.md`: "statement correct; ONE GAP"). `large-degree/REVIEW-SHORT.md` lists two more gaps, in Appendix `app:limit`, since repaired.
> In the results that we kept, the reviews found one false step and one step without proof, both in the proofs of the results in Appendix `app:classes`, and two places in Appendix `app:limit` where the text needed a further argument.
 - "We have done both" (moving smaller results): `notes/README.md` still says that this advice "has not been acted on yet". Update the note.
 - The list ends with Theorem `thm:bounded`. The commits of 31 December from 07:53 to 10:21 added the Lean proofs for all files of this audit. Add: "Later that morning the remaining results were proved in Lean, except for those listed in Section ..."

**11. Smaller points.**
 - Headers that still say "Not checked in Lean" although the results now are: `bounded-degree/PROOF.md`, `bounded-max-degree/PROOF.md`, `regular-graphs/README.md` (it also says that the theorem of Kumar and Pragada has not been checked by us).
 - `LICENSE-text.md` names a folder `logs/` that no longer exists.
 - `Sharp` and `Union` both declare `LapEnergy.indepNum_top`, so they cannot be imported together, and `StatementCheck.lean`, which imports `Sharp`, cannot be extended to the examples. Rename one of them.
 - `companion/index.html` is correct but lists less than is in Lean (nothing on classes, maximum degree or the theorem of Kumar and Pragada). `TODO.md` has this item.

All other sentences about Lean in the five documents agree with the files.

## What agrees with the repository

- The first proof by Fable, the referee's shorter proof by Opus, and 7/5, 36/25, 28/19 in this order (29 December 19:02, 30 December 13:26 and 20:05).
- The stronger conjecture that was false (`notes/README.md`), the literature comparison and its two pieces of advice.
- The order of the Lean work in the night and morning to 31 December.
- The counts 7658 boxes and 29858 tests (from the first audit) and 80508 boxes (counted again), 922 boxes, 2703 graphs, 1,018,997,864 graphs, the "about a third" of the first stage.

## Not checked

- The proofs, beyond Lean's own check. The counts 47949 and 29858 and the build time of two and a half hours (the surviving logs add up to about 2.1 hours).
- Ke's paper and the other references.
- The release dates of the models, and which model was used before 21 December.
