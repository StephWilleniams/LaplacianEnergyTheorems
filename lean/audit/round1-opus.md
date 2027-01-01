# Audit of the Lean statements against the paper (Claude Opus 5.6, 31 December 2026)

**Result.** No Lean statement contradicts or falls short of a theorem that the paper's table says it proves, except one detail of Proposition `prop:counterexample` (problem 4).
The problems are in the prose about Lean: two false sentences in `README.md`, one unsupported sentence in the paper, and incomplete lists of what is not in Lean.

## Method
- All definitions were read in the Mathlib source (commit fc4f59e, clean checkout, the revision in the manifest).
- `audit.lean` restates the claims with definitions written from scratch: L and Q entry by entry, mean degree = (sum of degrees)/n, energy = sum of |z - c| over the *complex roots of the characteristic
  polynomial with multiplicity*, tau = least size of a vertex cover, no decidability assumption on edges. Lean accepts the derivation of these versions from the project's theorems, with the three standard axioms only.
  Covered: every listed theorem except `sharp_trace_zero` and `posPart_ge_of_fract`, which were compared by reading.
- `graphs.py` rebuilds the graphs from the paper's prose. Its GQ(2,4) comes from an elliptic quadric in PG(5,2), not from the 27 lines.

## Definitions, unfolded
- `card V - indepNum`: `(Fintype.card V : R) - (G.indepNum : R)`. The subtraction is in R, so it is not truncated. `indepNum` is the supremum of the sizes of finite independent sets. It equals tau (proved in `audit.lean`).
- `lapEnergy G`: sum over i in V of |mu_i - 2m/n|. The mu_i are Mathlib's eigenvalues of `lapMatrix R = diagonal(degree) - adjMatrix`, repeated by multiplicity (their multiset is the root multiset of the characteristic
  polynomial). m is `edgeFinset.card`, cast to R before the division.
- `signlessEnergy G`: the same with `degMatrix + adjMatrix`.
- "traceNorm" is not a definition. The statements contain the sum of |eigenvalues| of the Hermitian matrix A - diagonal w. The hypothesis `hH : IsHermitian` always holds (`adj_sub_diag_herm`), so nothing is vacuous.
- Empty graph: 2m/n = 0/0 = 0 in Lean, and both sides are 0. In the `fract` theorems the hypothesis excludes it. Graphs without edges: both sides are 0.
- Decimals such as 3.59 are the exact rationals. `Int.fract x = x - floor x`.
- `variable` lines add only `Fintype V`, `DecidableEq V`, `DecidableRel G.Adj` (and `0 < eps` in `Limit`). These do not restrict the graph.
- V is in an arbitrary universe. In `limit_*`, c0 may depend on the universe, which is harmless because every finite graph is isomorphic to one on `Fin n`.

## Table

| Claim | Lean statement in ordinary mathematics | Verdict | Remark |
| --- | --- | --- | --- |
| `thm:main` | `traceNorm_ge`: for all finite G and real w, 4/3 (n - alpha) + 1/3 sum w <= sum of abs. eigenvalues of A - diag w | exact | |
| `cor:energies`, inequalities | `lapEnergy_ge`, `signlessEnergy_ge`: 4/3 (n - alpha) <= LE, QE | exact | |
| `cor:energies`, "strict if G has an edge" | none | not in Lean | problem 3 |
| `prop:sharp`, first part | `sharp_iff`: the inequality holds for all n, all G on Fin n and all w, iff abs(kap) <= 1, lam <= 1 + kap, lam <= 2 - 2 kap | equivalent | Fin n instead of any finite set; equivalence proved in `audit.lean` |
| `prop:sharp`, trace zero | `sharp_trace_zero`: for all eps > 0 there are G, w with sum w = 0, tau > 0 and trace norm < (4/3 + eps) tau | equivalent | tau > 0 is stated, so not vacuous |
| `prop:counterexample` | `graph18_counterexample`: graph18 is connected and LE < 2(18 - alpha) | slightly weaker | "= 24", i.e. tau = 12, is not in Lean; problem 4 |
| `prop:eightfifths` | `graph54_eight_fifths`: LE(graph54) = 8/5 (54 - alpha) | exact (for the explicit graph) | LE = 72 and alpha = 9 are lemmas, not in the theorem; problem 5 |
| `thm:universal` | `lapEnergy_ge_universal`: 28/19 (n - alpha) <= LE for all G | exact | |
| `thm:fractional`, LE | `lapEnergy_ge_of_fract`: 9/32 <= fract(2m/n) <= 1/2 implies 8/5 (n - alpha) <= LE | exact | end points included, as in the paper |
| `thm:fractional`, QE | `signlessEnergy_ge_of_fract`: the same with [1/2, 23/32] and QE | exact | |
| `thm:limit`, inequalities | `limit_lap`, `limit_signless`: for all eps > 0 there is c0 such that 2m/n >= c0 implies (12/7 - eps) tau <= LE, QE | equivalent | one c0 for each energy; the larger one serves both |
| `thm:limit`, best possible | `limit_sharp_lap`, `limit_sharp_signless`: for all eps > 0 and c0 there is G with 2m/n >= c0 and LE (QE) < (12/7 + eps) tau | equivalent | strictness forces tau > 0; also shows that `limit_*` is not vacuous |
| `lem:base` | `lemmaB`: n - alpha <= n/6 + 1/3 sum max(mu_i, 0) + 2 sum max(-mu_i, 0), mu_i eigenvalues of diag p - A | equivalent | these sums are tr M and tr N; the sum of phi(u) in the paper is the same number |
| `thm:bounded` | `lapEnergy_ge_meanDegree_3` to `_6`: 2m/n <= 3.59, 4.77, 5.86, 6.9 implies 12/7, 8/5, 20/13, 3/2 times tau <= LE | exact | |
| README, n = 7 to 13 | c = 7.93, 8.95, 9.96, 10.97, 11.97, 12.98, 13.98; constants 28/19, 16/11, 36/25, 10/7, 44/31, 24/17, 52/37 | exact | all equal 4n/(3n-2) |
| README, `posPart_ge_of_fract` | for phi in [9/32, 1/2] there is b in (0,1) such that p_v in Z - phi implies 4/5 tau + b sum p <= sum of positive eigenvalues of diag p - A | exact with its comment | an inequality for general weights, not itself "the bound 8/5" |

The other appendix B lemmas named in the paper (`Pair.star`, `sparse_dense`, `sparse_weight`, `core_limit`) also match. In Lean `ordE` counts ordered pairs, hence the factor 2 there.

## The two graphs
- **18 vertices.** The graph from the prose and the Lean graph are isomorphic: 54 edges, mean degree 6, connected, alpha = 6, tau = 12, LE = 23.6136, Laplacian eigenvalues 0, 0.1932, 6 (12 times), 7.6889, 8 (twice), 12.1179.
- **54 vertices.** The graph of the Lean `Line` type is isomorphic to the collinearity graph of GQ(2,4): 27 vertices, 10-regular, alpha = 6, Laplacian eigenvalues 0, 9 (20 times), 15 (6 times). With three K9: 243 edges, mean degree 9,
  LE = 72, alpha = 9, tau = 45. It is not connected, and the paper does not say it is.
- The sharpness graphs of `LimitSharp` have the mean degree and energy 6rs given in appendix B (tested for two small sizes for each energy).
- The numbers in the paper for the 20-, 13-, 11-, 8- and 5-vertex examples are also right.

## Axioms and compiled files
- Every listed theorem depends on exactly `propext`, `Classical.choice`, `Quot.sound` (printed by me from the compiled files).
- All 174 `.lean` files, `lakefile.toml`, the manifest and the toolchain file are byte-identical in the repository and `/tmp/lk`.
- In a copy that held the repository's sources and the compiled files, `lake build --no-build --rehash` reports all 18598 targets up to date. As a control, changing 4.77 to 4.78 in `Bounded.lean` made it fail.
- `leanchecker` rechecked the constants of 15 modules, including every one with a listed theorem, and accepted them. The certificate modules `Strips.*`, `Roots.*` and `BdCert*` were not rechecked this way.
- No `sorry`, `native_decide`, `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `notation` or metaprogram. The two `macro`s are tactic abbreviations inside proofs, and the `set_option`s are resource limits or linters.
- The counts 7658 boxes, 29858 tests and 47949 boxes are right.

## Problems, most serious first

**1. False: `README.md` line 39 ("What is here", `lean/`).** It says Lean proves "the main theorem, both corollaries, their sharpness, ...".
 (a) The constant 4/3 is *not* sharp for the energies: 28/19 is proved for LE. Only the sharpness of the main theorem is in Lean. (b) The strictness in `cor:energies` and all of `cor:classes` are not in Lean.
 (c) "the bound 8/5 for average degrees away from an integer" is too strong: only fractional parts in [9/32, 1/2] are covered. (d) The bounds for bounded average degree are missing.
> Lean 4 proofs of the main theorem and its sharpness, the bound 4/3 for both energies, the 18-vertex counterexample, the graph with ratio 8/5, the bound 28/19 for all graphs, the limit 12/7 for large average degree, the bound 8/5 when the fractional part of the average degree is in [9/32, 1/2], and the bounds for bounded average degree

**2. False as it reads: `README.md` line 24.** "The bounds for bounded average degree are proved in Lean" closes a paragraph that includes "at least 3/2 for planar graphs". Lean has nothing on planar graphs.
> The bounds for bounded average degree are proved in Lean. The step to planar graphs (Euler's formula) and the results for maximum degree 2 and 3 are not.

**3. Incomplete and partly wrong: "What Lean checks", "The following are not in Lean: ...".**
 - It omits the strictness in Corollary `cor:energies`, Corollary `cor:classes`, the 20-vertex example (it says "smaller counterexamples", but 20 > 18), the constants 41/25 and 3/2 after Theorem `thm:fractional`, and the statement on unions of regular graphs.
 - It says "the propositions that are not in the table" are not in Lean. But Proposition `prop:core` is in Lean (`core_limit`), as appendix B says, and so is Proposition `prop:local` (`local_ineq`).
> The following are not in Lean: the statement that the inequalities in Corollary~\ref{cor:energies} are strict, Proposition~\ref{prop:equality}, the bound for $\LE+\QE$, Proposition~\ref{prop:fractional} and the remarks after it, Theorems~\ref{thm:small}, \ref{thm:maxdeg} and~\ref{thm:classes}, Corollary~\ref{cor:classes}, the results of Appendix~\ref{app:regular}, the constants $\tfrac{41}{25}$ and $\tfrac32$ mentioned after Theorem~\ref{thm:fractional}, all examples other than the graphs with $18$ and $54$ vertices and the graphs that show that the constants in Proposition~\ref{prop:sharp} and Theorem~\ref{thm:limit} are best possible, and the search over small graphs.

 Strictness for LE follows from `lapEnergy_ge_universal` in a few lines (`LE_strict` in `audit.lean`). Strictness for QE needs the equality case.

**4. Slightly weaker: Proposition `prop:counterexample`.** The paper claims LE < 2 tau = 24. The theorem gives LE < 2 tau. The value tau = 12 is nowhere in Lean; there is only the lemma alpha <= 6. Either add `graph18.indepNum = 6` to the theorem
 (proved in `audit.lean`, `g18alpha`), or write in the table:
> Proposition~\ref{prop:counterexample}, without the value $\tau=12$

**5. Statement that is trivially true as written: Proposition `prop:eightfifths`.** "There is a graph on 54 vertices with LE = 8/5 tau" holds for the graph with no edges, where both sides are 0. The Lean theorem is about a specific graph, but its statement
 does not say tau > 0 either. The lemmas `graph54_energy` and `G54.indep` supply it.
> There is a graph on $54$ vertices with $\LE(G)=72$ and $\tau(G)=45$, so that $\LE(G)=\tfrac85\tau(G)$.

 In Lean, state `lapEnergy graph54 = 72 ∧ graph54.indepNum = 9` in the theorem.

**6. No support in the repository: Section `sec:dev`.** "the 20-vertex counterexample, which we checked in Lean". The repository has no Lean file on a 20-vertex graph, and `COVERAGE.md` row 13 says it is not in Lean. If an earlier file exists, add it. Otherwise:
> ... found the $20$-vertex counterexample. (An early Lean check of it is not in the repository.)

 I cannot tell whether that check took place, so confirm it from the logs first. In the same section "together with the examples" should be "together with the two examples in Section~\ref{sec:results} and Proposition~\ref{prop:counterexample}".

**7. Out of date: `companion/index.html`, "Not in Lean".** "The other results for particular averages" are listed as not in Lean, but 12/7 up to 3.59, 20/13 up to 5.86 and 3/2 up to 6.90 are in Lean.
> The bound of 1.6 for the other averages up to 5.65, the results for particular classes of networks, and the search ...

**8. Understated: how much of Theorem `thm:small` is in Lean** (abstract; `README.md` lines 18, 32, 67). Besides average degree at most 4.77, the fractional-part theorem gives [5.28125, 5.5] and the part of each listed interval from k + 9/32 to k + 1/2. Only `COVERAGE.md` row 10 says so.
> formalised only for average degree at most $4.77$ and where the previous result applies

**9. `COVERAGE.md` does not list every result that the paper presents.** (Rows 24 to 27 were added at 07:42, while I was working. This refers to that version.) Still missing:
 - Lemma `lem:base` and the other results of appendix B, and Proposition `prop:local` (all in Lean);
 - the necessary condition on every graph H if the best constant is 8/5 (Question 2);
 - "the energy increases by at most 4 for each edge added" (Question on connected graphs);
 - LE >= 2 tau for regular graphs and for disjoint unions of complete, complete multipartite and threshold graphs (last question);
 - the ratio 40/23 for the Clebsch graph with four K4 (appendix C);
 - that the smallest counterexample without connectedness has 11 vertices (row 13 has the graph but not the minimality).

 Row 12 should say that tau = 12 is not in the theorem.

**10. Minor.**
 - tau is written n - alpha throughout Lean. The paper defines it so, and it is correct, but no lemma in the repository links it to vertex covers. `tau_eq` in `audit.lean` could be copied.
 - `lean/README.md` describes `posPart_ge_of_fract` as "the bound 8/5". Suggested: "and `posPart_ge_of_fract`, the inequality for general weights behind them".
 - The paragraph on computer checks in "What Lean checks" does not mention that Theorem `thm:bounded` also uses one, checked by the kernel from the repository's certificates.

All other sentences about Lean in the four documents agree with the Lean statements. "About two hours on one core" was not tested; the surviving build logs add up to about 1.4 hours.
