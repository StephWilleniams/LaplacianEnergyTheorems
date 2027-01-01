# Audit of the Lean statements against the paper

Date: 31 December 2026. Repository state: commit 9e09e4b plus the untracked `lean/COVERAGE.md`.

## Result

No Lean statement says less, or something different, than the paper claims for it, except for two trivial side facts (problem 4). I found no trick in the sources. The problems are in the prose around the Lean results, and in `COVERAGE.md`, which is incomplete.

## What I did

- Read every headline statement and unfolded it to Mathlib (commit fc4f59e, v4.36.0):
  - `adjMatrix`: entry 1 if adjacent, else 0. `degMatrix`: diagonal of degrees. `lapMatrix = degMatrix - adjMatrix`.
  - `IsHermitian.eigenvalues`: the roots of the characteristic polynomial with multiplicity, indexed by the vertex type (`charpoly_eq`).
  - `indepNum`: `sSup` of the sizes of independent finsets, which is the maximum for a finite type.
  - `edgeFinset`: the edge set as a finset. `Int.fract a = a - ⌊a⌋`. `fromRel`: symmetrised, loops removed.
- Searched all sources for `axiom`, `opaque`, `unsafe`, `implemented_by`, `extern`, `macro`, `syntax`, `notation`, `elab`, `attribute`, `native_decide`, `sorry`, `instance`, `set_option`, `variable`, `include`. Found only two tactic macros in `Sound3.lean`, `DecidableRel` instances for the explicit graphs, and options for heartbeats, recursion depth and exponentiation. No `variable` line adds a hypothesis to a headline theorem. `limit_lap` and `limit_signless` take `ε` and `0 < ε` from a `variable`/`include`, which is what they should have.
- Wrote `/home/claude/audit-fable/Check.lean`, outside the repository and outside the namespace `LapEnergy`. It defines the mean degree, `tau`, the trace norm, `LE` and `QE` again, shows by `rfl` that they agree with the repository's definitions, restates all 27 theorems in these terms and proves each by the repository's theorem. It compiles with no error against the built library. So no name in the statements is shadowed, and the compiled statements are the ones in the sources. All of them depend only on `propext`, `Classical.choice`, `Quot.sound`.
- `lake build --no-build` in `/tmp/lk` reports all 18598 jobs up to date, and its sources are identical to the repository's.
- Sanity lemmas, proved in `Check.lean`: `lapEnergy` of K2 is 2; for the graph with no vertices `lapEnergy` and `tau` are 0; `tau ≥ 0` always.
- `/home/claude/audit-fable/Tau.lean` proves that Mathlib's own `SimpleGraph.vertexCoverNum` equals `card V - indepNum` for a finite graph. The repository does not prove this.
- An independent Python script built both particular graphs from the Lean definitions (floating point):

| | vertices | edges | mean degree | α | τ | components | LE |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `graph18` | 18 | 54 | 6 | 6 | 12 | 1 | 23.6136 |
| `gq24` | 27 | 135 | 10 | 6 | 21 | 1 | 60 |
| `graph54` | 54 | 243 | 9 | 9 | 45 | 4 | 72.0000 |

  `graph18` is isomorphic to the graph of Proposition `prop:counterexample`, built separately from the paper's words, and the bridge ends at a vertex on neither added edge. Its spectrum is 0, 0.1932, 6 (twelve times), 7.6889, 8, 8, 12.1179. `gq24` has Laplacian spectrum 0, 9 (20 times), 15 (6 times) and is strongly regular with parameters (27, 10, 1, 5). That graph is unique, so it is the collinearity graph of GQ(2,4).

## Table

Here n = |V|, m = number of edges, c = 2m/n in the reals (0 when n = 0), α = `indepNum`, τ = n − α as a real number, μ_i the eigenvalues of D − A, q_i those of D + A, LE = Σ|μ_i − c|, QE = Σ|q_i − c|. All subtractions and divisions are in ℝ, so nothing is truncated. Graphs are on an arbitrary finite type in any universe, unless stated.

| Claim | Lean statement in ordinary mathematics | Verdict | Remark |
| --- | --- | --- | --- |
| `traceNorm_ge` (Thm `thm:main`) | For every G and every w: V → ℝ, the sum of the absolute eigenvalues of A − diag(w) is ≥ (4/3)τ + (1/3)Σw | exact | The Hermitian hypothesis is an argument that always holds |
| `lapEnergy_ge`, `signlessEnergy_ge` (Cor `cor:energies`) | LE ≥ (4/3)τ, QE ≥ (4/3)τ, for every G | exact | Strictness is not in Lean, as `COVERAGE.md` says |
| `sharp_iff` (Prop `prop:sharp`) | The inequality with (λ, κ) holds for all n, all graphs on `Fin n`, all w, iff \|κ\| ≤ 1, λ ≤ 1 + κ, λ ≤ 2 − 2κ | equivalent | Graphs on `Fin n` only. Every finite graph is isomorphic to one, but Lean does not say so |
| `sharp_trace_zero` (Prop `prop:sharp`) | For every ε > 0 there are G and w with Σw = 0, τ > 0 and trace norm < (4/3 + ε)τ | exact | Not vacuous, since τ > 0 is part of it |
| `graph18_counterexample` (Prop `prop:counterexample`) | `graph18` is connected and LE < 2(18 − α) | weaker, trivially | "2τ = 24" is not stated. α ≤ 6 is a separate lemma, α ≥ 6 is not proved |
| `graph54_eight_fifths` (Prop `prop:eightfifths`) | LE(`graph54`) = (8/5)(card − α) | equivalent | 54 vertices and α = 9 are separate lemmas, so τ = 45 > 0 |
| `lapEnergy_ge_universal` (Thm `thm:universal`) | LE ≥ (28/19)τ for every G | exact | |
| `lapEnergy_ge_of_fract` (Thm `thm:fractional`) | If 9/32 ≤ c − ⌊c⌋ ≤ 1/2 then LE ≥ (8/5)τ | exact | |
| `signlessEnergy_ge_of_fract` | If 1/2 ≤ c − ⌊c⌋ ≤ 23/32 then QE ≥ (8/5)τ | exact | |
| `limit_lap`, `limit_signless` (Thm `thm:limit`) | For every ε > 0 there is c₀ such that every G with c ≥ c₀ has LE ≥ (12/7 − ε)τ; the same for QE | equivalent | Separate c₀ for LE and QE (take the larger); c₀ may depend on the universe. No value given, as the paper says |
| `limit_sharp_lap`, `limit_sharp_signless` | For every ε > 0 and every c₀ there is G with c ≥ c₀ and LE < (12/7 + ε)τ; the same for QE | exact | Forces τ > 0. See problem 3 for a stronger reading in the prose |
| `lemmaB` (Lemma `lem:base`) | For every G and p, with λ_i the eigenvalues of diag(p) − A: τ ≤ n/6 + (1/3)Σmax(λ_i, 0) + 2Σmax(−λ_i, 0) | exact | The remark on equality is not in Lean |
| `lapEnergy_ge_meanDegree_3` to `_6` (Thm `thm:bounded`) | c ≤ 3.59, 4.77, 5.86, 6.9 gives LE ≥ (12/7, 8/5, 20/13, 3/2)·τ | exact | The decimals are exact rationals |
| `lapEnergy_ge_meanDegree_7` to `_13` (`lean/README.md` only) | c ≤ 7.93, 8.95, 9.96, 10.97, 11.97, 12.98, 13.98 gives 28/19, 16/11, 36/25, 10/7, 44/31, 24/17, 52/37 | exact | All implied by `lapEnergy_ge_universal` |

The Lean lemmas named in `limit-proof.tex` (`Pair.star`, `sparse_dense`, `sparse_weight`, `core_limit`) exist, and their statements agree with the text on a first reading. I did not unfold them fully.

## Problems, most serious first

1. **A Lean check that is not in the repository.** Section "How the result was developed" says "an agent had found the 20-vertex counterexample, which we checked in Lean". There is no Lean file for the 20-vertex graph, and `COVERAGE.md` row 13 says "no". Proposed: "…the 20-vertex counterexample, which we checked in Lean at the time; that file is not in the repository", or add the file.

2. **README.md, "What is here", row `lean/`:** "the main theorem, both corollaries, their sharpness". Only the main theorem is sharp. The corollaries are not, since the constant for LE is at least 28/19. Proposed: "the main theorem and the fact that its constants cannot be improved, both corollaries, …".

3. **"The best constant tends to 12/7"** (abstract, README, companion page, Question 4). Lean proves: the infimum of LE/τ over graphs of mean degree at least c₀ lies between 12/7 − ε and 12/7 for large c₀. The abstract and Theorem `thm:limit` fit this. Question 4 speaks of "the best constant for graphs of a given average degree", and for that reading the upper bound is shown only at even integer average degrees. Proposed for Question 4: "by Theorem `thm:limit` the best constant for graphs of average degree at least c tends to 12/7 as c tends to infinity".

4. **Side facts not in the headline statements.** Proposition `prop:counterexample` says "2τ(G) = 24", and Lean has only α ≤ 6. Proposition `prop:eightfifths` says "54 vertices", which is a separate lemma. Proposed: add `graph18.indepNum = 6`, `Fintype.card V54 = 54` and `graph54.indepNum = 9` to the two theorems, or add to the table "(connected, LE < 2τ)".

5. **`COVERAGE.md` does not list every result the paper presents.** Missing:
   - The two further statements after Theorem `thm:fractional`: 41/25 for 11/32 ≤ f ≤ 13/32, and 3/2 for 9/32 ≤ f ≤ 43/64. The paper says they are not in Lean.
   - Lemma `lem:base` and the other lemmas of the limit appendix, which are in Lean.
   - Results stated inside "Open questions": tr(I − A)⁺ ≥ 3n/2 − α; the equality cases of Question 3; the connected graph on 1064 vertices with LE < 1.636716τ; QE = (312/199)τ for 13 copies of GQ(2,4) with 27 copies of K13, and so the constant for QE is below 8/5; LE ≥ 2τ for regular graphs, complete multipartite graphs and threshold graphs; "at most 4 for each edge added".
   - That the smallest counterexample without connectedness has 11 vertices.
   - In the classes appendix: the ratio 40/23 for the Clebsch graph with four K4.
   - LE ≥ 2τ for bipartite graphs, and that every graph with LE < 2τ contradicts the older conjecture (both from cited theorems).
   - The equality remark after Lemma `lem:base`.
   
   None of these is claimed to be in Lean.

6. **Two identities the paper uses silently.** The paper defines LE as the trace norm of L − cI and τ as the vertex cover number. Lean uses Σ|μ_i − c| and n − α. Both identities are standard and neither is proved in the repository. Proposed: add to "What Lean checks": "The energies are written as Σ|μ_i − 2m/n|, and τ as n − α". `Tau.lean` (20 lines) could be added to tie τ to Mathlib's `vertexCoverNum`.

7. **`sharp_iff` is stated for graphs on `Fin n`.** Equivalent, but a reader has to supply the isomorphism. The "if" direction follows from `traceNorm_ge` for every type, so the theorem could be restated for all finite types at no cost.

8. **`lean/README.md`, row `Bounded.lean`.** True, but for n = 7 to 13 the theorems are implied by `lapEnergy_ge_universal`. Proposed: "(for n ≥ 7 these follow from `Universal`)".

9. **Not about Lean:** README.md gives the intervals of Theorem `thm:small` as "up to 10.5" in the text and "up to 11.2" in the folder table. The paper says 10.5.

## What I could not verify

- "29858 tests" and "47949 boxes". I confirmed 7658 leaf boxes in `Roots/`.
- "about two hours on one core".
- That `Strips/` and `Roots/` come from the certificates named. This does not affect correctness.

## Harmless conventions

- For a graph with no vertices Lean's mean degree is 0/0 = 0 and LE = QE = τ = 0. Every theorem is true there, and the fractional-part hypotheses fail.
- Graphs without edges: c = 0, and the theorems hold with no extra hypothesis, as the paper claims.
- Instance arguments (`Fintype`, `DecidableEq`, `DecidableRel`) are universally quantified and cannot change the values.
