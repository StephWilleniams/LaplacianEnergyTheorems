# Third check (Fable): the new Lean files and the rewritten texts

1 January 2027, commit `c07a399` (working tree clean), compiled files in `/tmp/lk`. I did not edit the repository and did not read the
other auditor's report of this round or of round 2.

**Result.** The statements in `SmallDegree`, `FractionalConst`, `BaseEquality`, `Examples3` and `FracCoverEq` say what the paper claims.
The claim "every theorem, proposition and corollary of the paper is proved in Lean apart from Euler's formula" is true: I went through
all of them (list in section 2). Nine points in the texts still need a change (section 3); none concerns the truth of a theorem.

## 1. The new statements

Judged from `#check` on the compiled files (`sig.out`). `StatementCheck3.lean` restates them with the definitions of
`StatementCheck2.lean` (`tauN` = least size of a vertex cover, `lapE`, `sigE`, `adjE`, `tauF`) and derives them from the project's
theorems. It compiles without error or warning; all 16 `#print axioms` lines show only the three standard axioms; the five files contain
no `sorry` and no `native_decide`, and neither do `El*.lean`, `Fc*.lean`, `Elem/`, `FracC/`.

| Claim | Lean statement | Verdict | My version (`Audit3`) |
| --- | --- | --- | --- |
| Theorem `thm:small` | `lapEnergy_ge_small_meanDegree`: c = 2m/n, and c ≤ 5.90 or c in [6.04, 6.82], [7.07, 7.77], [8.09, 8.74], [9.10, 9.71], [10.11, 10.68]; then (8/5) tau ≤ LE | exact | `small` |
| 41/25 for 11/32 ≤ f ≤ 13/32 | `lapEnergy_ge_41_25_of_fract`, f = `Int.fract` of the average degree | exact | `c4125` |
| 3/2 for 9/32 ≤ f ≤ 43/64 | `lapEnergy_ge_3_2_of_fract` | exact | `c32` |
| (not in the paper) | `signlessEnergy_ge_41_25_of_fract` (19/32 ≤ f ≤ 21/32), `signlessEnergy_ge_3_2_of_fract` (21/64 ≤ f ≤ 23/32) | extra | `c4125Q`, `c32Q` |
| Equality in Lemma `lem:base` for disjoint edges, p = 1 | `lemmaB_eq`: all degrees 1; tau = n/6 + (1/3) tr X^+ + 2 tr X^-, and tau = n/2 | exact | `base_eq`, with "every vertex has exactly one neighbour" |
| tau_f = tau if tau is the matching number | `fracCoverNum_eq_tau_of_matching`; also `fracCoverNum_le_tau` for every graph | exact | `tauF_eq_tau`, `tauF_le_tau` |
| Four K3 and C12(2,3): ratio 15/8 | `K3C12_example`: max degree 4, LE = 30, tau = 16 | exact | `exK3C12`; `circ12_adj` confirms the circulant graph |
| K3 and the Wagner graph: "a limit of ratios" 16√15 − 60 | `maxDegree_three_limit`: for every eps > 0 a graph of max degree 3 with LE < (16√15 − 60 + eps) tau | weaker | see problem 4. `maxdeg3` (adds tau > 0); `wagner_adj` |
| After `thm:limit`: average degree s, LE = 6s, tau = (7/2)s − 2 | `H2Ks_example`, s = 2k | exact | `exH2Ks`; `graphH_adj` |
| Equality in Prop. `prop:cubic` for GQ(2,4), delta = 1 | `regular_cubic_eq` | exact | `cubic_eq` |
| Question 3: equality for K2 and GQ(2,4) with P = I | `question3_eq_K2`, `question3_eq_gq` | exact | `q3_K2`, `q3_gq` |
| 2 is best possible for split graphs | `split_best`: K_n is split and LE = 2 tau = 2(n − 1) | exact | `split_two` |
| A graph with LE < 2 tau has nuc(A) > LE | `energy_gt_of_lt` | exact | `older_conjecture` |

The number of boxes is right: 66322 leaves in `lean/Elem/`, 90 slices, 90 pairs of files in `small-average-degree/certificates/`.

## 2. "Every theorem, proposition and corollary is proved in Lean"

Checked one by one against the compiled project: Theorems `thm:main`, `thm:limit`, `thm:universal`, `thm:fractional`, `thm:small`,
`thm:bounded`, `thm:maxdeg`, `thm:classes`; Corollaries `cor:energies`, `cor:classes` (edge counts); Propositions `prop:sharp`,
`prop:equality`, `prop:eightfifths`, `prop:sum`, `prop:local`, `prop:counterexample`, `prop:fractional`, `prop:cubic`, `prop:core`; and
Lemmas `lem:base`, `lem:star`, `lem:dense`, `lem:weight`. Lemmas `lem:min`, `lem:cs`, `lem:delete` have no theorem of their own with the
paper's wording; they are steps inside the proofs (`COVERAGE.md` row 43 says so, and the sentence in the paper does not mention lemmas).
The only gap is Euler's formula, in Corollary `cor:classes` and in the last sentence of Theorem `thm:classes` (d). The sentence is true.

## 3. Problems, with proposed wording

**1. Paper, section "What Lean checks": the to-do note and the audit sentence.** The note says that `SmallDegree`, `FractionalConst`,
`BaseEquality` and `Examples3` "have to be audited", and omits `FracCoverEq`. Proposed, in place of the note (add the result of the other
auditor):

> The files added on 1~January (\texttt{SmallDegree}, \texttt{FractionalConst}, \texttt{BaseEquality}, \texttt{Examples3} and
> \texttt{FracCoverEq}) were compared with the paper in a third check on the same day, which found no statement that differs from our claim.

`lean/README.md` needs the same: "... and on 1 January 2027 at the other files that existed then, and later that day at `SmallDegree`,
`FractionalConst`, `BaseEquality`, `Examples3` and `FracCoverEq`." It should also name `StatementCheck3.lean` once it is added.

**2. Paper, after Theorem `thm:small`: "The method fails when the average degree is slightly below an integer that is at least 6."** The
theorem also leaves out the values just above each integer: the gaps are (5.9, 6.04), (6.82, 7.07), (7.77, 8.09), (8.74, 9.1),
(9.71, 10.11). Proposed:

> The theorem leaves out the averages close to an integer that is at least $6$, on both sides: from $5.9$ to $6.04$, from $6.82$ to
> $7.07$, and so on. At average degree $9$ there is no room at all, because the graph in Proposition~\ref{prop:eightfifths} gives equality.

(If the method is known to fail there, and not only the search for certificates, keep "fails"; the repository does not show which.)

**3. `small-average-degree/`: the referee report and the proof describe another state.** `REVIEW.md` accepts 91 certificates with
68,866 leaves and the interval [10.11, 10.685]; the folder and Lean have 90 slices with 66322 boxes and [10.11, 10.68]. `PROOF.md`
section 9 still says "Not done: a referee's reading of 2-6 and 8; exact check of all slices but one; Lean", which contradicts its own
status line. `README.md` lists `check.py` but not `check_independent.py`. Proposed for `README.md`:

> - `REVIEW.md`: the referee report. It was written for an earlier set of 91 certificates (68,866 boxes, up to 10.685). The 90
>   certificates here (66322 boxes, up to 10.68) are the ones that Lean checks; [say how they differ].
> - `check_independent.py`: the referee's checker.

and delete section 9 of `PROOF.md` or replace it by "Nothing: refereed (`REVIEW.md`) and proved in Lean."

**4. The constant for maximum degree 3.** The paper says the conjectured constant 16√15 − 60 "is a limit of ratios for disjoint unions
of copies of K3 and of the Wagner graph". `maxDegree_three_limit` proves only that some graphs of maximum degree 3 have a ratio below
16√15 − 60 + eps. It does not say that the ratios of these unions stay above the constant, and its statement does not name the graphs
(the proof uses them). `COVERAGE.md` row 36 says "approach". Proposed for row 36: "`maxDegree_three_limit` (graphs of maximum degree 3
with ratio below 16 sqrt15 - 60 + eps, for every eps > 0; not that this is the limit)". In the paper: "The first is approached from
above by ratios of disjoint unions ..." only if you add the lower bound; otherwise "Disjoint unions of copies of $K_3$ and of the Wagner
graph have ratios below $16\sqrt{15}-60+\varepsilon$ for every $\varepsilon>0$."

**5. `lean/README.md`: the table has no row for `FracCoverEq.lean`.** Proposed: "| `FracCoverEq.lean` |
`fracCoverNum_eq_tau_of_matching`: tau_f = tau if the vertex cover number equals the matching number |".

**6. `lean/README.md`: "takes about four hours on one core, most of it for `Strips/` and `Roots/`."** This phrase is from the time
before `Elem/` (6.3 MB, 66322 boxes) and `TriFree/` (7.5 MB, 80508 boxes) existed; `Strips/` and `Roots/` are 1.2 MB and 2.5 MB. I
could not time the build. Proposed: "most of it for the certificates in `Strips/`, `Roots/`, `TriFree/`, `Elem/` and `FracC/`", or
measure it.

**7. Paper, "What Lean checks": "Lean proves the statement for all graphs with at most as many edges as Euler's formula allows."** Lean
assumes m ≤ 2n and m ≤ 3n, which is a little more than Euler's formula allows. Proposed: "... Lean proves the statements for all graphs
with at most $2n$ edges (outerplanar, and planar without triangles) or $3n$ edges (planar), which contain these classes by Euler's
formula."

**8. Paper, same section: "Where the text gives the energy of an example as a decimal, Lean proves a bound for it."** For the chordal
graph and the graph with 1064 vertices the text also says how close the ratio is ("less than 2 by only about 10^-5", "slightly above
8/5"), and Lean has only the upper bounds. Proposed addition: "These are upper bounds; that the ratios of the chordal example and of the
connected example are close to $2$ and to $\tfrac85$ is a numerical statement."

**9. Small points.** (a) The list of the project's own definitions in the paper omits the constant $\lambda_2$ and the disjoint union
of copies; add "the constant $\lambda_2$". (b) Lean also proves 41/25 and 3/2 for the signless Laplacian energy (fractional parts in
[19/32, 21/32] and [21/64, 23/32]); the paper could say so after Theorem `thm:fractional`, or `COVERAGE.md` row 24 could name
`signlessEnergy_ge_41_25_of_fract` and `signlessEnergy_ge_3_2_of_fract`. (c) The companion page says that "the results for particular
kinds of network in the paper" are in Lean; if planar graphs are ever mentioned there, add "except Euler's formula". As it stands the
page is correct.

What I could not check: the history in "How the result was developed" and "Use of AI" (dates, which model did what, token counts,
Gemini's review), the sentence about what the other auditors did, and the build time.

## 4. Files

`StatementCheck3.lean` (imports `StatementCheck2`; namespace `Audit3`, universe `uB`; add it to `roots` and `globs`), `sc3.out`,
`Sig.lean`, `sig.out`, `run.sh`, `mrun.sh`.
