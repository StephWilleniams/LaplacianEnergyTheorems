# Referee report: app-classes.tex, app-other.tex and the matching statements in main.tex
Repo state fcc12d3. Every proof in the two files was re-derived by hand from the LaTeX before the Markdown sources were opened. Nothing in the repo was changed.
Totals: ERROR 1, MISMATCH 6, UNCLEAR 9, STYLE 1.

## ERROR

**E1. app-other.tex, lines 158-159 (Step 7 of Proposition prop:other:unions).** A claimed strict inequality is false at k = 22.
Quoted: `in exact arithmetic one finds that $T_{2,k}(\sigma_k)<0$ for $8\le k\le22$ and`
At k = 22, sigma_k = (4/5)(0.35 - 2/20) = 1/5, and T_{2,22}(1/5) = 2(2+1/5) - 22(1-4/5) = 0 exactly. K_{2,22}(1/5) = 0 too, so K does not help. (This is the Higman-Sims graph, k = 22, delta = 2, s = 1/5, where the bounds are equalities.)
The proposition is not affected: Step 5 needs only T <= 0, and the Lean check accepts equality.
Replacement: `in exact arithmetic one finds that $T_{2,k}(\sigma_k)\le0$ for $8\le k\le22$, with equality only for $k=22$, and`

## MISMATCH

**M1. main.tex, lines 768-770 (after Theorem thm:classes).** The referee reports are about other proofs than the ones now printed.
Quoted: `A separate AI agent refereed the` / `proofs. It found a mistake in the proof of (e) and repaired it, and it checked the certificates for (d) with its own program. A second referee, which was a different model, found a step without proof in a lemma behind (b), and supplied the argument.`
REVIEW.md and REVIEW2.md referee graph-classes/PROOF.md. Appendix app:classproofs prints the proofs of (a), (b), (e) from PROOF-SHORT.md, which use other arguments (the repaired step in (e) and the lemma behind (b) no longer occur). graph-classes/README.md says of PROOF-SHORT.md that "the text itself has not been reviewed".
Replacement: `A separate AI agent refereed our first proofs. It found a mistake in the proof of (e) and repaired it, and it checked the certificates for (d) with its own program. A second referee, which was a different model, found a step without proof in a lemma behind (b), and supplied the argument. The proofs of (a), (b) and (e) in Appendix~\ref{app:classproofs} are different and shorter. They were found during the work in Lean, and they are the ones that Lean has checked.`
The same applies to line 590 (`both in the proofs of the results in Appendix~\ref{app:classes}`): write `both in the first proofs of the results in Appendix~\ref{app:classes}`.

**M2. main.tex, lines 740-741 (after Theorem thm:maxdeg).** Same problem for part (a).
Quoted: `A separate AI` / `agent refereed the proofs and checked the boxes with its own program.`
Part (a) is now proved through Theorem thm:classes (b), not by the proof that was refereed in bounded-max-degree/PROOF.md.
Replacement: `A separate AI agent refereed the proofs of (b) and (c) and an earlier proof of (a), and checked the boxes with its own program.`

**M3. app-classes.tex, line 78.** The text says more than the program checks.
Quoted: `\item The cells are adjacent and cover the range of $c$, and $0<b<1$ at the ends of each cell.`
bounded-max-degree/check.py asserts `0<=b0<=1 and 0<=b1<=1`. I checked that 0 < b < 1 does hold at all ends in the three certificates, so nothing is lost. Either make the assertion strict, or
Replacement: `\item The cells are adjacent and cover the range of $c$, and $0\le b\le1$ at the ends of each cell. (In the three certificates below $0<b<1$.)`

**M4. app-classes.tex, line 842, and main.tex, line 475 ff.** What Lean proves about the chordal example.
Quoted (app): `and this lies between $-483.15$ and $-483$. [\lean{chordal\_example}]`
Lean proves only LE < 2 tau - 966 (with chordality, the average degree and tau), not the lower bound.
Replacement: `and this lies between $-483.15$ and $-483$. Lean proves the upper bound. [\lean{chordal\_example}]`
Quoted (main): `That the ratios of the chordal example and of the connected example are close to $2$ and to $\tfrac85$ is a numerical statement.`
This is out of date: the appendix now proves both bounds for the chordal example by hand.
Replacement: `For the chordal example and the connected example with $1064$ vertices Lean proves only upper bounds for the energy. Appendix~\ref{app:classproofs} also proves a lower bound for the first. That the ratio of the second is larger than $\tfrac85$ comes from a separate computation.`

**M5. main.tex, line 475.** Wrong pointer.
Quoted: `These include the classes in question, as explained after Corollary~\ref{cor:classes}.`
The argument for outerplanar and planar graphs is in the proof of the corollary, and the one for triangle-free planar graphs is after Theorem thm:classes.
Replacement: `These include the classes in question, as explained in the proof of Corollary~\ref{cor:classes} and after Theorem~\ref{thm:classes}.`

**M6. graph-classes/README.md, line 26 (the command behind table (ii) in app-classes.tex).** The command fails.
Quoted: `python3 check.py certificates/tf4.txt 4 certificates/tf4.tree`
check.py takes the tree before the bound; the command stops with `ValueError: Invalid literal for Fraction: 'certificates/tf4.tree'`. (check_fast.py does take the bound first.)
Replacement: `python3 check.py certificates/tf4.txt certificates/tf4.tree 4`

## UNCLEAR

**U1. main.tex, line 767 (planar triangle-free graphs).** The argument is right, but the reduction and the count are not given.
Quoted: `To see this we may assume that the graph is connected and has a cycle. Every face is then bounded by at least four edges, and the bound follows from Euler's formula~\cite[Theorem~4.2.9]{Diestel}.`
Replacement: `To see this we may assume that the graph is connected, because an edge between two components creates no triangle and can be added in the plane. A tree has $n-1\le2n-4$ edges. Otherwise the boundary of every face contains a cycle, which has at least four edges, and every edge is on the boundary of at most two faces. So the number $f$ of faces satisfies $4f\le2m$, and Euler's formula $n-m+f=2$~\cite[Theorem~4.2.9]{Diestel} gives $m\le2n-4$.`
For n <= 2 the average degree is at most 1, which the sentence "This includes all planar triangle-free graphs" needs.

**U2. main.tex, line 724.** Quoted: `We may assume that $G$ has at least three vertices.` No reason is given.
Replacement: `If $G$ has at most two vertices, its average degree is at most $1$, and the table applies. So let $n\ge3$.`

**U3. main.tex, Question q:bonus.** Quoted: `For $P=I$ we can prove the weaker inequality`
For P = I the conjectured bound is (8/5)n - (6/5)alpha. It is larger than (3/2)n - alpha only if alpha < n/2. For alpha > n/2 the proved bound is the larger one, although both are then at most n, which is the trivial bound.
Replacement: `For $P=I$ we can prove the following inequality, which is weaker if $\alpha(G)<\frac n2$ (for $\alpha(G)\ge\frac n2$ both are trivial, because the left side is at least $n$):`

**U4. main.tex, line 538 (1064 vertices).** Quoted: `where every vertex of one copy of $K_{28}$ is joined by an edge to one vertex of a different component.`
This can be read as one common component.
Replacement: `where the $28$ vertices of one copy of $K_{28}$ are joined, by one edge each, to the $28$ other components.`

**U5. main.tex, lines 400-401 (18 vertices).** Quoted: `The deviations from the average sum to zero, so` followed by `\LE(G)=2\bigl((6-0)+(6-\mu_2)\bigr)=24-2\mu_2<24`.
This uses mu_2 <= 6, which is not said. (If mu_2 >= 6, the energy would be 12, so the conclusion holds in any case.)
Replacement: `We have $\mu_2\le1$, because $G$ has a cut vertex. The deviations from the average sum to zero, so`

**U6. app-classes.tex, line 490.** Quoted: `If it holds for the components of $H$, we can add up, so we may assume that $H$ is connected.`
The term (7/2)c on the right is not additive, so a reader has to see that it goes the right way.
Replacement: `If it holds for the components of $H$, we can add up, because the term $\frac72c\ge0$ then occurs once for every component. So we may assume that $H$ is connected.`

**U7. app-other.tex, line 328.** Quoted: `matrices $U$ in exact rational arithmetic, and for all $14{,}953{,}900$ graphs that it had discarded in $26$ of the $2000$ parts.`
It sounds as if all 14,953,900 were certified exactly. REVIEW.md, section 2, item 6: all but 263 were done by the compiled double-precision code.
Replacement: `matrices $U$ in exact rational arithmetic, and for all $14{,}953{,}900$ graphs that the first test had discarded in $26$ of the $2000$ parts, in double precision for all but $263$ of them and in exact arithmetic for those.`

**U8. app-other.tex, line 14.** Quoted: `When $\delta$ is the second largest eigenvalue this is a theorem of Balla~\cite[Theorem~1.16]{Balla}.`
The number 1.16 is right for the current arXiv text, but his inequality has another form, 2(k-(k-l)^2/n) <= l(l+1)(2l+1)/(1-2(k-l)/n) - l(3l+1) with l = lambda_2. With s = (k-l)/n it is equivalent to ours (I checked the algebra).
Replacement: `When $\delta$ is the second largest eigenvalue, so that $s=(k-\delta)/n$, this is equivalent to the first inequality in a theorem of Balla~\cite[Theorem~1.16]{Balla}.`
The numbering depends on the version (our notes have 1.15 for v4), so the bibliography should name the arXiv version.

**U9. app-other.tex, Lemma lem:other:T.** Quoted: `Let $H$, $\delta$ and $s$ be as in Proposition~\ref{prop:cubic}, with $k\ge1$ and $\delta>0$. If $s\le1$, then`
The proposition also assumes s <= 1/2, and Step 4 and the use of T need the lemma without it.
Replacement: `Let $H$, $k$, $\delta$ and $s$ be as in the first sentence of Proposition~\ref{prop:cubic}, with $k\ge1$ and $\delta>0$, but without the assumption $s\le\frac12$. If $s\le1$, then`

## STYLE

**S1. app-classes.tex, line 617 ff.** `\pi=\frac a{1-b}` uses pi for the numbers 4/3 and 3/2. Use another letter, for example `\varpi`, throughout the subsection on triangle-free graphs.

## Checked, no finding

- **thm:maxdeg (b), (c).** Leaf step, K_2 bound, sum over edges, signs, degree bounds 5,3,3,3, and the 384 coefficients, by hand. The function F typed from the LaTeX equals `F` in check.py at 2100 random rational points. check.py re-run on d3, d4_lo, d4_hi: cells 9/6/5, starting boxes 54/111/93, final boxes 877/570/685, as in the table.
- **Part (a).** All identities by hand: trivially perfect induction, (splitkey), the cases m>k, m<k, m=k and the four exceptions, multipartite. Inequality (W) tested on all connected split, trivially perfect and complete multipartite graphs with at most 8 vertices and many c (53,866 tests, minimum 0 up to rounding).
- **Part (b).** Lemmas and theorem by hand, including c', c'', the limit and lambda_2. The bounds of the finite check hold numerically. All 422 matrices in CycCertData.lean re-verified exactly with my own parser: 417 patterns, at most two parts, division points at multiples of 1/64. Lemma lem:classes:onecycle tested on random labelled graphs.
- **Part (c).** Every case by hand, including the small ones and the table of pairs (n_1,c_2). (C1), (C2), (C3) tested on all connected cographs with at most 8 vertices, and (E) on those and the other graphs of part (a): minimum 0.
- **Part (d).** All vertex inequalities by hand and on 6000 random triangle-free graphs, as well as both parts of the proposition. e(u;v) typed from the LaTeX equals `half` in check.py at 1600 random rational points. check.py on tf4 and check_fast.py on tfall re-run: 15 cells/120/13886 and 30 cells/3081/66622, as in the table; 78 pairs of a cell and a degree, zeta^3 = zeta^4 = 0 for degrees >= 13.
- **Part (e).** Weights and cases by hand; the tree lemma tested on all trees with 3 to 12 vertices.
- **Chordal example.** All numbers recomputed by hand.
- **Regular graphs.** Edge lemma by hand, both polynomial identities with SymPy, 200,000 random points for the lemma; cubic inequality and Lemma lem:other:T on random regular graphs; the finite checks in Steps 6 and 7 in exact arithmetic (only E1 fails).
- **P = I.** By hand, and on 3000 random graphs.
- **Search.** The two lemmas and both tests by hand. Table, counts and percentages agree with the logs. The four graphs decoded from the logs: components and values as stated. Ties: 7, 1 and 4 connected graphs for n = 12, 13, 14. The search itself was not repeated.
- **Planar, outerplanar.** m <= 2n-3 and m <= 3n-6 and the use of the table are right. Diestel's theorem numbers were not checked against the book.
- **1064 vertices.** 14896 edges, average degree 28, LE <= 1624, tau >= 990, ratio < 1.641 are right; alpha = 16 for GQ(3,9) was taken from Lean.
- **Other examples in main.tex.** Recomputed: 18, 20 and 13 vertices, K_3+K_2, K_4+2K_2, C_5+3K_2, K_3 with the Wagner graph, C_12(2,3), Clebsch, 312/199.
- **Lean.** All names cited in the two files exist, and the statements I compared agree with the text except for M4. I did not recompile Lean.
- **Compilation.** A copy of the paper compiles without undefined references.
