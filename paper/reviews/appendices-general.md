# Referee report: app-tools.tex, app-general.tex, and the text on thm:bounded, thm:fractional, thm:universal, thm:small in main.tex
Files read: /home/claude/laplacianenergytheorems/paper, 1 January 2027. Nothing there was changed. Line numbers are those of the files as read.

ERROR: 0. MISMATCH: 1. UNCLEAR: 8. STYLE: 2.

## MISMATCH
M1. app-general.tex 525-526. `univS` is not the proposition itself: it has the hypothesis `hR : AllOk` (the certificate is accepted). That is proved separately as `Edge3.allOk` in lean/RootsAll.lean, and `lapEnergy_ge_universal` combines the two.
Quoted: "In Lean the proposition is \lean{univS} and the theorem is \lean{lapEnergy\_ge\_universal}."
(the line break is after "is")
Replace by: `In Lean the proposition is \lean{univS}. It has the hypothesis that the certificate is accepted, which is proved as \lean{allOk}. The theorem is \lean{lapEnergy\_ge\_universal}.`

## UNCLEAR
U1. app-tools.tex 181-182. The scheme says that all edges at u share the multiplier, but never says that the numbers z_v in (T7) may differ from edge to edge. Appendices app:universal and app:small depend on this.
Quoted: "All the edges at $u$ must use the same $\lambda_u$."
Replace by: `All the edges at $u$ must use the same $\lambda_u$. The numbers $z_v$ in \ref{fact:Y} may be different for every edge, because \ref{fact:Y} holds for every choice of them.`

U2. app-tools.tex 207. With z_i >= 0 the substitution does not reach x_i = h_i. Lean proves the half-open box first (`leaf_open` in ElSound.lean; `param` needs x < h).
Quoted: "There, $x_i=(l_i+h_iz_i)/(1+z_i)$ with $z_i\ge0$, and after"
Replace by: `There, $x_i=(l_i+h_iz_i)/(1+z_i)$ with $z_i\ge0$, which gives all $x_i$ with $l_i\le x_i<h_i$, and the end point $h_i$ follows by continuity. After`

U3. app-tools.tex 116. The coefficients c_j are unique only if the box is not degenerate.
Quoted: "consider the box of all $x$ with $l_i\le x_i\le h_i$ for every $i$."
Replace by: `consider the box of all $x$ with $l_i\le x_i\le h_i$ for every $i$, where $l_i<h_i$.`

U4. app-general.tex 561. The condition is stated as an alternative that never occurs. In all 90 files J contains both n and n+1. check.py requires the last element of J to be at least n+1, and the first to be at most n unless J starts at 1.
Quoted: "For each slice we check that $J$ contains $n+1$ or ends at $n$, and that $J$ does not begin after $n+1$."
Replace by: `For each slice we check that $J$ contains $n$ and $n+1$.`
The next sentence ("So $j\ge n+1\ge c$ ...") stays correct.

U5. app-general.tex 589, 629, 631. $\Gamma_u$ is a number here, while $\Gamma(u)$ is the set of neighbours throughout the paper.
Replace $\Gamma_u$, $\Gamma_v$ by $g_u$, $g_v$ in these three lines, e.g. line 589: `\gamma_u\le g_u:=a+d_2\bar\beta-(j_u-d_2)\beta(j_u),`. Line 598 uses a local $g=a+j\bar\beta$; rename that one to $g_0$ in lines 597-601, or use $\Lambda_u$ for the bound.

U6. main.tex 253. The contrast is not a real one. In Theorem thm:universal the penalty also depends on the original degree, through B(p_u) with p_u = (original degree) - c.
Quoted: "Here the penalty depends on the original degree of the vertex."
Replace by: `Here we choose the size of the penalty separately for each value of the original degree.`
The same sentence is in app-general.tex 531: "Here the penalty depends on the degree that the vertex had at the beginning." Replace by: `Here the size of the penalty is chosen separately for each degree that a vertex can have at the beginning.`

U7. main.tex 223-224. For each box there are up to four polynomials, one for each combination of the ends of the degree classes: 29858 for 7658 boxes.
Quoted: "on each box we check that the Bernstein coefficients of a polynomial are nonnegative, in exact arithmetic."
Replace by: `on each box we check that the Bernstein coefficients of at most four polynomials are nonnegative, in exact arithmetic.`

U8. main.tex 710-711. The missing variable is y = 1/c. It is missing because c is a fixed number for each certificate, not because there is no penalty.
Quoted: "without the penalty, so there is one variable fewer."
Replace by: `without the penalty. Here $c$ is a fixed number for each constant, so there is one variable fewer.`

## STYLE
S1. app-tools.tex 64-76. In the proof of (T5) the letter $V$ is a sum of squares; in (T3) it is the vertex set and in (T8) $V_u$ is a third quantity. Write $\sigma^2$ for the sum of squares here and in the proof of Lemma lem:general:Q (app-general.tex 50-55).
S2. app-general.tex 530. "We divide the remaining part $[4.76,5.9]$ of the first range": the remaining part begins at 4.77. Replace by: `We cover the remaining part of the first range by the interval $[4.76,5.9]$. We divide this interval and the five intervals of the theorem into $90$ smaller intervals, and for each of them`

## Checked, no finding
By hand, from the LaTeX, every line of:
- (T1) to (T9), Lemmas lem:common:reduce and lem:common:ends, and the scheme.
- app:bounded: the identities (eq:general:ab), vertices of degree one, the ranges of the states and of t, Lemma lem:general:Q, Lemma lem:general:hand (all four ranges of t and the values of g at the ends), extreme degrees, the degree bounds for F (243 and 1600).
- app:fractional: the deduction of the three statements and of the signless bound, (eq:general:fC1) with the decimals quoted, the cases k<=2, k=3, k=4, the 72 and 2628 cases, the degrees (864).
- app:universal: Lemma lem:general:lost (i) to (v), the K_2 lemma (all constants; the tight case p>=5/7 has margin 0.00018), (eq:general:leaf), (eq:general:r1), (eq:general:r2), the range of t, Peel, Low and Leaf at the ends of the classes (also when c+p_u<6), the clique case, the degree list.
- app:small: the example at c=5, the conditions for J, the range of t, the clique case, the degrees (384).

By computer (own scripts /tmp/reviewgen/t1.py, t2.py, inv.py):
- The functions E and F were written from the LaTeX text and compared with the repository's checkers at random rational points, exactly. Bounded: 1599 points over the four certificates. Universal: 1462. Small: 124 over 31 draws of slices. Fractional (E only): 400 over all 16 files. No difference.
- (T3) to (T8), Lemma lem:general:Q and sum T_v >= sum(e_1+e_1) were tested on random weighted graphs with 3 to 9 vertices, and Propositions prop:general:bounded, prop:general:frac and prop:general:univ on those with at most 8 (floating point). No violation beyond rounding. Proposition prop:general:small was not tested this way.
- The identity in the clique case of app:universal was confirmed symbolically.
- bounded-degree/check.py accepts the four certificates. Cells, pairs and leaves agree with Table tab:general:bounded, and so does the column of multipliers.
- all-graphs/check.py and check_independent.cpp both accept: 36 cells, 642 trees, 7658 leaves, 29858 polynomials, 1296 to 8000 coefficients.
- small-average-degree/check.py accepts all 90 certificates. Counted from the files: slices 11, 8, 11, 12, 21, 27 with the stated union, 66322 leaves, 113699 polynomials, 9 to 37 cells. Cells settled by hand occur only in [4.98,5] and [5,5.01].
- Counted in lean/Strips and lean/FracC: intervals, a, b and leaves agree with Table tab:general:frac (totals 47949 and 54290). R is between 6 and 19, with 8 cells for each k and class.

Lean and cross-references:
- The statements of all theorems named in these sections were compared with the text and with lean/COVERAGE.md. Only M1 differs.
- A copy of main.tex compiles with no undefined or multiply defined references.

Comparison with the Markdown sources (the four PROOF.md files, read in full after the steps above):
- Nothing that the proofs need is missing from the LaTeX. The K_2 lemma is now proved by hand for all weights; in all-graphs/PROOF.md it used a box check.
- Left out, and not needed for the theorems: the certificates for n = 7 to 13 and the value c*(n) = n^2(n-1)/(n^2-2n+2) above which the inequality of Proposition prop:general:bounded fails (bounded-degree, sections 0 and 9); Corollary 2 of fractional-part/PROOF.md; the file formats.

Not done: small-average-degree/check_independent.py and fractional-part/check.py were not run in full (for the latter, only its side conditions, on all 16 files). bounded-degree/check_independent.py was not run. Lean was not rebuilt; its statements and definitions were read.
