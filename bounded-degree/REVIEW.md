# REVIEW11: referee report on PROOF_P2.md (n = 3..13, real mean degree up to c_n)

**Verdict: correct. No gap found.** All 17 certificates pass my own exact checker, written from the text before opening chk.py. The edge inequality (EI) of all 17
was also proved a second time by a different method that uses neither the trees nor Bernstein coefficients. Corrections (section 4) are wording only.
Scope: a computer-assisted proof with one author and one referee; the matrix part has not been formalised.

## 1. Section by section
| Section | Verdict |
|---|---|
| 0 constants, Theorem => Corollary | correct |
| 1 Lemmas 1-3, (1.1) | correct |
| 2 induction | correct |
| 3 (K), (R), (Q), (R'), (S) | correct |
| 4 edge sum, (EI) | correct |
| 5 extreme degrees | correct |
| 6 Lemma H | correct for every t |
| 7 certificate format, leaf test, coverage | correct, completely specified |
| 9 formula for c*(n), ceiling n + n/(n+1) for K,R alone | algebra checked, correct; the numerical LP limits were not checked |

**Real c.** p_u = d_u - dbar >= d_u - c for every real dbar <= c; the constant a does not depend on c. tr P = 0 is used only for the whole graph. The class passes to induced subgraphs. Peeling, leaf step (needs b >= 1/2) and averaging
do not use the value of c. c enters only through p >= d - c, i.e. through coverage. Vertices with d = n and p in [n-c,0), and d = n+2 when c > n, are inside the stored strips and occurred in the graph tests (d = n, p < 0: 180 to 14000 times per certificate).

**(R).** tr((J/d)N) = tr((J/d)M) - (sum p - 2e(B))/d, and +2e(B)/d is dropped in the safe direction. **(Q).** Same with M and N exchanged; now 2e(B) has the bad sign and is bounded by sum(d_v-1): right, u is a neighbour of v outside B.
**(R').** The denominators nu_u (variance part) and mu_u (mean part) are the sharp ones; multiplying by m_u = mu_u gives 1 - m/D = |p|/D and (rho-s)^2 >= 0. m_u = 0 forces t = 0. Valid also at p = 0.
**(S).** Diagonal k mu^3 - k nu mu nu = k mu p (mu+nu); an edge gets (k_u nu_u + k_v nu_v)t(1-t) - 2K t^3 from the two ordered pairs; non-adjacent pairs are <= 0. Lemma K3 re-proved for gamma = k nu.
**Signs.** All of R, Q, R', sum C_K are >= 0 and subtracted with multipliers >= 0; kappa in [0,1]. The regrouping is an exact identity. Multipliers depend only on the state of the vertex, so lam_u is the same at all edges at u ("first cell in the file" makes it single valued).

**Section 5.** d_u enters e(u;v) and V_u/d_u only as 1/d_u, and e(v;u) only through -(q_v/d_v)d_u, slope <= 0. So alpha/d + beta - gamma d with gamma >= 0: decreasing if alpha >= 0, concave if alpha < 0. (R') adds only a 1/d_u term. Apply first in d_u, then in d_v.
 The cells use one p-strip for all their degrees, a superset of the class, so no end point of a strip depends on d.
**Lemma H.** All three ranges of t >= 0 and t < 0 re-derived; both end values of f are right. Needs |t| < a < 1 (true: |t| <= sqrt(m_u m_v)), which gives t(1-t) >= 0 for t >= 0 and nu_u nu_v > 0.
**Leaf test.** Degrees 2 in each variable, or (4,3,4,3,3) with (S): correct (my checker asserts them). F = D_uD_vE' - (nonnegative)(quantities >= 0 on the feasible set), so F >= 0 gives E' >= 0 wherever D_uD_v > 0.
 D = 0 cannot occur at a non-isolated vertex. p = 0 is on the border of two cells and mu, nu, D, G agree there from both sides.
**Coverage.** Checked exactly for every integer d with d - c < 2 on the arrangement of all break points; closed cells, so borders are covered. The m-range must reach sup{G < a} of the strip: a-(1-b)plo or a-b|phi|, as in (C1). t in (-1/(n-1), 2) is right.

## 2. Certificates
(A) `mychk.py`: exact; symbolic polynomial -> Bernstein tensor on the root box -> exact subdivision down the tree. (B) `bb.cpp`, `bbs.cpp` (with S): interval branch-and-bound, first-order mean value form, directed rounding, ALL integer degree pairs, reads only the multipliers.
| file | (A) | roots | leaves | (B) | (B) leaves |
|---|---|---|---|---|---|
| n3_c3 | accept | 27 | 686 | proved | 215378 |
| n3_c3.5 (S) | accept | 44 | 438 | proved | 292684 |
| n3_c3.59 (S) | accept | 119 | 656 | proved | 298734 |
| n4_c4.5 | accept | 52 | 333 | proved | 192873 |
| n4_c4.5_KR | accept | 52 | 517 | proved | 182239 |
| n4_c4.77 | accept | 133 | 840 | proved | 381763 |
| n5_c5.86 | accept | 168 | 922 | proved | 643781 |
| n6_c6.9 | accept | 133 | 529 | proved | 470737 |
| n7_c7.93 | accept | 133 | 512 | proved | 757163 |
| n8_c8.95 | accept | 102 | 387 | proved | 756559 |
| n9_c9.5_KR | accept | 52 | 158 | proved | 368822 |
| n9_c9.8_KR | accept | 52 | 204 | proved | 453721 |
| n9_c9.96 | accept | 102 | 375 | proved | 798823 |
| n10_c10.97 | accept | 102 | 481 | proved | 860189 |
| n11_c11.97 | accept | 102 | 278 | proved | 965021 |
| n12_c12.98 | accept | 102 | 315 | proved | 1072221 |
| n13_c13.98 | accept | 102 | 312 | proved | 1189752 |

Not vacuous: my polynomial equals the definition in section 4 at 3400 exact random points over all files. On five files (A) rejects E - 0.0001, a dropped root, a zeroed leaf, and c + 0.001; E - 0.00001 still passes on the two n = 9 files, as expected from positive margins.
(B) fails when one multiplier of n9_c9.8_KR is damaged, at a point where E has dropped to zero. History of (B): earlier versions stalled because of poor branching and a poor choice of y; in each stall I looked at, E was positive or the box was degenerate. Only the search changed, not the inequality.
Limits of (B): it trusts g++ and IEEE directed rounding, and has had no second reader. (A) trusts Python integers.
chk.py, read afterwards: sound. Its conditions are Python `assert`s, so it must not be run with `python -O`.

## 3. Attempts to break it (floating point, evidence only)
- (S_c) at the bold c, n = 3..13: the problem is convex in P, so it can be minimised reliably. 556-602 connected graphs per n (a random 35% of the 7-vertex graphs, all smaller ones, cliques to K_16, cliques minus a few edges, glued cliques, strongly regular graphs, GQ(2,4) and complement, multipartite, random).
  No negative slack. Near zero only K_2 and K_n (0 in exact arithmetic); next K_{n+1}, 0.007 to 0.04, as section 9 predicts.
- Averaged inequality on true M, N, 11 certificates, 2667 to 14666 graphs each: identity to 4e-14; R, Q, R', sum C_K >= -4e-15; sum T_v >= 0.028; E' >= 0.0011 on every edge; no uncovered state.
- Lemma H: 1.3e5 to 2.3e5 feasible random states for each n, minimum 6e-8, never negative. (S): 6000 random (H,P,K) with K of any sign pattern, minimum -1e-33.

## 4. Corrections (all cosmetic)
1. Lemma H: say that |t| < a < 1, hence t(1-t) >= 0 for t >= 0 and nu_u nu_v >= (1-t)^2 > 0.
2. Section 4: say that no vertex is isolated in case (iii), so D_u > 0 and V_u/d_u makes sense.
3. Section 5: say that the reduction is done first in d_u, then in d_v.
4. tests.txt still has the placeholder @HH@; the docstring of chk.py says "section 5", it is section 7.
5. chk.py: replace asserts by explicit failures, or test `__debug__`.

## 5. Lean
**Best target: n9_c9.8_KR** (LE >= (36/25) tau for dbar <= 9.8; families K, R only, no (Q), (R'), (S); 52 roots, 204 leaves). Second: n4_c4.5_KR (8/5 for dbar <= 4.5), which reuses everything except the data.
n4_c4.5 has fewer leaves but needs (R'). The S files are poor targets (1600 coefficients per leaf).

**The box check runs in the kernel; I tried it** (`leantest/`, Lean 4.36, no Mathlib, `by decide +kernel`, no native_decide, one theorem per root). A wrong statement is refused; `#print axioms` on the first root shows only [propext].
| file | theorems | CPU time | result |
|---|---|---|---|
| n9_c9.8_KR | 52 | about 2 min 40 s | all accepted |
| n4_c4.5 | 52 | about 3 min 40 s | all accepted |
n4_c4.5_KR not timed; the operation count suggests about 1.6 times n4_c4.5.
Design: ternary trees of Int (depth 5 = 243 Bernstein coefficients); `lo k`, `hi k` = midpoint subdivision scaled by 4; leaf = 4096 E - sum y_i g_i, all entries >= 0. Root coefficients have at most 46 bits.
**What this does not prove:** in the prototype the root tensors are data computed in Python. That they are the Bernstein coefficients of D_uD_vE', C1, C2, ... and that `chk = true` implies EI are still to be proved.

| Part | Lemmas | Lines (rough) |
|---|---|---|
| A | tr X^+ and its variational form; Lemmas 1, 2, 3 | 250-400 (less if REVIEW.md section 2 is already formalised) |
| B | induction: high G, isolated vertex, leaf, tau under deletion | 200-300 |
| C | (1.1), (K), (R) (use the test vectors 1 and e_v - e_w, or traces with J/d) | 150-250 |
| D | averaging, vertex sum = edge sum, reduction to (EI) | 200-300 |
| E | extreme degrees; bounds on m, p, t, d; coverage by cells | 150-250 |
| F | Lemma H | 80-150 |
| G | soundness of `chk`: evaluation of a tree, `lo`/`hi` lemmas, nonnegativity | 200-350 |
| H | root tensors: compute them in the kernel from the multipliers. Each term is f(p,m) g(p',m') h(t), so one generic lemma on products of quadratic Bernstein forms suffices | 150-300 |
Total about 1400-2300 lines plus the data (about 2 MB with stored root tensors, a few kB if H computes them). Main risks: H, and the bookkeeping in D. These are estimates; only the kernel run was tested.

## 6. Not checked
Generators, LP limits in section 9, old/, novelty, whether the constant 2a is best possible for LE itself. The author's test scripts were not re-run.

## 7. Files
mychk.py, mychk.out; selftest.py/.out; bb.cpp, bbs.cpp, bb.out; attack.py/.out; avg.py/.out; misc.py/.out; leantest/, lean.out, lean4.out, lean9.out; log.md. Note: lean.out records a first n4_c4.5 run that hit my 280 s limit; lean4.out is the complete one.
