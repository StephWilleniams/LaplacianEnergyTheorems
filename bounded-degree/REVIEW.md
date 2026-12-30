# REVIEW8: referee report on MC.md (LE >= [4k/(3k-2)] tau for mean degree <= k, k = 4..13)

**Verdict: correct. I found no gap.** The hand part (sections 1-4) was re-derived line by line. The one finite computation, (EI), was proved again
for every k = 4,...,13 with my own code, written from MC.md before opening check4.py / cert3.cpp, with my own subdivision and a different reduction. Corrections are cosmetic (section 3).

## 1. Section by section
**Statement and Corollary: correct.** a+2b = 2, a(c-1) = bc, 1-b = a/2, 1/2 <= b < 1 hold. For ANY real dbar <= c: p_u = d_u - dbar >= d_u - c, tr P = 0, LE = 2 Phi, so (S) at the integer c gives LE >= 2a tau.
Nothing uses connectivity or a lower bound on dbar; tr P = 0 is used only for the whole graph. MC.md does not use SHARP.md; it needs only Lemmas 1-3 of REVIEW.md, section 2.

**Section 1: correct.** N_uv = 1-t; row u of MN gives sum t(1-t) = mu nu + |xi|^2; Lemma 1 gives Phi(H) >= sum_W mu + Phi(H-W).

**Section 2 (induction): correct.**
- Class: deleting vertices lowers d_u and keeps p_u, so p_u >= d_u - c survives.
- (i) Phi(H) - a tau(H) - b tr P >= [slack of H-x] + G_x - a. Isolated x with G_x < a: mu_x >= p_x^+ >= b p_x and tau is unchanged.
- (ii) v a leaf, u its neighbour, u of any degree (u may itself be a leaf: K_2). A cover of H-{u,v} plus u covers H. AM-GM and the two minors give 2(1-b)|t| + 2b|1-t| >= 2(1-b) = a since b >= 1/2. No upper bound on G is used.
- (iii) G is the convex combination (1-b)mu + b nu, so m <= G < a. p >= 0: (1-b)p <= G < a gives p < 2, so d <= c+1. p < 0: b|p| <= G gives |p| < c/(c-1), and d <= c-1. The state space is bounded.
  D_u > 0 because no vertex is isolated here.
- Averaging: each T_v is a valid lower bound for the SAME number, so sum T_v >= 0 suffices. Vertices with a poor deletion bound need no separate treatment. D_v = max(mu_v,nu_v) for every v is legitimate (Lemma 2 needs only D_v >= M_vv, N_vv).

**Section 3 (edges): correct.**
- (3.1): |xi|^2/D = sum t(1-t)/D - m >= 0 and kappa in (0,1].
- (3.2): tr((J/d)X[B]) = (sum p - 2e(B))/d enters with a minus sign, so the edge term is +2e(B)/d >= 0 and is dropped in the safe direction.
- Regrouping: exact identity sum T_v = sum_edges E + sum_u lam_u R_u + sum_u (1-kappa_u)|xi_u|^2/D_u, verified on 6835 (graph, P) pairs to 5e-13. lam_u, kappa_u depend only on the state of u, so each vertex term is split
  equally over its d_u edges; 1/d_u goes with p_v and 1/d_v with p_u, as written.

**Section 4 (hand lemmas): correct.** All steps of (4a) and (4b) re-derived. Hypotheses to respect: lam = 0 at both ends (p <= -5/6 for c = 4, p <= -19/23 for c >= 5), d <= c-1; (4b) also needs d_u = d_v = c-1, m <= 3/50 and delta >= 0 (from the class).
  The number (1-r)/((1+r)(1+theta r)) is 0.8511 > 4/5 for c = 4 and 0.8560 > 10/13 for c >= 5. In (4a) the bound T <= a/(1-a) is automatic (T <= sqrt(m_u m_v) < a).

**Section 5 (EI): correct, independently proved; see section 2 below.** MC.md does not specify the certificate well enough to re-run the tree from the text alone: missing are the tree file format, the scaling of y1, y2 (units 1/256) and the
exact rule of the mean-value step. This is a gap of documentation, not of proof: the inequality itself is fully specified, and I proved it without the author's tree.
  I read check4.py afterwards: arithmetic, sequential mean-value step, kink of lam, coverage of roots and hand-lemma conditions are sound. It does not assert y1, y2 >= 0, which the argument needs; I checked all ten trees, minimum y = 0, so the stored trees are fine.
  I did not re-run check4.py.

**Boxes to real points: correct.** Closed boxes cover the closed range. mu = nu = 0 is excluded (D > 0). mu = 0 or nu = 0 alone is included. p = 0 lies in the '+' family, so '-' with d >= c is not needed. d_u <= d_v suffices as E is symmetric.

## 2. My checker
`myei.cpp`: variables (q = |p|, m) at both ends. t is not a box variable: E is quadratic in t, and t runs over the hull of [max(-s,1-q'), min(s,1+q')], s = sqrt(mu mu'), q' = sqrt(nu nu'); the quadratic is minimised exactly at the expansion point
(t is bisected only when its range is long). First-order mean-value form in the four other variables with interval gradients, multipliers y1, y2 >= 0. Doubles, all rounding upward. Hand lemmas used only on pieces with q >= q0 >= A0/B0 at both ends.
`exact4.py`: re-checks my tree in exact rational arithmetic (Python Fractions, outward integer square roots) and checks that the root boxes cover the domain.

| k | boxes proved | infeasible | hand (4b) | smallest bound | interval | exact rational |
|---|---|---|---|---|---|---|
| 4 | 62395 | 6935 | 1 | 8.744e-08 | all proved | all accepted |
| 5 | 88217 | 11394 | 1 | 7.594e-08 | all proved | all accepted |
| 6 | 94223 | 14778 | 1 | 1.449e-07 | all proved | all accepted |
| 7 | 131688 | 22694 | 1 | 1.132e-08 | all proved | all accepted |
| 8 | 156308 | 28836 | 1 | 2.954e-07 | all proved | all accepted |
| 9 | 186650 | 38233 | 1 | 2.023e-08 | all proved | all accepted |
| 10 | 223232 | 48012 | 1 | 1.743e-07 | all proved | all accepted |
| 11 | 259130 | 57627 | 1 | 1.404e-07 | all proved | all accepted |
| 12 | 301513 | 71873 | 1 | 2.230e-07 | all proved | all accepted |
| 13 | 349292 | 86150 | 1 | 2.296e-08 | all proved | all accepted |

Sensitivity: with E replaced by E - 0.015 the checker fails for c = 4 exactly at (3,3); with E - 0.03 exactly at (2,5), (3,3), (3,5). This agrees with the adversarial minima below, so the checker is not vacuous.

## 3. Corrections to MC.md
1. State the tree format, y in units of 1/256, and the mean-value rule, or replace the certificate by the smaller one here (c = 4: 62395 boxes instead of 94323).
2. Add `assert y1 >= 0 and y2 >= 0` to check4.py.
3. Say in (4a) that T <= a/(1-a) is automatic, and in (4b) that delta >= 0 comes from the class.
4. In (iii) say explicitly that p < 0 forces d <= c-1 and that no vertex is isolated.

## 4. Attempts to break it (floating point, evidence only)
- `adv.cpp`, adversarial minimisation of E over feasible states, outside the (4b) region. c = 4: smallest 0.0047 at (3,3), on the border of the (4b) region; then 0.0161 at (3,5), 0.0259 at (2,5). c = 5: 0.0041 at (4,4). c = 9: 0.0038 at (8,8). c = 13: 0.0048 at (12,12). None negative.
- `gtest.py`, 1500 random graphs with n <= 11 (random, regular, clique unions, multipartite), P in the class, projected subgradient descent on the slack of (S) (few steps, so not a deep search): smallest slack of (S) 9e-16, R_u >= -2e-15, sum T_v >= 0 and E >= -1.5e-15 when d >= 2 and G < a (equality at K_c).
- `thm.py`, 399893 random unions (1486 component types: all connected graphs with <= 7 vertices, cliques, circulants, abelian Cayley graphs, GQ(2,4), Schlaefli, ...): no violation for any k.
- GQ(2,4) + 3 K_9: dbar = 9, ratio 1.6 against the bound 1.44.

## 5. Is 8/5 best possible for dbar <= 4?
**Not attained (proved here).** For k = 4,...,13 and every graph with an edge and dbar <= k: LE > [4k/(3k-2)] tau.
Proof. Let P = D - dbar I, delta = dbar > 0, and suppose LE = 2a tau. Every component then has slack 0 in (S), and every step of the induction is an equality.
 Equality in Lemma 1 means that the deleted pieces of M and N are again the positive and negative parts, so the diagonal entries mu_u, nu_u stay the same throughout.
 (i) Peeling a non-isolated x with equality: M[V-x] N[V-x] = 0 gives M_ix N_xj = 0 for all i, j != x, so column x of M or of N vanishes off the diagonal; as X_xv = -1 at a neighbour v, MN = 0 then gives mu_x = 0 or nu_x = 0.
 (ii) Leaf step with equality: b > 1/2 forces t = 1 and nu_u = nu_v = 0.
 (iii) Averaged step with equality: every E = 0. All certified lower bounds are strictly positive, and in section 4 E = 0 only for m = 0, t = 0, p = -1, d = c-1. So mu = 0 at all remaining vertices.
 A vertex isolated at its stage: equality needs mu = nu = 0, impossible if it has a neighbour in G; a component K_1 of G has slack b delta > 0.
 So each vertex has mu = 0 or nu = 0. If u ~ v with mu_u = 0 and nu_v = 0, then t = 0 and 1-t = 0, a contradiction. So each component has all nu = 0 or all mu = 0.
 All nu = 0: N = 0 there, so L - delta I is PSD on the component, false on the all-ones vector. All mu = 0 in every component: tr P = -tr N < 0, but tr P = 0. Contradiction. QED (one reader: me)

**Best example found: 40/23 = 1.7391** = Clebsch graph (folded 5-cube; 16 vertices, 5-regular) + 4 K_4: mean degree 4, tau = 11 + 12 = 23, Laplacian spectra {0, 4^10, 8^5} and 4 x {0, 4^3}, LE = 24 + 16 = 40. The spectrum and tau were checked in integers.
 Searches: linear programme over mixtures of the 1486 types on a grid of real c <= 4; annealing over H on 6-16 vertices mixed with K_4 (also c = 2.5-3.8 with K_3 or K_4); circulants and abelian Cayley graphs up to 32 vertices with degrees 5-8. All stop at 40/23
 (reached independently by annealing at n = 16). At c = 4 the next best partner (apart from two copies of Clebsch) has 14 vertices and gives 20/11 = 1.8182. No single connected graph in the catalogue with mean degree <= 4 is below 2.
 So the true constant for dbar <= 4 lies in [8/5, 40/23]. Whether 8/5 is approached by a sequence is NOT settled; I found no sign of it. A compactness argument may give a constant strictly above 8/5, but I have not proved that.

**Other k**, best mixture found (mean degree at that integer) against the bound:
 k = 5: 1.8182 / 1.5385; 6: 1.8898 / 1.5; 7: 1.9178 / 1.4737; 8: 1.8 / 1.4545; 9: 1.6 / 1.44; 10: 1.8462 / 1.4286; 11: 1.9165 / 1.4194; 12: 1.9512 / 1.4118; 13: 1.9549 / 1.4054.
 As dbar <= k is monotone, 1.7391 also serves for k = 5-8 and 1.6 for k = 9-13. The constant is attained for no k in 4..13 and not visibly approached.
 (S) itself, with P free in the class, is sharp: K_c with P = -I and K_2 with P = I.

## 6. Lean formalisation of c = 4 (estimate, nothing tried)
- Matrix part: Lemmas 1-3 exist (REVIEW.md, section 2). New: peeling, leaf step, averaged sum, three-point inequality (use the vectors 1 and e_u - e_w instead of traces), double counting vertices/edges: about 500-800 lines.
- Section 4: about 100-150 lines (`nlinarith` / `field_simp`).
- (EI): a soundness theorem for a box checker, about 600-1000 lines. Easiest is an integer or dyadic checker with cleared denominators and t eliminated or as a fifth variable, plus the tree as data (138662 lines here, about 62000 real leaves for c = 4).
  `native_decide` should be quick but adds the compiler to the trusted base; plain kernel evaluation would probably need splitting into many lemmas. I would first try to shrink the tree (tuned multipliers, more hand lemmas).
- Total about 1200-2000 lines plus data. The checker's soundness proof is the main cost.

## 7. Not checked
- check4.py and cert3.cpp were not re-run; cert3.cpp was not read. The stored trees were checked only for y >= 0. None of this is needed for the verdict.
- My own checkers have had no second reader. The interval checker trusts IEEE rounding modes and g++; the exact one trusts Python integers.
- ALT.md beyond its use in MC.md; SHARP.md; novelty; non-integer k; k = 3 and k >= 14.
- The strictness proof in section 5 is new and needs its own reader.
