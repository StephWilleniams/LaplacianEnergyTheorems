# REVIEW5: referee report on the paper draft (sections 2-4) and OPEN_B sections 3-4

2026-12-29. Scripts (own code, in /home/claude/review5/): `exact5.py` (examples, exact rational root isolation), `enum5.py` (all graphs, geng),
`ext5.py`, `eq5.py` (SDP: minimum of the slack over **all** W), `cls5.py` (graph classes, symbolic identities).
"Correct" means I re-derived it by hand. Numerics are evidence only, except `exact5.py`.

## 0. Summary
* **No mathematical error found** in the paper's sections 2-4 or in OPEN_B sections 3-4. Every stated proof goes through. A few are terse; the missing lines are below.
* **One claim has no support I could find:** "every connected graph with at most 11 vertices satisfies LE >= 2tau and QE >= 2tau". See 1.7.
* The equality proof is written out in section 2, ready for an appendix.
* Worth adding to the paper: Lemma 1 + Lemma 2, Theorem 6 with the oriented corollary, Theorem 7.

## 1. Paper draft

| # | Item | Verdict |
|---|---|---|
| 1.1 | Prop. sharp (region) | correct |
| 1.2 | Prop. equality | correct; full proof in section 2 |
| 1.3 | Corollary, strictness | correct |
| 1.4 | LE + QE >= 2 norm(A) >= 4tau | correct |
| 1.5 | 54-vertex example | correct, exact |
| 1.6 | K_3+K_2, K_4+2K_2, 13-vertex, 20-vertex examples | correct, exact; one ambiguity |
| 1.7 | "at most 11 vertices", ranges 12-20 and 12-13 | **unsupported at n = 11**; confirmed for n <= 10 |
| 1.8 | Open question 2 (constant 19/45) and question 5 | correct |
| 1.9 | Main proof, section 3 | correct; notation and three small wording gaps |

**1.1.** K_2, W=I: 2 >= lambda + 2kappa. K_a, W=-I: a >= lambda(a-1) - kappa a. Conversely the upper hull of (0,-1), (4/3,1/3), (0,1) is
lambda = 1+kappa, then lambda = 2-2kappa, which is the region. "Remains valid if lambda is decreased" uses tau >= 0; say so.
Trace-zero family: norm a + 2(a/2) = 2a, tau = (a-1) + a/2, tr W = 0. Correct.
**1.3.** Equality forces W = I on at least one K_2 and 0 on isolated vertices, so tr W >= 2, contradicting tr W = 0. No circularity.
**1.4.** arXiv:2607.19817, Theorem 1.2, is stated for all graphs, not only connected ones (arXiv page read through a summarising tool, not the proof).
**1.5.** GQ(2,4) rebuilt from the 27 lines: 10-regular, alpha = 6; LE(G) = 72 and tau = 45 with all eigenvalues rational. Average degree (270+216)/54 = 9.
The paper states the spectrum and alpha without a source: add "strongly regular with parameters (27,10,1,5)" and a reference.
**1.6.** Exact: K_3+K_2 QE = 28/5, tau 3; K_4+2K_2 QE = 8, tau 5; 13-vertex graph connected, 21 edges, alpha = 4, QE in
[17.858986102002, 17.858986102008], and the edge list agrees with the graph6 string. K_3+K_2 is the smallest QE failure (none on <= 4 vertices).
*Ambiguity:* "join it by a single edge to a K_8" gives two non-isomorphic graphs. Bridge at a vertex on an added edge: LE = 31.65527 (Ke's value).
Bridge at a vertex not on an added edge: LE = 31.65893; this is the one in our figure script (bridge 0-12, added edges 2-3, 6-7, 10-11). Both have exactly two
eigenvalues below 8 and both are below 32. Fix: "join a vertex that is not on an added edge to a K_8 by a single edge". The figure caption is correct.
**1.7.** I enumerated all graphs, connected or not, on n <= 10 (counts 12346, 274668, 12005168 for n = 8, 9, 10, the known totals): no LE failure at all, and no
connected QE failure (floating point; smallest gap about -4e-15, i.e. ties). Ke's archive also has an n = 10 LE scan. **I found no script, log or
output for n = 11 in any directory here** (only the sentence in the README, the companion page and the paper). n = 11 has about 10^9 connected graphs, which I could not run.
Either attach the log, or write "at most 10" with ranges 11-20 (LE) and 11-13 (QE), and change question 4 and the companion page. The deductions
from the enumeration to the ranges are valid.
*New fact available, checkable by hand:* the disconnected graph **C_5 + 3K_2** (11 vertices, 8 edges; first listed in /home/claude/openA/disc.out) has tau = 3 + 3 = 6 and
average degree 16/11. The Laplacian eigenvalues below it are 0 (four times) and (5 - sqrt 5)/2 (twice), so LE = 2[6(16/11) - (5 - sqrt 5)] = 82/11 + 2 sqrt 5 = 11.92668 < 12.
With the enumeration, **the smallest counterexample to LE >= 2tau, if connectivity is dropped, has exactly 11 vertices** (upper bound exact, lower bound floating point).
**1.8.** If 2m-9n = q > 0, take 9 copies of H and q copies of K_9: average degree 9 and the ratio bound gives S(H) >= (8/5)tau + (19/45)q. If q < 0, take 27 copies of H and
|q| copies of GQ(2,4): the same constant. So the statement is a correct consequence, and a failure would give lambda* < 8/5. These three lines could go in the paper.
The "2703 graphs" figure was not checked.
**1.9.** Compared line by line with REVIEW.md section 2: same proof, all signs and weights right; Step 4 identity rechecked symbolically. Edits:
1. **Notation clash:** N[v] is the closed neighbourhood in "sum over u in N[v]", while N[S], N[B], N[S,v] are submatrices of the matrix N. N[v] is never defined. Use Gamma(v) for the
   neighbours and write the sum over {v} u Gamma(v). Also define Z[S,v] (the column of Z at v restricted to S).
2. "otherwise the rows of M and N at v would vanish": add "which contradicts X_uv = -1 for a neighbour u".
3. "If k = 0 we are done": add "since delta/3 > 0" (this is needed in the equality case).
4. Induction: say that the empty graph is the base case and that S may be empty. LE and QE need n >= 1.
5. Step 2: the bounds with delta hold because M_uu - N_uu = p_u, so the larger of M_uu, N_uu is M_uu if p_u >= 0 and N_uu = M_uu - p_u if p_u < 0.
Section 1, "the energy falls by at least 4/3 for each guard posted": loose. After the first step the quantity is no longer the smaller network's own Laplacian
energy (the average is kept fixed, and there is a trace correction). Suggested: "that a quantity closely related to the energy falls by enough for each guard posted".
Section 5: the signless Laplacian is defined in the Lean file, not in Mathlib; the sentence on Mathlib definitions should except it.

## 2. Proof of the equality case (for an appendix)

**Proposition.** norm(A - W) = (4/3)tau(G) + (1/3)tr W iff G is a disjoint union of copies of K_2, on which W = I, and isolated vertices, on which W = 0.

Notation as in section 3 of the paper, P = W; Gamma(v) = neighbours of v. Equality in the theorem is equality in (plus): tr X^+ = (2/3)tau + (2/3)tr P.

*If.* Both sides are additive over components. For K_2 with P = I, X = I - A has eigenvalues 0 and 2, so tr X^+ = 2 = 2/3 + 4/3. For K_1 with P = 0 both sides are 0.

*Only if.* Induction on the number of vertices; the empty graph is trivial. Let equality hold for (G,P).

**(a) An isolated vertex u.** The proof of the theorem gives
tr X^+ >= M_uu + tr(X[V-u])^+ >= max(p_u,0) + (2/3)tau(G-u) + (2/3)(tr P - p_u) >= (2/3)tau(G) + (2/3)tr P.
All are equalities, so max(p_u,0) = (2/3)p_u, hence p_u = 0, and equality holds for G - u. Apply induction to G - u.

**(b) No isolated vertex.** Let v minimise delta_u over all vertices, delta = delta_v > 0. The proof of the theorem gives
 tr X^+ >= tr(X[S])^+ + sum_{u in {v} u Gamma(v)} M_uu + |xi|^2/delta >= (2/3)(tau(G[S]) + d) + (2/3)tr P + T_v >= (2/3)tau(G) + (2/3)tr P,
where the last step uses T_v >= 0 and tau(G) <= tau(G[S]) + d. So equality holds for (G[S], P[S]), and T_v = 0.

*Step A: B is non-empty, delta = 1, and t_u = 1 on B.* By (step1) and Step 3, T_v >= delta/3 + (sum over u in B of the brackets). If B is empty, T_v >= delta/3 > 0, a contradiction.
So k = |B| >= 1 and T_v >= [k(delta-1)^2 + (rho-1)^2 + V/k]/(3 delta). As T_v = 0, delta = 1, rho = 1, V = 0; so t_u = 1 for u in B.
Moreover every inequality used with positive weight on the way to T_v >= 0 is an equality.

*Step B: k = 1.* The weight (k+1)/(3k) of (ii) and the weight 1/3 of (iii) are positive, so both are tight. With delta = rho = 1 and V = 0 they read Sigma = p and
Sigma = (1 - 1/k)p + k. Hence p = k^2. If k >= 2, the weight of (i) is also positive, so Sigma = k, giving k = k^2, a contradiction. (For k = 1 the weight of (i) is 0 and (i) is not used.)
So B = {u} and M_uu = Sigma = p_u = 1. Therefore N_uu = M_uu - p_u = 0.

*Step C: neighbours w with p_w < 0.* The three bounds averaged in Step 3 have weight 1/3 each, so all are tight:
 M_ww = t_w^2 = 1 + p_w = p_w + (1-t_w)^2.
The last equality gives (1-t_w)^2 = 1, so t_w is 0 or 2. If t_w = 2, then p_w = 3, contradicting p_w < 0. So t_w = 0 (and p_w = -1).

*Step D: v itself.* By Steps A and C every neighbour has t in {0,1}, so s = sum t(1-t) = 0. By (s), mu nu + |xi|^2 = 0, and both terms are >= 0; so xi = 0 and mu nu = 0.
Step 1 is tight. Its last inequality is (1/3)mu + (2/3)nu - (2/3)min(mu,nu) >= delta/3, where the difference of the two sides is max(nu - mu, 0)/3; so nu <= mu.
Hence mu = delta = 1, nu = 0 and p_v = mu - nu = 1.

*Step E: d = 1.* N is PSD and N_vv = nu = 0, so row v of N vanishes. For a neighbour w with p_w < 0, N_wv = 1 - t_w = 1, a contradiction. So there is no such w, and Gamma(v) = {u}.

*Step F: {u,v} is a component.* M[{u,v}] = [[1,-1],[-1,1]], so y = e_u + e_v satisfies y^T M y = 0, and My = 0 because M is PSD. For x not in {u,v}, x is in S, and
M_xu = -M_xv = -xi_x = 0. Also N_xu = 0 because N_uu = 0 and N is PSD. So X_xu = 0, i.e. x is not adjacent to u.
Hence {u,v} is a component K_2 with p_u = p_v = 1, and G[S] = G - {u,v}. Equality holds for (G[S], P[S]); induction finishes the proof. QED

*Differences from OPEN_B Theorem 5:* same argument, correct there. Degenerate points now explicit: weight of (i) is 0 at k = 1; delta > 0; xi = 0 comes from s = 0; S may be empty.
*Numerical test* (`eq5.py`): min over all W of the slack, for all 1043 graphs on 2-7 vertices without isolated vertices. It is 0 (to 1e-10) exactly for K_2, 2K_2, 3K_2; the next value
is 0.824 (C_5). The minimum is attained since the slack is coercive in W, so this is the predicted pattern.

## 3. OPEN_B section 3

| Item | Verdict |
|---|---|
| Lemma 1 (Hermitian, weighted) | correct |
| Lemma 2: 2tau_f >= tau + 1 | correct |
| Theorem 6 (Re(triangle gain) >= 0) | correct |
| Oriented graphs, the abs(tr W) form | correct |
| Weights in [1, 1+2/Delta] | correct; add one line |
| Theorem 7 (signed, unit gain; exact region) | correct |
| Signed Laplacian energy, constant 1 best | correct |
| norm(L-cI), norm(Q-cI), all real c | correct |
| A_alpha energy | correct |
| Normalised Laplacian | correct |

**Lemma 1.** The vertices of the fractional matching polytope are half-integral, supported on vertex-disjoint edges (x=1) and odd cycles (x=1/2); this also gives a maximiser for weights |h_e|.
U with entries h/|h| on them is a partial isometry with zero diagonal: a single edge contributes 2|h|, a cycle sum |h| = 2(1/2)sum|h|. State ||Y|| >= |tr(U*Y)| if ||U||_op <= 1. For |h|=1 use nu_f = tau_f.
**Lemma 2.** b >= 1: removing one half-vertex x keeps a cover because each neighbour of x has value >= 1/2. Correct. Checked on the test graphs.
**Theorem 6.** The gauge is a diagonal unitary that is 1 on S and v, so H[S] is untouched and the induction is unaffected; say this. (MN)_vv = 0 gives a real s = sum(Re t - |t|^2).
Step 3 and the Step 4 brace hold with squares replaced by moduli. (iii) uses tr((1/k)J H[B]) >= 0, the sum of Re(gain) over triangles at v inside B. The condition is orientation-independent
and hereditary. Correct. "Constants cannot be improved on this class" is right because the class contains all ordinary graphs; it says nothing about oriented graphs alone.
**Oriented.** Triangle gains are +i or -i. Applying the result to -H and -W gives -(1/3)tr W, hence |tr W|. Correct; same for triangle-free gain graphs.
**Weights.** With y = h - t the brace is (1/3)[k hbar^2 + sum y^2/k + 2 sum (h-hbar) y], minimised at y = -k(h-hbar) (rechecked symbolically). Then
sum x^2 <= (2/Delta) k xbar <= 2 xbar needs k <= Delta. Missing line: Delta(G[S]) <= Delta(G), so the interval stays valid in the induction. Weights are positive reals.
*All weights >= 1 (open):* by minimax this is equivalent to a dual matrix Y with ||Y||_op <= 1, diagonal -1/3, Y_uv >= 0 on edges and <Y,A> >= (4/3)tau, so one SDP per graph covers **all** weights >= 1.
It holds for all 1043 graphs above (floating point), with zero slack only for the copies of K_2. Much stronger evidence than OPEN_B's 60 samples; still not a proof.
**Theorem 7.** -K_a with W = I has norm a, so lambda <= 1 - kappa; K_a with W = -I gives lambda <= 1 + kappa. Sufficiency from Lemmas 1, 2 and convexity. Both families are signed graphs, so the gain case follows.
-K_4, W = I: 4 < 16/3. Correct.
**Signed Laplacian.** Each -K_{b+2} contributes J (norm b+2), each K_b contributes -J (norm b), average degree b: total 2b(b+2), tau = 2b^2+2b-2. Correct. The constant 1 is never attained since the bound is tau + 1.
**norm(L-cI).** W = Deg - cI has trace s; for Q, W = cI - Deg has trace -s. The other two terms are |tr| and Lemma 1. L(K_a) - aI = -J gives a = tau + 1. Correct.
**A_alpha.** A_alpha - (2 alpha m/n)I = (1-alpha)(A - W) with W = -(alpha/(1-alpha))(Deg - dbar I), traceless. Correct.
**Normalised.** norm(R Y R) <= ||R||_op^2 norm(Y) with R = Deg^{1/2}, trace of (1-c)Deg is (1-c)2m. K_{a,a}: 2 against tau = a. Correct.
**Tests** (`ext5.py`; graphs on <= 7 vertices, exact minimisation over W): oriented 158, Re >= 0 gains 299, weights 2583, signed 2897, Lemma 1 with gains 443 cases; least slack -1e-10. `cls5.py`: 20000 random cases for L-cI, Q-cI, A_alpha, normalised; no violation.

## 4. OPEN_B section 4

| Item | Verdict |
|---|---|
| (a) LE + QE >= 4tau | correct |
| (b) Konig-Egervary: norm(A-W) >= 2tau for every W, region lambda <= 2 - 2abs(kappa) | correct |
| (c) regular | correct (rests on Kumar-Pragada) |
| (d) clique partitions; equal cliques | correct |
| (e) disjoint cliques, LE | correct |
| (f) dbar >= tau; complete multipartite | correct |
| (g) threshold graphs, LE | correct; one step needs an argument |

**(b)** Only 2tau_f >= 2nu = 2tau is needed; the "iff" is a side remark, also correct. Region: necessity from K_1 and K_2 with W = I, -I.
**(d)** tr Y^+ >= sum x_i^T Y x_i for orthonormal x_i, and x_i^T(A - Deg + dbar I)x_i = (a_i - 1) - b_i + dbar. With equal sizes the mean of the b_i is dbar. Correct.
**(e)** Cauchy-Schwarz direction right. This is for LE only: QE fails (K_3+K_2). Consistent with (d), as the sizes differ.
**(f)** Trace zero and the eigenvalue -dbar give LE >= 2dbar; sum n_i^2 <= alpha n. This also covers LE only (QE has no eigenvalue 0 in general), although my random multipartite tests found no QE failure.
**(g)** "so tau = f" needs that (V \ K) u {x} is independent, x the least-degree vertex of K. Proof: suppose y ~ y' both outside K. Compare neighbourhoods of x and y. If N(x) - y is contained in N(y) and N(x) - y' in N(y'), then
(K - x) + y + y' is a clique of size omega + 1. Otherwise, say, N(y) - x is contained in N(x), so y' ~ x, contradicting N(x) = K - x. Hence tau <= f, and tau >= omega - 1 = f. The same comparison shows
degrees outside K are <= f (neighbours lie in K - x). Then S_f = f(f+1) + (m - f(f+1)/2) = m + f(f+1)/2. For 2f > n the closed form (f/n)[(n-f)^2 + f] is right, and (n-f)^2 >= n-f. Correct.
Merris's identity was checked numerically on 1699 threshold graphs. Uses f >= 1, i.e. G has an edge.
**Examples:** exactly five graphs on <= 7 vertices have QE < 2tau, all disconnected (1 on 5, 1 on 6, 3 on 7): confirmed. Then 4, 7, 12 graphs on 8, 9, 10 vertices, again none connected.
Two clique sizes below 40 (up to 24 copies each): least QE ratio 8/5, exact. Annealing claims not repeated.

## 5. Recommendation
**Put in the paper (short, complete, clean):**
1. Lemma 1 + Lemma 2 as one lemma: norm(A - W) >= 2tau_f >= tau + 1 for every W. Half a page. It gives LE >= 2tau for Konig-Egervary graphs (the paper's "bipartite" case, with no citation needed), and is better than 4/3 for tau <= 2.
2. Theorem 6 as a remark after section 3: list the four changes and state the oriented corollary. No re-proof needed if the gauge sentence and "edges in B" sentence are included.
3. Theorem 7, together with -K_4: shows where 4/3 stops, five lines given item 1.
4. The equality appendix (section 2 above).
5. One sentence listing the classes with LE >= 2tau: Konig-Egervary, regular, equal clique partitions, disjoint cliques, complete multipartite, threshold. Proofs of (d)-(f) are two lines each.
**Keep in the notes:** weights [1, 1+2/Delta] (artificial range; state "all weights >= 1" as an open question), threshold proof, norm(L-cI), A_alpha, normalised Laplacian (routine corollaries).
Theorem 6 and 7 are not in the Lean file; say so if they are included.

## 6. Not checked
* The 11-vertex enumeration; the 2703-graph test; annealing claims; Ke's Lean files and the 19-vertex example.
* Novelty and bibliography, including whether LE + QE >= 2E and the facts used from Merris are stated as cited. Full proof of Kumar-Pragada (used in (a), (c), the normalised c = 1 bound).
* The Lean file beyond the three statements and the definitions of the energies (not rebuilt). Paper sections 7-11 were read but not checked against logs.
* The appendix proof in section 2 has had no second reader.
