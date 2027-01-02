# IDEAS: possible routes to LE(G) >= (8/5) tau(G)
Written 30 December 2026. Labels: [P] short proof or exact check here, [N] numerical evidence from my scripts, [L] taken from the literature, [G] guess.
"Not found" means that I did not find it in the searches listed in part B. It is not a claim of novelty. Nothing here is a proof of 8/5.
Notation as in PROOF_Y2.md: X = P-A = M-N, mu, nu, p, t, xi, D, e_u = p_u - d_u + c, Phi = tr X^+, a = 4/5, b = a(c-1)/c.

## Summary
| rank | approach | what it could reach | tried before? |
|---|---|---|---|
| 1 | Deletion with memory: keep the pair (M,N) after each step, potential psi(nu,p,e) | 8/5; passes every test I ran at a = 4/5 | not found, not in our notes |
| 2 | Vertex-by-vertex statement (LD), proved by weighted induction | 8/5; tight at K_c and GQ(2,4) | statement not found; method is known for other problems |
| 3 | Gaussian local maxima plus the 2026 simplex theorem | at most 1.572 as it stands, 1.585 with greedy completion | not found for energy; used for transitive graphs |
| 4 | Deleting N[I] with 2 or 3 centres | a = .795 with 2, .80 with 3 (tests) | lemma is ALT A29; no scheme yet |
| 5 | Cube inequality after conditioning (3-point and 4-point bounds) | 8/5 for regular graphs, 1 or 2 above the mean degree | used for spherical codes; not found here |
| 6 | The best cap: choose the direction by a variational principle | 8/5 (exact on all tight examples) | not found |
| 7 | Split the problem: clique packing for Phi, local sparsity for alpha | something for graphs with few or many triangles | halves known; combination not found |

Three facts found on the way.
* **F1 [N, exact LP].** At P = I every maximum independent set of GQ(2,4) (72 of 72), Clebsch (16/16), Petersen (5/5), C_6, C_5 and K_{6,6} plus matchings (16/16) is a *cap* of the vectors whose Gram matrix is M:
  there is a direction g with <x_v,g> larger on the set than off it. For GQ(2,4) the vectors span R^6 and adjacent ones are at 120 degrees, so any cap of angular radius below 60 degrees is automatically independent.
* **F2 [P].** Along GQ(2,4) -> Clebsch -> Petersen -> C_6 -> P_3 -> K_1 with P = I, if (M,N) is updated by the Schur complement and *never re-diagonalised*, then N = J/m with m = 3,4,5,6,7,8, tr M = 36, 20, 12, 7, 24/7, 9/8, and no trace is lost at any step.
  The known loss .0144 at C_6 comes only from replacing (M',N') by the positive and negative parts of X'.
* **F3 [P].** Phi(GQ(2,4), I) = 36 is also the value of 9 disjoint triangles (a spread of lines), 4 each; equally of all 45 lines with weight 1/5. So on the energy side the tight example is a clique packing. The hard part is alpha = 6.

---
# (a) The approaches

## 1. Deletion with memory
**Idea.** The ceiling 1.569-1.573 (ALT A9, PLANS section 1) assumes (i) one centre, and (ii) a right side a tau + sum psi(p_u,e_u). A step really produces a pair (M',N') of PSD matrices with M'-N' = X', and nothing forces us to forget it.
Let psi depend on nu_u as well. C_6 (nu = 1/6) and C_5 (nu = 1/5), whose conflict at (p,e) = (1,8) gives the ceiling, are then different states.
**Inequality to prove.** For every PSD pair (M,N) with M-N = P-A in the class e_u >= 0:
   tr M >= a tau(H) + sum_u psi(nu_u, p_u, e_u),   psi(nu,p,0) >= b p,   psi(nu+r,p,e) <= psi(nu,p,e) + r for r >= 0.
Step: T_v = sum_{N[v]} mu_u + |xi_v|^2/D_v - a d_v - sum_H psi + sum_{H-N[v]} psi(nu_w - M_wv^2/D_v, p_w, e_w + lost edges); show that some weighted average of the T_v is >= 0.
**Why the ceiling does not apply.** Both assumptions are needed for it. Test (`potmip.py`, exact disjunctive program over psi, P = I, c = 9, a = 4/5, all 143 connected graphs on <= 6 vertices, about 40 named graphs, their descendants and random perturbed pairs, 466 configurations) [N]:
| potential | re-diagonalised after each step | pair kept |
|---|---|---|
| psi(e), one centre | a = .785 possible, .79 not | a = .78 possible, .80 not |
| psi(nu,e), one centre | a = .785 possible, .79 not | **a = .80 possible**, also with T averaged over v, and with all graphs on <= 7 vertices |
So the gain needs both changes together. With a = .80 the solution must have slack 0 at GQ(2,4), and it has.
**Weak points.** (1) M'N' = 0 is lost, hence the identity sum t(1-t) = mu nu + |xi|^2 at later steps. X^- minimises the trace but is not smallest in the PSD order, so one cannot re-diagonalise for free. A substitute is needed, for example carrying the product M'N' as a third object, or using only inequalities true for all pairs (minors, (Y2+), the cube without the identity).
(2) psi varies fast in nu (slope about -16 near nu = 1/6, e = 8). (3) Only P = I and one c were tested. (4) At a = 4/5 a box certificate has no margin along the chain, so hand lemmas are needed at five states.
**Sources.** Kumar-Pragada (the step and its SDP form, which allows any feasible pair) https://arxiv.org/abs/2607.19817 ; Mojallal (equality forces every deletion to be tight) https://arxiv.org/abs/2608.04367 ; a potential that grows along certificates in colouring, abstract only: Narang et al. 2026, found through Consensus.
**First cheap experiment.** Extend `potmip.py` to P = pI for p in {-1,-.5,0,.5,1.5,2} and to mixed diagonals, with psi(nu,p,e) on a coarse grid. If a = .76 is infeasible with random non-minimal pairs included, drop it.
**Second.** Find which constraints replace (1.1): minimise T over triples (M,N,A) at the state of C_5 and C_6.
**Partial result.** Any a > .7865 at c = 9 would pass the limit of all present methods; a = 3/4 for c in [6,10] is the natural first target.

## 2. (LD): the inequality at each vertex, by weighted induction
**Conjecture (LD).** H any graph, c >= 2 an integer, P = D - cI, M = (P-A)^+. There is a random independent set I with
   **P(v in I) >= 1 - (M_vv - b p_v)/a   for every vertex v,   a = 4/5, b = a(c-1)/c.**
Summing over v gives Phi >= a tau + b tr P, the "K_c-form" of exact-constant.md section 4, hence LE >= (8/5) tau when dbar is an integer. By LP duality (LD) is the weighted statement alpha_w(H) >= sum_v w_v [1 - (M_vv - b p_v)/a] for all w >= 0.
**Tests** (`localdem.py`, `ld2.py`) [N]. All connected graphs on 2 to 7 vertices, c = 2,...,7: true, slack 0 only at K_c, next smallest .057. c = 9: GQ(2,4) 0 (equality, by symmetry), GQ minus an edge .024, plus an edge .016, minus a vertex .18, K_9 joined to GQ by an edge .0095.
1500 random graphs on 8 to 14 vertices with c near dbar: no violation. Annealing for 3 minutes (8 to 15 vertices): no violation; 5 of 16 runs stopped at slack 0. Both tight examples are tight at every vertex.
**Why it is not blocked.** It is a stronger statement, not a method, so no ceiling applies to it. It gives the induction more to use: the demands may be kept at every vertex, and the weights w may be moved between steps. For ||A||_* >= 2 tau the vertex version P(v in I) >= 1 - mu_v already follows by blowing up vertices (Lemma 5 of large-degree/PROOF.md).
**What transfers.** Kelly-Postle introduced such local demands; Martinsson-Steiner proved Shearer's bound at each vertex for triangle-free graphs; Davies extends it. The step in Davies section 2 is: with probability 1-eps only change the weights to w_v exp(eps u_v), with probability eps delete N[x] for a random x, and choose the drift u so that the two first-order terms cancel.
Our deletion lemma supplies the jump. The drift is a move that none of our proofs has.
**Weak points.** A blow-up with p_v != 0 is not of the same type: copies of v have M-entry mu_v and N-entry nu_v, whose difference p_v should be 0. So the weights must enter another way, for instance through a pair with M-N = P-A and a separate weight vector. And the class e_u >= 0 needs its own demands (approach 1 may supply them).
**Sources.** Davies https://arxiv.org/abs/2609.04654 (sections 1, 2 and appendix B, in the relevant pages) ; Kelly-Postle https://arxiv.org/abs/1811.11806 ; Martinsson-Steiner https://doi.org/10.1017/fms.2025.10112 .
**First cheap experiment.** Minimise the slack of (LD) by a longer and better local search (one that can find GQ(2,4)) on 10 to 30 vertices with c = 4,...,9, starting from GQ(2,4) minus vertices, Clebsch with pendant graphs, and irregular graphs. One violation kills it. Then test non-integer c with the truth value of b.
**Partial result.** (LD) with a = 2/3, b = 2/3 for all P would be a vertex version of Theorem 1, new as far as I found. With a = 18/25 it would show whether weights cost anything.

## 3. Local maxima of a Gaussian field, and the simplex theorem of 2026
**Idea.** Let g ~ N(0,M), or N(0,X_+^q) with q >= 1, and I = {v : g_v > g_u for all u ~ v}. I is always independent, so
   **alpha(H) >= sum_v P(g_v > max_{u~v} g_u).**
Each term depends only on the covariance on the star of v. There is no induction, no potential and no lost edge.
**Values** (`locmax.py`, `locR.py`, `srgs.py`, `locS.py`): the constant obtained when alpha is replaced by E|I| [N]:
| graph (with cliques K_c) | true alpha | E of the set | constant from E | from alpha |
|---|---|---|---|---|
| GQ(2,4), c = 9 | 6 | 5.25 | 1.574 | 1.600 |
| Higman-Sims, c = 20 | 22 | 10.1 | 1.572 | 1.642 |
| GQ(3,9), c = 28 | 16 | 9.3 | 1.582 | 1.615 |
| M22; (162,56); McL; Gewirtz | | | 1.595; 1.605; 1.629; 1.653 | |
| K_{c,c} + matchings, c = 20, q = 1 / q = 8 | 10 | | 1.643 / 1.765 | 1.765 |
Annealing for 3 minutes (`anneal.py`, 8 to 27 vertices, c = 3..9): lowest 1.828. This search is weak: it does not even find Clebsch.
All 1370 cases with n <= 7, c = 3..6: at least 1.914. 400 random graphs on 8 to 18 vertices: at least 1.967. **Nothing below 1.571 was seen**, against 1.4737 for the best certificate now in hand.
**The tool.** Mulgund (September 2026) proves that the maximum of n Gaussians with unit variances is stochastically at most that of the regular simplex vector, at every threshold. Jin, Li, Tan and Wang (November 2026) prove the stronger spherical cap conjecture. Harangi and Virag had stated it in 2013 for exactly this use.
Consequence at a star with equal data [P from the theorem]: P >= E F_d(tau B), tau^2 = (mu+t)/(mu-t), F_d the distribution function of the simplex maximum, B standard normal. This gives 4.99 at GQ(2,4), 4.26 at Clebsch, 2 at C_5 and 1 at K_3 (exact at the last two).
Extra gain [P]: if N(v) has no edges and p >= 0 on N(v), the residual covariance is >= kappa J with kappa = (1-t)^2/nu - t^2/mu when the star data are equal, so a common Gaussian can be split off first.
On homogeneous states this gives 1.71, 1.65, 1.59, 1.56, 1.55, 1.52, 1.48 at c = 3, 4, 6, 9, 12, 20, 40 (`starq2.py`) [N, grid].
**Why it is not blocked.** It is not a deletion argument. Its own ceiling is 1.572 (Higman-Sims). One round of greedy completion in the order of g gives 5.57 at GQ(2,4), which is 1.585. So **alone it cannot give 8/5**.
**Weak points.** (1) Unequal thresholds on a star: the simplex comparison is false there (Mulgund, Remark 2.2 of the July paper). The proof there (exponential tilts and a centred product inequality for log-concave functions) may still give a formula. (2) For vertex-transitive graphs the formula in lambda_min alone is false (Jin et al., Prop. 4.11).
(3) With q = 1 and c -> infinity the homogeneous bound decays (1.35 at c = 1000), so q must grow or small eigenvalues must be damped. (4) K_c with P = -I has M = 0: add a small independent noise, which gives exactly 1.
**Sources.** Harangi-Virag https://arxiv.org/abs/1308.5173 ; Mulgund https://arxiv.org/abs/2609.28452 and https://arxiv.org/abs/2607.14087 ; Jin et al. https://arxiv.org/abs/2612.06442 ; Milman https://arxiv.org/abs/2501.11018 (abstract) for the product inequality.
**First cheap experiment.** Minimise 2Phi/(n - E|I| + (c-1)g_H/c) by a longer annealing, validated on Clebsch and GQ(2,4), over graphs on 12 to 40 vertices, taking the best q in {1,2,4,8}. If something falls below 1.45, drop it.
**Second.** Regular graphs of degree c+1: insert the star bound in Theorem K and see whether 1.4699 improves.
**Partial result.** For disjoint unions of arc-transitive graphs and cliques the simplex bound is already a theorem, so a constant above 1.4699 there is a finite calculation. This is the fastest route to something provable and new.

## 4. Deleting N[I] with two or three centres
**Inequality.** ALT A29: Phi(H) >= Phi(H-N[I]) + sum_{N[I]} mu + tr(xi Q^-1 xi^T), Q >= M[I], N[I]; tau drops by at most |N(I)|. Average over independent pairs with a common neighbour, and possibly triples.
**Tests** [N] (`potmip.py --rediag`, P = I, c = 9, so M'N' = 0 is restored at each step and all existing lemmas stay valid): one centre .785; **two centres .795 (1.59), not .80; three centres .80.** With the pair kept and psi(e) only, two centres already pass at .80, also averaged and also on all graphs with <= 7 vertices.
On GQ(2,4) and Clebsch a pair deletion is lossless and tau drops by exactly |N(I)|. At Petersen it leaves P_3 and loses .0144; three or four centres avoid this.
**Why it is not blocked.** The proof of A9 uses |I| = 1.
**Weak point.** The averaged step is no longer a sum over edges. It involves M_vw for the two centres and the codegree, so the certificate lives on paths u-v-w (9 or more real variables). A decoupling lemma is the real work.
**Sources.** ALT A29; two-vector lemma in PLANS section 2. In the literature I found only |I| = 1 (Kumar-Pragada, Samanta et al. https://arxiv.org/abs/2610.24146).
**First cheap experiment.** For c = 9 and general P, compute the averaged pair step on true matrices for the 86 graphs of `avgfam.py` at a = .76 and .78 with the best linear psi. If it is negative on regular graphs of girth 5, drop it.
**Partial result.** a > .785 at c = 9, with the present tools and a larger certificate.

## 5. The cube inequality after conditioning: 3-point and 4-point bounds
**Idea.** (S3) is 1^T (M o M o M) 1 >= 0. At GQ(2,4) it is an equality (64 - 80 + 16 = 0), and this is the equality in a Krein condition. By Cameron-Goethals-Seidel such graphs have strongly regular subconstituents, which is why the chain GQ -> Clebsch -> Petersen loses nothing.
So also use the cube of the *conditioned* matrix, for every v:
   **sum_{u,w not in N[v]} omega_u omega_w ( M_uw - M_uv M_wv/D_v )^3 >= 0,**  with equality at GQ(2,4) again, because Clebsch is an equality case of Theorem K. The next level (Petersen) is not tight (1.44 against 1.68).
Also available: the fourth-moment inequality, which needs the rank of M and is tight at GQ(2,4) because the 27 vectors form a tight 4-design [P: 1.6875 = 1.6875].
**Transfer.** Liao and Yu write k-point bounds with counts of k-vertex subgraphs as the only variables and exclude strongly regular graphs that pass the Krein conditions. Our problem for regular H of degree c+1 or c+2 has this form: variables = densities of small rooted subgraphs together with entries of M; objective = alpha through a greedy or approach 3 bound.
Cohn, de Laat and Leijenhorst give a two-line trace argument of this kind (their Theorem 1.3), a model for a hand proof.
**Why it is not blocked.** It adds global constraints; it is not a deletion scheme. But it only bounds S from below. A lower bound on alpha must come from elsewhere.
**First cheap experiment.** For (N,k) in the 25 pairs of UPPER 4b, solve the 4-point count SDP with inner products from delta = 2. Each infeasible pair is removed at once.
**Partial result.** Removing the 25 pairs; a stability version of Theorem K for delta = 1; possibly 8/5 for unions of regular graphs whose second eigenvalue is at most k-c.
**Sources.** https://arxiv.org/abs/2609.37901 ; https://arxiv.org/abs/2403.16874 ; https://arxiv.org/abs/1812.06045 (abstract) ; Balla https://arxiv.org/abs/2110.15842 ; Cameron-Goethals-Seidel https://doi.org/10.1016/0021-8693(78)90220-x (not read, statement from memory).

## 6. The best cap
**Idea.** By F1 the right direction g gives alpha exactly on every tight example; a random g gives only 5.25 of 6. For a vector h in the range of M put f = h^+ and use the weighted Caro-Wei bound
   **alpha >= sum_v f_v / ((I+A)f)_v .**
At GQ(2,4) with g a root of E6 this is exactly 6. Choose h as a maximiser of a functional such as sum_v (h_v^+)^2 - eps h^T A h^+, and use first and second order conditions. Since (P-A)h = X h, the neighbour sum is (A h^+)_v = (A h^-)_v + p_v h_v - (Xh)_v, which ties it to the spectrum.
**Test.** Connected graphs on <= 7 vertices, c = 3..6, need > 0: the largest cap set equals alpha in 31 of 33 cases and always exceeds the need (`caps.py`) [N].
**Why it is not blocked.** No deletion, no average; equality is possible on all tight examples.
**Weak point.** No candidate functional is known. The maximum has to be compared with a trace, and averaging over g is what makes that easy in approach 3. Disjoint unions need one direction per component.
**Sources.** Bounds of the form alpha(I+A)-J copositive (Motzkin-Straus): de Klerk-Pasechnik (abstract). E[f f^T] is completely positive, which is what is needed; M o M is only doubly nonnegative (see dead ends).
**First cheap experiment.** For GQ(2,4), Clebsch, GQ(3,9), Higman-Sims and 200 random graphs, maximise the Caro-Wei sum over h by gradient ascent and compare with the need. If local maxima at GQ(2,4) often give 5, the variational proof is unlikely.
**Partial result.** Probably none before the main step. High risk.

## 7. Clique packing against local sparsity
**Idea.** By F3, pinching to cliques is lossless for Phi at GQ(2,4). In general Phi(H,P) >= sum_i y_i Phi(K_i, P) for any fractional clique partition y (Abiad et al., Lemma 3.3, extended to a diagonal P by convexity [P]). If H has many triangles this is large; if it has few, alpha is large by Shearer-type bounds with sparse neighbourhoods.
**Inequality.** For regular H of degree c+1: max{ packing bound } >= a(1 - alpha/N) + b, with alpha/N bounded below by the number of triangles per vertex.
**Test on the examples.** GQ(2,4): energy side exact, but the sparse-neighbourhood bounds are far from 6 at degree 10 (Caro-Wei gives 27/11). Clebsch: triangle-free, edges give 16 against the true 20. So it is not tight and cannot give 8/5 by itself. It could give a range of triangle densities where 8/5 holds.
**Sources.** https://arxiv.org/abs/2509.05814 ; https://arxiv.org/abs/2609.04654 .
**First cheap experiment.** For 10-regular graphs with T triangles at each vertex, c = 9, compute the best known bounds of both sides as functions of T. If the gap covers all T in 0..20, drop it.

## Suggested order of work
Approach 3, first experiment (an hour) and the arc-transitive case; approach 2, violation search (an hour); approach 1, the general-P test (a day). Approach 4 is the fallback for 1 because it keeps all existing lemmas. Approaches 1 and 2 are the only ones here that can reach 8/5 for all graphs without a new idea for alpha.

---
# (b) Annotated bibliography
Status: F = read in full text; R = relevant pages read; A = abstract or search record only; M = from memory, not checked.

**Energy and independence number**
* F Kumar, Pragada, Energy and independence number, https://arxiv.org/abs/2607.19817 . Averaged deletion of N[v]; the SDP (min tr M over M >= 0, M >= A) accepts any pair, the basis of approach 1.
* F Mojallal, Extremal graphs for the energy-independence inequality, https://arxiv.org/abs/2608.04367 . Equality passes to every H-N[v]; extremal graphs are well-covered. GQ(2,4) shares the first property but not equality for ||A||_*.
* F Abiad, Coutinho, Juliano, Reijnders, https://arxiv.org/abs/2509.05814 . SDP duality; pinching Lemmas 3.2 and 3.3; a Schur product argument that replaces alpha by Schrijver's theta for highly regular graphs.
* F Liu, Tang, Zhang, square-energy conjecture, https://arxiv.org/abs/2607.18031 . Relax M o M to the doubly nonnegative cone, fold non-edges onto the diagonal, average over vertex deletions combined with a second flat estimate. The two-estimate trick is worth copying.
* A Samanta, Deepshikha, Das, https://arxiv.org/abs/2610.24146 . Signed graphs, same method.

**Gaussian fields and geometry**
* R Harangi, Virag, https://arxiv.org/abs/1308.5173 . Local maxima of random eigenvectors; formula for cubic transitive graphs; the cap conjecture (their 2.13).
* R Mulgund, https://arxiv.org/abs/2609.28452 . Simplex domination at every threshold; corollary for arc-transitive graphs of every degree. States a Lean formalisation (not checked by me).
* R Mulgund, https://arxiv.org/abs/2607.14087 . The version with R >= J/m; Remark 2.2 (false for unequal thresholds); tilting proof.
* R Jin, Li, Tan, Wang, https://arxiv.org/abs/2612.06442 . Spherical cap conjecture; counterexample for vertex-transitive graphs.
* F Balla, Janzer, Sudakov, https://arxiv.org/abs/2305.18252 . MaxCut from theta by hyperplane rounding; shows how a vector solution is turned into a bound, but with the factor 1/pi.
* A Milman, https://arxiv.org/abs/2501.11018 ; A Bafna et al. 2025 (independent sets on expanders) and Narang et al. 2026 (Gaussian certificates in colouring), seen through Consensus.
These are recent preprints. I did not check their proofs.

**Tight example, designs, k-point bounds**
* R Cohn, de Laat, Leijenhorst, https://arxiv.org/abs/2403.16874 . Three-point bound in full; trace-of-cube proof for triangle-free strongly regular graphs.
* R Liao, Yu, https://arxiv.org/abs/2609.37901 . Krein conditions are the degree-3 Gegenbauer inequalities; k-point bounds in subgraph counts; exact dual certificates.
* A de Laat, Machado, de Oliveira Filho, Vallentin, https://arxiv.org/abs/1812.06045 .
* M Cameron, Goethals, Seidel 1978, https://doi.org/10.1016/0021-8693(78)90220-x . Record checked, paper not read.

**Schur products and second eigenvalue**
* R Balla, https://arxiv.org/abs/2110.15842 . Theorem 1.15 with equality at equiangular systems; the proof keeps an extra vector Z orthogonal to the projections, which strengthens the plain Schur argument and may do the same for (S3).
* R Jin, Milojevic, Tomon, Zhang, https://arxiv.org/abs/2509.03490 . Lemma 6.3: 4n S_{T^2/2n} >= S_T^2 under a bound on lambda_n. Constants too weak at c = 9.
* R Raty, Sudakov, Tomon, https://arxiv.org/abs/2311.02070 . Test matrices Y o (I - A/t + E). Orders of magnitude only.
* F Janzer, Tomon, Yip, https://arxiv.org/abs/2609.37961 . If every large principal submatrix has a large top eigenvalue, a +-1 vector does nearly as well. Elegant, but for MaxCut.

**Local methods**
* R Davies, https://arxiv.org/abs/2609.04654 . Weighted induction with drift; appendix B gives the process view.
* R Davies, Sandhu, Seo, Tan, https://arxiv.org/abs/2605.05149 . Local occupancy with fugacity below 1/Delta.
* A Kelly, Postle, https://arxiv.org/abs/1811.11806 ; A Martinsson, Steiner, https://doi.org/10.1017/fms.2025.10112 (described in Davies).

**Eigenvalue sums**
* F Kothari, Tudose, On Brouwer's Laplacian conjecture, https://arxiv.org/abs/2606.12197 . Brouwer's conjecture from a nuclear norm bound for centred split graphs. Upper bounds on eigenvalue sums; see dead ends.
* A de Klerk, Pasechnik 2002, copositive formulation of alpha, seen through Consensus.

**Coverage.** alphaXiv (about 12 searches), OpenAlex (4 batches of 10 phrasings, one citation list), Consensus (2 searches, one more was refused by its rate limit), SciSpace (1), web (1). For Lieb-Thirring, Fermi projections, interlacing families and flag algebras the keyword searches returned nothing usable, and I did not go deeper. Nikiforov and Koolen-Moulton were not read. MathSciNet and zbMATH were not reached. Only short general queries were sent out.

---
# (c) Dead ends
1. **State-dependent psi with re-diagonalisation.** Fails at a = .79 like the old potential [N]. The memory is essential.
2. **Theta-type and doubly nonnegative relaxations for alpha.** Lovasz, Schrijver and Hoffman bound alpha from above. A valid inequality for all doubly nonnegative matrices bounds a theta-like number instead of alpha, and GQ(2,4) has Hoffman bound 9 against alpha = 6. One needs completely positive matrices.
3. **Purely spectral bounds.** Already excluded in FOR_ALT section 3; the literature gave nothing that changes this.
4. **Hyperplane rounding (half-spaces) and Grothendieck.** They lose a constant factor or log n. Only narrow caps or local maxima are close to tight.
5. **Hard-core occupancy at small fugacity.** It needs fugacity below 1/Delta, while GQ(2,4) needs independent sets of maximum size. At infinite fugacity the known general bound is Caro-Wei, 27/11.
6. **Brouwer, Grone-Merris-Bai, Ky Fan.** These bound eigenvalue sums from above by degrees. We need a lower bound that sees independent sets. The routing argument over level cuts did not transfer.
7. **Asymptotic Schur product results.** The constants are unspecified or 1/4, useless at c = 9. They could matter for making c_0 in the 12/7 theorem smaller, which I did not pursue.
8. **Simplex bound with the formula in lambda_min for all regular graphs.** False for vertex-transitive graphs of degree 33 (Jin et al.). The star event itself is still valid; only the comparison fails.
9. **Simplex bound with q = 1 for large c.** The homogeneous estimate falls to 1.26 at c = 10^5 [N].
10. **An early version of my own test** (`potlp.py`, `potlp2.py`, `potlp3.py`) reported success too easily, because some graphs reached by a step were not themselves checked. Use only `potmip.py` with `--nopeel`. If vertex peeling is allowed as a free move, even psi(e) passes at .80 on a small catalogue, so tests with peeling say little.

# Files in /home/claude/lit16
NOTES.md (log); lib16.py, chain.py (F2); potmip.py (approaches 1, 4: `potmip.py a mode maxI nmax Lip DESC seconds [--nopeel --rediag --avg]`); localdem.py, ld2.py (LD); locmax.py, locR.py, locS.py, srgs.py, starq.py, starq2.py (approach 3); caps.py (F1); anneal.py (short searches for 2 and 3).
All numerics are floating point.
