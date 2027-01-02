# Novelty and significance check, 30 December 2026

"No earlier version found" means exactly that. It is not a claim that a result is new.

## 1. Bottom line
* No earlier version found of any lower bound c*tau (c>0) for LE or QE over all graphs, or of ||A-W||_* >= (4/3)tau + (1/3)tr W.
* The proof strategy is NOT new. It is Kumar-Pragada's: delete N[v], Schur complement, induct. The averaging version
  (all-graphs, bounded-degree) is even closer to them: they also average over all v and reduce to one inequality per edge.
  The paper lists averaging and edge-splitting as differences from its own Theorem 1 without saying that this is Kumar-Pragada's structure. Fix this.
* Two special cases follow from old results: bipartite graphs and regular graphs (section 3).
* Good specialist paper (linear algebra / graph spectra level), not a major result. Theorem 1 and the 12/7 limit carry it.

## 2. Result by result
### (1) ||A-W||_* >= (4/3)tau + (1/3)tr W
Status: no earlier version found.
Closest: Kumar-Pragada https://arxiv.org/abs/2607.19817 (E >= 2tau; W=0 only, where it is stronger than (1)). Read in full.
Samanta-Deepshikha-Das https://arxiv.org/abs/2610.24146: 2tau for signed graphs, zero diagonal. Relevant pages read.
Abiad et al. https://arxiv.org/abs/2509.05814 Lemma 3.2: a decomposition inequality for the energy of ANY symmetric matrix. No tau bound for nonzero
diagonal, but it means "only matrices with zero diagonal" in the introduction needs qualifying.
Unnoticed application: energy of graphs with self-loops, Gutman et al. 2022 https://doi.org/10.46793/match.87-3.645g, is ||A + I_S - (s/n)I||_*, trace zero.
So (1) gives E(G_S) >= (4/3)tau for every loop set S. The sharpness example (K_a + (a/2)K_2) is exactly a graph with TWO loops at each vertex of K_a
(checked numerically: ratio 1.342 at a=100). With single loops the same family gives 5/3, so 4/3 is not shown sharp there.
Bounds for E(G_S) found: in terms of n, m, number of loops, extreme eigenvalues, E(G); none in terms of tau found.
Techniques: PSD splitting, Schur complement, closed-neighbourhood deletion: standard since July 2026 in this problem. The choice of v minimising
max(M_vv,N_vv), and the three-bound averaging that closes the case p>=0, were not found elsewhere.
Significance: best result. Clean, sharp, equality case, one-page proof, Lean.
Referee: "Kumar-Pragada's method with a diagonal; why should W be arbitrary?" Answer with LE, QE, L-cI, A_alpha and self-loops.

### (2) LE >= (36/25)tau
Status: no earlier version found. Das-Mojallal-Gutman 2015 https://doi.org/10.1016/j.amc.2015.06.064 has tau only in UPPER bounds
(abstract read at https://ideas.repec.org/a/eee/apmaco/v268y2015icp83-92.html). Gutman et al. 2015 and Wang-Huang https://arxiv.org/abs/2010.03980: other parameters.
Techniques: K-P averaging + edge split; Schur cube (also Balla-Raty-Sudakov-Tomon use Schur squares); Bernstein/box certificates are standard in computer-assisted proof.
Significance: modest. Not sharp, method stalls near 1.45, gap to 8/5 remains. Improving 1.44 to 1.46 changes nothing. Reaching 8/5 would change a lot.
Referee: "Why publish a non-sharp constant with 1725 boxes?"

### (3) best constant -> 12/7
Status: no earlier version found. Exact asymptotic, by hand, both LE and QE. Dense/sparse splitting and random subsets are standard tools; the combination not found.
Significance: second best; the only exact statement about LE itself over a broad class. Should be proved in the paper, not in a repository file.
Referee: "c_0 is astronomically large; and please include the proof."

### (4) bounded average / maximum degree
Status: no earlier version found. Delta=2 is a finite computation about paths and cycles. The table is one method at eleven parameter values.
Significance: low. Keep planar >= 3/2, and Delta<=3 >= 11/6, in a remark or short section.

### (5) classes
* Split, threshold/trivially perfect >= 2: no earlier version found for LE. Adjacency analogue: Samanta https://arxiv.org/abs/2507.00798 (bipartite, split, threshold, cycle-clique).
  For perfect graphs the adjacency bound goes back to Hoffman 1970 (as Abiad et al. explain).
* Bipartite: ALREADY FOLLOWS. So-Robbiano-Abreu-Gutman (LAA 432, 2010) proved LE >= E for bipartite graphs (as reported in https://arxiv.org/abs/0906.4636), and
  E >= 2*matching = 2tau there. So only the non-bipartite unicyclic graphs are new content in the unicyclic result.
* Cographs 12/7 sharp: no earlier version found. Survey https://consensus.app/papers/details/w:63de094d-e97c-41bd-ae9a-0c9fd34f801f/ (abstract) and
  Helmberg-Trevisan https://arxiv.org/abs/1604.07867 (maximum LE, cographs included) do not have it, from their abstracts.
* Triangle-free 8/5: no earlier version found; not sharp; computer-assisted. Filler.
* Chordal "just fails": curiosity, one sentence.

### (6) counterexamples and 8/5
Status: the conjecture was refuted in public first by Ke, https://doi.org/10.5281/zenodo.25621230 (24-25 Dec 2026): n=20 for LE, n=19 signless, unbounded shortfall.
18 and 13 improve his orders, by the public record found. K_{6,6}+2 edges joined to K_6 is the smaller sibling of Ke's K_{4,4,4}+3 edges joined to K_8.
OpenAlex carries the record under a title saying "Minimal-Order"; the paper cites "small-order". Check the current version before posting.
MISSING CONTEXT: Gutman et al. (MATCH 59, 2008) conjectured E <= LE; refuted by Stevanovic-Stankovic-Milosevic (MATCH 61, 2009, 395-401) and Liu-Liu (same volume, 403-406).
Since E >= 2tau, every graph with LE < 2tau also has E > LE. So N2b fails only inside a class of graphs known since 2009. Checked: 18-vertex graph has E=26.36, LE=23.61.
Later families with E > LE: Ganie-Pirzada-Baskoro, EJGTA 3 (2015), https://doi.org/10.5614/ejgta.2015.3.1.10 .
Significance: low alone, since the conjecture was machine-made, one month old and already refuted. The GQ(2,4) example with ratio exactly 8/5 is the interesting one.

### (7) regular graphs and (Y2+)
Theorem K: one-eigenvalue case is Balla, now published: Adv. Math. 482 (2025) 110620, https://doi.org/10.1016/j.aim.2025.110620 (Thm 1.15 in arXiv v4). Identity confirmed symbolically.
Several eigenvalues above delta: no earlier version found. Looked in Balla v4, Balla-Raty-Sudakov-Tomon https://arxiv.org/abs/2311.07629 (Schur square, lambda_2 only),
Janzer-Tomon-Yip https://arxiv.org/abs/2609.37961 (Sept 2026, same). Balla's proof is matrix projection, not Schur cube.
The people who would care are this group, not the graph-energy readers. Possible separate short note; in this paper it distracts.
Yip https://arxiv.org/abs/2610.01657 (Oct 2026; relevant pages read) studies S_T, the sum of eigenvalues >= T, by Schur products, following Jin-Milojevic-Tomon-Zhang
https://arxiv.org/abs/2509.03490 (Lemma 6.3, as quoted by Yip). Those are recursive inequalities with unspecified constants, assuming a small least eigenvalue; different from Theorem K,
but "Schur product controls sums of large eigenvalues" is now an established idea and both must be cited. NOT read: 2509.03490 itself, Xu-Zhou 2610.02681, Raty-Sudakov-Tomon 2311.02070.
(Y2+): PSD of a principal submatrix tested on (1,z), plus z^T A z >= 0 and Cauchy-Schwarz. Elementary lemma; do not advertise as a result.

LE + QE >= 2E >= 4tau: one-line Ky Fan argument of the kind used throughout this literature. Exact statement not found, but Abreu et al. 2011 and
Das-Mojallal MATCH 74 (2015) 359-366 ("Relation between energy and (signless) Laplacian energy") could not be read and are the likely places. Call it an observation.

## 3. Claims in the introduction to fix
1. Credit averaging + edge reduction in Theorem 36/25 to Kumar-Pragada.
2. Add E <= LE conjecture and its refutations, and So et al. for bipartite.
3. Fajtlowicz citation: Kumar-Pragada and Samanta et al. cite "On conjectures of Graffiti II" (Congr. Numer. 60, 1987, 189-197) and Aouchiche-Hansen Conjecture 543
   (LAA 432, 2010, https://doi.org/10.1016/j.laa.2009.06.015). The paper cites the 1988 Discrete Math. paper. I could not open either; follow the survey.
4. Qualify "only for matrices with zero diagonal" (Abiad et al. Lemma 3.2).
5. Ke's title/version; Balla's journal reference.
6. Kumar-Pragada is an unrefereed preprint; results that depend on it (LE+QE, regular graphs) should say so. Theorem 1 does not depend on it.
7. Cazenave: entry 40 is correct (v2 checked). "Several AI systems" there means two language models plus annealing.
8. Text says the disconnected minimum is 11 vertices, but only cites a check of connected graphs. A disconnected enumeration exists (notes/small-counterexamples.md); cite it.

## 4. Comparison with real papers
* Kumar-Pragada (8 pages): sharp 2tau for all graphs, 1980s named conjecture, two-page idea. Stronger in importance than this paper.
* Akbari-Kucukcifci-Saveh-Yazici, Discrete Math. 348 (2025) 114582: partial results towards the same conjecture. Theorem 1 + 12/7 compares well with this.
* Stevanovic-Stankovic-Milosevic, MATCH 61 (2009), 7 pages: counterexamples to a natural conjecture. Comparable to result (6), with a better motivated conjecture.
* Samanta-Deepshikha-Das, arXiv 2610.24146: adapts K-P's method and adds a full equality characterisation. Closest in type.

## 5. Venues
Mathematical level: Linear Algebra Appl.; Electronic J. Linear Algebra; Linear Multilinear Algebra; Discrete Math.; Electronic J. Combin. is a stretch, best with (1)+(3) only. Experimental Math. if the computation leads.
Lean part: Annals of Formalized Mathematics or ITP/CPP, only if more is formalised.
AI constraints: Elsevier (LAA, Discrete Math.) allows AI in methods with disclosure but calls AI-generated sections without real intellectual contribution inappropriate
(https://www.elsevier.com/en-us/about/policies-and-standards/generative-ai-policies-for-journals). LMS wants a human-readable proof even with formalisation
(https://www.lms.ac.uk/publications/policies/AI). arXiv can suspend for hallucinated references (https://cerncourier.com/a/arxivs-one-strike-rule-on-ai/).
Present draft, mostly Claude's text and never read by an expert, is not ready for these. Policies of the other journals not checked.

## 6. Lead / cut
Lead: Theorem 1 with sharp (lambda,kappa) region and equality; then 12/7 with full proof; then 8/5 example and conjecture; then 36/25 as "what computation adds".
Short: counterexamples; split/trivially perfect and cographs.
Cut or move: average-degree table; Delta=4 windows; triangle-free; few-cycle part (e); 500-copy chordal example; (Y2+); H_m family and regular-graph restrictions; process narrative (separate essay).

## 7. What was and was not searched
Searched: OpenAlex (title/abstract, 40+ phrasings), Consensus, SciSpace, alphaXiv, web search. Forward citations of Kumar-Pragada (6), Samanta 2025 (3), Akbari 2025 (4),
Wang-Ma 2017 (24), Abiad 2025 (5), Mojallal 2026 (3), Cazenave (13), Balla (25), Gutman-Zhou 2026 citations (all 71 by title); older Gutman-Zhou citations (560+) through a keyword filter (98 hits, first 50 titles read).
Not reached: MathSciNet (subscription); zbMATH (page fetch failed); Ke's Zenodo page and GitHub repository and Gebendorfer's PDF (fetch service limit; only OpenAlex abstract used for Ke);
Abreu et al. 2011, Das-Mojallal 2015 (abstract only), Akbari 2025, So et al. 2010, Stevanovic et al. 2009 full texts. Non-English literature not covered. OpenAlex lags by days, so work of the last week may be missing.
The proofs were not re-refereed here. check.py re-verifies four small examples, the self-loop example and the Balla identity.
