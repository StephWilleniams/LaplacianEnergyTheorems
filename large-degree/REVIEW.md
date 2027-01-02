STATUS: complete, 2026-12-30. Referee report on /home/claude/p4/PROOF_P4.md.
Method: every line re-derived by hand before reading NOTES.md; own scripts r1_lemmaB.py, r2_noise.py, r3_families.py (floating point; evidence only).

# Verdict
No gap found. Theorem 1 and its Corollary are correct as stated. Only cosmetic corrections (end). Two additions: QE is sharp too, and a much simpler base lemma already gives >= 3/2.

| Statement | Verdict |
|---|---|
| (L1)-(L3) | correct |
| Lemma B, incl. 1.1 reduction, 1.2 step, Lemma S, all cases of 1.3 | correct |
| 2.1-2.8 set-up, hubs, cut K, good vertices | correct |
| Lemma 3 | correct |
| Lemma 4, Corollary 4' | correct |
| Lemma 5 (claim with noise, blow-up, rounding, minimax) | correct |
| Section 6 combination, (2.4) | correct |
| Section 7 parameters | correct, no circularity |
| Upper-bound family | correct |

# 1. Lemma B
* Two forms: tr N = tr M - tr P turns R into N/6 + (7/3)tr M - 2 tr P; same as tr M >= (3/7)tau + (6/7)tr P - N/14.
* 1.1: gain k/6 + p/3 + (2e-p)/3 = k/6 + 2e/3; p cancels, so P is arbitrary. J/7 <= I needs exactly k <= 7, and N[v] u N[v'] has <= 3+3+1 = 7. (a)-(e) re-derived.
* 1.2: D > 0 since M_uv - N_uv = -1 on an edge. (MN)_vv = 0 gives |xi|^2. Both cases mu_v >= nu_v, nu_v > mu_v give >= D/3. 7/3 is lowered to 2 only against |xi|^2 >= 0. S' may be empty or reducible: harmless, the induction is over all graphs.
* Lemma S: identity sum_pairs zz'(t-t')^2 + (z.t)^2 = Z sum z t^2; sign M_uu' - N_uu' = -S_uu' <= 0 is the right way round.
* Vertices with nu_u >= D, t_u < 0: contribute >= 7/6 in both (T0) and (T2); they are outside the star, so nothing is used twice. A low w with t_w < 0 stays in B' and its bound holds for all real t.
* E2 rechecked at the ends and for concavity (coefficient of q^2 is g1 - 1 < 0).
* Four neighbours with a low one: weights 25/108, 20/27, 5/6, right side 35/36, 7/6; remainders 11/108, 34/27, 7/6; minima 13/12 and 218/225; total -19/6 + 3.99/D + (23/36)D, 3059/300 = 10.197 > 361/36 = 10.028. Correct; this is the tightest case (margin .0266 in T by my grid).
* d'>=5: 23d'^2 - 134d' + 143 = 48 at 5, increasing.
* Numerics: all 1252 graphs on <= 7 vertices, minimised over P: min slack 0 (rounding). 30+ named/random graphs. Adversarial descent on T at the prescribed vertex of irreducible graphs: min 1.08.

# 2. Set-up and K
* (2.1) is where "tau much smaller than n" is excluded: if tau is small then Phi >= (6/7)tau already. Isolated vertices, stars, very irregular sequences are all covered by it.
* (2.3): the hub term w^+ - a w is >= 0 for either sign, so LE and QE are both covered.
* Pigeonhole: J >= 2/om disjoint intervals against sum|lambda| <= 2n. K depends on G, but every later use needs only 1/om <= K <= eta^5 c/16, where both ends are independent of G. Harmless.
* X' keeps the original w_u = d_u - c but A restricted to V': the proof uses d'_u only for |X'e_u| >= sqrt(d'_u). Consistent. Hubs, (g1)-(g3), (2.8) re-derived with their constants.

# 3. Lemma 3
X_b[I] = W[I] - A[I] - X_s[I]. Diagonal entries: |w_u| = |mu_u - nu_u| <= C by (g1), so large degrees are not an issue on V0 (hubs are gone and low-degree exceptions are counted). A principal submatrix does not raise rank. "Large part" always means the compression of the fixed X_b, never a new spectral cut. Sum of the three terms <= eta^4/(4B^2), giving kap.

# 4. Lemma 4
* PSD after update uses only M_uu, N_uu <= C1; R_+, R_- keep M - N = X_b[S'] exactly.
* psi <= B: s_w = y_w + sum(R_+)_ww - M_ww, and the bound is taken before the new R_+ is added. Holds also for vertices about to be discarded, so a discard costs <= B.
* Trace budget and rM <= 4 sqrt(q) n: correct (the contradiction case rM > 2n closes).
* (4.2): current M, N, S are used, after discarding. Signs of the cube terms are right; exceptional neighbours cost <= 2C1^3 B each. The bracket constant is exactly 256/128 - 2 = 0.
* Termination: each step removes a vertex.
* My runs with moderate parameters confirm the algebra, PSD, trace and s-bounds. (4.2) itself needs the astronomically large degrees of section 7, so it was tested only as the cube inequality with actual exceptional counts (120 dense graphs, no violation).

# 5. Lemma 5
Blow-up has zero entries between copies in both A~ and E~, so no loops arise; the diagonal corrections (x-y)^+, (y-x)^+ make both diagonals equal h. h > 0 is justified. Claim re-derived in both ranges h >= 1/4, h < 1/4; r is far below 1/64. F is finite and contains the empty set, the game is bilinear on compact sets, so minimax is elementary. Rounding error 1/R + (5/2)eta <= 4 eta. Tests: 3964 noisy steps, 400 full blow-up runs, no violation.

# 6. Combination
Lemma B is applied for each fixed I, everything is linear in the indicator of I, so only the marginals matter. Thinning gives rho' = min(rho, r). pi and sig enter with 1 - 2r, once. For 1 - 2r < 0 the loss is <= eta^2 C = eta. Total 5 + 3 + 10/3 + small <= 12. Errors are in n, and n <= 2(1+1/c)tau turns 156/7 into < 46.

# 7. Constants
Order: eta -> C, C1, Lam, B, delta, eta1, om, J, c0; then G; then K. No circularity. All conditions rechecked in logarithms for 1/eta = 10, 20, 50, 215, 1000, 1600. 12/7 - 46/215 = 1.50033. The bound is positive only for 1/eta >= 27 and exceeds 3/2 only for 1/eta >= 215.

# 8. Matching family
s even, H = K_{s,s} + perfect matchings, plus 2K_s: n = 4s, mean degree exactly s. H contributes |-s|+|s|+2s = 4s, each K_s contributes s; LE = 6s. tau = 3s/2 + 2(s-1) = 7s/2 - 2. Ratio 12s/(7s-4) -> 12/7 from above. Legitimate, simple, mean degree -> infinity. It is disconnected; adding two joining edges changes LE by O(1), so connected examples exist (s = 60: 365.8 against 360).
**Addition: QE is sharp too.** H (degree s+1) with two copies of K_{s+4} (degree s+3): mean degree s+2+2/(s+2), QE = 6s + O(1), tau = 7s/2 + 6, ratio -> 12/7 (1.7398 at s = 60). PROOF_P4 states sharpness only for LE.

# 9. Robustness: >= 3/2 without the delicate cases of Lemma B
**Lemma B_theta, theta = .31:** tau(S) <= sum(theta + 2 theta mu_u + 2 nu_u) for all S and all real diagonal P.
Proof. Induct on N. Isolated vertices are removed at once (gain theta >= 0). Take v of least D over ALL vertices; no reductions. As in 1.2, T >= theta + 2 theta D + sum_B f_u, f_u = 2 theta mu + 2 nu + 2t(1-t)/D - (1-theta) (the coefficient of |xi|^2/D is 2+2theta >= 2).
 Y (nu_u >= D, t_u < 0): f_u >= 2 - (1-theta) > 0. Let d' be the number of other neighbours.
 d' >= 2: uniform star, g1 = 2theta - 1/d' >= 0, g2 = 1/d', g1 + g2 = .62 >= 1/3. Type mu: >= g1 D + 1/D - .69 >= 2 sqrt(.12) - .69 > 0 (.6928). Type nu: >= 1 - .69 by E1, E2.
 d' = 1: f_u + (1-theta) >= (2 theta t^2 + 2 - 2t)/D >= .387/D, and .387/D + .62 D >= .97 > .38. d' = 0: clear. QED
Sections 2-6 run unchanged with 1/6 -> theta, a = 1/(1+theta); the pointwise bound becomes theta(2h-1) >= -theta eta^2. Result: LE, QE >= (2/1.31 - 41 eta)tau = (1.5267 - 41 eta)tau, so >= (3/2)tau for all c >= c0(1/1600).
So the 3/2 conclusion does not depend on 1.1, on low vertices, or on the case d' = 4. It does depend on Lemmas 3, 4, 5; I have no substitute for those.

# 10. Clean statement
For every integer k >= 10, eta = 1/k, B = exp(256(k+1)^3 k^3), L = 288 B^4 k^14, c0 = 16 k^5 L^ceil(2L): every finite simple graph with mean degree c >= c0 has LE, QE >= (12/7 - 46/k) tau. Hence liminf_{c->inf} inf LE/tau = 12/7, and the same for QE by section 8. In particular LE, QE >= (3/2)tau once c >= c0 with k = 215. This says nothing at practical mean degrees, and does not decide whether LE >= (12/7)tau for all large c.

# 11. Corrections (cosmetic)
1. Symbols reused: J (all-ones / number of intervals), S (graph / active set), M,N (sections 1, 2, 4, 5), W (matrix / W_u), w (low vertex / (1-t)^2 / index), R (R(S,P) / 1/eta / R_+-).
2. 1.3, d' >= 5, g* >= 0: say that without w the bound is 1/6 + D/3 > 0.
3. The case minimum uses g* < 0 also for type nu vertices because their g_u > 0 > g*; say so.
4. Lemma 4: say explicitly that a vertex discarded at a step is counted with its updated psi <= B.
5. State that the infimum is over graphs with tau > 0.

# 12. Literature
Brief search only (arXiv 2507.00798, 2610.24146, 2605.22730 and search listings): nothing on LE against tau for large mean degree, and no 12/7. Absence in a brief search is not proof of novelty.

# 13. Not checked
* No formal (Lean) check; no exact-arithmetic numerics.
* The full theorem cannot be tested: c0 is far beyond any computable graph. On my 14 multi-scale families (stars, unbalanced K_{a,b}, rook, windmill, line graphs, unions, sparse-dense joins) LE and QE exceed (12/7)tau, so (2.1), which is under the hypothesis Phi < (6/7)tau, was exercised only by hand; (2.3) held on all.
* The author's scripts were not rerun or read. ALT.md was used only for A1.
