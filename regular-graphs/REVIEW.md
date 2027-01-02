# REVIEW9: referee report on /home/claude/upper/UPPER.md
Own code only (`thmK.py`, `gK.py`, `exact4.py`, `sec4.py`, `fam.py`, `certify.py`, `extra.py`). [E] = E(G) >= 2 tau(G), arXiv 2607.19817 Thm 1.2.
Notation as in UPPER.md: delta = k - c, s = tr(A - delta I)^+/N, a = alpha/N.

| result | verdict |
|---|---|
| Theorem K | CORRECT. Equality list incomplete (full classification in 1.2). The case lambda_2 = delta is KNOWN (Balla); see 1.3 |
| (T) | CORRECT |
| Prop. 3, 3a, 3b, 3c | CORRECT; [E] cited, used only for components of degree exactly c. One harmless rounding slip in 3c |
| 3d (windows) | computed on a grid in UPPER; now certified here, with slightly larger windows |
| 3e (1.4699) | grid only in UPPER, i.e. NOT proved there; PROVED here, given [E], by an exact certificate |
| Section 4, bounds (A),(B) | CORRECT |
| 4a (delta = 1) | CORRECT given the classification [C] |
| 4b (25 pairs) | CORRECT; identical list from independent code |
| H_m family | CORRECT for all m >= 2 |

## 1. Theorem K
### 1.1 Proof check
Every line verified by hand; identities also in sympy.
* Set-up: MF = 0 gives AF = F^2 + delta F. The diagonal of F^2 includes phi_u^2, and the u = v term accounts for it: (delta+phi)^3 - phi^3 - delta phi^2 = delta(delta+phi)(delta+2phi).
* Weights: w_u^2(delta+phi_u) = D is exactly what makes the diagonal total N D delta(delta+2s).
* Discarded terms: only non-adjacent pairs, each <= 0. Correct sign for f of either sign.
* Lemma. (i) f >= 1: RHS <= -2(1-s)^2 < 0 <= E. (ii) f < 0: both terms drop, and f = 0 is admissible. (iii) coefficient of S is D delta f(1-f)/(2P^2) + B/2 > 0;
  pq = P^2 - delta S + delta^2 <= (P-delta)^2. (iv),(v) correct; the constant is (11-3 sqrt13)/8 > 0. s = 0 and s = 1/2 cause no trouble (B >= 1 always). 1.2e7 adversarial samples: none negative.
* delta = 0: s(delta) is continuous and non-increasing, so the limit is legitimate. It says s(H,0) >= 1/2 for k >= 1, the known bound E(H) >= N.
* Disconnected H: connectivity is never used. Tested on 400 disjoint unions of up to 4 regular pieces (8858 (H,delta) cases).
* The "general form of (2)" for irregular graphs is also correct (2650 random cases).

### 1.2 Equality (UPPER lists six cases and gives no proof of completeness)
The six are exact, but there are more: C5 with delta = (sqrt5-1)/2; mK_2 for EVERY delta in [0,1]; and the infinite family GQ(q,q^2), (k,delta,s) = (q(q^2+1), q-1, 1/(q+1)).
**Proposition.** Let k >= 2, delta > 0, s <= 1/2. Equality holds in (K) iff H is a disjoint union of connected strongly regular graphs of one common order n, with eigenvalues k > delta > theta,
where s = (k-delta)/n and theta = -delta(delta+2s)/(1-2s) (equivalently, Krein parameter q^2_22 = 0 for the theta-eigenspace).
Proof. s = 1/2 is impossible (RHS > 0). The Lemma is strict unless p = q = f = s, so F_uv = s on edges and phi = s; then non-adjacent pairs force F_uv in {0,s}.
So F = s times a 0/1 PSD matrix with unit diagonal, i.e. an equivalence relation whose classes are unions of components. (s = 0 gives f = p = 0, k = delta^3 and delta >= k, hence k = 1.)
Each component has the eigenvalue k > delta, so rank F forces classes = components, each of order n = (k-delta)/s with a single eigenvalue above delta.
Equality also gives sum M_uv^3 = 0, i.e. sum_u x_u^{(x)3} = 0 for the Gram vectors x_u of each component, hence (M o M)M = 0. As MJ = 0 and M o M = s^2 J + (1-2s)A + (D^2-s^2)I, AM = theta M.
So A has eigenvalues k, delta, theta only. (delta must occur: otherwise the component is complete, which forces k = 1.) The converse reverses these steps. QED

### 1.3 Is it known? Partly, and this must be cited
* **I. Balla, "Equiangular lines via matrix projection", arXiv 2110.15842, Theorem 1.15 in v4 (1.16 in v5).** For k-regular G on n vertices with k - lambda_2 < n/2:
  2(k - (k-lambda_2)^2/n) <= lambda_2(lambda_2+1)(2 lambda_2+1)/(1 - 2(k-lambda_2)/n) - lambda_2(3 lambda_2+1).
  With delta = lambda_2, s = (k-lambda_2)/n this is ALGEBRAICALLY IDENTICAL to (K) (sympy: Balla times (1-2s)/2 = (K)). So the one-eigenvalue case of Theorem K, and the cubic inequality of section 4, are Balla's.
  Balla states equality "whenever" n = C(n-m(lambda_2)+1, 2) - 1 (pentagon, GQ(2,4), McLaughlin). That is only a sufficient condition; it misses Clebsch, Higman-Sims, GQ(3,9), McL(162).
* F. Ihringer, "Approximately strongly regular graphs", arXiv 2205.05792: Prop. 1.3 is a Krein-type inequality for all regular graphs in r = lambda_2 and the least eigenvalue; Prop. 2.1 allows several
  eigenvalues above a threshold r, but only for 1-walk-regular graphs, via Hadamard squares and a spectral-radius term. Different statement.
* Raty-Sudakov-Tomon, arXiv 2311.02070, and the note arXiv 2311.07629: Schur-product and trace arguments giving lambda_2 = Omega(k^{1/3}) etc., without exact constants or equality cases (read through summaries).
* I found no earlier version with tr(A - delta I)^+ for arbitrary delta and no hypothesis on lambda_2. That generalisation, and the equality classification 1.2, appear new. The search was brief, not exhaustive.

## 2. (T): correct
tr(A+b)^2(delta I-A) = N(delta k + delta b^2 - kt - 2bk), and (mu+b)^2 <= (k+b)^2 on (delta,k] for b >= 0. b = k(1-s)/(delta+s) >= 0 is where s <= 1 is used.

## 3. Unions of regular graphs
Prop. 3 is correct. Lemmas used: trace bound and alpha >= n/(deg+1) (degree < c; proved); [E] (degree = c; CITED, only E >= (8/5)tau needed); direct computation (degree > c; proved). (T) is used in 3a-3c, (K) in 3b and 3c only.
The proposition is really an equivalence: if H violates (U), then H plus the right number of K_c's (possibly after taking copies of H) has LE < (8/5)tau.
Exact thresholds (all k < 200, plus monotonicity of s_min in k for the tail):
* delta >= 4 trivial; delta = 3 as in the text (g(s) = -5 + 16/(3+s)).
* delta = 2: window exactly 11 <= k <= 78; largest threshold 3/20 at k = 22; k = 30 gives 13/112.
* delta = 1: largest threshold 0.2225670... at k = 9, then 2/9 at k = 10. Correction: s_min(30) = 0.423886 gives 0.220142, so "< .2201" should read "< .2202". Nothing depends on it.
**Theorem A (given [E]).** Let G be a disjoint union of regular graphs whose mean degree c >= 1 is an integer. If LE(G) < (8/5)tau(G), then G has a component H of degree c+1 with alpha(H)/|H| < 0.22257,
or of degree c+2 with 9 <= c <= 76 and alpha(H)/|H| < 3/20; and H satisfies delta/4 + delta/c + (5/4)s + a < 1. No component of degree >= c+3 can violate that inequality.
NOT established: LE >= (8/5)tau for such unions; anything restrictive for non-integer c beyond section 6; anything for irregular graphs. Section 7's "Never degree >= c+3" means "such a component is never the violating one", not "never present".

## 4. Second eigenvalue <= delta
* The cubic simplifies: (delta+x)^3 - delta(1-x)^3 - (delta+1)x^3 = delta(delta+1)(delta-1+3x). So  **N x(1-x)(1-2x) <= delta(delta+1)(delta-1+3x)**; for delta = 1 simply **N(1-x)(1-2x) <= 6**. (This is Balla's bound.)
* (A),(B): Schur complements, first step and greedy are correct. If the remaining set is larger than the guaranteed n, apply the test vector to an n-subset; the paper should say so.
* 4a, N <= 29: my enumeration (k >= 2, N >= k+1) is empty. N >= 30: every step checked. H-bar has least eigenvalue >= -2 since the non-principal eigenvalues of H are <= 1.
  Line graph case: k(1-3x) <= 1+x against 1-3x > 4/c. Join case: r = 0, r = 1 and cycles all give a > 1/8. All correct.
  [C] is needed only for connected regular complements on >= 30 vertices: least eigenvalue >= -2 implies line graph or cocktail party graph. I accept this as standard (also Brouwer-Cohen-Neumaier, Thm 3.12.2, cited from memory); not re-proved, book not opened.
* 4b: x in [1/10, 2/5] is right (x = 1/10 exactly at k = 7), and N <= 275 is certified on that interval. My code returns exactly the same 25 pairs and alpha ranges; "+1 kills 18, +2 kills 25" also confirmed.
  Combining Balla's bound on the least eigenvalue with the trace moments kills none of the 25.
**Theorem B (given [E], [C]).** In Theorem A, if the violating H also has second adjacency eigenvalue <= k - c, then k = c+2, (|H|,k) is one of the 25 pairs and alpha(H) is 11, 12 or 13 as listed.
(4a and 4b as statements about (U) do not use [E]; 4b does not use [C].)

## 5. H_m: correct for all m >= 2
Block computation checked for general m; multiplicities add to 6m+9. The alpha case analysis is complete. The detail left implicit: with one opposite fibre there are 4 free cells, holding at most 2 independent ones,
because a permutation disjoint from both an even and an odd one would have both parities. alpha = max(6, m+3).
LE = 20m+12 and tau = 11m+12 for m >= 3. Direct check for m = 2..7 (annihilating polynomial and power traces in integers, exact alpha): 56/33, 8/5, 23/14, 112/67, 22/13, 152/89.
"H_3 = GQ(2,4)" also follows from the spectrum 10, 1^20, (-5)^6 and the (cited) uniqueness of srg(27,10,1,5).

## 6. LE >= 1.4699 tau for all unions of regular graphs
UPPER.md (`regconst.py`): grid of step .01 in delta, floats, samples of k. That is a computation, not a proof. The gap is fixable; here is a proof.
**Theorem C (given [E]).** LE(G) >= 1.4699 tau(G) for every disjoint union G of regular graphs, any mean degree c.
Proof. Put lam = 1.4699.
 (1) *Reduction.* For each component let g = its degree excess sum, 2m - cn, and y = its part of LE - lam tau. As sum g = 0, LE >= lam tau follows if y >= 0 whenever g = 0 (true by [E]) and y_H/g_H + y_B/|g_B| >= 0 whenever g_H > 0 > g_B (this replaces R2).
 (2) *High H, degree k = c+delta:* y/N = 2u - delta - lam(1-a), u = delta+s; u >= 1-a by [E]; and 1-a <= k/(k+1).
     *Low B, degree j = c-eps:* y/n >= eps + 2(1-eps)^+ tau_B/n - lam tau_B/n, from tr(-A-eps)^+ >= E/2 - eps n_- >= (1-eps)tau, with n_- <= tau (inertia bound); and tau_B/n <= j/(j+1).
 (3) So it suffices that W = 2u - lam min(k/(k+1),u) - delta max(0, max_j (j/(j+1)) psi(c-j)) >= 0, where psi(e) = 2-(2-lam)/e for e <= 1 and lam/e for e >= 1. Only the two largest j < c matter.
     W is non-decreasing in u; delta+s(H,delta) is non-decreasing in delta. Since psi <= lam, W >= 0 once delta >= lam/(2-lam) = 2.773.
 (4) On a cell [d0,d1] use u >= d0+s_min(k,d0), with s_min from (K) and (T), and monotonicity of psi. For k >= 200 use s_min(200,.) and replace j/(j+1), k/(k+1) by 1.
     `certify.py` covers 0 <= delta <= 3, k = 1..199 and the tail k >= 200 with 13904 cells in exact rationals; every cell passes (3 s). QED
The constant is the limit of the method: at k = 19, delta = 1 the inequalities allow 1.469956; 1.47 already fails there (and at k = 18).
Same certificate at lam = 8/5 (replaces 3d, no upper limit on k): a union of regular graphs with LE < (8/5)tau has a component with **delta in [0.179, 1.309] or [1.936, 2.153]**, the second only for 11 <= k <= 78. UPPER's "[.19,1.3], [1.95,2.15]" is slightly too narrow; use these.

## 7. Corrections to make in UPPER.md
1. Cite Balla for the case lambda_2 <= delta; present Theorem K as its extension to several eigenvalues above delta.
2. Replace the equality list by the classification 1.2 (add C5, mK_2, GQ(q,q^2)).
3. 3c: ".2201" -> ".2202". 3d: use the certified windows. 3e: relabel as proved, given [E], via Theorem C.
4. "Everything else PROVED is self-contained" is right for K, (T), 3a, 4b, H_m. Section 3's conclusion depends on [E], and 4a on [C].
5. Section 4: use the simplified cubic; state the n-subset remark in the greedy.

## 8. Clean statement of Theorem K for a paper
**Theorem K.** Let H be a k-regular graph on N vertices with adjacency matrix A, let delta >= 0 be real, and s = (1/N) sum_i (lambda_i - delta)^+. If s <= 1/2, then k(1-s)(1-2s) <= delta(delta+s)(delta+2s).
For k >= 2 and delta > 0, equality holds iff H is a disjoint union of strongly regular graphs of the same order with second eigenvalue delta and vanishing Krein parameter q^2_22.
When lambda_2 = delta this is Balla's theorem.

## 9. Not checked
The proof of [E] (only its abstract page was read; it is a recent preprint) and of SHARP S2.4; the proof of [C]; all searches of section 6 of UPPER.md; the heuristic 12/7 limit; the published status of the cited preprints; whether graphs exist for any of the 25 pairs.
