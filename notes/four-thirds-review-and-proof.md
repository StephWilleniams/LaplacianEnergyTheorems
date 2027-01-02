# Referee report on CD3.md (LE, QE >= (4/3) tau)

Reviewed 2026-12-29. Scripts, all in `/home/claude/review4/`: `sym.py` (exact symbolic checks), `bb.py` (independent exact
certificate), `num.py` (attempts to break the statements), `r9.py` (section 2 and GQ(2,4)). Nothing in `cd3/` was edited.

## 0. Verdict

**The theorem is correct. I found no error in the chain that proves it.** In addition, **the computer step and every case
distinction in section 7 can be removed**: one fixed convex combination of the author's own bounds proves Theorem C
for all n at once, and equal weights 1/3, 1/3, 1/3 prove Lemma N'. The full proof is in section 2 below. It takes about a
page, uses only linear algebra, needs no bound on P, and does not use the Kumar-Pragada theorem.

| Item | Verdict |
|---|---|
| Inputs (I1)-(I4), section 3.1 | correct |
| Lemma N', section 7.1 | correct (all ten bounds, both coverings); replaceable by a one-line proof valid for every p_u < 0 |
| Reduction (R), section 7.2 | correct |
| Theorem C (alpha), (beta), (gamma), section 7.3 | correct |
| Theorem C (delta) and gnx.py | correct; independently certified; now unnecessary |
| Corollary C, induction | correct |
| Theorem A, Lemmas 1, 2, 3, B, step (C1) (h75) | correct; those needed are reproved below. Peeling of p_u outside (-1,2) is unnecessary |
| Theorem 1, Corollary 2 (h86, degree 2) | Theorem 1 correct; Corollary 2 is now a special case |
| Theorem R, Prop. R2, Corollary R9, section 2 | correct |
| Theorem B, section 3 | correct (hand cases re-derived; rdx.py read and rerun); superseded |
| Section 7, attack point 6 / section 8 | **misstatement**, harmless: see 1.6 |

## 1. Details

### 1.1 Inputs
MN = 0 at (v,v) gives mu nu + m.n + |xi|^2 = 0 because M = N off the diagonal on non-neighbours; so s = mu nu + |xi|^2.
mu - (2/3)p_v - min(mu,nu) = c(p_v) in both sign cases. (I3) is the Schur complement; (I4) follows from
M_uu - N_uu = p_u. mu = nu = 0 is impossible at a non-isolated vertex; mu = 0 forces t = 0 and nu = 0 forces t = 1 for all
neighbours, so the 0/0 conventions are sound.

### 1.2 Lemma N' (lines 348-379)
All of (a)-(e) and (a')-(e') re-derived, including the replacement of q by 1 in (d), (e), (d'), (e') (coefficient of q is
-1/3, so it is the safe direction). Coverage is complete for w = 0 (t <= 0 split at D = 1 - t; t >= 0, D < 1 split at 2 - 2D and 2D/3;
D >= 1 split at t = 3/2 and 2D/3) and w = 1/3 (t <= 0 split at (1-t)(1-t/3); D <= 1 split at t = 1 -+ D; D > 1 split at t = 2 and
t^2 + 2t = 2D). Affineness in w is right. **Simplification:** at w = 1/3 the average of the three basic bounds is
 h_u(1/3) >= (D-1)^2/(3D),
since [t^2 + (1-t)^2 + 2t(1-t)]/(3D) = 1/(3D) and the q-terms cancel exactly. No case split and no p_u >= -1 are needed.

### 1.3 Reduction (R) (lines 381-407)
s/D = w s/D + (1-w) sum t_u(1-t_u)/D is an identity; s/D >= min(mu,nu) and w >= 0 are used correctly;
c(p_v) + w min >= wD holds in both cases for w <= 1/3. (B4): tr((I-E)X) = (1 - 1/n)P^+ + 2e(Pos)/n, so edges only help.
Weights sum to 1 and the P^+ coefficient is 2/3 for K1, K2, K5, K5', K3, K7 (`sym.py`); all weights are >= 0 on the stated
ranges (K3, K7 need n >= 3). Empty Neg and empty Pos are fine.

### 1.4 Theorem C
(alpha), (beta), (gamma) re-derived. (beta): coefficient (n-2)(n+1) = E - 2, reduced discriminant E(2 - n/2) + n, negative
from n = 5 on (value -5 at n = 5). rho > 1 and rho < 0 are allowed throughout. (gamma) with n = 1 is not strict, correctly.
**gnx.py:** the table (A, c_2, c_1, c_0, c_V) equals (R) (residual 0 in `sym.py`); minimum over rho exact; V-endpoint,
D_l and D_h/D_l used in the safe direction; box contains the region left by (alpha), (gamma) (rho_max >= 1 + sqrt(n-1));
bisection covers the box; Fractions throughout. Rerun: 1187 / 981 / 1013 boxes. **Independent certificate** `bb.py`, different
method (subdivide (rho, V), treat D by exact minimisation of quadratics, table built from the raw weights): G_n >= 10^-6
certified for n = 2, 3, 4 with 87 / 23 / 21 boxes.

**Hand proof for every n >= 1 (replaces alpha-delta).** Take w = 1/3 and
 ((n-1)/(3n)) (B2) + ((n+1)/(3n)) (B3) + (1/3) (B4):
weights sum to 1, P^+ coefficient (n+1)/(3n) + (1/3)(1-1/n) = 2/3. (R) becomes exactly
 T_v >= [ n(D-1)^2 + (rho-1)^2 + V/n ] / (3D) >= 0.        (`sym.py`: residual 0)
For n >= 2 this is the mixture (1/n) K1 + ((n-1)/n) K5, so it lies inside the author's own family.

### 1.5 Earlier results
* (C1)/Lemma 1, Lemma 2, isolated vertices, Lemma B(a): correct. Proofs of what is needed are in section 2; Lemma B(a) is
  not needed. For the record: if p_u >= 2, pinching gives a surplus (p_u - 2)/3; if p_u <= -1, a surplus -(2/3)(1 + p_u). Pinching:
  tr X^+ = max{tr(Pi X) : 0 <= Pi <= I}, restrict to block-diagonal Pi.
* Theorem A needs only "every (G,P) without isolated vertices has some v with T_v >= 0". Correct, no hidden use of connectivity.
* Lemma 3 (K_2): correct, all three cases.
* Theorem 1 (degree 2): cases A, B, C1, C2 re-derived, including mu nu Phi = q(nu), mu nu 3F = E(nu), both endpoint
  values and both AM-GM steps. Correct.
* Kumar-Pragada (arXiv:2607.19817): **the proof below does not depend on it.** I did not open that paper.

### 1.6 Correction needed in the text
Section 7 says CD "is tight for K_a + (a/2)K_2 with a suitable W". It is not tight for finite a: with P = -1 on K_a and
P = 1 on the K_2's, ||A - W||_* = 2a while (4/3)tau = 2a - 4/3. The ratio tends to 4/3 only as a -> infinity. That
still shows that the constant 4/3 in CD is best possible. Exact equality does occur for disjoint unions of K_2 with P = I.
Consistent with the new bound: K_2, P = I has D = 1, t = 1, T_v = 0. Also consistent: K_{4,4}, P = 0 has T_v = 4/3 and the bound gives 5/6.

### 1.7 Section 2
Theorem R (a)-(d): re-derived, correct. (P0)/(P1) are equivalent to existence of kappa because K_1 and large K_n give both
signs of g; the irrational case by continuity for a fixed pair is valid; K_n computations correct; the compactness in (d) is valid.
With lambda* >= 4/3 now available, "kappa < 0 for integers c >= 13" improves to c >= 5.
R9: GQ(2,4) rebuilt from the 27 lines. Exact: A^2 + 4A - 5I = 5J, degree 10, tau = 21; hence Laplacian spectrum 0, 9^20, 15^6. K_9 and
GQ(2,4) give kappa <= -19/45 and >= -19/45, both with slack exactly 0. 3K_9 + GQ(2,4) has ratio exactly 8/5, confirming
lambda* <= 8/5. The converse is correct.

### 1.8 Attempts to break it (floating point, evidence only)
`num.py`: 79 graphs (cliques plus K_2's, C5[2K_1] and C5[K_2] (twins), multipartite, split, Petersen, Paley 13, hypercube,
lollipop, barbell, random), P of six types including values well outside (-1,2) and the boundary values -1, 0, 1, 2: 13850
local minimisers of a, min T_v = -3e-16, min(T_v - new bound) = -3.5e-15, min Lemma 1 slack = -4e-14: rounding level.
Adversarial Nelder-Mead over P: min T_v = 1e-11, min(T_v - bound) = 7e-13. Final inequality minimised over P (convex):
smallest slack -2e-16. All graphs on <= 7 vertices: LE/tau and QE/tau >= 1.8333.

## 2. Self-contained proof

Conventions: real symmetric matrices; >= 0 means positive semidefinite (PSD); tr(ZZ') >= 0 for PSD Z, Z'. Z[S] is the
principal submatrix on S. G is a finite simple graph with adjacency matrix A, tau(G) the vertex cover number, P = diag(p_u).
For symmetric X, the spectral theorem gives PSD M = X^+, N = X^- with X = M - N, MN = 0. ||X||_* = tr M + tr N = 2 tr X^+ - tr X.

**Theorem.** For every graph G and every real diagonal P,  tr(P - A)^+ >= (2/3) tau(G) + (2/3) tr P.   (1)
Equivalently ||A - W||_* >= (4/3) tau(G) + (1/3) tr W for every real diagonal W. Hence LE(G), QE(G) >= (4/3) tau(G).

**Lemma 1.** If X = R - R' with R, R' PSD then tr X^+ <= tr R.
Proof. Let Pi be the orthogonal projector onto the range of M. Pi M = M and Pi N = 0 (as NM = 0), so
tr M = tr(Pi X) = tr(Pi R) - tr(Pi R') <= tr(Pi R) <= tr R. QED

**Lemma 2.** Let Z be PSD, v an index, S a set of indices not containing v, z = Z[S,v], D > 0, D >= Z_vv.
Then D Z[S] - z z^T is PSD.
Proof. For x supported on S, Cauchy-Schwarz for the form Z gives (x.z)^2 = (x^T Z e_v)^2 <= Z_vv x^T Z x <= D x^T Z[S] x. QED

**Set-up.** X = P - A, M = X^+, N = X^-, D_u = max(M_uu, N_uu). Fix a vertex v with d >= 1 neighbours. Let S be the set of
non-neighbours other than v, mu = M_vv, nu = N_vv, D = D_v, xi = M[S,v], and t_u = -M_uv for u ~ v. Since M - N = X:
 N_uu = M_uu - p_u;   N_uv = 1 - t_u for u ~ v;   N[S,v] = xi.
D > 0: otherwise mu = nu = 0, row v of M and of N is zero, contradicting X_uv = -1. From (MN)_vv = 0:
 s := sum_{u~v} t_u(1 - t_u) = mu nu + |xi|^2.                                                              (2)
As mu nu / D = min(mu, nu), this gives s/D >= min(mu,nu) and |xi|^2/D = s/D - min(mu,nu).

**Lemma 3 (deleting N[v]).** tr X^+ >= tr(X[S])^+ + sum_{u in N[v]} M_uu + |xi|^2/D.
Proof. X[S] = (M[S] - xi xi^T/D) - (N[S] - xi xi^T/D), both PSD by Lemma 2. By Lemma 1,
tr(X[S])^+ <= sum_S M_uu - |xi|^2/D. Add sum_{N[v]} M_uu. QED

**Proposition 4.** If D_u >= D_v for every neighbour u of v, then
 T_v := sum_{u in N[v]} (M_uu - (2/3)p_u) + |xi|^2/D - (2/3)d >= 0.
Proof. *Step 1 (the vertex v).* mu - (2/3)(mu - nu) + |xi|^2/D = mu/3 + 2nu/3 - min(mu,nu) + s/D. Write s/D = (2/3)s/D + (1/3)s/D and use
s/D >= min(mu,nu) in the last part. Since mu/3 + 2nu/3 - (2/3)min(mu,nu) equals D/3 if mu >= nu, and D/3 + (nu-mu)/3 if nu > mu,
 T_v >= D/3 + sum_{u~v} [ M_uu - (2/3)(1 + p_u) + (2/3) t_u(1-t_u)/D ].                                     (3)

*Step 2 (bounds for M_uu).* By Lemma 2 (S = {u}), M_uu >= t_u^2/D and N_uu >= (1-t_u)^2/D. Since M_uu - N_uu = p_u and
max(M_uu, N_uu) >= D: M_uu >= D if p_u >= 0, and M_uu >= D + p_u if p_u < 0.

*Step 3 (p_u < 0).* Average M_uu >= t^2/D, M_uu >= D + p_u, M_uu = p_u + N_uu >= p_u + (1-t)^2/D with weights 1/3 each. The bracket in (3) is at least
 [t^2 + (1-t)^2 + 2t(1-t)]/(3D) + D/3 + (2/3)p_u - (2/3)(1 + p_u) = 1/(3D) + D/3 - 2/3 = (D-1)^2/(3D) >= 0.

*Step 4 (p_u >= 0).* Let B = {u ~ v : p_u >= 0}, n = |B|. If n = 0, then T_v >= D/3 > 0. Let n >= 1; sums below run over B;
 Sigma = sum M_uu,  p = sum p_u,  rho = (1/n) sum t_u,  V = sum (t_u - rho)^2.
Let J be the all-ones matrix on B; J/n and I - J/n are PSD. Then
 (i)   Sigma >= nD                                              (Step 2);
 (ii)  Sigma = p + sum N_uu >= p + [n(1-rho)^2 + V]/D            (Step 2; sum (1-t_u)^2 = n(1-rho)^2 + V);
 (iii) Sigma >= (1 - 1/n) p + [n rho^2 + V]/D.
For (iii): Sigma = tr((J/n) M[B]) + tr((I-J/n) M[B]). By Lemma 2 the first term is >= t^T(J/n)t/D = n rho^2/D. In the second,
M[B] = X[B] + N[B]. Here tr((I-J/n)X[B]) = p - (1/n)(p - 2e(B)) >= (1-1/n)p, where e(B) is the number of edges inside B. By Lemma 2,
tr((I-J/n)N[B]) >= (1-t)^T (I-J/n) (1-t)/D = V/D.

Add ((n-1)/(3n)) (i) + ((n+1)/(3n)) (ii) + (1/3)(iii). The weights are nonnegative with sum 1, and p gets coefficient
(n+1)/(3n) + (n-1)/(3n) = 2/3. With sum t_u(1-t_u) = n rho(1-rho) - V, the part of (3) formed by D/3 and the terms u in B is at least
 D/3 + (n-1)D/3 - (2/3)n + (1/D){ (n+1)[n(1-rho)^2+V]/(3n) + [n rho^2+V]/3 + (2/3)[n rho(1-rho) - V] }.
The brace equals [ n + (rho-1)^2 + V/n ]/3. (Check: n(1-rho)^2 + n rho^2 + 2n rho(1-rho) = n; the V coefficients
(n+1)/(3n) + 1/3 - 2/3 = 1/(3n).) So this part is >= [ n(D-1)^2 + (rho-1)^2 + V/n ]/(3D) >= 0. With Step 3, T_v >= 0. QED

**Proof of the Theorem.** Induction on |V|; the empty graph is trivial.
*Isolated vertex u.* M_uu >= 0 and M_uu - N_uu = p_u, so M_uu >= max(p_u, 0) >= (2/3)p_u. X[V-u] = M[V-u] - N[V-u], so by Lemma 1
tr X^+ >= M_uu + tr(X[V-u])^+ >= (2/3)p_u + (2/3)tau(G-u) + (2/3)(tr P - p_u), and tau(G-u) = tau(G).
*No isolated vertex.* Choose v minimising D_u over all vertices. Proposition 4 applies. By Lemma 3, induction for G[S], and T_v >= 0,
 tr X^+ >= (2/3)tau(G[S]) + (2/3)sum_S p_u + sum_{N[v]} M_uu + |xi|^2/D = (2/3)[tau(G[S]) + d] + (2/3)tr P + T_v.
N(v) together with a cover of G[S] covers G, since every edge meets N(v) or lies in S; so tau(G) <= tau(G[S]) + d. This is (1).
*Norm form.* ||A - W||_* = 2 tr(W-A)^+ - tr W; use (1) with P = W.
*Energies.* With c = 2m/|V|: L - cI = -(A - W) for W = diag(d_u) - cI, and Q - cI = A - W for W = cI - diag(d_u); tr W = 0 in both. QED

**Refinement proved on the way.** At such a v, if n >= 1: T_v >= [ d(D-1)^2 + (rho-1)^2 + V/n ]/(3D). If n = 0: T_v >= [ D^2 + d(D-1)^2 ]/(3D).

### Notes for a Lean formalisation
* State Prop. 4 for real symmetric M, N, PSD, with MN = 0 and M - N = P - A. No eigenvalues are needed after M, N are obtained.
* Order: Lemma 2 (Cauchy-Schwarz) -> Lemma 1 (projector) -> identity (2) -> Lemma 3 -> Steps 1-4 -> cover inequality -> strong induction.
* In (iii), avoid tr(ZZ') >= 0: J/n needs only x = 1 in Lemma 2, and tr((I-J/n)Z) = (1/n) sum_{u<w} Z(e_u - e_w, e_u - e_w), a sum of
  nonnegative numbers. So (iii) follows from Lemma 2 at the vectors 1 and e_u - e_w.
* The two algebraic endpoints, checked by `sym.py`, should yield to `field_simp; ring`. Lean was not available here, so this is untested.

## 3. Not checked
* The first agent's numerics (lp.py, ls.py, cls.py, one.py, cat.pkl, k9.py) and the tables in sections 1 and 4. I tested (I9) only on graphs with <= 7 vertices.
* The original FOLLOWUP.md and BOUNDS.md, and h75's Proposition C, formula (T) and Remark D. None is used by the proof above.
* Higman-Sims and McLaughlin values; literature and novelty (including whether E(G) >= (4/3)tau(G) or this theorem is known).
* The proof in section 2 is mine and has been checked by me and by the scripts, but by nobody else. It should get its own reader or a Lean check.
