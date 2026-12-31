# REVIEW12: referee report on PROOF_P1.md, LE(G) >= (36/25) tau(G) for every finite simple graph (2026-12-30)

**Verdict: correct as far as I can determine.** Every step of sections 0-6 was re-derived by hand. The edge inequality (EI) was confirmed by two methods of my own: an exact check of the certificate, and a branch-and-bound that uses
neither the tree nor the reduction to extreme degrees. No failing step, and no gap that needs a new idea. One sentence needs a fix (F1); F2-F5 are cosmetic. This is one referee's reading plus computation, not a formal proof.
Certificate checked: a72.txt sha256 9f49e923..., a72.tree sha256 9cb7760a....

## 1. Verdict per section
| Section | Verdict | What was checked |
|---|---|---|
| 0, Theorem S => claim | correct | dbar >= 9: c = dbar, e_u = 0, tr P = 0. dbar < 9: c = 9, e_u = 9 - dbar > 0, s = 0, tr P = 0. In both cases RHS = a tau, and LE = 2 Phi because the trace is 0. Every real dbar is covered; (S) is used at one c only |
| 1, Lemmas 1-3 | correct | Lemma 3 subtracts the same z z^T/D_v from M[S] and N[S]; D_v > 0 for a non-isolated v |
| 2, lost edges | correct | see section 2 below |
| 3, reductions | correct | (i)-(iv); all conditions hold at once at every vertex of a minimal counterexample. p <= 3, p >= -6/5 and both m bounds re-derived |
| 4, (K), (R), (S3) | correct | (R) holds for any non-empty subset. Empty excess set: the sum is 0 <= 3. One element: t^2/D_u - nu_v <= p_v. All of N(u): this is (R1). It needs p_v <= 3 at every neighbour; that holds because no vertex is isolated or peelable |
| | | (S3): w may depend on the state; the non-adjacent terms are <= 0 by |N_uw|^2 <= nu_u nu_w |
| 5.1, extreme degrees | correct | see section 3 below |
| 5.2, range of t | correct | not needed by my second method, which starts from t in [-3,3] |
| 6.1, Lemma H' | correct | identity (1-y)(1-Py+y) = 1 - Py - y^2(1-P), the bound K <= 1/100 and all four t ranges re-derived; real c is fine |
| 6.2, K_2 | correct | both cases; no upper bound on p is used |
| 7, certificate | correct | the text specifies it fully: my checker was written from section 7 alone and accepted it. Root count 168 + 406 - 10 = 564 confirmed by hand |

## 2. Accounting of lost edges
- Deleting W raises e_w by |N(w) n W|. RHS(H-W) contains -s y B(p_w)(e_w + |N(w) n W|), so RHS(H) - RHS(H-W) contains **+** s y B(p_w)|N(w) n W|, a cost. The sign in (2.1) is right.
- One step at v: w outside N[v] pays once per common neighbour of v and w. v itself has no neighbour outside N[v].
- Sum over v: the triples (v, u, w) with u in N(v) n N(w), v and w distinct and non-adjacent, are exactly the ordered non-adjacent pairs in N(u). For fixed u, each x in N(u) pays B(p_x) at most d_u - 1 times. Nothing is paid twice or left out.
- Edge form: the cost -s y (d_u-1) B(p_v) sits in e(u;v). Peeling pays at most d_x B0; the leaf rule pays (d_u-1) B0, once for each other neighbour of u. K_2 components pay nothing.
- Numerically: (2.2) with exact tau on both sides, (2.3), and the full identity behind (5.1) on about 29,600 random (H,P) with real c (up to 26 vertices): violations at most 1e-13 (rounding).

## 3. Section 5.1
- E' = alpha/d + beta - gamma d with gamma = s y (B(p_u) + B(p_v)) >= 0. Decreasing if alpha >= 0, concave if alpha < 0. The two degrees can be moved one after the other.
- Peel and Leaf get weaker as d_u grows, so a real state satisfies them at the upper end of its class; the certificate uses exactly these weaker conditions at both ends. This repairs the earlier flaw.
- [2,8] with c + p < 8: the real degrees lie inside [2,8], and the formula is only evaluated beyond c + p; nothing uses eps >= 0 there.
- Class 2 is unbounded above through d = c + p, that is 1/d = y/(1+py), polynomial after multiplying by 1 + py > 0. y = 0 is included as a limit and is not needed.
- Degrees in 7.4: my checker computes the polynomials symbolically and asserts that no degree exceeds the declared one. B(p) is affine on each cell (0 and 1/2 are cell borders).

## 4. Computations
**Method 1, exact (mychk.py, mychk.out).** Written before opening chk6.py. Symbolic polynomials, integer arithmetic. Result: 564 roots, 1725 leaves, depth 13, smallest coefficient 5.149e-5, largest multiplier 256: all accepted.
Self-tests: polynomial and constraints equal a separate direct definition at 609 exact random points, one per cell/option pair (selftest.py, direct.py). Sabotage is rejected (mut.out): one leaf zeroed, one leaf deleted, C1 or Peel multipliers dropped, a = 73/100.
I then read chk6.py: sound, same result (23 s here).

**Method 2, branch and bound (bb3.cpp, bb_all.out).** Uses only the 20 lines of multipliers. Variables p, m, p', m', t, y, d y and 1/d for each end; degrees are the actual ones, real, with no upper bound (this contains every integer degree), y in [0,1/9], and Peel and Leaf at the actual degree.
Result: **all 186 cell pairs proved** (10.1 million boxes, 65 s). Ordinary doubles with acceptance margin 1e-7, not outward rounding, so it is strong evidence and not a proof. Formulas agree with the direct definition at 18,742 points to 7.5e-15.
Controls: (EI) lowered by 0.015 is not proved for the pairs (18,18) and (10,18).
Note: my first version left 3 pairs open. The cause was my heuristic for choosing multipliers, not the inequality; restarts fixed it.

**Adversarial search on (EI)** (adv.py; integer degrees up to 1e6, real c): no violation in 189 pairs. Minimum .0139 at cells (10,18) and .0142 at (18,18), which agrees with the margin stated in section 9; 0 only at the clique state p = -1 (hand cells).

**Graphs** (graphs.py, near.py)
| Attack | Size | Result |
|---|---|---|
| one step, averaging, (5.1), E' on true matrices | 29,640 (H,P); 2,050 survive the reductions, 62,331 edges | no violation; min E' = -4e-16 at cliques. Only about 10 of the 20 cells occur in surviving true graphs |
| Theorem S minimised over P | 18,720 runs: connected graphs up to 7 vertices, near-cliques, multipartite, for 12 values of c from 9, 9.0001 to 1e5 | min 0 (to 1e-14), only at K_c with P = -I |
| Theorem S on near-extremal graphs (GQ(2,4), Schlaefli, K_{s,s} with matchings, Paley and others) | 3,024 runs | smallest gap 0.154 tau |
| LE/tau on GQ(2,4), Schlaefli, K_{s,s} + matchings with cliques, and unions of cliques | 18,074 graphs | minimum 1.6, at GQ(2,4) + 3 K_9 |

## 5. Corrections
- **F1 (wording, should be fixed).** 7.1 says a state on a common border "may use either" cell. Say: *each vertex chooses one cell and uses it for all its edges*. (K), (R1), (R2) and (S3) are sums over all edges at u with the same kappa_u, lam_u, Lam_u, w_u. The check covers all closed cells, so any fixed choice works.
- F2. 7.4: stress that the coefficients are taken at the *declared* degrees. Some leaves have a lower actual degree, and there the coefficients at the lower degree can be negative. This matters for Lean.
- F3. chk6.py relies on `assert`; `python -O` would switch the checks off. Add a guard.
- F4. Section 3: "<= 0" for (3.1) can be "< 0"; state n >= 1 in the Corollary.
- F5. Section 8: say that true graphs reach only about half of the cells, so the graph tests say little about the others.

## 6. Lean plan
**The box check runs in the kernel (done here).** leantest/: Lean 4.36, no Mathlib, `by decide +kernel`, no native_decide. **All 1725 leaves accepted in about 7.5 min CPU, 1.8 MB of source; first theorem of each of the 8 files: axioms [propext].** Controls agree with mychk.py: on 103 leaves, a = 73/100 rejects 32, zero multipliers reject 87.
A direct port of review11's tensors would cost about 190 times its run for n9_c9.8_KR (2.7e8 against 1.4e6 coefficient operations), so I changed the method:
- Put x_i = (l_i + h_i z_i)/(1+z_i). Then F prod (1+z_i)^(n_i) has coefficients binomial * Bernstein coefficient; F >= 0 on the box if all are >= 0.
- Evaluate at z_i = 2^(128 stride_i): one big integer holds all (up to 8000) coefficients. The kernel uses GMP for this.
- Carry a bound b on the sum of |coefficients|. If b < 2^127, the integer is >= 0 and the top bit of every 128-bit slot is 0, then all coefficients are >= 0.
- The formula is evaluated directly from the multipliers, so there are no stored tensors (this removes risk H of review11).
**Not proved in the prototype:** soundness of the packing, that the leaves cover each root box, and that the root list is complete.

**Definitions.** a = 18/25; B p = 3/25 * min 1 (2*p) for p > 0, else 0; mu, nu, D, m, t, xi2, g as in section 1; `Phi p M := M.trace` through the decomposition (M,N) of `parts`; `Cell`, `Tree`, `E'`, `Peel`, `Leaf`, `PH` (packed value).

**Lemmas.** (M,N PSD, M*N = 0, M - N = diagonal p - A throughout)
| # | Statement | Source |
|---|---|---|
| L1 | X = R - R', both PSD => trace M <= trace R | in `parts` |
| L2 | Z PSD, Z v v <= D, 0 < D => (Z - z z^T/D) PSD | `psd_sub`, `cs` |
| L3 | v not isolated: 0 < D_v and Phi H >= Phi H[S] + sum_{N[v]} mu + xi2 v / D_v | new; pattern in `core`, `local_ineq` |
| L4 | sum_{v~u} t(1-t) = mu_u nu_u + xi2 u | `split_sum`, new |
| L5 | B' non-empty subset of N(u), k = card B' : sum_{B'} (t^2/D_u - nu_v) <= (sum_{B'} p_v)/k | `sum_le_card_trace`, `cs`, new |
| L6 | L5 and p <= 3 => sum_{v~u} max (t^2/D_u - nu_v) 0 <= 3 | new |
| L7 | Schur: sum_{edges} C(u,v) >= 0 for every w : V -> R | new; Mathlib's Hadamard product of PSD matrices, or Gram vectors |
| L8 | (2.1) for any W; tau(H) <= tau(H-W) + card (W n cover) | new |
| L9 | (2.2): Phi H - RHS H >= T_v, given (S) for H - N[v] | L3, L8 |
| L10 | sum_v T_v >= right side of (2.3) (double count of triples) | new |
| L11 | (S) passes from H-x to H if x is isolated, or if g_x >= a + s d_x y B0 | L1, L8 |
| L12 | (3.1) for a leaf | L4, L9 |
| L13 | K_2 component: T_v >= 0 (section 6.2) | new, nlinarith and sqrt |
| L14 | ranges: -6/5 <= p <= 3 and the two bounds on m | new |
| L15 | sum over edges, (5.1) | L4-L7, L10 |
| L16 | alpha/d + beta - gamma d on [d0,d1] is >= its minimum at the two ends | new |
| L17 | Peel and Leaf at d => Peel and Leaf at the upper end | new |
| L18 | Lemma H' (section 6.1) | new; same as Lemma H of P2 with a' for a |
| L19 | packing: PH represents (polynomial, denominator, degrees, bound); closed under +, *, neg | new |
| L20 | bound < 2^(W-1), n >= 0, land n mask = 0 => all coefficients >= 0 | new, induction on the slots |
| L21 | leafOk => E' >= 0 on the closed box under C1, C2, Peel, Leaf | L19, L20; half-open box plus continuity |
| L22 | chkTree = true => every point of the root box lies in an accepted leaf box | new, induction on the tree |
| L23 | the 564 roots cover all cells and options | decide |
| L24 | Theorem S by strong induction on card V; Corollary | pattern `core`, `traceNorm_ge`, `lapEnergy_ge` |

**Reuse from FourThirds.lean:** `quad_nonneg`, `symm_apply`, `diag_nn`, `cs`, `psd_sub`, `parts`, `sum_le_card_trace`, `far`, `split_sum`, `lapEnergy`, `sum_shift`, `abs_split`, the last step of `lapEnergy_ge` (which writes tau as card V - indepNum), and the induction pattern of `core`. `local_ineq` is specific to 4/3.

**Size (estimates).** Matrix part L1-L7: 350-550 lines. Induction and accounting L8-L15, L24: 600-900. Calculus L16-L18: 200-350. Checker soundness L19-L23: 450-750. Total about 1600-2550 lines plus data (60 kB if `chkTree` reads the tree directly).

**Main risks.** (1) L19-L20, the packing proof with degree bookkeeping: syntactic degrees must stay at or below the declared ones (zero constants have to be dropped, as in Core.lean) and must be raised to the declared degree before the test. (2) L10 and L15, double sums over non-adjacent pairs.
(3) Kernel memory if one theorem covers a large root; keep one theorem per root. (4) `Nat.pow` exponent limit: set exponentiation.threshold. (5) D_u in a denominator: work with D_u D_v E' throughout.

## 7. Not checked
The search programs (lp*.py, slp.py, gen6.cpp), the claims of section 9 about larger a, novelty, and the author's own test scripts (not re-run).

## 8. Files (/home/claude/review12)
mychk.py/.out, direct.py, selftest.py, mut.sh/.out; bb.cpp (first version), bb3.cpp, bb_all.out, ptcheck.py, pt.cpp; adv.py/.out; graphs.py, near.py; leantest/ (Core.lean, gen.py, p0-p7.lean, neg2.lean, neg3.lean, kernel.out); log.md
