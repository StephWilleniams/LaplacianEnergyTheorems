# Referee report on push/PROOF75.md: LE(G) >= (7/5) tau(G)

2026-12-29. Files checked are fixed by md5 in `md5.txt`. Own scripts (all in /home/claude/review7/): `mycheck.py` (exact checker, written
from the text before any script in push/ was opened), `mutate.py`, `sample.py`, `attack.py`, `attack_big.py`, `rare.py`, `thmS.py`.

## Verdict
**I found no gap that affects the theorem.** Every hand step was re-derived; the certificates pass my own exact checker; numerical attacks found no violation.
Four places need a sentence or a corrected range (C1-C4). This is a referee's reading plus a computer check, not a formal proof.

## Verdict by section
| Section | Verdict | Remarks |
|---|---|---|
| 0 | correct | all constants and (0.1)-(0.4) recomputed |
| 1, S => claim | correct | c = dbar >= c0, any real: e_u = 0. dbar < c0: with c = c0, e_u = c0-dbar > 0, h = e0, e' = g = 0, tr P = 0. No integrality used |
| 2 | correct | Lemma 3 also when S is empty; D > 0 because v is not isolated |
| 3.1, 3.2 | correct | peeling: d_x-e_x = c+p_x-2e_x, gc = e', b p+ = a+e0; H-x stays in P_c |
| 3.3 | correct | lambda_max(N) <= max(c-e_u) <= c; lambda_max(M) <= max(c+2p_u-e_u) <= Lam, needs (R) |
| 3.4, 3.5 | correct | (H[S],P) stays in P_c, sum e_w grows by exactly sum o_u; (R) is not needed for H[S] |
| 4.1-4.7 | correct | (4.4) re-derived in both signs |
| 5.1-5.6 | correct | the block edge lemma re-derived in full; the minus sign in h_z - n xi_z/D is right |
| 6.1, 6.2, 6.5, 6.6, 6.4(i) for x <= 1/10 | correct | tight state x = t = 0, D = 1: equality is attained, consistent |
| 6.3, rest of 6.4 | correct | duality re-derived; certificate passes |
| 7.1 | correct, wrong range in hypothesis (C1), convention (C2) | (1)-(5), signs, e(U) and k_u terms re-derived |
| 7.2, 7.3 incl. hand case n = 1 | correct | 2 psi - CC = 1/200 for every h; min BB, G >= .35/x and both y-cases recomputed |
| 8.1 | correct | gu < 0 re-derived; any number of dominating t_u allowed |
| 8.2 | correct, (b) needs one sentence (C3) | the bound is affine in n, ex and the loss bound are free of n |
| 8.3 | correct | all numbers recomputed |
| 9 | correct | case list complete, accounting below |
| 10 | correct specification | suffices for what the proof needs; small addition (C4) |

## The points asked about
**Accounting.** -g per neighbour comes from g e_v and is used only in Form I; Form II drops g e_v >= 0. |xi|^2/D has total coefficient b-dl. It is spent once: by the block U in R1/R2
(the other neighbours are crude and use none), and by the W's in R3 (U and Z crude there; each z in S counted at most d <= c times). In R1/R2 the cross edges U-others
cost lam n g per outside neighbour, at most 3g, paid by Cr_u >= 3g for W (s(1-s)(.018) against .0165375 s(1-s)) and 1/20 for Z. Each e_u, o_u is used once.
**Deficit in R3.** |W| <= d <= c, hc = 1/2, c = (200/21)/s: sum_W W^_w >= -(D/2-(200w/21)x/s)^+. x/s >= x is used in the safe direction in 8.2; 7.3 keeps x/s. dl = 1/8 needs D >= 3/4, exactly
where it is used.
**Several dominating t_u.** loss = p+ (psi Z_J - j(b-w4)) with J = {gu < 0}. Z_J follows from |arcsin sqrt(Z_J) - arcsin sqrt(j/n)| <= arcsin sqrt(1-k). n = 6 is worst.
**Case list.** x in [0,1/2], [1/2,1] and sign + (x in [0,1]); D split at 19/50 (R1, R2) and at 1/2, 3/4, 3 (R3); n = 0, 1-5, >= 6; rho <= 5/2 or >= 5/2; types W, Z, U cover all (p_u, t_u), with t > 1 allowed.
In sign -, x = 0 forces t = 0, so U is empty. In sign +, x = 0 forces t = 1. s in (0,1] is inside the certified [0,1]. No missing case.
**Boxes to points.** Re-proved: q, R, Q, PP fall as x grows; R and CC are affine in (s,g), AA is affine in each of s, g, x, so corners suffice with g as a free variable;
Q falls as e'Lam/c grows, since 2-x-1/x = -(1-x)^2/x; e'Lam/c falls in s as kap < 1; PP is concave in V' (psi >= 0); W^+hD is affine in s; num/den is monotone in R and Q.
**h strictly inside (0,e0).** Handled in full: 5.6 for p_u < 0 is an affine minorant in s plus a term g(N-M) >= 0, and the block bounds use the true g.

## Certificates
`mycheck.py` takes the parameters from the text, not from the files. Result: 1722 W boxes (16 lists), 2071 A boxes, 14329 C boxes, full coverage, no failed inequality. Smallest slacks
(of the squared inequalities): W 7.5e-5, A 5.9e-5 (n = 1, R1; also proved by hand), C 2.1e-5 (R3 slope). `mutate.py`: 7 damaged certificate sets, all rejected.
`sample.py` evaluates the lemma formulas at random interior points and corners of every A box, and at random points of every C box with n = 6, 9, 50: no violation.
**Comparison with verify.py (opened afterwards):** same inequalities, same domains, different coverage algorithm; it passes in 7.7 s. I found no discrepancy.
It uses `assert`, so it must not be run with `python -O`, and it must be started inside push/.

## Numerical attack (floating point, evidence only)
* `attack.py` 87823 states and `attack_big.py` 129314 states (cliques, cliques with pendants, stars, multipartite, regular, random; c from c0 upwards, mostly h < e0; adversarial descent on T):
  (4.4), 4.1, 5.2, 5.3, 6.1-6.6, 7.1 and 8.1 with random multipliers, deficit bound, assembled bound <= T and >= 0: 0 violations. min T = .005 (K_2, P = I).
* `rare.py` drives states to sign -, x <= 1/2, n >= 6, small D: 55874 states, smallest D found .705, 191 states in the R3lo case, 0 violations. For n >= 6 and D <= 1/2 in R3 I found no actual state,
  so that sub-case is checked by proof and certificate only.
* `thmS.py`: Theorem S minimised over P (a convex problem) for all connected graphs with 2 to 7 vertices: least slack .005, at K_2, for every c tried. Also K_9, K_12, GQ(2,4), Paley 13 with four values of c: least .2 or more.
* LE/tau: GQ(2,4) + 3 K_9 = 1.6000 (dbar = 9 < c0, tau = 45); + k K_9 for k = 0,1,2,4,6: 2.857, 2.276, 1.881, 1.671, 1.758. Connected graphs up to 7 vertices: at least 2.

## Corrections to the text
C1. 7.1 says "dl, lam in [0,1]", but dl = -1/20 is used. The proof never uses the sign of dl. Write "dl real, lam in [0,1]".
C2. 7.1 and 8.1 divide by nu^ (sign +), which is 0 when x = 0. Say: 1/nu^ may be replaced throughout by 1/nu' for any nu' >= nu^, nu' > 0 (4.2 allows this), and likewise 2-nu^ by 2-nu'.
    The checkers do exactly this with nu' = x2.
C3. 8.2(b) takes the maximum over j <= 6, but J can have more than 6 elements when n > 6. Add: Z(k1,6) = 1 and b-w4 >= 0, so every j > 6 gives at most the j = 6 value.
C4. 8.2/10, family R3: state that C6-(10/21)x >= 0 is needed before squaring. It holds, as C6 >= 4.515. Both checkers test it.

## Lean formalisation (rough guesses, not measured)
* Linear algebra (positive/negative part, Lemmas 1-3, Gershgorin, trace pairings (2)-(4) of 7.1 and 8.1): 600-900 lines. Part may exist from the earlier formalisation of the 4/3 proof.
* Induction frame, class P_c, tau under deletion, counting of o_u, k_u, e(U): 400-600. Sections 4-6 by hand: 500-700. Lemmas 7.1, 7.2, 8.1: 600-900. 8.2(a)-(d), 8.3, section 9: 600-900.
* Certificates: 18122 boxes. A verified checker over rationals plus a soundness proof: 500-800 lines. `native_decide` is easy but adds the compiler to the trusted base; kernel evaluation
  probably needs integer scaling and splitting into chunks. The arcsine argument in 8.2(b) is best replaced by its polynomial form (the test with squares).
* Total about 3000-5000 lines. The hardest parts are 8.1 with 8.2 and the soundness of the box checks.

## Not checked
REVIEW.md section 2 beyond the lemmas re-proved here (assumed, as instructed); PUSH.md, push/old/, the certificate generators and the author's test scripts; novelty or literature; Python's Fraction arithmetic itself.
