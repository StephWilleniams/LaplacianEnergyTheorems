# Referee report on /home/claude/y2/PROOF_Y2.md (LE >= (16/11) tau for every graph) - fable14, 2026-12-30
Read every line of sections 0-7 and re-derived it by hand; read chkz.py against the text; ran chkz.py once (EXACT OK, 1/c in [0,1/8], 186 roots, 1129 leaves).
No independent checker written (by instruction). No file in /home/claude/y2 was changed.

## Verdict: no error found. The reasoning is complete; what remains unverified is only the certificate itself (one checker so far).

## Points the author asked about
- (Y2+) for every graph, and its scaled form in section 4 (x = z/d, multiply by d): correct. z_v >= 0 may differ on every ordered edge.
- 5.1 shared z: correct. With (p,m) of both ends, t, y, z_u, z_v fixed, E' = alpha/d_u + beta - gamma d_u, gamma = s y (B(p_u)+B(p_v)) >= 0. I checked every occurrence of d_u:
  (1+1/d)G_u, (1+1/d)eps_u, the cost s y (d-1) B(p_v), -zeta z^2 p_v/d, -kappa m/d, -V/d; e(v;u) has none. kappa, zeta, w depend on the class, not on d. So the minimum over a class is at an end, then the same for d_v.
  Conditions at the upper end: the true conditions (g_u < a + s d_u y Bm; right side of (3.1) < 0) imply Peel, Leaf with dU because both are monotone in d. Low is lo <= d <= c+p. Class 1 evaluated at 7 when c+p < 7 is harmless.
- Lemma K2: correct. Bt(p) <= B(p)(1+(p-1)y) on [0,1/c0], h_y affine in y; y = 1/c0 uses only a(1-1/c0) = 1-a/2; y = 0 is the box check. The box bounds in chkz.py (S range with the right signs since 1/2 < a < 1, delta lower bound, min of B at ends and interior knots times the factor at the left end, isqrt) are sound.
  The lemma does not need e >= 0. Ranges -NM <= p <= PM hold because (ii) is applied first.
- 7.4 degree bounds: re-derived term by term: (p,m) = (4,3) if zeta or w is not 0 at that end, else (3,2) (the other end's zeta, w do not raise it); t: 3 iff w_u w_v > 0; y: 2 + number of full ends. All correct.
  Remark: chkz.py does NOT verify these degrees (it interpolates at the declared degree), so an under-declared degree would be unsound. The independent checker should expand symbolically.
- Lost edges: (2.1), (2.2), (2.3), the peel step (ii) (at most d_x neighbours, each B <= Bm), the leaf bound (3.1) (each w in N(u)-v once), K_2 components (nothing lost): all correct.
  For w not in N[v], N(w) n N[v] = N(w) n N(v); the count per (u,w) is at most d_u - 1.
- Certified polynomial: `F`/`side` in chkz.py equal D_u D_v E_u E_v E' minus the multiplier terms of 7.4, with 1/d = y/E at a full end; Peel, Low, Leaf as in (5.2). It is the inequality the proof needs.
- Section 3 ranges, 5.2 range of t, Lemma H' (algebra with a' = a + a y^2/(1-y)): correct.

## Small things to fix
1. chkz.py only requires 0 <= y0 < y1 <= 1/c0. The theorem needs y1 = 1/c0 and y0 = 0 (header `8/11 8 0 13/100`: true here). Enforce it, or with several y-ranges check that they cover (0,1/c0].
2. State in 7.4 that the degree bounds are part of the proof, or have the checker confirm them.
3. Text only: in 6.1 the hand lemma is used with actual degrees (no end-point step); say so.

## Evidence (own script t_S.py)
Minimising Phi - RHS over P in the class c for 25 small graphs (K_2..K_11, stars, cycles, random), c from 8 to 200: no violation. Zero gap at K_2 (c = 8, p = q = 1) and K_9 (c = 9, P = -I), as the proof predicts.

## What depends on the constant (for 28/19: a = 14/19, c0 = 7)
- c0 = 2a/(3a-2) (K2 at y = 1/c0; needs a > 2/3). Lemma H': a + a/(c0(c0-1)) < 1, a > 1/2, a+Bm <= 1, NM < c0.
- Static inequalities (already in the checker): Bm < a, a NM <= c0 Bm, a+Bm <= 1, a+Bm+(1-a)NM <= 3/2, PM(a+Bm) <= 4, last knot >= PM. For a = 14/19, Bm = 7/50 they hold (NM = 1.19, PM = 3.33).
- Numbers written into the text: K = 1/77 at y = 1/8, classes 1 / 2..7 / >= 8, the cell table, 186 roots, hand cells [-6/5,-4/5] (must reach -NM).
- If separate tables are used for different ranges of c: B and the cells may differ per range (c is fixed in the induction), K2 must be checked for each B, and the ranges must cover (0,1/c0].
Everything else (sections 1-5, the form of F) is independent of the constant.

## Context
At c = c0 the penalty vanishes and (S) is the earlier bounded-degree statement for n = 8; the new content is c > 8. 16/11 = 1.4545 > 36/25 = 1.44, upper bound 8/5 unchanged.
