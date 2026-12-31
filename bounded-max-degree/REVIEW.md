# Referee report on /home/claude/s1/PROOF_S1.md (2026-12-30)

Written by one AI agent. Hashes of the files read: `sha256.txt`.

## Verdicts

| claim | verdict |
|---|---|
| A. max degree <= 2, constant (43 sqrt5 - 15)/41, best possible, not attained; connected: 2 tau | **Correct.** No gap. |
| B. max degree <= 3, 11/6; 48/25, 93/50, 246/125 on the stated ranges | **Correct**, computer-assisted; certificates re-verified exactly by an independent checker. |
| C. max degree <= 4, 7/4 outside 2.93 < dbar < 3.05; 12/7 there | **Correct**, computer-assisted. The window rests on the quoted theorem of bounded-degree/PROOF.md (12/7 for dbar <= 3.59, any maximum degree), which I did not re-referee. |
| D. K_3 + M_8 with limit 16 sqrt15 - 60; 4 K_3 + C_12(2,3) with 15/8 | **Correct** in exact arithmetic. They are upper bounds; that they are the constants is conjecture, as the text says. |

One documentation gap (tree syntax, below). No mathematical gap found.

## 1. Hand check

**Part A.**
- A1: number of eigenvalues >= 2 recounted for P_n and for n = 0,1,2,3 mod 4 (n/2+1, tau-1, n/2, tau). The extra term for n = 4k+1 needs 1/sin(pi/2n) >= 2; its smallest value is 3.236 (n = 5). Correct for every c in [0,2], K_1 and C_3 included.
- A2: K_1 (needs exactly |s| <= 1, i.e. c >= 1 + delta/2); P_2k (reduces to k >= 1); P_2k+1 (numerators add to 2k - c > 0); even cycles; C_3 (6 - c > 4);
  one-sided slope F'(0+) = -1 or +1 for n = 1, 3 mod 4; n = 7 (8.988 > 8); n >= 9 (n(4/pi - 1) >= 2 from n = 7.32).
- C_5: both branches of E_c, the reduction to g(c) <= delta, monotonicity on [4/3, gamma], log-derivative on [gamma, k0], and g(gamma) = (36-16 sqrt5)/(13-sqrt5) = (97-43 sqrt5)/41 all recomputed.
- Three cases of the theorem: c = 1 + delta/2 is excluded by irrationality; c = 2 forces a union of cycles. Not attained: equality for 1 + delta/2 < c < 2 would force all components K_2, so c = 1. Approached by x C_5 + y K_2, c -> gamma through rationals.
- Numerics (evidence): n <= 160, 2001 and 4000 values of c: no slack below -4e-15.

**Part B/C, the reduction.**
- (N) implies the claim: k_v = d_G(v), c = dbar gives X = L - cI, trace 0. Each graph uses one value of c, and the induction runs at fixed c and b. So gluing of cells or ranges is only the statement that c lies in some closed cell; dbar <= 1 is inside the first cell. No monotonicity in c is needed.
- Deletion: d_H(v) falls, k_v stays, so d <= k <= Delta persists. Isolated vertices: any label, uses 0 <= b <= 1. High G: correct.
- Leaf: pinching to {u,v}, tau(H) <= 1 + tau(H-u-v). Both labels may be any integers in 1..Delta, and (K2) is indeed required and checked for all of them. K_2 components are this case. The formula for Phi(K_2;k,k') is right.
- Case (3): all d >= 2, so only types 2 <= d <= k <= Delta occur. After removing N[v] the induction hypothesis (N) is used, not case (3), so smaller degrees in H[S] do no harm. sum T_v >= 0 suffices.
- L1, L2, L3 correct (Th_v = 0 is impossible for a non-isolated v). (2.1), (K), (R) correct; the term 2e(B)/d >= 0 is dropped in the right direction.
- (S): correct. Non-adjacent u,w have M_uw = N_uw, so |M_uw| <= sqrt(nu_u nu_w) whatever the signs of p_u, p_w; with |K_uw| <= sqrt(K_uu K_ww) and AM-GM the contribution is <= 0. The earlier error (m instead of nu) is not present.
  K depends on the current type only, and (S) is applied to one graph at a time, so evaluating it after peeling is legitimate.
- Edge averaging: the identity for sum T_v is right; it needs kap <= 1 and lam >= 0 on [0,cap], both checked. G < a and G(cap) >= a give m < cap, since G has slope 1 in m. cap = 0 gives G >= a, so such types cannot occur in case (3).
- B7: 2a <= 8 sqrt3 - 12 and 2a <= 12/7 at c = 3 recomputed; correct.

**Certificate logic.** Degrees (5,3,3,3) correct (my checker builds the polynomials symbolically and stops if a degree is exceeded). Th_u Th_v > 0, so F >= 0 gives E' >= 0. t^2 <= mu_u mu_v <= 4 and (1-t)^2 <= nu_u nu_v <= 9/4 give [-1/2, 2]; both bounds verified on every cell. All pairs with positive caps have a root.

**Examples.** alpha by exhaustion: M_8 3, C_12(2,3) 4 (triangle-free, 4-regular). Characteristic polynomials as stated. 5 K_3 + 2 M_8: LE = 1220/31, ratio 61/31. Mixture ratio (2c^2-12c+48)/(18-c); derivative 0 and second derivative > 0 at c* = 18 - 4 sqrt15, value 16 sqrt15 - 60.
c* is irrational, so K_3/M_8 mixtures do not attain it. 4 K_3 + C_12(2,3): LE = 30, tau = 16.

## 2. Independent exact checker (`mychk.py`, output `mychk.out`)

Written from PROOF_S1.md and the certificate files before opening chk_s1.py or the generators. Method differs from the author's: symbolic polynomials, exact change of basis to Bernstein form on the root, integer midpoint subdivision (author: interpolation on each leaf).
(K2) by exact minima of quadratics. All nine files accepted, first run, with the same numbers of cells, roots, leaves and the same smallest coefficients as the author:

| file | roots | leaves | smallest coefficient |
|---|---|---|---|
| d3 | 54 | 877 | 5.2e-7 |
| d3_0_2 | 24 | 172 | 4.9e-5 |
| d3_2_22 | 12 | 85 | 3.8e-4 |
| d3_28_3 | 12 | 110 | 4.7e-4 |
| d3_e1 | 18 | 115 | 3.5e-5 |
| d3_e2 | 6 | 155 | 3.7e-5 |
| d4_lo | 111 | 570 | 1.9e-5 |
| d4_hi | 93 | 685 | 5.2e-7 |
| d4 | 15 | 68 | 2.4e-5 |

Mutations (`mut.py`, on d3_2_22; 8 kinds: larger a, larger range, missing root, zeroed leaf, negative y, changed om, changed b, kap > 1): all rejected.
chk_s1.py, read afterwards: sound. It relies on `assert`, so it must not be run with `python -O`.

## 3. Second method, without the trees (`bb3.cpp`, output `bb3.out`)

Subdivision from the multipliers only, with its own search for y. E' is evaluated from its definition in B5 and interpolated. Double precision with margin 1e-10, not directed rounding, so strong evidence and not a proof. Every box of all nine files resolved.
Smallest E' found by random search plus local descent over feasible states:

| d3 | d3_0_2 | d3_2_22 | d3_28_3 | d3_e1 | d3_e2 | d4_lo | d4_hi | d4 |
|---|---|---|---|---|---|---|---|---|
| .0012 | .0080 | .0163 | .0107 | .0060 | .0112 | .0071 | .0042 | .0588 |

Control: with 2a raised to 93/50 on the cell [5/2, 51/20] the search did not finish in 100 s, that is, it proved nothing, as it should.
History: two earlier versions were too slow on d3 (up to 2.4 million boxes in one cell) and were stopped and deleted. Only the search for y and the branching were changed, not the inequality.

## 4. Attacks (`gen.cpp`, `attack.py`, `part3.py`; floating point)

- Pool: all connected graphs with max degree <= 3, n <= 12, and max degree <= 4, n <= 9 (own generator; the numbers per n agree with the known sequences as I remember them). For 60 values of c in each range the best constant over ALL mixtures was computed from the dual problem.
  No violation. Minima on the grid: 1.96774 for degree 3 (c = 2.505), 1.9288 for degree 4 (c = 2.999; the pool stops at n = 9, so it does not contain C_12(2,3)). Connected graphs: minimum 2.
- (N) with admissible labels: about 2 million tests (n <= 8, n <= 7), all labels for n <= 5 on finer grids. Never negative. Smallest slack with n >= 2: 0 for K_2 with labels (1,1) at c = 1.2 in d3_e1 (equality, allowed), .0034 for K_3 in d3.
- True M, N on 15000 random labelled graphs with all degrees >= 2, many with non-adjacent pairs of opposite sign: identity to 2e-13; R_u >= -2e-15; sum C_K >= 0; L3 to 3e-14; E' >= .0033 on edges with G_u, G_v < a.

## 5. Corrections to make

1. **Tree syntax is not specified.** Section B6 describes the content but not the format. Add: "`R q i j` starts the root for cell q (from 0) and types i <= j in the order of the multiplier file; then the tree in pre-order; `S k` halves axis k (0 = c, 1 = m_u, 2 = m_v, 3 = t), lower half first; `L y1 ... y6` is a leaf, y in units of 1/4096." I guessed this and it was right.
2. d4 is listed as [358/100, 4] but its command in all.ok asks for [359/100, 4]. Harmless; make them agree.
3. B6, bound on nu: say that for p >= 0, nu = m <= G < a.
4. chk_s1.py: replace `assert` by explicit failures.
5. State in the theorem that part (ii) of B2 depends on the certificate n3_c3.59 of bounded-degree.
6. The title of section C and the abstract should call lambda_3 = 16 sqrt15 - 60 and lambda_4 = 15/8 conjectures wherever they appear (the text does; keep it so in a paper).

## 6. Statements for a paper

**Theorem 1.** Let G have maximum degree at most 2 and at least one edge. Then LE(G) > ((43 sqrt5 - 15)/41) tau(G), and the constant (1.97929...) cannot be increased. If G is connected, LE(G) >= 2 tau(G), with equality for K_2, C_3 and C_4.

**Theorem 2 (computer-assisted).** Let G have maximum degree at most 3 and mean degree d. Then LE(G) >= (11/6) tau(G). Moreover LE(G) >= (48/25) tau(G) if d <= 2; LE(G) >= (93/50) tau(G) if 2 <= d <= 11/5 or d >= 14/5; LE(G) >= (246/125) tau(G) if d <= 67/50 or d >= 149/50.

**Theorem 3 (computer-assisted).** Let G have maximum degree at most 4 and mean degree d. Then LE(G) >= (12/7) tau(G), and LE(G) >= (7/4) tau(G) unless 293/100 < d < 61/20.

**Proposition 4.** The best constants lambda_3, lambda_4 for maximum degree at most 3 and 4 satisfy 11/6 <= lambda_3 <= 16 sqrt15 - 60 = 1.96773... and 12/7 <= lambda_4 <= 15/8. The value 15/8 is attained by 4 K_3 + C_12(2,3).

## 7. Not checked

- The 12/7 theorem of bounded-degree (I read its statement and range, and the range covers the window; I did not redo its proof or certificate).
- The exhaustive runs C3 to C5 beyond my own pool (n <= 12 and n <= 9), the annealing, the "NUMERICAL" remarks in B7, novelty and literature.
- The generators mkcert.py, lpu.py, gens1.cpp (not trusted by the proof, not read). The author's test scripts were not re-run; upper_check.py was read, not run.
- Nothing was checked in Lean.
