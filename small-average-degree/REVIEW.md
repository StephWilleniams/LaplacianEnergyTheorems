# Referee report on /home/claude/elem/PROOF.md (LE >= (8/5) tau by induction with a penalty for lost edges)
1 January 2027. Independent referee; PROOF.md read as of 31 Dec 10:11; nothing in /home/claude/elem or in the repository was changed.

## Verdict
**No error found. The reduction (sections 0-8) is correct, and my own exact checker accepts all 91 certificates now in certY/.**
Result, as far as I can verify it: LE(G) >= (8/5)(n - alpha(G)) for every graph whose mean degree lies in
[4.76, 5.90], [6.04, 6.82], [7.07, 7.77], [8.09, 8.74], [9.10, 9.71], [10.11, 10.685]
(the first 50 slices give up to 9.36; 41 slices that appeared in certY at 11:21 today give [9.36, 9.71] and [10.11, 10.685]).
With bounded-degree (n = 4, mean degree <= 4.77) this gives all mean degrees <= 5.90.
Not checked by me: Lean; the search programs (not part of the proof). Everything is the work of AI agents; no human expert has read it.

## 1. The reduction, step by step (all re-derived by hand)
| step | result |
|---|---|
| Sec 0: LE = 2 Phi (trace 0), j = d kills the penalties, class closed under induced subgraphs with j kept, X(H-W) = X(H)[V-W] | correct |
| Empty graph; (i) isolated vertex (G_x >= 0, no neighbour so no loss) | correct |
| (2.1) | correct: the penalty of a remaining w grows by Delta_{j_w} times |N(w) n W| |
| (ii) peeling; which j survive | correct. The test "(1-b)(j-c) >= a + j Dbar at the first j above J, and 1-b >= Dbar" needs j >= c there; see correction C3 |
| (iii) tau(H) <= tau(H-N[v]) + d_v; (F2) | correct (Schur complement with D_v >= mu_v, nu_v; D_v > 0 for a non-isolated v). For w outside N[v], N(w) n N[v] = N(w) n N(v) |
| existence of a good vertex | sum_v T_v >= 0 gives one v with T_v >= 0; all v are non-isolated at that stage. Correct |
| Sec 4 count of lost edges | correct: a pair (v,w) non-adjacent, distinct, with common neighbour u is an ordered pair in N(u); each w has at most d_u - 1 partners |
| (K), (Y), (S3) | re-derived. (Y) holds for arbitrary z_v >= 0, so z may depend on everything, per ordered edge. K_{j_u j_v} is PSD on V as a pull-back of a PSD matrix on J |
| (R), (R') | re-derived from bounded-degree sec 3. Stated there for d >= 2; the proofs hold verbatim for d = 1 (V = 0, rho = t). (R') needs p_u <= 0, which is "r = 0 if j > n" |
| Sec 5 identity (4.1) - sum E' | every term checked; sum_{v~u}[t(1-t)/D_u - m_u/d_u] = |xi_u|^2/D_u; needs 0 <= kappa <= 1, lam, r, zeta >= 0, one multiplier per vertex for all its edges |
| both ends of an edge | E' is symmetric in (u,v) with (z_uv, z_vu) exchanged; roots i <= j with all (up to 4) combinations of ends suffice, also for i = j |
| Sec 6 | correct. With c, j, m, t, d_v, z_uv, z_vu fixed, E' = alpha/d_u + beta - gamma d_u exactly, gamma = Delta_{j_u} + Delta_{j_v} >= 0 (the terms -d Delta_u from g_u and -(d-1) Delta_v). alpha >= 0: decreasing; alpha < 0: concave. Then the same in d_v at each end. C1, C2 and the condition G <= B(d2) do not depend on d, so one set of hypotheses serves all corners; z must be common to the corners, y need not be. The checker format does exactly this |
| large j | all j outside J are removed in (ii): above J because G >= (1-b)(j-c) >= a + j Dbar >= a + d Dbar; below J because b(c-j) grows and a + j Dbar falls. j in J without cells: the covering test shows there is no admissible m >= 0 |
| large t | Sec 8, correct: t outside [-1,2] gives t^2(1-t)^2 > 4; m(m+|p|) <= B^2/(4b(1-b)) with B = a + j Dbar, maximum of a product of two affine functions; uses m >= 0 and G <= a + j Dbar, true after (ii) |
| D > 0 | F = D_u D_v E' - ...; F >= 0 gives E' >= 0 only where D_u D_v > 0, which holds (no isolated vertex) |
| closed ends | boxes are closed; slices share end points; at an integer end (c = 5) j = n+1 has p = 0 and both descriptions of the state agree |
| Lemma H | every line recomputed (t <= 0; 0 <= t <= a/(1+a); t >= 1/(1+a); between). |t| <= 1 comes from m <= 1 and C1. Hand-hand pairs have Delta = 0 and K = 0 at both ends, so E' has no z, no loss term and no cubic term. Correct |
| intervals | the 91 slices are contiguous without holes inside the six intervals above (exact rational end points compared) |

## 2. Errors
None.

## 3. Gaps
None that affects the result. Two places where the text relies on something it does not say (both enforced by the checkers):
* G1. Sec 3(ii), "for j above the list use (1-b)(j-c) >= ...": this is G_u >= h(p_u) only if j >= c. So J must reach at least n+1 (and begin at most at n+1). chky.py requires max J + 1 > n+1 and min J - 1 < n; mine max J + 1 >= n+1, min J - 1 <= n. Repair: correction C3.
* G2. Sec 8 gives the tree format by example only. The proof needs: exactly one root for every pair i <= j of cells not both hand; u = cell i, v = cell j; cells numbered from 0. Repair: correction C5.

## 4. Small corrections (exact text)
* C1. Status table, line "the edge inequality on the slices" and the sentence after the table are out of date. Replace by: "COMPUTER certificates. All 91 slices in certY/ are accepted by chky.py and by an independent exact checker (ref-elem/refchk.py)."
* C2. Sec 0 has no statement of the result. Add after (S): "**Theorem.** (S) holds on each slice in certY/. Hence LE(G) >= (8/5) tau(G) if the mean degree of G is in [4.76, 5.90], [6.04, 6.82], [7.07, 7.77], [8.09, 8.74], [9.10, 9.71] or [10.11, 10.685]."
* C3. Sec 3(ii), replace "for j above the list use (1-b)(j-c) >= a + j Dbar at the first such j and 1-b >= Dbar; below the list use b(c-j) >= a + j Dbar at the last such j." by "J contains n+1, or ends at n (so every j above J has j >= c, and every j below J has j <= c). For j above the list use G_u >= (1-b)(j-c) >= a + j Dbar at the first such j and 1-b >= Dbar; below the list (j >= 1) use G_u >= b(c-j) >= a + j Dbar at the last such j."
* C4. Sec 1, last line but one, replace "(R),(R'),(S3): bounded-degree sec 3." by "(R),(R'),(S3): bounded-degree sec 3; (R),(R') are stated there for d >= 2, but the proofs do not use it."
* C5. Sec 8, after "`R i j`": add "(cells are numbered from 0 in file order; u is cell i, v is cell j; every pair i <= j not both hand occurs exactly once)". After "(those that exist)": add "; if d1 = d2 that end has one value only".
* C6. Sec 8, "Side conditions": add "J consecutive, min J >= 1; 0 <= m0 <= m1; (a + (max J) Dbar)^2 <= 8b(1-b)" (the last is at present only in the paragraph on t).
* C7. Sec 8, range of t: after "with B := a + j Dbar >= G" add "(true for every vertex after 3(ii), as G < a + d Dbar - (j-d)Delta_j <= a + j Dbar)".
* C8. Sec 5, "(r = 0 if p_u > 0)" and Sec 8 "r = 0 if j > n" differ only at c = j = n+1, where p = 0; harmless, but say "r = 0 if j > n" in both places.
* C9. Sec 8, last sentence and the files: chky_as_run.py is no longer needed.

## 5. My checker (task 2)
`refchk.py`, written from PROOF.md alone before I opened chky.py. Fractions and Python integers only. Bernstein coefficients at degree (5,3,3,3) on the root box, then de Casteljau halving with integer matrices; it checks every side condition of sec 8, the two conditions of 3(ii), the t-condition, the degree bound, and that the set of roots is complete.
* Self-test: the integer Bernstein form against a direct evaluation of F from the formulas of secs 5 and 8 at random points of 40 random sub-boxes: 0 mismatches.
* `run_all.log`, `run_new.log`: **all 91 slices ACCEPTED**, 68,866 leaves, 117,824 leaf tests. This includes [4.98, 5] (3008 leaves) and [5, 5.01] (3165 leaves) and every slice of every interval. Cells, roots, leaves and tests agree slice by slice with chk_all.log / chk_new.log of chky.py.
* Differences between the two programs (none affects soundness):
  1. chky.py wants the roots in the fixed order and one item per line; mine takes any order and reads tokens.
  2. chky.py wants the first j above J to be > n+1 and the last below < n; mine >= n+1 and <= n.
  3. chky.py wants m0 < m1; mine m0 <= m1.
  4. chky.py keeps the power basis and converts to Bernstein form at each leaf; mine subdivides the Bernstein form.
  5. On malformed numbers chky.py ends with a Python traceback (exit code 1, no "REJECTED" line); mine prints REJECTED.
* Corrupted certificates. `mut_5.41.log`: 69 mutants of y_5.41_5.61 and the unchanged file as control, through both programs. `mut_5.log`: 16 mutants of y_5_5.01 (hand cells, b, Delta, theta, cover, missing root, truncation): all rejected by both.
  Of the 69, both accept 7, all legitimately: s changed (all r are 0 in that file); Delta_4 := Dbar, J without j = 8, w(8) changed (j = 4 and j = 8 have no admissible state in that slice); one y := 0 and z := 0 (twice) at leaves with slack. One differs: two roots exchanged with their trees (still a valid certificate): mine accepts, chky.py rejects (difference 1).

## 6. Attempts to break the theorem (task 3; floating point)
* `t1_unions.py`, `t1b_ratio.py` (theorem itself). A union with mean degree c and LE < (8/5) tau exists among given components iff no b has f_i >= b s_i for all i (f = LE_i(c) - 1.6 tau_i, s = 2e_i - c n_i). Library: 3449 graphs (K_1..K_30, K_{a,b}, complete multipartite, cocktail party, K_n minus matchings, cycles, cubes, Petersen, Clebsch, Shrikhande, Paley 5/13/17/29, triangular and lattice graphs and complements, Kneser, Hoffman-Singleton, GQ(2,4) and Schlaefli, all connected graphs on <= 7 vertices, 2000 random graphs on 8-14 vertices), c in steps of .002.
  GQ(2,4): alpha = 6 computed, tau = 21. GQ(2,4) + 3 K_9 has mean degree exactly 9 and LE = 72 = (8/5) 45: the window closes to 0.00000 at c = 9 and nowhere else.
  Smallest LE/tau over unions: [4.76,5.90] 1.818 (c = 5, complement of T(6) + K_5); [6.04,6.82] 1.883; [7.07,7.77] 1.872; [8.09,8.74] 1.726 (c = 8.74, GQ(2,4) + K_9); [9.10,9.71] 1.742 (c = 9.10, GQ(2,4) + K_9); [10.11,10.685] 1.927. No violation.
* `t2_S.py` (statement (S) with the b, Delta_j of each of the 91 files): 5,139,568 instances (1139 graphs, among them 150 induced subgraphs of GQ(2,4), with j = d, constant j, random j >= d; c at both ends, the middle and a random point). No violation. Smallest slack 0 (c = 5: K_5 with j = 4, K_1 with j = 5); next .0013 (K_2, j = 7, c = 6.04), .0035 (K_2, j = 6, c = 5.01), .0053 (K_9, j = 8, c = 9.10).
* `t3_local.py` (true matrices M = X^+, N = X^-, 27,279 instances over the 91 slices): (K), (R), (R') (s = 1/2 and random s), (Y) with random z, (S3) with the kernel of the file, (F2), Phi(H)-RHS(H) >= T_v + Phi(H')-RHS(H'), sum T_v >= (4.1) >= sum E' (random z and best z): all hold, smallest value -2e-12 (rounding). On 1116 reduced graphs (every vertex admissible; 42,589 edges) every admissible state had a cell and max_z E' >= -1.5e-16; the minimum is the equality case K_5, c = 5.

## 7. What I ran
refchk.py --selftest; refchk.py on 50 + 41 slices (about 75 minutes, one process); mutate.py (both checkers); t1_unions.py; t1b_ratio.py; t2_S.py; t3_local.py. Logs: run_all.log, run_new.log, mut_5.41.log, mut_5.log, t1.log, t1b.log, t2.log, t3.log; diary NOTES.md. All in /home/claude/ref-elem.
