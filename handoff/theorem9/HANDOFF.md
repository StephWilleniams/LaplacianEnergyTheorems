# HANDOFF (31 December 2026) - elementary proof of LE >= (8/5) tau for more mean degrees
Work was stopped by the user. Nothing is running. Read PROOF.md first. (HANDOVER.md is the OLDER note, from before this work; NOTES.md is my diary.)

## 1. State of knowledge, strictly
* PROVED on paper by the author, NOT refereed, NOT in Lean: the reduction to the edge inequality (PROOF.md secs 2-8).
* ACCEPTED BY THE EXACT CHECKER (`chky.py`, rational/integer arithmetic): only the slice **[4.98, 5]** (certY/y_4.98_5, 3008 boxes; accepted by the version now saved as chky_as_run.py; the present version only has one more side condition, which this file passes).
  Also one trial file for [8.5,8.52], since overwritten.
* FLOATING POINT ONLY (the generator reported a complete tree; the trees have NOT been run through chky.py): the other 49 slices in certY/. All 50 files pass all exact SIDE conditions (not the box tests).
* No certificate at all: [9.36, 9.72], [10.11, 10.70], [11.12, 11.34], [12.13, 12.29] (the run was interrupted at 9.36). Only LP margins exist there.

## 2. Slices in certY/ (file y_LO_HI.txt/.tree), 27,520 boxes in all
| range, covered without holes | slices | boxes | exact checker |
|---|---|---|---|
| [4.76, 4.98] | 2 | 496 | not run |
| [4.98, 5] | 1 | 3008 | ACCEPTED |
| [5, 5.01] | 1 | 3165 | not run |
| [5.01, 5.90] | 7 | 1781 | not run |
| [6.04, 6.82] | 8 | 2995 | not run |
| [7.07, 7.77] | 11 | 5613 | not run |
| [8.09, 8.74] | 12 | 7291 | not run |
| [9.10, 9.36] | 8 | 3171 | not run |

## 3. How to run
* Checker: `python3 chky.py certY/y_*.txt` (one core; about 9 s for 200 boxes, 40-50 s for the 3000-box slices; perhaps 15-25 minutes in all; needs numpy). Exit code 0 iff all accepted.
* Generator: `g++ -O3 -march=native -ffast-math -o geny geny.cpp`; `./geny NAME.txt NAME.tree MAXLEAVES` prints OK or FAIL with the box. Floating point, not trusted.
* Search: `python3 drive2.py TAG lo:hi [lo:hi ...]` (LP + rounding + generator, widths .2 down to .005, three levels of cells; log d2_TAG.log, output certY/). To resume: `python3 drive2.py F 9.36:9.72 10.11:10.70 11.12:11.34 12.13:12.29`. Needs numpy, scipy, numba, highspy.
  `five2.py` made the two slices at 5 (b = 16/25, hand cells j = 4, one class per degree, m-intervals split at .35).
* lpc.py: LP with adversary (class C); wr.py: rounding and file writing; drive.py: `attempt`. mapY.py -> mapA.txt: LP margin at step .02 for c from 4.76 to 16 (floating point; computed before z was shared inside the LP, so slightly optimistic).
* File formats: PROOF.md section 8.

## 4. Intervals suggested for the theorem (IF all certificates are accepted and a referee agrees)
 mean degree <= 5.90 (with bounded-degree for <= 4.77), [6.04, 6.82], [7.07, 7.77], [8.09, 8.74], and, once made, [9.10, 9.72], [10.11, 10.70]. The Lean theorem for fractional part [9/32,1/2] is contained in these up to 10.5 and continues above.
 LP margins are positive also near [11.12,11.34], [12.13,12.29] and in shorter pieces; I would leave them out, except as a remark.

## 5. Tests made
* test_elem.py (floating point, true matrices), run once on an EARLIER set of slices (attic/old2, range 4.76-8.7), not on the present certY: 9838 instances of (S), smallest slack 0, none negative; 728 reduced graphs, 4170 edges: smallest E' = .0038; families K,R,R',Y,S3, T_v <= Phi-RHS and sum T >= sum E' hold up to 1e-14.
  28563 unions of standard graphs with mean degree in that set: smallest LE/tau 1.88. That set did NOT reach 9.1, so the critical family near 9 (GQ(2,4) with copies of K_9; exactly 8/5 at mean degree 9) is untested. Repeat with certY, including 9.1 upwards: `python3 test_elem.py SEED REPS`.
* Mutation tests were made for the older checker only (attic/chkc.py, format without Y): all 11 mutants rejected. Not repeated for chky.py.

## 6. Obstructions (floating point)
* Without penalty (S) is false near integers (PROOF.md sec 0; obst.py).
* Just below 6, 7, 8, ... (5.905-6.035, 6.83-7.06, 7.78-8.08, 8.75-9.09, ...) the LP is negative with all families tried (K,R,Q,R',Q',S3,N-cube,commutator,Y,Y*,triangles, general penalty tables). Three patterns bind: K_n; K_2 with both j = n+1; the (n+1)-regular triangle-free pattern with nu = m, t = 1-m.
  Dropping the K_2 constraint altogether does not repair it (c = 6: -.023, c = 8: -.084). At c = 9 exactly the constant 8/5 is attained, so no margin is possible there.
* Idea not tried to the end: deleting N[v] and N[w] together for non-adjacent v, w gains sum over common neighbours of (a - g_x).

## 7. Next steps, in this order
1. Run chky.py on all of certY. 2. Referee for PROOF.md (least certain: sec 4 count of lost edges, sec 6 shared z, sec 8 range of t, which was added last). 3. Independent second checker from PROOF.md. 4. Finish 9.36-9.72 and 10.11-10.70. 5. Repeat tests and mutations. 6. Lean: penalty, K, R, R', S (K constant on j), Y with z per leaf shared by class ends, hand flag; degree (5,3,3,3), 384 coefficients per test.

## 8. Files
KEEP: PROOF.md, HANDOFF.md, NOTES.md, certY/ (1.7 MB), chky.py, chky_as_run.py, geny.cpp, lpc.py, wr.py, drive.py, drive2.py, five.py, five2.py, test_elem.py, sidechk.py, obst.py, mapA.txt, mapY.py, d2_E.log (together under 0.2 MB).
USEFUL, not needed: lpx.py, lpp.py, lpg.py (exploratory LPs with the other families), HANDOVER.md, bounded.py, bounded3.py (not mine).
CAN GO: attic/ (superseded programs and certificates, about 3.5 MB), try/ (scratch, 1.3 MB), __pycache__, geny (binary).
