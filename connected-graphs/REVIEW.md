# REVIEW15: referee report on s3/PROOF_S3.md

## Verdict
| claim | verdict | label for a paper |
|---|---|---|
| Lemmas 1-4, section A2 | correct | proved |
| A, n <= 10 | confirmed by our own brute force over all graphs, ties settled exactly | complete floating-point enumeration (long double), equality cases exact |
| A, n = 11 to 14 | no error found; large parts repeated independently, with identical results | floating-point computation with measured error |
| B (1064 vertices) | correct | proved, using exact computation (characteristic polynomials, alpha(GQ(3,9)) = 16) |
| C (Propositions 5-7, B5) | correct | proved; B5 can be made self-contained |

## 1. The argument of Part A
* Lemma 1: |X|_vv >= ||X||_*/n for some v; X[S] = M[S] - N[S]; the factors telescope. Applied afresh to X[S] each time. Correct.
* Lemma 2: tau(G) = n - alpha(G) <= n - alpha(S), as an independent set of G[S] is one of G. Strictness is inherited from LE < 2tau.
* A2: d = (2/n)(m_H + sum e_u + y), because the edges of G are those inside S, between S and the rest (sum e_u), and outside (y). 0 <= e_u <= n-k, 0 <= y <= C(n-k,2). Correct. X[S] = -(A_H - W), W diagonal, so (F) follows.
* Both tests are minima over sets invariant under relabelling, so they depend only on the isomorphism class. The labels e, y are never carried up a level, so no compatibility between levels is needed.
* Disconnected graphs: there is no connectivity test before the last level in phase1, phase2, labf or climb. geng is called without -c.
* T(H) = 2k(1-alpha/n) increases with n, so the lists made with n = 15 serve n <= 15. n = 11: f(H) <= LE(H) < 22(1-alpha/11) <= 22(1-alpha/15).
* Lemma 3(a), (b): correct. fmin.h and lab.h compute exactly these expressions; signs checked term by term (tr, +d trU, -(2/n) m trU, the box terms with lo = 0, hi = j).
* phase1.cpp has TN = 15 and margin 0.01 as stated. Its header comment says alpha/17: stale, correct it. Discard is `lb >= T`, so a NaN keeps the graph. In the last level and in phase2's direct test a NaN would LOSE the graph,
  but none can arise (the 1e-20 under the root keeps the denominator positive) and the logs contain none.
* Twin rule: correct (adjacent and non-adjacent twin classes are disjoint, so the relation is an equivalence). Our repeat does not use it.
* Exact ties: the margin is on the keeping side at every filter; at the last level all values below 0.3 or 0.4 are listed.
* Logs: 2000 distinct parts in log.txt and p2.log, sums 1,018,997,864 / 1,006,700,565 / 35,154,053, file sizes agree; parents 662,877 and 260,393 agree.

## 2. Independent repeat
Own code, sharing nothing with s3 except geng and nauty-labelg: double precision, no eigenvalue solver. The contraction is U = p(p(...p(Z/R))), R >= ||Z||, p(x) = x(3-x^2)/2. p maps [-1,1] into itself with p(1) = 1, p'(1) = 0, so a rounding error in one step
is not carried on: ||U|| <= 1 + local error of the last step (< 1e-12 for order <= 14 by the standard inner-product bound). The bounds are then evaluated from the entries of U, and 1e-7 is subtracted. All 2^k neighbourhoods are tried, no twin rule.
1. n <= 10: brute force over all graphs. No violator. Climb from all 6-vertex graphs against brute force: identical lists for n = 7, 8 (DEL 0; 8 also 1.5), 9 (0, .5, 1, 1.999), 10 (0, 1). Counts 10, 27, 221 and 59 agree with s3.
   All equality cases for n <= 9, and the 10 at n = 10, are exact. (One at n = 9 is not regular, and is disconnected: "all ties are regular" is about connected graphs, n = 12 to 14.)
2. n = 12 from s3's level-11 list: 2,523,136 children, no violator, 22 ties, all exact, 7 connected: the seven listed.
3. n = 13 from s3's level-11 list, both levels: 93,265,920 and 17,334,272 children. Exactly two violators, 2 sqrt5 - 60/13 and 4 sqrt2 - 76/13. One connected tie, K_13.
4. n = 14, last level complete from s3's 13-vertex list: 173,678,592 children. One violator, exactly -2/7. Four connected ties, the four listed.
   Lower levels by random sample: 20,000 of 662,877 parents (40,960,000 children) and 5,000 of 260,393 (20,480,000 children). Every class our tests keep and s3's lists lack (296 and 1) was certified as rightly discarded.
5. Level 11 repeated from geng: 460 of the 2000 parts (0-457, 700, 1500) = 335,325,810 graphs, 32.9 % of all. Only violator C_5 + 3K_2, exactly 2 sqrt5 - 50/11; only connected tie K_11.
   Our labelled lists on these parts have 78, 3,397 and 72,377 graphs for n = 12, 13, 14. Those absent from s3's lists (0, 243, 2,041) were all certified as rightly discarded.
6. phase1's discards at its own threshold 22(1-alpha/15): all 14,953,900 discarded graphs in 26 parts (24 random, and 1, 88) certified: all but 263 by the compiled code, those 263 by exact rational certificates.
7. Random sample of 2,000 discarded graphs from 100 random parts: 2,000 exact certificates (rational U with zero diagonal, I-U and I+U positive definite by exact LDL^T, tr(UA) >= 22(1-alpha/15)). No failure.
No wrong discard was found anywhere.
Not repeated: 67 % of level 11 (outside the random parts of items 6 and 7), and 97-98 % of the two lower climbs for n = 14. `bash runall.sh` resumes the full repeat; `l14/` holds the finished parts.

## 3. Part B
GQ(3,9) rebuilt as the 112 points of the elliptic quadric in PG(5,3): srg(112,30,2,10) checked. Full 1064 x 1064 Laplacian: connected, m = 14896, mean degree 28. Colour refinement gives 7 cells (3, 25, 3, 90, 243, 25, 675). The trivial-sector polynomial is x(x-28)(quintic), as stated.
Whole characteristic polynomial: x (x-28)^944 (x-40)^60 q5 q3^2 q2^24; checked at 6 random points modulo two primes, and it follows from the symmetry argument.
Exact root isolation: 29 eigenvalues below 28, LE = 1620.348053853..., LE/990 = 1.636715205912..., with 1.636715 < ratio < 1.636716 in rational arithmetic. alpha(GQ(3,9)) = 16 by our own search (uses Witt transitivity on non-collinear pairs), alpha(G) = 74, tau = 990.

## 4. Part C, by hand
* Prop. 5: correct. Bridges give d'n <= dn - 2; monotonicity of tr Z^+ is used twice in the right direction; the passage from irrational weights works because raising d makes the constraint strict (sum p_i n_i > 0) and sum p_i tau_i > 0. Weights equal to 0 stay 0.
  Table recomputed by hand: all five rows right, given alpha = 21, 22, 22, 6 for the 162-vertex graph, McLaughlin, Higman-Sims, GQ(2,4). These are quoted, so cite a source.
* Prop. 7: correct. 4N-1 edges connecting 4N components must be a tree of bridges. z_C(u)^2 = 20/27 and 8/9; rank 10N; 36N + 92N/27 - 40N/27; ratio 2048/1215.
* B5: correct. A proof that needs no reference: for bipartite G with signature S, X - SXS = -2A, so LE >= ||A||_*. With U the adjacency matrix of a maximum matching, ||U|| <= 1 and tr(UA) = 2 nu = 2 tau (Koenig).
* B4 depends on the 36/25 theorem and on large-degree/PROOF.md, neither checked here. "That route is closed" is conditional on the latter.

## 5. Gaps and fixes
1. A5 item 2: rounding is measured, not bounded, and the bracketed "crude worst case" is not a proof. Fix: say so, or finish `runall.sh`, whose error bound is provable. Even then the result relies on compiler, processor, geng and nauty-labelg.
2. The counts "after (F)", "after (L)", "level 12/13 classes" depend on how well the program searches for U: we get 4,232 where s3 has 5,004. Say in the table that they are not mathematical invariants.
3. run14.sh, run14b.sh: a crash of nauty-labelg would go unnoticed (errors to /dev/null, no pipefail). Add `set -o pipefail` and compare line counts. Our samples show no loss.
4. n <= 10 may now be stated in the same theorem; brute force takes minutes.
5. Correct the comment alpha/17 in phase1.cpp.
6. Theorem A should say "computational result". The upper end 18 is exact: `Q~~wO??????G?~?~?^_Fy?~?B{?` is connected, LE - 2tau = -0.386375686...; `QTm|y@??PAGF?QOLgBI@t?\k@y_` has -0.531713662...

## 6. Statement for the paper
> **Computational result.** A complete enumeration in floating-point arithmetic found no connected graph on at most 14 vertices with LE(G) < 2 tau(G). Among all graphs on at most 14 vertices it found exactly four with LE < 2 tau, all disconnected: C_5 + 3K_2 (n = 11), C_5 + 4K_2 and one further graph (n = 13), and one graph on 14 vertices.
> For these four the inequality was verified exactly, and every connected graph on 11 to 14 vertices found with |LE - 2 tau| < 10^-6 satisfies LE = 2 tau exactly. The search rests on a proved deletion lemma. Its rounding error was measured (at most 1.6 x 10^-4 in 2.5 x 10^7 bounds, against a safety margin of 10^-2), not bounded rigorously.
> A second program, with a different algorithm and double precision, confirmed n <= 10 in full, n = 12 and 13 from the 11-vertex lists, the last step for n = 14, and one third of the 11-vertex stage.
> Since a connected graph on 18 vertices with LE < 2 tau is known, the smallest one has between 15 and 18 vertices, the lower end depending on this computation.
>
> **Proposition (proved, with exact computation).** There is a connected graph with 1064 vertices, 14896 edges and tau = 990 with 1.636715 < LE/tau < 1.636716. Hence the infimum of LE/tau over connected graphs is less than 1.636716.

Do not write "we prove that no connected graph on at most 14 vertices ...".

## 7. Files for a public repository
From s3: simd.h, fmin.h, eigd.h, lab.h, phase1.cpp, phase2.cpp, labf.cpp, climb.cpp, b2g.py, run14.sh, run14b.sh; checks: audit.cpp, fminA.h, labA.h, climbT.cpp, brute.cpp, plumb.py, chain.py, ties.py, util.py; Part B: best.py, join.py; logs: l11/log.txt (76 kB), p2.log, labf.log, climb14.log, climb14b.log, v12.txt, v13.txt, v14.txt; PROOF_S3.md.
Lists: L11_12.g6 (15 kB), L12_13.g6 (65 kB), L11_13.g6 (0.5 MB), L13_14.g6 (0.3 MB). Give only checksums for the larger ones (md5 L11_14.g6 20d1223f4f7fbfffbfff581a16064087, L12_14.g6 3ac16e63260cf9db6cdfa9ed1c300ef6).
From review15: core.h, climb.cpp, lev11.cpp, brute.cpp, recheck.cpp, cert.py, recheck_fails.py, labduel.py, exact.py, partB.py, e2e.sh, runall.sh, fin.sh, l14/log.txt, rc_*.txt, rcfix_*.txt, cert2.txt, partB.log, fin.log, X13.txt, X14.txt. (Paths to s3 are hard-coded in lev11.cpp, recheck.cpp and cert.py.)
Leave out: l11/*.bin, f11_*.bin, L11_15.*, all binaries. State nauty 2.8.8, g++ 13.3 and the AVX-512 requirement.
