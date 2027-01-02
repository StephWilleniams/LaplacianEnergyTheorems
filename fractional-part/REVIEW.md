# REVIEW16: independent check of /home/claude/n1/PROOF.md (sections 1 and 4; briefly 2 and 3)
An AI referee's report; not a human or Lean check.

## Verdicts
| claim | verdict |
|---|---|
| Section 1, (F1)-(F4) and minors | correct |
| 4.1 reduction (i)-(v), (4.1), (C1)-(C4) | correct |
| 4.2 (K), (R), (R'), (S) | correct with the stated hypotheses |
| 4.3 (EI) implies (L); only 1/d in {1/2,1/3,0} needed | correct |
| 4.4 certificate | verified in exact integer arithmetic, all 7 strips |
| Theorem L, Corollary (LE for f in [9/32,1/2], QE for f in [1/2,23/32]) | no error found; proof complete, computer-assisted |
| Theorem N, Theorem V, LD counterexample (n=82) | correct |

## Hand check: the points most likely to fail
* Hypothesis is on p_v only, not on degrees, so it survives deletion; phi and b stay fixed. RHS(empty)=0.
* (ii) needs G_x>=a only; (iii) is monotone in k. Tightest: b(1+f1)=.8008 (strip 1), .8009 (strip 3).
* (iv) covers degree 1 and K_2; tau drops by at most 1. (1,2) at b=.612, phi=.5 needs the sqrt(5/4) bound (2.118>=2.024).
* Triangles enter (R),(R') only through +2e/d >= 0, which is dropped. mu_u=0 forces t=0, so (R') is |p|s^2 d/D there. (R') uses p_u<=0; only k=0 uses it.
* (S): Schur product is PSD for K>=0; non-adjacent terms are <=0 by AM-GM since |M_uw|=|N_uw|<=sqrt(nu_u nu_w). K_uv is a Gram matrix in the vertex states, so it is PSD on V for any graph.
* One-ended multipliers factor out of the sum over v~u; K_uv needs both ends and is used only in (S).
* E = e(u;v)+e(v;u)+2K t^3; each 1/d occurs linearly in its own e. 1/d=0 is only an end point of the convex hull. No degree bound is used.
* Trace zero gives LE=2 tr X^+ for the whole graph. (L) is applied once to all of G, with one dbar; components need not have mean degree dbar. dbar<1 is allowed.

## Own checker, ex16.py (written before any program was opened)
Exact integers. D_u D_v E is a polynomial of degree <=(5,5,5,3) in (phi,m_u,m_v,t). A box passes if all Bernstein coefficients of
D_uD_vE - y1(mu mu-t^2) - y2(nu nu-(1-t)^2) - y3(a-G_u) - y4(a-G_v) are >0 for rational y>=0, or if one constraint has only negative coefficients. Floats only propose y and the cut.
Exact knots, so the text's argument about neighbouring doubles is not needed. (C1)-(C4), signs and 2^-20 multiples also checked exactly.
| strip | pairs | boxes | max depth | result |
|---|---|---|---|---|
| 9/32..5/16 | 2628 | 10538 | 8 | PROVED |
| 5/16..11/32 | 2628 | 10756 | 10 | PROVED |
| 11/32..3/8 | 2628 | 10146 | 6 | PROVED |
| 3/8..13/32 | 2628 | 11116 | 5 | PROVED |
| 13/32..7/16 | 2628 | 11028 | 25 | PROVED |
| 7/16..15/32 | 2628 | 11608 | 8 | PROVED |
| 15/32..1/2 | 2628 | 12414 | 22 | PROVED |
Self-test (t1.py): polynomials agree with a separate direct evaluation of E to 1.4e-14; Bernstein tensors and subdivision agree exactly at random rational points.

## Damaged certificates (t2.py, strip 3/8..13/32; stops after 4 failures or 40 s)
Rejected, with sampled admissible points E<0: kappa/2, lam*.7, lam*1.3, K=0, a sign flip in w, classes swapped, one knot of lam +.5, strip to 1/2, a=.84, b=.65 (the last three also break a side condition). kappa=1.2: rejected by the sign condition (one pair also failed, no E<0 found).
Setting all r_l=0 was NOT rejected; see Finding 1. The checker is not at fault: r only has to be >=0.

## Tests on true matrices (floating point)
* t1.py, 4000 matrices per strip, with triangles, degree 1, zero mu or nu, p of both signs: (K),(R),(R'),(S),(F3) never below -1.2e-14. Smallest slack of (L) .0206. 1748 graphs in case (v): sum T - sum E >= 0, smallest E .023.
* t3.py: 1161 graphs (all connected ones on <=7 vertices, K_n to 44, K_{s,s} with matchings, C_n, GQ(2,4), Clebsch, Schlaefli, Higman-Sims, M22, Gewirtz, Hoffman-Singleton). For fixed dbar the best disjoint mixture is a linear program, so all mixtures of the pool with real weights are covered. Grid: dbar=j+i/64, j<=25.
  Smallest LE/tau in the range: 1.828 (K_9 + GQ(2,4), f=1/2). Smallest QE/tau: 1.804 (K_13 + GQ(2,4), f=1/2). Bound: 1.6. At integer dbar the same pool gives 1.600 (LE) and 1.568 (QE).
  Hill climbing on graphs with 7-13 vertices: 1.98 (LE), 1.87 (QE).

## Findings (none affects correctness)
1. (R') is superfluous in 4 strips: with r=0 the same certificates pass exactly on 11/32..3/8, 3/8..13/32, 13/32..7/16, 15/32..1/2 (rzero.py). In the other three, 84, 96 and 3 pairs fail within 400 boxes (E<0 found by sampling in the first two strips; in 7/16..15/32 none found, so those 3 may only need more boxes). Re-optimising there might remove (R') from the paper.
2. The multipliers in the .txt files are shortest decimal forms of doubles (.9999990463256836 means 1-2^-20). Section 4.4 calls them exact without saying they must be read as doubles. Fix: say so, or print integers over 2^20.
3. Section 4.4 says this is not exact arithmetic. ex16.py now supplies that; the neighbouring-doubles paragraph can go if it becomes the main checker.
4. chk does not test (C4) (as the text says). ex16 does.
5. Section 2, "No other b helps": the limit "hubs of large degree give every (K,P)" is only sketched. The inequalities for K_c, K_2 and K_{c+2} are right. Write the limit out if it is used. The c>=5 counterexamples do not need it.

## Sections 2 and 3
LD: eigenvalues, M_xx=1+c/(c+L) and the threshold L>5c^2/(c-4)-c re-derived; smallest n = 127, 92, 83, 82, 83, 84 for c=5..10; demand 165/328 at c=8. Theorem N: averaging, the three ranges of t and equality for K_n re-derived; 12000 tests, min slack -2e-15. Theorem V: blow-up and minimax argument correct; 1500 tests, min margin .038. The corollary for a=b=2/3 is correct.

## Literature (short search, not a review)
Four web searches and four papers (read through a page-summary tool) gave no Laplacian energy bound that depends on the fractional part of 2m/n. 'On Laplacian energy in terms of graph invariants' (Appl. Math. Comput. 268, 2015; abstract only) has lower bounds in n, m and the first Zagreb index, and vertex cover number only in upper bounds. arXiv 2507.00798 treats E>=2tau for adjacency energy. arXiv 2609.06442 is an upper bound for LE.

## Statement for the paper
**Theorem.** Let G be a finite simple graph with mean degree dbar, vertex cover number tau, and f = dbar - floor(dbar). If 9/32 <= f <= 1/2 then ||L - dbar I||_* >= (8/5) tau. If 1/2 <= f <= 23/32 then ||Q - dbar I||_* >= (8/5) tau. More generally, for phi in [9/32,1/2] there is b=b(phi) in (0,1) with tr(P-A)^+ >= (4/5) tau(H) + b tr P for every finite simple H and every real diagonal P with entries in Z - phi. The proof is computer-assisted; the finite check was done in exact integer arithmetic.

## Not checked
Section 5 (strips with a=3/4 and 41/50, the upper-limit table); the equivalence (Wt) and its tests; the generator; chk.cpp and chk2.py as programs (I only read their logs and grepped chk.cpp afterwards); a formal proof; the known 28/19 and 4c/(3c-2) results that the text cites.
