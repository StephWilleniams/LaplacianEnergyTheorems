STATUS 2026-12-30: (*) not broken (tests N2, N16, N17, N29). PROVED: F(1/4) for P = I by hand, F(1/10) for all P with exact certificate (PROOF_P3.md; unrefereed). F(1/7), F(1/4) open.

# Working notes, Plan 3 (family F(kappa))

## N1. Reformulation (used everywhere below)
Q = P + I, B = A + I, X = Q - B.  F(kappa) <=> tr(Q-B)^+ + a alpha(G) >= b tr Q for all real diagonal Q.
SDP dual: min_P [tr(P-A)^+ - b tr P] = max{ -<Pi,A> : 0<=Pi<=I, diag Pi = b }.  slack(G) = that + a alpha - b n.
Regular graph, second eigenvalue r, k > r simple, mult(least part) < .8n: slack = 1.2 alpha - [ n(4-r)/5 + r - k ] at kappa=2/5 (P = rI).
Closed-twin blow-up by m turns (a,b) into (a/m, 1-m(1-b)); at kappa=2/5: m=2 gives (3/5,3/5), m=3 (2/5,2/5): both follow from the 4/3 theorem.
## N2. Exhaustive (exh.c, floating point, smoothed Newton in P; all connected graphs)
n<=9 (273k graphs): no violation of F(2/5). Smallest slack at kappa=.4: K_2,K_3: 0; n=4,5: .400; n=6: .3077 (EQjO); n=7: .499 (C_7); n=8: .5585; n=9: .5076.
## N3. Regular annealer (sareg.c) : fixed P = delta I recovers GQ(2,4) from random starts (T0 .3-.6, 20 s); with p optimised it does not. scan1.py/scan1.out = grid of (n,k,delta).
## N4. IDEA (h-weighted average). h_u := b - (1-b)mu_u - b nu_u (>0 after peeling), T_v = a - sum_{N[v]} h_u + |xi_v|^2/D_v.
Weights omega_v = h_v. If N = 0 (P >= A): sum h_v T_v = a sum h - h'(A+I)h >= sum h_v [a - h_v(1+p_v)] and h(1+p) <= 1/(4(1-b)), which is <= a iff (4 kappa-1)^2 <= 0,
i.e. exactly at kappa = 1/4. At kappa=1/4: 1 - q h = (mu+nu-1)^2/4 + nu(2-nu). To test: sum_v h_v T_v >= 0 at kappa = 1/4 for true matrices.
## N5. THEOREM P=I (hand proof, to be written up): for every graph  tr(I-A)^+ >= (3/2) n - alpha,  i.e.  sum (lambda_i - 1)^+ >= n/2 - alpha.  This is F(1/4) on the class P = I.
Proof idea: v with nu_v minimal. a=1,b=3/4, p=1: T_v = 1/2 + sum_{u~v}[nu_u - 1/2 + t(1-t)/(1+nu_v)], R_v = 1 + sum_u[nu_u - t^2/(1+nu_v)] >= 0 (three-point ineq.)
T_v - R_v/2 = (1/2) sum_u [nu_u - (nu_v+(1-t)^2)/(1+nu_v)] >= (1/2) sum_u (nu_u-nu_v)/(1+nu_v) >= 0 by (1-t)^2 <= nu_u nu_v.
## N6. Star-level (radius 1) information cannot give F(kappa) near 1/4 for small degrees: homogeneous fake state nu=0,t=1,mu=p, d-regular needs p>=sqrt(d) (three-point) while T_v>=0 needs
p >= [2+kappa-(2+4kappa)/(d+1)]/(1-kappa). d=2 fails for kappa > .0711; d=3 for kappa > .134; d=4 > .1818; d=5 > .2217; d>=6 never (kappa<=1/4). Double-star (edge ball) constraint repairs d>=3 up to 1/4.
## N7. Degree-2 vertices: FOLDING. v with neighbours u,w non-adjacent: replace v,u,w by one vertex v' ~ N(u) u N(w); alpha drops by exactly 1. X' = T'XT with column e_u+e_w+c e_v.
Succeeds if (1-c^2)(mu_v-b p_v)+2c(t_u+t_w-2b)-2(1-b)-2x >= 0, x = M_uw. Common neighbours give entry -2: enlarge the class to weights A_uv >= 1 on edges.
At kappa = 1/4, nu_v=0: fold works iff mu/4+1/mu >= 1/2+2x, N[v] works if mu/4+1/mu >= 5/4-x: always one of them. 
## N8. LP lpE.py (per-edge, star-level info, vertex weights omega(state,d) free or =1) [grid, evidence only]
d in {3,6,20,inf}: omega=1: kappa=1/10 +.067, kappa=1/7: 0 at the single fake state (p=1.75,nu=0,t=1,d=3). So F(1/7) by uniform averaging needs only: d=2 and the window p in (1.732,1.75) at d=3.
d>=6: kappa=1/5 feasible with free omega (+.038), kappa=1/4: -.008 (d=6, p 1.75). omega=1 fails at 1/5 (-.016), omega=D is worse.
## N9. DOUBLE SUBDIVISION reduction for adjacent degree-2 vertices u,v (path x-u-v-y): H' = H-{u,v}+xy has alpha(H')=alpha(H)-1 (x not~ y); if x~y just delete u,v.
X' = T'XT, columns e_x + c e_v, e_y + c' e_u, (1+c)(1+c')=2. Succeeds if a - 2b + (1-c^2)G_v+(1-c'^2)G_u - 2c N_xv - 2c' N_yu >= 0, G = (1-b)mu+b nu. For nu=0: mu_u+mu_v >= 2.414 suffices, any kappa.
x~y: deletion of {u,v} always succeeds (as the leaf step).
## N10. LP lpS.py: degree-independent multipliers, kappa=1/4, states with -1<=p<=1 only, all d>=2 (corners 1/d in {0,1/2}): FEASIBLE (value 0+, binding on the tight curve p=1). So F(1/4) for P<=I looks provable
at star level (omega=1 is not enough (-.059), free omega is). Class P<=I closed under induced subgraphs. For the Laplacian: Delta <= dbar+1.
## N11. N=0 case (P>=A) of F(kappa), kappa<=2/5, is a global statement: tr P >= 1'A1 = 2m and Caro-Wei: sum[ (a/(1-b))/(d+1) + d - b/(1-b) ] >= 0. At 1/4: 4/(d+1)+d>=3; at 2/5: 6/(d+1)+d>=4 (equality d=1,2).
## N12. Weighted class W: A_uv >= 1 on edges, 0 on non-edges. SDP test (wclass.py, all connected n<=6 + Pet,C7,C8): F(1/4), F(2/5) still true, same minima. (Allowing A_uw<=0 on non-edges: false, C_5.)
## N13. STAR FOLD (key move). v with N(v)=B not a clique; replace N[v] by one vertex z, column z = 1_B + c e_v, adjacent to everything adjacent to B (entries -sum A <= -1, class W).
alpha(G') <= alpha(G)-1 (if z in I': swap z for two independent vertices of B; if not: add v). Value: T_fold = [T_v without the xi bonus] + h_z, h_z = b-(1-b) z'Mz - b z'Nz, any real c.
For N=0: T_fold = a-db+(1-b)(mu+d^2/mu) (c=d/mu) >= 0 for ALL d and mu<b/(1-b) at kappa=1/4. So all the star-level fakes of N6 are killed by the fold.
If B is a clique then W=N[v] is a clique, deletion works by the clique case of F: Pi = bI-y(J-I).
## N14. Coordinator message (30 Dec): F(1/7) no longer needed for the 12/7 limit (p4/PROOF_P4.md). Useful device from there (their 1.1): reducible configurations. If I0 independent, N[I0] in Q, |I0|=i, then
F for G-Q implies F for G as soon as g_b(G[Q]) + a i - b|Q| >= 0 (g_b = min_P tr(P-A)^+ - b tr P, a small SDP). This removes pairs of low vertices with a common neighbour, so the d-regular fakes of N6 disappear.
Priority stays: break (*).
## N15. LP with star fold (lpF.py), grid: kappa=1/7, all d>=2: omega=1 -.007; omega=2/(1+mu): +.011; omega free: +.027.
## N16. Structured tests (struct1.py, kappa=2/5, P optimised or p*I for vertex-transitive): no violation. Closest: GQ(3,9) 2.40 (.0214/vertex, alpha=16), its edge-nonneighbourhood n=54 1.80, second subconstituent 3.6,
Clebsch .40, HS 6.4, M22 8.4, Gewirtz 4.8, Paley 13 1.28, T(5) 1.4, rook 3x3 1.2.
Plan: graphs with second eigenvalue <=1 / <=2 are exactly switchings of equiangular line systems at 1/3 / 1/5; search subsets+switchings of the 28-line (E7) and 276-line systems. Condition for violation at P=rI:
r=1: 1.2 alpha + lam1 - 1 < .6 n;  r=2: 1.2 alpha + lam1 - 2 < .4 n.
## N17. Line-system searches for violations of (*) (P=rI, exact alpha; any violation would be rigorous up to eigenvalue rounding)
r=1, 28 lines (E7): swsa.c finds GQ(2,4) (0) and Clebsch (.4), nothing lower. r=2, 276 lines (Co3): unions of orbits of random subgroups with switching (orbsa.c, orbrun.py):
45 groups: minimum slack 2.4, attained by GQ(3,9) (n=112,k=30,alpha=16) and by a 70-vertex graph k=18, alpha=12. Plain annealing on 276 lines does not find them (validation failure of that version, ignore it).
## N18. After restart (30 Dec 11:03): orbit search still running; 73 groups, minimum still 2.4 (GQ(3,9), and the 70-vertex graph). Reducible configs (redcfg.py): two degree-2 vertices with a common neighbour are
reducible for all kappa<=2/5 (slack .144 at 1/4); degree-3 pairs are not. Star fold fails for nu>=.04 (hom.py), so fold alone does not give 1/4: radius-2 information needed at d=3,4,5.
Next: LP with omega=0 on degree-2 vertices, each vertex >=3 having at most one of them (charge sigma).
## N19. lpH.py: degree-2 split 2A (no 2-neighbour), 2B (one), all other vertices at most one 2-neighbour. omega=1, only K,R: kappa=1/10 feasible (0 only at clique state (0,1)x2, tight, needs hand lemma);
1/8: -.004 without, feasible with weighted star (y=1.5,2 on the 2-neighbour); 1/7: -.004 (3-3 window). Nice values: kappa=1/16: (a,b)=(3/4,11/16), LE>=(3/2)tau-n/8, needs no 2-vertex device; kappa=1/10: (4/5,7/10), LE>=(8/5)tau-n/5.
Certificate plan: E = P2's e(u;v) with G -> G+kappa, x=1/d corners, Bernstein leaves (P2 section 7.4).
## N20. DECISION: prove F(1/10): a=4/5, b=7/10 (LE >= (8/5)tau - n/5). lpI.py: omega=1, K,R only, one multiplier set for d>=3, one for d=2, share constant: margin +.011 (1/9: -.003). kappa=1/16 with ONE set for all d>=2: +.015.
Induction: peel G_x>=b; leaf step 2(1-b)=a-2kappa; Q-reduction (two 2-vertices with common neighbour) with Pi=I-R, R>=0 entrywise PSD, diag 1-b, R<=I, <R,A[Q]> >= b|Q|-a i. Lemma H of P2 holds with a replaced by b, any degrees.
## N21. lpJ.py (piecewise multipliers, omega=1): kappa=1/12 feasible +.0036 with 5+5 cells; kappa=1/10 LP -.007..-.013, binding: infinite-degree hubs p=2.18 with low vertices. Remedy: omega constant per cell (lpL.py).
## N22. With omega constant per cell (lpL.py): kappa=1/10, cells p cut at -1,-.8,0,.6,1.2,7/3 (one set d>=3, one d=2): margin +.0118. kappa=1/9 +.0005, 1/8 -.006. => certify kappa=1/10 (mult10.json, gen10.py, chk10.py).
## N23. F(1/10) CERTIFIED: mult10.json (10 cells, share 1/40), cert10.json (1425 leaves), chk10.py exact: ALL OK (chk10.ok). red10.py: reduction matrices exact. Remaining: write PROOF_P3.md, test identities on true matrices, mutation test.
   LE >= (8/5) tau - n/5, QE same. Then: P<=I at kappa=1/4 (LE>=2tau-n/2 when Delta<=dbar+1): D-normalised multipliers (omega = D*g) make E polynomial and exactly E=C2 at p=p'=1.
## N24. P<=I, kappa=1/4: with R over ALL neighbours infeasible (LP -.15: hub (p=1,m=.22) against (p=-.67,m=.25)). Fix: R_u over a subset B' of N(u) (p_v >= theta) is equally valid, and since p<=1 the vertex term
kappa+(1-b)p_u^+... >= l_u * avg_{B'} p_v can be settled at the vertex, so the edge inequality has no degrees at all (lpR.py).
## N25. P<=I at kappa=1/4 not completed. After the subset fix the edge inequality is feasible except that it is tight to first order also at the corner p=p'=1, m=m'=1/2 (h=0): derivative conditions force k'-2l'=1/2 exactly there,
so no uniform margin exists and a box certificate cannot be used as it stands; needs a hand lemma near p=1. Left open (statement P<=I, kappa=1/4: tested only numerically).
## N26. PROOF_P3.md written: Theorem 1 (P=I, kappa=1/4, by hand), Theorem 2 = F(1/10) (certificate 1425 leaves).
## N27. Consequences
* F(1/10): LE,QE >= (8/5)tau - n/5: beats (4/3)tau iff alpha < n/4, never beats (7/5)tau. F(1/4) (open) would beat 7/5 iff alpha < n/6; (*) iff alpha < n/5, and 1.44 iff alpha < n/6. (*) alone never gives 8/5.
* Theorem 1 for a k-regular graph: s(H,1) + alpha/N >= 1/2.
* CONDITIONAL on (*): if H is a union of components with excess g = sum_H (d_u - c) >= 0 (integer c) and alpha(H) <= 2g/c, its contribution to LE-(8/5)tau, V = 2Phi - (8/5)(1-1/c) g - (8/5) tau_H, is >= 0:
  V >= (4/5)tau_H + (8/5)g/c - (4/5)n_H = (4/5)(2g/c - alpha). Equality GQ(2,4), c=9: 2*27/9 = 6. So under (*) a regular counterexample component of degree c+delta needs alpha/N > 2 delta/c;
  with UPPER 3b,3c: delta=1 needs alpha/N in (2/c, .2226), c >= 9 ; delta=2 alpha/N in (4/c, .15), c >= 27. All 25 pairs of UPPER 4b would violate (*) (required alpha is 12.2 to 15, above the listed values).
## N28. Irregular annealer irr.c (P reoptimised): n=12,16,20 best slack .60,1.55,2.05; it misses Clebsch (n=16, .4), so it is NOT validated and counts for little.
## N29. H_m, m=2..8: slack 1.6(m-3) for m>=3, 1.6 for m=2 (P=I optimal). Focused scan2.out (delta=1, 8<=k<=13, 2.5k<=n<=3.2k): no violation; best .8 at (24,9). 25 pairs of UPPER 4b: all would violate (*) (needed alpha exceeds listed by >= 1.0).
Searches stopped (background jobs killed) 30 Dec.
