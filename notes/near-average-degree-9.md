# n2 REPORT: deletion with memory, and the window c ~ 9 (31 December 2026)
Labels: [P] proved in PROOF.md (not refereed); [N] floating point. **No new constant for LE/tau is proved.** Agent stopped here because the decisive test below came out negative.

## Answer to the decisive question
**No, not with the present inequalities [N].** `homz2.py`, `homz3.py`: c = 9, integer p, memory-free psi(k,d) arbitrary, spectral pairs, (K) with either sign, (Y2+), Schur cubes MMM and MNN, and (Z) of PROOF.md with the best test vector for each codegree. Only edges and pairs whose two ends are in the same state are imposed, on a grid.
 This is a necessary condition for an edge certificate with these families. All states of degree <= 3 were left out, that is, multi-centre steps there were assumed to be free.
| c, a | 9, .77 | 9, .775 | 9, .78 | 9, .80 | 8.95, .80 | 9.03, .80 |
|---|---|---|---|---|---|---|
| margin | +.0106 | -.0009 | -.0125 | **-.0587** | -.0104 | -.0166 |
 So the obstruction is not at d <= 3 but already in the first step from full degree. Since the LP is infeasible without the d <= 3 states, I did not set up the multi-centre averages as local inequalities.
**The obstruction.** The dual is a mixture at (k,d,nu) = (1,10,1/3), t = 2/3 (the state of GQ(2,4)): non-adjacent pairs with codegree 9 (which land on K_2-like vertices, psi(1,1) <= .6) and pairs with codegree 1, instead of codegree 5 for every pair.
 Local inequalities see the number of paths v-u-w, that is, the mean codegree, but not that the codegrees are equal. (Z) without optimised test vectors changes nothing (-.0651 with and without it); the sharp form gives -.0587.

## What survives: a scheme with few centres, without memory [N]
c = 9, a = 4/5, p integer (k = -1..3), spectral pair renewed at each step. psi = (32/45) k - .015 e, except psi(1,1) = .576, psi(1,2) = .627, psi(1,3) = .72, psi(1,4) = .658, psi(1,5) = .70 (file keep43.pkl).
 Moves: the average of the N[v] step over all v; a leaf step; removal of one vertex; N[I] with I independent, |I| <= 4, all degrees in I at most 3, consecutive centres at distance 2.
* Search (`mix.py`): 317 configurations, closed under the graphs reached, hill climbing up to 10 vertices: some move is always >= 0. Exactly 0 at GQ(2,4), Clebsch, Petersen (which needs 4 centres), K_9.
* Control: with one centre only it fails (GQ(2,4): -.33).
* 42828 random graphs with up to 24 vertices (`valid.py`): no failure, but most are easy.
* **Attack with glued pieces** (`glue.py`: Petersen, Clebsch, C_5, C_6, P_3, K_2, GQ(2,4), joined by edge switches, added edges or identified vertices, then local edits; 11641 evaluations): 41 apparent failures, 26 distinct. All came from my cap of 60 on the list of sets I.
  With all sets enumerated (`recheck.py`) none remains; the smallest best move among the 26 is +.127 (three Petersens in a row), always with 3 centres. So the statement was not broken. It is not proved.
* Subcubic graphs with k = 1 (`lowdeg.py`, `lowdeg2.py`): 3 local centres always suffice except at the Petersen graph itself. Removing bounded sets by pinching does not work (K_{1,3}: -.55, 2-ball: -.74).
**Consequence.** Memory is not needed at c = 9: a potential of (p,d) alone is not contradicted by truth (`truth2.py`) and the end of the chain is repaired by 3 or 4 centres.

## Memory itself
* General diagonals P, mixed, non-minimal pairs, c = 9 and 20 (`pot2.py`): a = .8 is feasible when the pair is kept, also with averaged steps; infeasible (-.136) with psi(p,e) and re-diagonalisation. The kill test is passed. It uses the best move and a finite catalogue.
* Chain with the pair kept (`chainkept.py`): feasible at exactly .8 with the rule "least degree", not at .80001. Averaging over all v fails at P_3 for every potential [P, Lemma 5].
* All-pairs reduction to edges [P, Proposition 2]. Homogeneous limits of the edge scheme: about .785 at c = 9, .79 to .80 for c >= 14 (`sch2.py`), so memory passes the old limit 16/21 at large c but does not shrink the window (8.90, 9.03).
* Aim of about 1.54 for all graphs: NOT reached. Full edge LP with memory at c = infinity, integer p, a = .77: -.012 after 600 s and still rising (`cgl.py`, `l77.log`), so undecided. a = .73 has margin +.010 with 30 cells, which is below 28/19. Agent y2 continued this at large c.
* State-dependent weights for the Gaussian star bound: only the uniform weight follows from alpha >= E|I|. Restricting to chosen states is legitimate only as a random multi-centre step (deleting N[I], I the star maxima in those states). Not run.

## The precise next question
Find an inequality that controls the SPREAD of the codegrees of non-adjacent pairs (sum of k_vw^2, not only of k_vw) at p = 1, d = 10, nu near 1/3, exact at GQ(2,4), where every non-adjacent pair has codegree 5. For example a cube of the conditioned matrix M[S] - xi xi^T/D_v (IDEAS 5), which is exact on Clebsch.
 Test it by adding it to `homz3.py`: it must bring -.0587 to 0 at a = .8. Only then is it worth writing the d <= 3 multi-centre averages as local inequalities.
 At c = 9 exactly any certificate must have margin 0 at GQ(2,4), so hand lemmas are needed there; for c != 9 in the window there may be room.

## Files
PROOF.md, NOTES.md (log N1-N25), pot2.py, chainkept.py, truthadv.py, truth2.py, lowdeg.py, lowdeg2.py, mix.py, keep43.pkl, valid.py, glue.py, recheck.py, homz.py, homz2.py, homz3.py, sch2.py, sch4.py, lpm.py, lpg.py (unreliable, superseded), cgm.py, cgl.py, orc*.cpp, test_scheme.py.
