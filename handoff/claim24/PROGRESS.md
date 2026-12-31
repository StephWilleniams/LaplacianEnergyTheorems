# Lean formalisation: progress
Build: `./mk.sh Module ...` (compiles X.lean to build/X.olean if source newer; FORCE=1 to redo; log in build/X.log). env in env.sh. Mathlib shared from /home/claude/lean/le.
Order: FourThirds EnergyTools Graph18 Graph54Data Graph54 Sharp
## Stage 1: DONE (30 Dec, all axioms = propext, Classical.choice, Quot.sound)
- Graph18.lean `graph18_counterexample` (12 s; certificate from gen18.py)
- Graph54.lean `graph54_eight_fifths` (92 s)
- Sharp.lean `sharp_iff`, `sharp_trace_zero` (12 s)
## Stage 2: next = kernel certificate check, risk test
- Kron.lean (fast kernel arithmetic, pairs of Nat, Kronecker packing) and KronSound.lean `nonneg_of_ok` DONE.
- Edge3.lean = stage 3 polynomial (checked against pk.py by emit3.py eval). Kernel time measured: ~0.2-0.3 s per test (29858 tests => ~2 h), all sampled leaves accepted.
- Next: Edge2.lean (stage 2 polynomial), certificate for stage 2 rounded to nice numbers (gen2.py), then matrix lemmas.
- Edge2.lean, Check2.lean: polynomial + tree checker for stage 2. cert2/s0..s6.txt: certificates (gen2.py; strip 4 made with U=512, others U=256; V=1024). Kernel test: 22 ms per box, W=200 -> about 20 min for all 7 strips.
- MatrixFacts.lean: Pair structure, (K), (R)-type bound `RR`, Schur `schur`, deletion lemma. Then Stage2 induction.
- Sound2.lean `chk_sound` DONE (61 s). MatrixFacts.lean DONE. Next: Cert2.lean (static conditions, rows of pairs), Edge2Real.lean (F1 = 6291456000*(D D' E - ...)), Frac.lean (induction), data files Strip0..6 from emit2.
## Stage 2: DONE. Fractional.lean: lapEnergy_ge_of_fract, signlessEnergy_ge_of_fract, posPart_ge_of_fract (axioms OK)
Order: FourThirds EnergyTools MatrixFacts Kron KronSound Edge2 Check2 Sound2 Cert2 Edge2Real Frac Frac2; ./all2.sh (Strips/, 20 min, 42 files); Fractional
Data: cert2/s*.txt from gen2.py (V=1024, U=256; strip 4: U=512); Lean files from write2.py i W (W=208; strips 4, 6: 280).
## Stage 3: next. Edge3.lean polynomial ready; same pattern (Sound3, Cert3, Edge3Real, All1, All2, Roots/).
- Check3, Cert3, RootData done; Roots/P000..P079 written by write3.py 24 400 (bounds: bnd3.py); ./all3.sh compiles them (chain of imports, ~40 s each, 4 GB). First file accepted: ~0.065 s per test.
- Next: Sound3 (copy of Sound2 pattern), Edge3Real, All1 (vertex inequalities, reductions), All2 (induction).
- Sound3, Sound3b (Acc.sound) DONE. all3.sh running (Roots). Next Edge3Real.lean (F1 in math form), Edge3EI.lean (end points of classes, EI), Univ1.lean (Y2+, H', K2, ranges), Univ2.lean (induction), Universal.lean.
- Edge3Real, Edge3EI (EI_acc), Univ1 (Y2+, lost edges, H'), Univ2 (K2, ranges, exists_cell, vertex_sum3) DONE. Next Univ3 (exists_T3, induction), RootsAll (from write3all.py), Universal.
- Univ3 (edge3, exists_T3) DONE. Next Univ4 (induction univS), RootsAll (AllOk; generated), Universal.lean.
- Univ4 (univS: Theorem S given AllOk) DONE. RootsAll.lean (from write3all.py) and Universal.lean written; they need all Roots/*.olean (./all3.sh), then ./mk.sh RootsAll Universal.
## Stage 3: DONE (31 Dec). Universal.lean `lapEnergy_ge_universal`, axioms propext, Classical.choice, Quot.sound.
Generators: generators/make_roots.py (with cert3.py, bnd3.py) writes RootData, Roots/, RootsAll.
# SECOND JOB (31 Dec): Part A limit theorem 12/7 (A1 BaseLemma.lean, A2 LimitSharp.lean, A3 sparse sets, A4 conclusion); Part B Theorem 9 (B1 <= 4.77, then feasibility report B2, stop).
- A1 DONE: BaseLemma.lean, BaseLemma2.lean `lemmaB`, `lemmaB_core` (ClaimB).
- A2 DONE: LimitSharp.lean (limit_sharp_lap, limit_sharp_signless).
- A3 plan (simplified, all deterministic, matrices on full V with sets S as Finsets):
  L3 (LimSparse): H = M-N on sparse I, rank r, Frobenius F on I => parts of H[I] have trace <= sqrt(r F).
  L4 (LimDense): keep M-N=H fixed; step at u: a = M col u, e = N col - M col; M' = M - aa^T/C1 + 2ee^T/C1, N' = N - aa^T/C1 + 2ee^T/C1 (PSD since N_uu <= C1/2);
     s_w += a_w^2/C1, zeta_w += 2e_w^2/C1; discard zeta_w > eta/2; potential sum_S (exp(Lam s) - (2B/eta) zeta) - theta |S|; choice of u by Schur cube with M.
  L5 (LimWeight): one weight g in [g0,1] on S; f(S)= tr positive part of -(sqrt g sqrt g (A+E)) on S; drop >= (1-eps) g(N(v)); v minimises k_v/g_v; use a e^T+e a^T <= theta aa^T + ee^T/theta. No minimax needed:
     final step uses g = q^+ , q = 5/6 - pi/3 - 2 sigma, on good vertices with h<=1.
  Core: spectral functional calculus fc f = U diag(f lambda) U^T; hubs removed; x+y >= ((1-e3)c - KC)/((1+e3)c).
- LimDense.lean `sparse_dense` (L4) DONE. Next LimWeight.lean (L5).
- LimWeight.lean `sparse_weight` (L5) DONE. Next LimCore.lean: L3 (sparse_trace), spectral calculus, core inequality, then Limit.lean.

- LimSpec.lean DONE (spectral pieces, sparse_trace, exists_cut). LimCore.lean DONE: `core_limit` (136 s).
- NEXT A4: Limit.lean (hub removal, limit_lap, limit_signless).

- Limit.lean DONE: `limit_lap`, `limit_signless` (A4). PART A COMPLETE. NEXT: B1.

### B1 (bounded mean degree, n = 4,5,6 → c = 4.77, 5.86, 6.90; generic in n)
Files: BdEdge.lean (polynomial F, checker, no Mathlib), BdSound.lean (soundness, copy of Sound2), BdReal.lean (F1 = scaled edge inequality),
BdHand.lean (Lemma H, (Q)), BdCore.lean (cover, EI, vertex sum, induction), generators/bounded.py -> BdCert<n>.lean, Bounded.lean (final theorem).
- After B1 (request from main): write LIMIT-PROOF-SHORT.md (simplified limit proof as checked by Lean, lemma names next to steps, replaces Appendix B); then the B2 feasibility report; then stop.

- B1 DONE: Bounded.lean `lapEnergy_ge_meanDegree_n`, n = 4..13 (not n = 3, which needs the Schur family S). Build: ./mk.sh BdEdge BdCert4 ... BdCert13 BdSound BdReal BdCore BdInd Bounded

- Order from main: LIMIT-PROOF-SHORT.md, then n = 3 (c = 3.59, with S) in NEW files (do not change the B1 files), then B2 feasibility report, then stop.

- n = 3 DONE (new files, B1 files unchanged): BdsEdge BdsData3 BdsCert3a-d BdsCert3 BdsSound BdsInd BoundedThree: `lapEnergy_ge_meanDegree_3` (12/7, c = 3.59).
- NEXT: B2 feasibility report only.

## THIRD JOB (from main): every paper claim in Lean. List: /home/claude/laplacianenergytheorems/lean/COVERAGE.md. New files only, message to main after each numbered claim.
Order: 3,5,11,14,17,21; 13,15,20; 18,19; 22; then claim 10 (elementary route: K,R,R',Q,S, multipliers per (j,d); LP probe in /tmp/sad, positive c 4.8-4.87, 5.1-5.7, 6.15-6.25, 6.55-6.65).
B2 report sent. Claim 23: lemma is easy (~80 lines) but not worth it by itself.
Extra items (main, statement audit): (i) indepNum=6 for graph18 (g18alpha in /home/claude/audit-opus/audit.lean); (ii) graph54: lapEnergy=72, indepNum=9; (iii) n - indepNum = least vertex cover (tau_eq, same file); (iv) 20-vertex connected graph; (v) LE>=2tau regular; unions of complete / complete multipartite / threshold graphs; 40/23 example; "at most 4 per added edge"; condition on H in Question 2.
New claims: 24 (41/25, 3/2 other fractional parts), 25 (QE=312/199 tau), 26 (1064-vertex connected), 27 (tr(I-A)^+ >= 3n/2 - alpha). 25-27 with step 2. Elementary route certificate: other agent, /home/claude/elem.
Equality.lean: claims 3,5 (generated from FourThirds pieces).

- DONE third job: Equality (3,5), KumarPragada (11), Tau (iii), FracCover (14), SparseGraphs (17).

- Regular.lean DONE (21, `regular_cubic`). NEXT step 2: examples 13,15,20,25,26,27,(i),(ii),(iv),(v).

- Union, Examples1, Examples2 (+SmallCerts, generators/psdcert.py), VertexBonus DONE (13, 25, 27, i, ii, iv, v except multipartite unions). NEXT: Chordal (20), Hermitian (15), 26, then 18,19,22.

- Chordal (20), Hermitian (15) DONE. 26: GQ39 in progress: alpha<=16 by counting t(x) (10-t)(t-5)(t-6)>=0 outside a 17-set; LE<=1624 via tn(lapS G0 28)-tr (bridges PSD); statement LE<1.641 tau.
- main: 26 as LE < 1.641 tau agreed. Claim 10: WAIT for handover from second agent (small penalty, slices ~[4.77,5.87],[6.04,6.77]).

- 26 DONE: Connected1064.lean (connected_example). NEXT: 18.

- 18(b,c) DONE: MdEdge MdSound MdReal MdInd MdA*,MdB*,MdC* MaxDegree (generators/maxdeg.py). NEXT 18(a)+19(b) in files Cyc*: induction on labelled graphs (peel leaf+nbr, ends in 2-regular = cycles), odd cycles with labels: tn >= n+1 by reflection certificates S (S^2=d^2): C5 z!=0, C7 all z, C9 z=0, P8 all z (n>=9, pinch vertex with z=1), P10 z=0 (n>=11); (n-2)delta+4 from S=I-2J/n; C5 handled by weights.

- CycCert CycCertData CycTools CycBound CycGraph CycInd DONE (oneCycle_ind: labelled induction with D,s). NEXT FewCycles.lean: 19(b), 18(a), sharpness with xC5+yK2.

- FewCycles (19b, 18a), FewCyclesSharp (lam2_best) DONE. NEXT 19(a),(c),(d),(e), then 22, 24.

- main: after ALL of 19 is finished write CLASSES-SHORT.md (short proofs of 19(b), 19(a) if induction works, other parts if simpler; ordinary maths + Lean names).
- ClsTools DONE (Prj, Wset, Wset.union, Wset.univ, lapEnergy_ge_of_Wset). TrivPerf.lean in progress (tp_ind).

- TrivPerf, SplitG, SplitThm, ClassesA (19a: lapEnergy_ge_two_tau_of_split_or_trivPerf). NEXT Cotree.lean (19c): CT inductive with n,alpha,z,sp; rep by sets; Seinsche; then arithmetic C1-C3 in Nat; sharpness H_s; also complete multipartite (item v) via CT.

- Cotree, CotreeIneq (CT.ine) DONE. NEXT ClassesC.lean (cograph 12/7 + sharpness with H_r = two sides of r matched pairs, + 2 K_{2r}), Multipartite.lean (item v).

- ClassesC, Multipartite DONE (19a,19c,v reported). NEXT 19(e): Tree.lean: labelled forest induction on vertex subsets S: tn(X_S)>=2(|S|-|I|)+W(S), kap=sqrt5-2, s=kap/10, a: label1 kap, label2 -s, else 0; edge weight beta: 2s if both 2, -s if exactly one is 2, 0 else; peel leaf pair, except path x,y,z all label 2: P3 block / P4 block. Then W(T)>=kap(n+14)/10 by counting, Weyl to G. Then 19(d) checker.

- TreeInd, SparseConn DONE (19e, reported). NEXT 19(d): Tf* files (triangle-free; certificates graph-classes/certificates tf4, tfall_a-d).
- TfEdge, generators/trianglefree.py, TfA/TfB data and checks: run ./tfall.sh (restartable), log build/tfall.log. Then TfSound, TfReal, TfInd, TriangleFree.
- TfStatic TfInd TfMain DONE; TriangleFree.lean written, waits for TfB certs (tfall.sh) then ./mk.sh TfACert TfBCert TriangleFree. THEN: CLASSES-SHORT.md, claims 22, 24.

- 19(d) DONE (TriangleFree.lean), claim 19 complete. NEXT CLASSES-SHORT.md, 22 (UnionsRegular), 24 (Fractional other constants).

- CLASSES-SHORT.md reported. Claim 22 DONE: RegularUnion.lean (component_bound), UnionsRegular.lean (`unions_of_regular`); build ./mk.sh RegularUnion CycInd UnionsRegular. NEXT: 24.

- PAUSED 31 Dec by the user. See HANDOFF.md. Claim 24: trees in cert24 done, FcEdge/FcSound/FcReal compiled, FcL1/FcL2 not.
