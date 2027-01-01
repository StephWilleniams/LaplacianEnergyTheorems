# REVIEW17: referee report on n3/PROOF.md (31 Dec 2026)
VERDICT: theorem confirmed on all listed ranges, given sections 1-4b (checked by hand, no error) and (EI)
(checked by my own interval program on 67/67 slices). One statement about sources is wrong, one datum is missing.
Not a formal proof, not a human referee.

## 1 Hand check
(1)-(7), Lemma 1, F, Lemma 2, 2.4, Lemma 3, 2.5, induction, 4, 4b: re-derived, correct. Points looked at:
- Lemma 1 needs R positive definite (c_1>0). In 2.4 R >= uu^T + diag(n/sig^2) with eps>0 for every vertex, so this holds for every graph,
  also with mu_v=0, equal neighbours, rank-one M. eps>0 is a hypothesis and must be checked by a program.
- Degree classes: E is affine in each of 1/d_u, 1/d_v for a common z; four corners suffice.
- tr P is not 0 in the induction: harmless, b tr P is in RHS; L_v and T_v use G_v = mu_v - b p_v throughout.
- Star bound is applied to the current H with its own M; eps depends on c+p only. No minimality is needed.
- Integer c is only in star-only slices, where no division by D occurs.
Tests: 420 adversarial stars x 256 references, MC 400000 each: 0 violations, smallest (MC - best bound) .00096.
(2)-(7) and both summation steps on up to 4000 true matrices with random multipliers: smallest value -4e-13.
E in plain floats at 4000 feasible points in each of 12 slices: smallest .0014.
## 2 Own checker: rc.cpp (EI), side.py (exact side conditions), myrefs.py (tables). Results in res/. 67/67 accepted, ~50 s.
## 3 Damaged certificates: mut.log. ## 4 brk.py: lowest ratio 1.739 in the ranges (c=4), 1.818 at c=5.
## 5 Attribution: see findings.
## Findings
F1 (source claim wrong) 2.6 says his Appendix B uses the Gaussian correlation inequality and that Sidak is the novelty here. arXiv 2607.14087v4 App. B (B.1-B.4)
   already uses Sidak-Khatri, the same self-convolution, CLT and density bound. Lemma 1 here is his proof.
F2 (missing datum) refs.txt does not contain L0, and L0 cannot be recomputed exactly from it (lam, gam are rounded). Fix: publish L0.txt or use myrefs.txt.
F3 (minor) 4b tail: "values at m_v=3" must read minimum over 1<=j<=n_0+8. Table in 7 rounds slice ends: 11.2163 is 11.21625.
F4 (minor) chapter 2 should state eps_v>0 again in Lemma 3, and W_i>=0.
## Not checked: source of chkH/chk3/chkH2/chkL2; results (a), (b); 2612.06442; compiler/libm/mpmath correctness; no Lean.
