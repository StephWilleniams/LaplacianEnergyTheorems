# Referee report: paper/limit-proof.tex (Theorem thm:limit)

## Verdict

The proof is correct. I checked every step by hand and compared it with the Lean files. I found no false
inequality, no wrong constant or sign, no quantifier in the wrong order, and no parameter that differs from Lean.
Two steps need an extra sentence (Gaps). The remaining points are small.

The claim after Theorem thm:limit in main.tex is correct, for LE and for QE.

## Errors

None.

## Gaps

**G1. Lemma lem:dense, "Potential", last bullet: the bound psi_w^new <= B is not justified.**

Text: "A vertex $w\in S'$ that is left out because $z_w^{\rm new}>\tfrac12\eta$ has
$\psi_w^{\rm new}\le B=\tfrac12L\eta<Lz_w^{\rm new}$, so leaving it out does not lower $\Psi$."

The only bound given earlier is M_ww + s_w <= C_1. It comes from z_w <= eta/2, which fails for exactly these
vertices, so a reader cannot use it for s_w^new. The claim is true for another reason, the one used in Lean
(`hs'B` in LimDense.lean): a_w^2 <= M_uu M_ww <= C_1 M_ww with the old M.

Replacement: "A vertex $w\in S'$ that is left out because $z_w^{\rm new}>\tfrac12\eta$ still has
$s_w^{\rm new}=s_w+\tfrac1{C_1}a_w^2\le s_w+M_{ww}\le C_1$, with the old $M$, because $a_w^2\le M_{uu}M_{ww}\le C_1M_{ww}$. So
$\psi_w^{\rm new}\le B=\tfrac12L\eta<Lz_w^{\rm new}$, and leaving it out does not lower $\Psi$."

**G2. Lemma lem:dense: the process is never said to stop, and the choice of u needs S nonempty.**

The text gives two moves, but not that they are repeated until S is empty. The potential claim uses this (at the
end Psi - |S|/2 = 0), and "This is a contradiction" is false for empty S.

Replacement for "At the start $S=U$ and $s=z=0$.": "At the start $S=U$ and $s=z=0$. As long as $S$ is not empty we do one of the
two steps below, freezing or deletion. Each removes at least one vertex from $S$, so the process ends with $S=\emptyset$."

In the potential paragraph, replace "This proves the claim." by "At the end $\Psi-\tfrac12|S|=0$, and this proves the claim."

## Small corrections

**S1. (F3) cites Lemma lem:cs for more than it states.** The lemma in main.tex needs v not in S and concludes for Z[S].
(F3) says that the whole matrix Z - zz^T/D is PSD. This is true by the same proof, and all uses are on sets without v.
Replace "then $Z-zz\T/D$ is PSD (Lemma~\ref{lem:cs})" by
"then $Z-zz\T/D$ is PSD (this is the proof of Lemma~\ref{lem:cs}, which does not need $v\notin S$)".

**S2. (F1) has no reference.** Add at the end: "This is Lemma~\ref{lem:min} for $X$ and for $-X$."

**S3. (S2): J must be an integer.** The proof counts J intervals. The parameters paragraph says "integer", (S2) does not.
Replace "and $J\ge2/\omega$. Then" by "and let $J\ge2/\omega$ be an integer. Then".

**S4. Case k >= 4: the use of (E1) does not say which g_1, g_2.** Replace "then $g(u)\ge\tfrac16$ by \ref{E1}. So" by
"then $g(u)\ge\tfrac16$ by \ref{E1} with $g_1=\tfrac13-\tfrac1k$ and $g_2=\tfrac1k$. So". (The case k = 4 with a low vertex
does give its values.)

**S5. The letter D changes meaning.** In "The base inequality" D is max(mu_v, nu_v). In the next subsection, in $D-A-sI$ and
$D+A-(s+2)I$, it is the degree matrix. Replace "The average degree is $s$ and $D-A-sI=R-R'$" by
"The average degree is $s$ and, with $D$ again the degree matrix, $D-A-sI=R-R'$".

**S6. The letter h changes meaning inside Lemma lem:weight.** The statement defines h_u = max(M_uu, N_uu). The proof then sets
$h=k/g_v$ with k = P_vv, which is not h_v. Add after "Let $k=P_{vv}$ and $h=k/g_v$": "(this number $h$ is not related to the $h_u$ of the statement)".

## What was checked

By hand, against Lean:
- Base inequality: the reduction (coefficient 7/3), the three small-set cases, (LA)/(LB), Lemma lem:star, (E1), (E2), all cases
  of k, and all constants for the weights 6,5,5,5.
- Lemma lem:dense: Lambda, B, L, c', beta, eta_1, K_0, the cube bound, both PSD updates, the potential.
- Lemma lem:weight: theta, eta_1, P' - Q' = P - Q, the trace formula, (eq:five), both cases of h, the final (1-4 theta) gamma.
- Proposition prop:core: kappa, delta, zeta, omega, K_0, K_max, c_0, the count 4 eta m, (eq:xy), (eq:small), |U| <= eta m,
  (W1)-(W3). The sum gives (10 + 7/3) eta m, below the stated 20 eta m.
- Final proof: the three conditions on c, n <= 4 tau, |H_0|, the degree sum, the three hypotheses of the proposition,
  and 144 = (12/7) * 84.
- All \ref and \eqref targets exist, there are no duplicate labels, and the Lean names in brackets exist.

By script (floating point, except that the constants of the case k = 4 and the coefficients of D for k >= 4 were exact):
- Lemma lem:base and Lemma lem:star on 6000 random weighted graphs with 2 to 10 vertices: no violation.
- (E1), (E2) and (W3) on 10^6 random points each: no violation.
- The bound for one neighbour and (eq:five) on 4000 random matrices: no violation.
- 48k(k-2) >= (5k-1)^2 for 4 <= k < 5000 and 48(k^2-3k+3) >= (5k-1)^2 for 5 <= k < 5000. The differences are
  23k^2-86k-1 and 23k^2-134k+143, which increase from there on.
- The sharpness family for s = 2, 4, 6, 8. H with two K_s: average degree s, LE = 6s, tau = 7s/2 - 2. s+4 copies of H with 2s
  copies of K_{s+4}: average degree s+2, QE = 6rs, tau = 7rs/2 - 2s with r = s+4. The exact values equal the bounds in the appendix.

I did not run Lean or LaTeX, and I edited nothing in the repository.
