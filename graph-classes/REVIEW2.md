# Second referee report (fable14), 2026-12-30
Scope: graph-classes/PROOF.md (all sections), bounded-max-degree/PROOF.md, Theorems 8 and 9 of paper/main.tex.
Method: every line re-derived by hand before opening either REVIEW.md; both checkers read against the text (not re-run); short numeric scripts for doubtful steps.

## Verdicts
| part | verdict |
|---|---|
| GC 6: (Y1), (Y2) | correct |
| GC 6.6: (Y2) with z >= 0 for every graph | correct; holds in a slightly stronger form (below) |
| GC 6: reduction of Theorem F to (EI); check.py certifies the polynomial the argument needs | correct |
| GC 4: cographs 12/7 | correct |
| GC 5.2: Theorem E, repaired step (b) | correct |
| GC 1-3: Theorems A, B, chordal example | correct |
| GC 5.1: Theorem D | statement correct; ONE GAP in Lemma 5.1 (missed by author and first referee), fix below |
| BMD Part A (max degree 2) | correct |
| BMD Part B (max degree 3, 4) | reasoning correct; check.py matches B5/B6 |
| Paper Thm 8 (thm:maxdeg), Thm 9 (thm:classes) | say what is proved; two small wording points |

## The gap: Lemma 5.1, "tau(H) <= k+1+tau(F)"
Asserted without proof. It is false without the standing assumption tau != nu (net graph: triangle with a pendant vertex at each corner, tau = 3, k+1+tau(F) = 2),
because a cover of C plus a cover of F need not cover the edges between C and F. In the branch tau != nu it is true but needs an argument:
 1. For u in C, H-u is a forest, so tau(H) <= 1 + nu(H-u). With tau(H) >= nu(H)+1 this gives nu(H-u) = nu(H): every u in C is missed by some maximum matching; and tau(H) = nu(H)+1.
 2. Let M be a maximum matching with the fewest C-F edges, and suppose uw in M, u in C, w in F. Let M' be a maximum matching missing u. The component of M delta M' at u is a path starting with uw;
    it stays in the component of F containing w (joined to the rest of H only by uw); it has even length (else M' could be augmented). Switching M along it gives a maximum matching with fewer C-F edges. Contradiction.
 3. So nu(H) = k + nu(F), and tau(H) = nu(H)+1 = k+1+tau(F).
Brute force (t_uni.py): the identity holds for all 254 non-Koenig unicyclic graphs on <= 10 vertices.
Also in the same sentence: "(2.4) for F" should read "the pinching proof of (2.4)", since X[F] has diagonal d_H(v) - c, not d_F(v) - c (the 2x2 bound holds for any diagonal).

## Section 6 in detail
- 6.2: leaf step: b <= 1-b and a = 2b give G_u+G_v >= 2b(|t|+|1-t|) >= a; ranges -PN < p < PM, -1 < t < PM right.
- (R),(Q),(R'),(Q'),(X1),(X2) re-derived; subsets B' fine; (X1),(X2) need p_v < PM, -p_v < PN at neighbours, true in case (iii).
- (Y1),(Y2): right. Sup over y per edge is legitimate; denominators are > 0 on an edge when d_u >= 2.
- 6.6 for every graph: z^T M[B] z = z^T N[B] z + sum p z^2 - z^T A[B] z <= sum (mu_v + (d-1) nu_v) z_v^2 for z >= 0. Right. Numeric test on 4000 random graphs, random P and P = D - dbar I: smallest slack -7e-16.
- 6.4 summation re-derived term by term. Degrees >= 13: jointly affine in (x_u, x_v) because Y = Z = 0 there; the true expression (not the theta lower bound) is what is interpolated, so different trees at the two ends are harmless.
- check.py: `half` is exactly D_u D_v e(u;v) with theta lower bounds; leaf polynomial, Bernstein conversion, tiling of (d,p,m), sign conditions (w > 0, 0 <= k <= w, l,q,r >= 0 at corners, L,M,Y,Z >= 0) all present.

## Strengthenings / simplifications
1. (Y2) for every graph holds for any subset B' of N(u) with |B'| in place of d_u:  mu_u >= sum_{v in B'} (t^+)^2/(mu_v + (|B'|-1) nu_v). In particular d_u may be replaced by #{v ~ u : t_uv > 0}. (Numeric: t_y2sub.py.)
   Same for (Y1),(Y2) in the triangle-free case with |supp y|.
2. Before Cauchy-Schwarz: mu_u >= 2 z.t - sum (mu_v - nu_v) z_v^2 - (sum z_v sqrt(nu_v))^2 - 2 sum_{vw in E(B)} z_v z_w. Stronger, not edge-separable.
3. Theorem 8(a) is a special case of Theorem 9(b) (paths and cycles have at most one cycle). Part A of BMD is still worth keeping: it is fully by hand, 9(b) uses a finite check.
4. Theorem E: n >= 255 gam - 98 suffices (first referee noted this too).
5. Remark 6.6: for d_u = 1 the formula is the 2x2 minor; read 0/0 as 0.

## Paper wording
- After Theorem 8: "the extremal graphs are disjoint unions of copies of C_5 and K_2" - the bound is not attained; say the constant is approached by such unions.
- After Theorem 9: add that a second referee found an unproved step in the lemma behind (b) and supplied the argument. Notation: lambda_0 (graph-classes) = lambda_2 (paper).
- Everything else in Theorems 8 and 9 matches: 8(c) window is 2.93 < dbar < 3.05; 9(d) rightly claims QE only for 8/5; chordal example: tau = 98274861, LE = 2 tau - 966.27.

## Not done
Certificates not re-run (by instruction). bounded-degree/PROOF.md only read for Lemmas 1-3, (R),(Q),(R'). Floating-point remarks (LP infeasibility, "c >= 920", Part C numerics) not checked.

## Files here
NOTES.md, t_y.py, t_y2sub.py (Y-inequalities), t_uni.py (unicyclic identity), t_cog.py (C1-C3 on all cographs n <= 11 via invariants), t_51.py (Lemma 5.1 margins).
