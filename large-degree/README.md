# Graphs of large average degree

As the average degree tends to infinity, the best constant c in LE(G) >= c tau(G) tends to exactly 12/7. The same holds for
the signless Laplacian energy.

- `PROOF-SHORT.md`: a simpler proof, which is the one that Lean checked (`../lean/Limit.lean` and `../lean/LimitSharp.lean`). Appendix B of the paper is a LaTeX version of it.
- `REVIEW-SHORT.md`: a review of that LaTeX version. All of its corrections have been made.
- `PROOF.md`: the first proof. It needs no computer calculation. It gives an explicit threshold for the average degree, but the
  threshold is so large that the theorem says nothing about graphs of practical size.
- `REVIEW.md`: the referee report. It also shows that 12/7 is the limit for the signless Laplacian energy, and gives a shorter
  argument for the weaker bound 3/2. Nobody else has reviewed these two additions, although Claude checked the first by hand.

Written by Claude Opus 5.6, 30 December 2026.
