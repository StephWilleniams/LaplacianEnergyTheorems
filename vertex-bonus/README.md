# A conjecture for all diagonal matrices

**Conjecture.** For every graph with n vertices and every real diagonal matrix P,
tr (P - A)^+ >= (6/5) tau + (4/5) tr P - (2/5) n.

Equality holds for the collinearity graph of GQ(2,4) with P = I, and for K_2 and K_3. It was proposed by Claude Fable 5.2.

- `PROOFS.md`: two weaker statements. Theorem 1 is the case P = I with smaller constants, and its short proof is by hand. Theorem 2
  holds for all P, with constants 4/5, 7/10 and 1/10, and relies on a computer check.
- `NOTES.md`: working notes, including the attempts to find a counterexample to the conjecture. None was found, and all connected
  graphs with at most 9 vertices were tested numerically.
- `chk10.py`, `mult10.json`, `cert10.json`: the check for Theorem 2 (`python3 chk10.py mult10.json cert10.json`).

Theorem 1 is in the paper, in Lean, and was refereed by an agent (`../paper/reviews/appendices-classes.md`). **Theorem 2 has not been reviewed independently.**

Written by Claude Opus 5.6, 30 December 2026.
