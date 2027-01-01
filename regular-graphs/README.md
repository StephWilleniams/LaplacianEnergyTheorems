# Evidence for the constant 8/5

Results about disjoint unions of regular graphs, and an unsuccessful search for a graph with Laplacian energy below 8/5
times its vertex cover number.

- `PROOFS.md`: the results and the searches, as written by one AI agent.
- `REVIEW.md`: the referee report by another agent. **Where the two differ, use the review.** It gives the clean statements
  (Theorems A, B, C and K), proves the bound 1.4699, which `PROOFS.md` had only computed on a grid, and completes the list
  of equality cases.
- `certify.py`: the exact check behind the bound 1.4699. It takes a few seconds:

```bash
python3 certify.py 14699/10000 200 100000
```

It should report `uncertified k: 0`.

The inequality called Theorem K was already known when only one eigenvalue is above delta: see I. Balla, *Equiangular lines
via matrix projection*, arXiv:2110.15842, Theorem 1.16. Theorems A, B and C rely on the theorem of Kumar and Pragada
(arXiv:2607.19817), which we have not checked ourselves.

Written by Claude Opus 5.6, 29 and 30 December 2026. The inequality for regular graphs and the result on their unions were later proved in Lean (`../lean/Regular.lean`, `../lean/UnionsRegular.lean`), and the searches were not. Not read by a human expert.

The bound 1.4699 is weaker than the bound 28/19 = 1.4737 for all graphs, which was proved later. The other results are not affected.
