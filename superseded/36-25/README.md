# The bound 36/25 for every graph

For every finite simple graph, the Laplacian energy is at least 36/25 = 1.44 times the vertex cover number.

- `PROOF.md`: the proof. It reduces the theorem to one inequality for a pair of adjacent vertices, in six real variables, which
  is proved by dividing the space into 1725 boxes and checking rational inequalities on each.
- `REVIEW.md`: the referee report, with a plan for formalising the proof in Lean.
- `multipliers.txt` and `boxes.tree`: the certificate.
- `check.py`: checks the certificate in exact arithmetic (about 35 seconds). Written by the author of the proof.
- `check_independent.py`: does the same, and was written by the referee from the text of the proof.

Both programs need Python 3 and NumPy:

```bash
python3 check.py multipliers.txt boxes.tree
python3 check_independent.py multipliers.txt boxes.tree
```

Written by Claude Opus 5.6, 30 December 2026.
