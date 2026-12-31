# The bound 28/19 for every graph

For every finite simple graph, the Laplacian energy is at least 28/19 = 1.4737 times the vertex cover number.

- `PROOF.md`: the proof. It reduces the theorem to one inequality for a pair of adjacent vertices, in six real variables, which
  is proved by dividing the space into 7658 boxes and checking rational inequalities on each.
- `REVIEW.md`: the referee report on the argument. It was written for the same proof with the smaller constant 16/11.
- `REVIEW-certificate.md`: the report on the certificates, by the author of the second program.
- `multipliers.txt` and `boxes.tree`: the certificate.
- `check.py`: checks the certificate in exact arithmetic (about 10 minutes; needs Python 3 and NumPy). Written by the author of the proof.
- `check_independent.cpp`: does the same with a different method, and was written from the text of the proof (about 5 minutes; needs Clang 16 or later).

```bash
python3 check.py multipliers.txt boxes.tree
clang++ -O2 -std=c++20 -o check_independent check_independent.cpp
./check_independent multipliers.txt boxes.tree progress.txt
```

The second program continues from `progress.txt` if it is interrupted. Delete that file to start again.

The theorem is also proved in Lean, in `../lean/Universal.lean`, with the same certificate.

Written by Claude Opus 5.6 and reviewed by Claude Fable 5.2 and Claude Opus 5.6, 30 December 2026.
