# Graphs of bounded average degree

For every graph with average degree at most c, the Laplacian energy is at least the constant below times the vertex cover
number.

| Average degree at most c | Constant | Certificate |
| --- | --- | --- |
| 3.59 | 12/7 | `n3_c3.59` |
| 4.77 | 8/5 | `n4_c4.77` |
| 5.86 | 20/13 | `n5_c5.86` |
| 6.9 | 3/2 | `n6_c6.9` |
| 7.93 | 28/19 | `n7_c7.93` |
| 8.95 | 16/11 | `n8_c8.95` |
| 9.96 | 36/25 | `n9_c9.96` |
| 10.97 | 10/7 | `n10_c10.97` |
| 11.97 | 44/31 | `n11_c11.97` |
| 12.98 | 24/17 | `n12_c12.98` |
| 13.98 | 52/37 | `n13_c13.98` |

- `PROOF.md`: the proof. It reduces the theorem to one inequality for a pair of adjacent vertices, in five real variables.
  The inequality is proved by dividing the space into boxes and checking finitely many rational inequalities.
- `REVIEW.md`: the referee report, with a plan for formalising the proof in Lean.
- `certificates/`: the boxes. There are a few hundred for each constant. The files whose names end in `_KR` use a simpler
  version of the proof, and are the best starting points for Lean.
- `check.py`: checks a certificate in exact arithmetic. It was written by the author of the proof.
- `check_independent.py`: does the same, and was written by the referee from the text of the proof.

The first program needs only Python 3, and the second also needs NumPy:

```bash
python3 check.py certificates/n9_c9.8_KR.txt certificates/n9_c9.8_KR.tree
python3 check_independent.py n9_c9.8_KR
```

An earlier version covered average degree at most n for n = 4, ..., 13, with far larger certificates. It is in the history of
this repository.

Written by Claude Opus 5.6, 30 December 2026.
