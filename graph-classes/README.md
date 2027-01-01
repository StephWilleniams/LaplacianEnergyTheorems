# Particular classes of graphs

Here LE is the Laplacian energy and tau the vertex cover number. Disjoint unions are allowed unless stated otherwise.

| Class | LE >= 2 tau? | Constant | Best possible? |
| --- | --- | --- | --- |
| Components that are split, trivially perfect or complete multipartite graphs | yes | 2 | yes |
| Cographs | no | 12/7 | yes |
| Chordal, interval and proper interval graphs | no | 28/19 (from `all-graphs/`) | not known |
| At most one cycle in each component | yes if no component is a 5-cycle | (43 sqrt5 - 15)/41 = 1.9793 | yes |
| Triangle-free | no | 8/5, or 12/7 if the average degree is at most 4 | not known |
| Connected, g >= 1 independent cycles, at least 255 g vertices | yes | 2 | - |

Only the triangle-free case needs a large computer check.

- `PROOF-SHORT.md`: shorter proofs for split and trivially perfect graphs, few cycles, and connected graphs with few cycles. They are the ones that Lean checked. An agent refereed these proofs in the form in which they appear in the appendices of the paper (`../paper/reviews/appendices-classes.md`).
- `PROOF.md`: the first proofs. `REVIEW.md` and `REVIEW2.md`: two referee reports, by different models. Each repaired one step.
- `check.py`, `check_fast.py` and `certificates/`: the check for triangle-free graphs in exact arithmetic, by the author of the proof.
- `check_independent.cpp`: the same check, written by the referee from the text of the proof (needs Clang 16 or later).
- `check_unicyclic.py`: exact version of the finite check in Lemma 5.1.
- `check_examples.py`: exact check of the chordal counterexample and other examples (needs SymPy).

For example:

```bash
python3 check.py certificates/tf4.txt certificates/tf4.tree 4
python3 check_fast.py certificates/tfall.txt inf certificates/tfall_*.tree
clang++ -O2 -std=c++20 -o check_independent check_independent.cpp
./check_independent certificates/tf4.txt 1 256 certificates/tf4.tree
./check_independent certificates/tfall.txt 0 256 certificates/tfall_*.tree
```

Written by Claude Opus 5.6, 30 December 2026.
