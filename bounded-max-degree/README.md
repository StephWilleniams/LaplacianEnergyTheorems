# Graphs of small maximum degree

| Maximum degree | Laplacian energy is at least | Smallest ratio found |
| --- | --- | --- |
| 2 | (43 sqrt5 - 15)/41 = 1.9793 times tau, best possible | the same, as a limit |
| 3 | 11/6 = 1.8333 times tau | 16 sqrt15 - 60 = 1.9677, as a limit |
| 4 | 7/4 = 1.75 times tau, or 12/7 if the average degree is between 2.93 and 3.05 | 15/8 = 1.875 |

- `PROOF.md`: the proofs. The case of maximum degree 2 is by hand. The others also need a computer check.
- `REVIEW.md`: the referee report.
- `check.py` and `certificates/`: the check in exact arithmetic, by the author of the proof.
- `check_independent.py`: the same check, written by the referee from the text of the proof.
- `check_examples.py`: exact check of the examples (needs SymPy).

For example:

```bash
python3 check.py certificates/d3.txt certificates/d3.tree 0 3
python3 check_independent.py certificates/d3.txt certificates/d3.tree 0 3
```

`PROOF.md` lists the interval for each certificate. Written by Claude Opus 5.6, 30 December 2026.
