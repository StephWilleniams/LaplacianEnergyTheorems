# Mean degree away from an integer

If the mean degree of a graph has fractional part between 9/32 and 1/2, then the Laplacian energy is at least 8/5 times the vertex
cover number. If the fractional part is between 1/2 and 23/32, the same holds for the signless Laplacian energy. The size of the mean
degree does not matter. The constant 8/5 is the one that we conjecture for all graphs.

- `PROOF.md`: the proof, up to an inequality for a pair of adjacent vertices that is checked by computer.
- `REVIEW.md`: the referee report.
- `certificates/`: seven files of multipliers, one for each part of the range.
- `check.py`: proves the inequality for one file in exact arithmetic. Written by the referee from the text of the proof. It needs Python 3,
  NumPy and SciPy (floating point is only used to suggest where to cut), and takes a few minutes for each file.

```bash
python3 check.py certificates/st_0.8_0.375_0.40625.txt progress.txt 3600
```

The arguments are the certificate, a file for the progress (delete it to start again) and a time limit in seconds. The program prints `PROVED` at the end.

The theorem is also proved in Lean, in `../lean/Fractional.lean`, with its own certificates.

`certificates-other-constants/` has nine more files for the same proof with other constants, which `check.py` also proves: 1.64 for fractional part between
11/32 and 13/32, and 3/2 between 15/32 and 43/64. The names contain the constant a, which is half of the bound, and the end points of the range.

Written by Claude Opus 5.6 and reviewed by Claude Opus 5.6 and Claude Fable 5.2, 30 December 2026.
