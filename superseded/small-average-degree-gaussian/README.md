# Small average degree

The Laplacian energy is at least 8/5 times the vertex cover number if the average degree of the graph is at most 5.65, or lies in
[6.05, 6.5], [7.13, 7.5], [8.15, 8.5], [9.165, 9.5], [10.185, 10.5] or [11.195, 11.21625].

This combines three results. Up to 4.77 it is in `../../bounded-degree/`, and for fractional parts between 9/32 and 1/2 it is in `../../fractional-part/`. The rest is proved here.
The proof assigns a random height to every vertex, takes the vertices that are higher than all their neighbours as an independent set, and bounds its expected size from below.

- `PROOF.md`: the proof, up to an inequality in four variables that is checked by computer. Its section 7 lists the ranges.
- `REVIEW.md`: the referee report.
- `certificates/`: 67 files, one for each slice of the average degree.
- `check.cpp`: proves the inequality for one slice with interval arithmetic. `check_side.py`: checks the other conditions in exact rational arithmetic. Both were written by the referee from the text of the proof.
- `myrefs.txt`, `myF.txt`, `L0.txt`: tables of Gaussian integrals. `make_tables.py` writes them from `parameters.txt` and `L0.txt` (needs mpmath).

```bash
g++ -O2 -frounding-math -ffp-contract=off -o check check.cpp
for f in certificates/*.txt; do b=$(basename $f); ./check ${b%%_*} $f 5000000; done
python3 check_side.py
```

The loop takes about a minute. Written by Claude Opus 5.6, 31 December 2026.
