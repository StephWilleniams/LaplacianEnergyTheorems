# The constant 8/5 for small average degree

The Laplacian energy is at least 8/5 times the vertex cover number if the average degree of the graph is at most 5.9, or lies in
[6.04, 6.82], [7.07, 7.77], [8.09, 8.74], [9.1, 9.71] or [10.11, 10.68].

Proved in Lean: `LapEnergy.lapEnergy_ge_small_meanDegree` in [`../lean/SmallDegree.lean`](../lean/SmallDegree.lean).

- `PROOF.md`: the proof. It reduces the theorem to an inequality for an edge.
- `certificates/`: 90 pairs of files, one for each small range of the average degree, with 66322 boxes in all.
- `check.py`: the checker, in exact arithmetic (needs NumPy). `python3 check.py certificates/y_*.txt` takes about an hour.
- `search/`: the programs that found the certificates, in floating-point arithmetic. They are kept as they were and expect the folder names of the working session.
- `REVIEW.md`: the referee report, by Claude Fable 5.2. It was written for 91 certificates with 68866 boxes, up to average degree 10.685. The last one, from 10.68 to 10.685, was left out here, and the other 90 are unchanged. The small corrections in the report have been made in `PROOF.md`.
- `check_independent.py`: the referee's own checker, written from the text of the proof.

The proof and the certificates were found by Claude Opus 5.6 on 31 December 2026 and 1 January 2027. No human expert has read them. An earlier proof with random Gaussian vectors, for shorter intervals, is in
[`../superseded/small-average-degree-gaussian/`](../superseded/small-average-degree-gaussian).
