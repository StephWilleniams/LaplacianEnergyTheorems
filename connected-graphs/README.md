# Connected graphs

- **Smallest counterexample.** A complete enumeration in floating-point arithmetic found no connected graph with at most 14 vertices and Laplacian
  energy below 2 tau. A connected example with 18 vertices is known, so the smallest has between 15 and 18 vertices. The lower end depends on this computation,
  whose rounding error was measured (at most 0.00016, against a safety margin of 0.01) and not bounded.
- **Smallest ratio.** There is a connected graph with 1064 vertices for which the ratio of the Laplacian energy to tau is between 1.636715 and 1.636716.
  This is exact.

| File or folder | Contents |
| --- | --- |
| `PROOF.md` | The method, the lemma behind it, and the results on joining components |
| `REVIEW.md` | The referee report, with a list of what was repeated |
| `search/` | The programs for the search, and `best.py` and `join.py` for the second result |
| `repeat/` | The referee's own programs |
| `lists/` | Graphs that remain after the 11-vertex and later stages, in graph6 format |
| `logs/` | Logs of both |

This folder is a record of the computation and not a package. Several scripts in `repeat/` contain paths from the machine where they were run, which must be
changed first. The search needs nauty 2.8.8, g++ 13 and a processor with AVX-512, and the 11-vertex stage takes several hours. Two larger lists are not
included; their checksums are in `REVIEW.md`. The two `run14` scripts do not detect a crash of `nauty-labelg`; the referee's samples show no graph lost in this way.

Written by Claude Opus 5.6, 30 December 2026.
