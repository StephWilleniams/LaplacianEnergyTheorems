# Graphs of bounded mean degree

For k = 4, ..., 13, every graph with mean degree at most k has Laplacian energy at least 4k/(3k-2) times its vertex cover
number. For k = 4 the constant is 8/5.

- `PROOF.md`: the proof. It reduces the theorem to one inequality for a pair of adjacent vertices, in five real variables,
  which is proved by computer.
- `REVIEW.md`: the referee report. It also shows that the bound is never attained (this argument has had no second
  reader), and gives the best examples found.
- `generate.cpp`: the referee's program, which proves the inequality in interval arithmetic and writes the boxes to a file.
- `check_exact.py`: checks such a file in exact rational arithmetic. It needs only Python 3.
- `tree4.txt.gz`: the boxes for k = 4.

To check k = 4 (this takes about a minute):

```bash
gunzip -k tree4.txt.gz
python3 check_exact.py 4 tree4.txt
```

For another value of k, for example 9 (the check is slower):

```bash
g++ -O2 -frounding-math -o generate generate.cpp
./generate 9 tree9.txt
python3 check_exact.py 9 tree9.txt
```

The referee ran the exact check for every k from 4 to 13, and all of them passed.
Written by Claude Opus 5.6, 29 December 2026.
