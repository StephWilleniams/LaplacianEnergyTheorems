# HANDOFF: Lean formalisation (31 December 2026)

For an agent that has only the repository. All Lean files, `generators/` and the data folders named below live in `/home/claude/leanwork` on the old
machine; whatever is not in the repository's `lean/` folder yet has to be copied there first (list in section 2). Lean 4.36.0, Mathlib v4.36.0.
The list of claims and their status is `lean/COVERAGE.md`; the statements are in `paper/main.tex`.

## 1. Rules used so far
No `sorry`, no new axioms, no `native_decide`; `#print axioms` may show only propext, Classical.choice, Quot.sound. Statements in Mathlib's own terms, with a
comment. New files instead of changes to finished ones. If a proof shows that the paper is wrong or imprecise, report it first.

## 2. Finished
All claims in COVERAGE.md except 10 (rest), 24, 29, and those marked as computations. Finished last, possibly not in the repository yet:
- Claim 22: `RegularUnion.lean` (what one component contributes; 22 s), then `UnionsRegular.lean` (theorem `LapEnergy.unions_of_regular`; 4 s; needs also `CycInd`).
  Compiled, axioms as in section 1. The statement has NOT been reviewed independently.
- `CLASSES-SHORT.md`: short proofs in ordinary mathematics for 18(a), 19(a), (b), (e).
Order of a complete build: Lake finds it from the imports. The longest parts: triangle-free `TfA*`, `TfB*` (1248 s together), `TfSound` 286 s, the
strips of the fractional-part theorem (about 20 min), `FcSound` 77 s.

## 3. Claim 24 (NOT proved): LE >= (41/25) tau for f in [11/32, 13/32], LE >= (3/2) tau for f in [9/32, 43/64]
Idea: the chain of the 8/5 theorem (`Edge2, Check2, Cert2, Sound2, Edge2Real, Frac, Frac2, Fractional`) with the constant a as a parameter, a = Ac/1000, Ac = 820 or 750.
Constant of the theorem = 2a. [9/32, 1/2] with 3/2 follows from the finished 8/5 theorem, so the 0.75 files need only cover [1/2, 43/64] (one more file covers [15/32, 1/2]).

Trees: done. `generators/fracconst.py` (a changed `gen2.py`) reads `fractional-part/certificates-other-constants` and wrote `cert24/s0.txt ... s8.txt`. All 2628 pairs of
every strip closed in the generator's floating-point test (0 failures). The Lean kernel has checked none of them. Leaves:
| s | a | strip | leaves |
|---|---|---|---|
| 0 | .82 | 11/32..12/32 | 7624 |
| 1 | .82 | 12/32..13/32 | 7423 |
| 2 | .75 | 15/32..16/32 | 6378 |
| 3 | .75 | 16/32..17/32 | 6410 |
| 4 | .75 | 17/32..18/32 | 6417 |
| 5 | .75 | 18/32..19/32 | 6480 |
| 6 | .75 | 19/32..20/32 | 6756 |
| 7 | .75 | 20/32..21/32 | 6833 |
| 8 | .75 | 42/64..43/64 | 6347 |
That is 60668 leaves. At the 22 ms per leaf measured for the 8/5 strips this would be about 22 minutes of kernel time (an extrapolation, not measured).
Making all nine files took under 10 minutes on one core; if `cert24` is lost, run `python3 generators/fracconst.py I cert24/sI.txt SECONDS` again (restartable). The paths at
the top of the script are absolute and must be adapted.

Lean files: `generators/fracconst_lean.py` makes `FcEdge, FcSound, FcReal, FcL1, FcL2` (namespace `EdgeC`) from the old files by text replacement.
- `FcEdge` (2 s) and `FcSound` (77 s, `EdgeC.chk_sound`, axioms fine) compiled.
- `FcReal` (8 s) failed once because a text replacement hit too much; the script is corrected and the file now compiles.
- `FcL1` was being compiled when the session ended (empty log); `FcL2` was never compiled. Treat both as NOT compiled. First step: build and repair these two.
- New against the old chain: `static` asks 0 < phi < 1 and 0 < b < 1 (before: 9/32..1/2 and 1/2 <= b <= 7/10), and `c2ok` checks condition (C2) for each of the six pairs
  (sum of the two k = 0, 1, 2, 2, 3, 4 with 1, 19/17, 1, 41/29, 19/17, 1 for sqrt(1 + delta^2)). check.py accepts (C2) with 1.118033 and 1.414213; I have not
  tested the slightly smaller 19/17 and 41/29. If one fails, take a closer rational point of the circle and add the matching `edge_trace` line in `fracL`.
Still to do: (1) `generators/fracconst_write.py` does not exist, although fracconst.py calls it for `write`: adapt `emit2.py` + `write2.py` (one file D<i> with cells and the
strip `⟨phi, B, Ac, U, W, cells⟩`, four files R<i>a..d with the rows, one file S<i> with `good`); phi over 32, for s8 over 64; U = 256, V = 1024. (2) Choose W: the old strips
used 208, two of them 280; if a leaf fails in the kernel although the float test passed, increase W. Test a few rows first. (3) Final file, a copy of `Fractional.lean`:
the lemma `exists_strip` for each constant, then `lapEnergy` theorems for 41/25 and 3/2; the mirror statements for QE (f replaced by 1 - f) cost only a few lines.

## 4. Claim 29 (not started): equality in Lemma lem:base for disjoint edges with p = 1
`BaseLemma2.lemmaB` is the lemma. For a disjoint union of k edges and p = 1, X = 1 - A has eigenvalues 0 and 2, each k times, so everything on the left is explicit.
Take M = 1 - A, N = 0: M is PSD because M^2 = 2M, hence the sum of the positive eigenvalues is tr M = 2k. Use `copies` and `indepNum_copies` (`Union.lean`) for k copies of K_2.
First read the exact right-hand side in the paper. I expect a short file.

## 5. Claim 10 (rest of the bounded range): plan for the new certificates
The other agent works in `/home/claude/elem` (HANDOVER.md, NOTES.md, `chky.py` exact checker, `geny.cpp` generator, `cert/`, `certY/`, logs d2_*.log). It was unfinished when I last
looked: no PROOF.md, slices still being generated. What its notes say, not checked by me: without a penalty for lost edges the inequality is false near integers; with a penalty table
Del_j(d) slices around [4.76, 5.85] and [6.04, 6.76] close; `chky.py` accepts a slice [4.98, 5] with b = 16/25 and separate hand arguments for the cells with j = 4.
Do not start before there is a written proof and a final list of slices accepted by a second checker.
Reuse:
- `Kron`, `KronSound`: packed integer arithmetic, `Rep`, `nonneg_of_ok`. General; do not change.
- `BdEdge`, `BdSound`, `BdReal`, `BdCore`, `BdInd` (`Bdg`): (K), (R), (Q), (R'), p a free variable, vertex sum `Bdg.vertex_sum`, corners `Bdg.deg_interp`, induction with a penalty for lost edges.
- `BdsEdge`, `BdsSound`, `BdsInd` (`Bds`): the same with one kernel (S).
- `Edge3*`, `Check3`, `Sound3*`, `Univ1`-`Univ4`: the universal theorem, with the family (Y) (free z per edge) that the new format also uses.
- `MatrixFacts`: `Pair`, `Pair.row`, `Pair.RR`, `Pair.schur`, `Pair.edge_trace`, `Pair.del`, `Pair.del_nbhd`.
- `Tf*` with `generators/trianglefree.py`: the best model for a new checker from data to theorem (data file, rows in many files, `of_part`, `Acc`, static check).
Steps: (a) fix the edge polynomial with c as a box variable (p = j - c) and write it for arbitrary `Kron.Ops`; (b) soundness by copying `TfSound` or `FcSound`; (c) measure the kernel
time of 100 leaves before generating files; (d) induction as in `BdInd`, with Del_j(d) instead of one constant: the new point is the loss when a neighbourhood is deleted, which must follow the written
proof exactly; (e) the hand cells at c = 5 as separate lemmas; (f) one theorem per slice, then a covering lemma like `exists_strip`. Measured before: about 5 ms per leaf with 243 coefficients, 30 ms with 1600.
Keep the total below about 300,000 leaves.

## 6. Practical rules
- Build outside Lake: `mk.sh Module ...` (sources `env.sh`, compiles in the order given, logs in `build/`; FORCE=1, NE=number of errors). Inside the repository: Lake.
- Put `set_option maxRecDepth 100000` after the imports of every file with large terms; Lake does not pass command-line flags. Kernel files also need
  `set_option exponentiation.threshold 100000000`.
- Certificates: `decide +kernel` only. At most about 60 leaves per theorem and a few hundred per file; keep memory below 3 GB per file (some `TfB` files come near it). One module per core.
- Data, kernel checks and proofs in separate files. Collect rows with a lemma such as `of_part`; a large anonymous constructor or `interval_cases` over many rows hits the recursion limit.
- Multipliers and cell borders: round to small common denominators first; this decides the kernel time.
- `degree`, `edgeFinset`: instances for sums and suprema of graphs do not match. State lemmas for a graph H with `hH : ∀ u v, H.Adj u v ↔ ...`, or for any Fintype instance.
- `rw` under `if` fails with "motive is not type correct": use `simp only`. `push_cast` rewrites sums over lists: `push_cast [-Nat.cast_list_sum]`. `exact_mod_cast` does not see through `set` variables
  and does not cast 1/2 from ℚ: state the cast inequality first.
- Finite checks over ℚ: write a Bool function with `decide`, a soundness lemma over ℝ, and `decide +kernel` over `List.range` (example: `RegularUnion.RU.out`).
- `tn` (trace norm, `Union.lean`) with `tn_blocks`, `tn_le`, `tn_exists` is the quickest way to energies of disjoint unions.
