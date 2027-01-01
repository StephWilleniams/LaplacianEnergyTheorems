# Last check of the new material (Claude Opus 5.6, 1 January 2027)

Commit c07a399, not edited. I did not read `lean/audit/round2-fable.md`.

## Lean

| Theorem | Statement in ordinary mathematics | Verdict |
| --- | --- | --- |
| `lapEnergy_ge_small_meanDegree` | c = 2m/n <= 5.90, or in [6.04, 6.82], [7.07, 7.77], [8.09, 8.74], [9.10, 9.71], [10.11, 10.68], gives (8/5) tau <= LE | exact |
| `lapEnergy_ge_41_25_of_fract`, `lapEnergy_ge_3_2_of_fract` | fractional part in [11/32, 13/32] gives 41/25, in [9/32, 43/64] gives 3/2 | exact |
| `lemmaB_eq` | all degrees 1 and p = 1: equality, both sides n/2 | exact |
| `fracCoverNum_eq_tau_of_matching` | a matching covering at least 2 tau vertices gives tau_f = tau | equivalent |
| `lapEnergy_ge_two_tau_of_matching` | the same hypothesis gives 2 tau <= LE | equivalent |
| `regular_cubic_eq` | GQ(2,4) graph, degree 10, delta = 1: s <= 1/2 and equality | exact |
| `K3C12_example` | 4 K_3 + C_12(2,3): maximum degree 4, LE = 30, tau = 16 | exact |
| `maxDegree_three_limit` | for every eps > 0 a graph of maximum degree 3 with LE < (16 sqrt15 - 60 + eps) tau | exact as an upper bound; that the graphs are unions of K_3 and Wagner graphs is in the proof only |
| `H2Ks_example` | s = 2k >= 2: mean degree s, LE = 6s, tau = (7/2)s - 2 | exact |
| `question3_eq_K2`, `question3_eq_gq` | equality with P = I, values 2 and 36 | exact |
| `split_best` | K_n is split and LE = 2 tau = 2(n-1) | exact (tau > 0 for n >= 2) |
| `energy_gt_of_lt` | LE < 2 tau gives LE < nuc(A) | exact |
| `Sanity2.split_chordal`, `Sanity2.trivPerfect_chordal` | as named | exact |

- **Axioms:** all theorems named in `COVERAGE.md` (88 printed, with `_4`, `_5`, `_6`) depend only on `propext`, `Classical.choice`, `Quot.sound`.
- **Sources:** all `.lean` files and `lakefile.toml` agree with `/tmp/lk`, and Lake reports 19848 targets up to date. No `axiom`, `opaque`, `unsafe`, `native_decide`, `sorry` or the like.
- **Graphs, rebuilt independently (`work/g3.py`):** `circ12` is C_12(2,3), `wagner` is the Moebius ladder, `graphH k` is K_{s,s} with the two matchings (k = 1 to 5). LE and tau agree. 142 K_3 + 55 Wagner graphs give 1.9677335394, against 16 sqrt15 - 60 = 1.9677335393.
- **Counts:** 47949 (`Strips/`), 66322 (`Elem/`, and the same number in the certificates), 80508 (`TriFree/`) counted. 7658 agrees with `all-graphs/`, not counted again. The 90 slices cover exactly the stated ranges. `FracC/` has 54290 boxes.
- **"Every theorem, proposition and corollary is proved in Lean apart from Euler's formula": true.** I compared each numbered statement of the paper with `COVERAGE.md`.

## Problems

1. **`small-average-degree/PROOF.md`, section 9, contradicts the head of the file** and names the removed `HANDOFF.md`: "Not done: a referee's reading of 2-6 and 8; exact check of all slices but one; Lean."
   > ## 9. Checks. Referee report: `REVIEW.md`. All certificates are accepted by `check.py` and `check_independent.py`, and the theorem is proved in Lean.
2. **Paper, `sec:dev`: the disclaimer is too narrow.** It covers only events before 29 December and the author's requests. Later statements have no support in the repository either: the withdrawn 1.44 and its cause, the four plans, "found no error in the written proofs", the time limits, the recovery of the earlier proofs.
   > The events before 29 December, the requests of the author, and some details of the later work cannot be checked from the repository.
3. **Paper, "Use of AI": that Fable 5.2 refereed the present proof of Theorem `thm:small` is not recorded.** `REVIEW.md` says only "Independent referee". Add to `small-average-degree/README.md`, if it is right:
   > - `REVIEW.md`: the referee report, by Claude Fable 5.2. `check_independent.py`: the referee's own checker, written from the text of the proof.

   `check_independent.py` is not mentioned in that README at all. Also say that the report covers 91 slices up to 10.685, of which the repository keeps 90 up to 10.68.
4. **Paper, text after Theorem `thm:small`: "The method fails when the average degree is slightly below an integer that is at least 6".** The gaps lie on both sides of the integers (5.9 to 6.04, 6.82 to 7.07, 7.77 to 8.09, 8.74 to 9.1, 9.71 to 10.11), and no failure is proved.
   > We found no certificates when the average degree is close to an integer that is at least 6, and most of each gap lies below the integer.
5. **Paper, "What Lean checks": the `\todo` on files that have to be audited.** It also omits `FracCoverEq`. Replace it by visible text:
   > The files SmallDegree, FractionalConst, BaseEquality, Examples3 and FracCoverEq were written later and were checked afterwards in the same way [by one agent / by both].

   `lean/README.md` needs the same addition after "the other files that existed then". In the paper add the years to "31 December and 1 January", because the remark on dates comes only in a later section.
6. **Paper, "What Lean checks": the list of boxes omits the constants 41/25 and 3/2**, which need 54290 more.
   > for Theorem `thm:fractional` 47949, and 54290 more for the constants 41/25 and 3/2 mentioned after it
7. **`COVERAGE.md`, row 44, covers only the experiments in the open questions.** Add the calculation behind 1.52 (after Theorem `thm:universal`), the tests for components with at most 16 or 12 vertices (after Theorem `thm:maxdeg`), and the searches for the smallest ratio at average degree at most 4.
8. **`lean/README.md`:** `FracCoverEq.lean` is missing from the table. "Most of it for `Strips/` and `Roots/`" is no longer right: in the surviving logs `Roots/` takes about 1.0 h, `FracC/` 0.45 h, `TriFree/` 0.36 h, `Strips/` 0.18 h and `Elem/` 0.14 h. The logs are incomplete and add up to 2.7 hours, so I cannot confirm "about four hours".
   > | `FracCoverEq.lean` | `fracCoverNum_eq_tau_of_matching`: tau_f = tau if tau is the matching number |
   > ... most of it for the folders with certificates.
9. **`README.md`: the search up to 14 vertices was "largely repeated".** The report says 33 % of the first stage and 2 to 3 % of two lower stages for 14 vertices.
   > partly repeated by a separate AI agent
10. **Small.**
    - `superseded/small-average-degree-gaussian/README.md` links to `../bounded-degree/` and `../fractional-part/`; after the move these are `../../bounded-degree/` and `../../fractional-part/`.
    - `LICENSE-text.md` has "(`notes/`),  and": delete the comma and one space.

No other stale reference to `handoff`, `logs/` or `HANDOFF.md`, and no undefined reference or uncited entry in the paper. The companion page is correct.

## Limits
- The run that printed the axioms showed 6.8 GB of resident memory, which includes mapped Mathlib files. That is above the 4 GB I was given. I ran nothing of that size afterwards.
- I did not repeat the audit of the theorems from the earlier rounds, or rerun the certificate checkers.
