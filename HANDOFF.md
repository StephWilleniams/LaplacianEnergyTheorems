# Handoff, 31 December 2026

Work was paused at Steve's request. Nothing is running. Start here, then read the two detailed notes named below. Branch `setup-paper-and-lean`, pull request 1 (not merged).

## What Steve wants
- A paper for Hexagon (hexagonmath.org) with this public repository, Lean proofs and a companion page. **Every result that the paper presents should be proved in Lean**, and he wants to be told when this is done.
- Two independent audits, one by a Fable agent and one by an Opus agent, of the Lean statements and definitions against the paper. The first round is done (`lean/audit/`) and found no mismatch. It covers only `FourThirds`, `Sharp`,
  `Graph18`, `Graph54`, `Universal`, `Fractional`, `Limit`, `LimitSharp`, `BaseLemma2`, `Bounded` and `BoundedThree`. **Everything added later needs a second round.**
- Text first drafted by Steve is orange with a margin line, text by Claude black. For his sections (opinion, reflections) give prompts only; he drafts, then the text is revised together.
- Plain, factual tone. Report changes, exclusions and mistakes openly. Few agents, and no time limits for them.

## State
- `lean/COVERAGE.md` lists every claim of the paper and its Lean theorem. Open: **10** (part of Theorem `thm:small`), **24** (constants 41/25 and 3/2), **29** (a one-line remark on equality). The enumerations (23, 34) stay computations.
- All Lean files in `lean/` were built with Lake on 31 December 2026, with only the three standard axioms.
- The paper (`paper/main.tex`, 26 pages) and the README describe this state.

## To do, in this order
1. **Improved Theorem `thm:small`** (`handoff/theorem9/`, read `PROOF.md`, then `HANDOFF.md`). A new elementary proof, without Gaussian sets, would give LE >= (8/5) tau for average degree at most 5.90 and in [6.04, 6.82], [7.07, 7.77], [8.09, 8.74], later
   [9.10, 9.72] and [10.11, 10.70]. **Not a theorem yet**: the proof has not been refereed, and only the slice [4.98, 5] has passed the exact checker.
   a. Run `python3 chky.py certY/y_*.txt` (15 to 25 minutes).
   b. Independent referee for `PROOF.md`. Look first at the range of t (section 8), which was corrected last, then at the count of lost edges (section 4) and the shared z (section 6). The referee should also write a second checker from the text alone.
   c. Finish [9.36, 9.72] and [10.11, 10.70], and repeat the tests on the final slices, including GQ(2,4) with K_9 near 9.
   d. Lean, by the plan in section 5 of `handoff/claim24/LEAN-HANDOFF.md`.
   e. Then replace `thm:small` in the paper, the README and the companion page, and move `small-average-degree/` to `superseded/`. Until then the paper keeps the old theorem, which was refereed.
2. **Claim 24** (`handoff/claim24/`, section 3 of `LEAN-HANDOFF.md`). The certificates are translated (60668 leaves), and the kernel has checked none of them. `FcL1` and `FcL2` are not compiled yet, and the writer script and the final file are missing.
3. **Claim 29**: short, see section 4 of the same note.
4. **Second round of audits** (Fable and Opus, independently) of all statements added since the first round. Points to look at: the definitions of chordal, split, cograph, trivially perfect, `OneCycle`, `fracCoverNum`, and the explicit graphs. Extend `lean/StatementCheck.lean`.
5. **Texts**: review `graph-classes/PROOF-SHORT.md` (written from the Lean files, not reviewed); move the long table of Lean results in the paper to an appendix (suggested to Steve, he has not answered); update the companion page with the results for particular
   classes; note in `graph-classes/PROOF.md` the two small points about triangle-free graphs: for d >= 13 the interpolation in 1/d needs one choice of theta, y, z for the other end (take the better of the two), and the values at both orders of an edge may be chosen independently.
6. **For Steve**: draft the opinion and reflections sections; export the chat logs (to be checked for personal details, and shown to him before they go into this public repository); MathSciNet and zbMATH search; affiliation, email and ORCID; a human expert, for example Kumar or Pragada
   (their theorem is now proved in Lean here, `lean/KumarPragada.lean`); contact Cazenave and Ke. After the first full draft: review by Gemini Neon. See `TODO.md`.

## Practical notes
- Always rebuild with Lake before calling something proved: `cd lean; lake exe cache get; LEAN_NUM_THREADS=1 lake build` (about two and a half hours from nothing on one core, 16 GB). Every module must be listed in `globs` in `lean/lakefile.toml`. Check that
  the printed axioms are only `propext`, `Classical.choice`, `Quot.sound`. One file passed the agent's own script and failed in Lake, because the script raised `maxRecDepth`.
- Paper: `cd paper; pdflatex main` three times, then delete the auxiliary files.
- Companion page: `companion/index.html` is also a private claude.ai artifact of Steve's, "Laplacian energy explorer". It is updated by hand.
- Do not say that we formalised the paper of Kumar and Pragada: the Lean proof of their theorem was written from our description of their method.
