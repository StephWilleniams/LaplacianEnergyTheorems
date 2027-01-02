# Gemini's review, 1 January 2027

Google's Gemini reviewed the paper (commit c8268c9) and the repository. Its report is below, without the links to its own file system. First, what we did with each point.

| Point | Answer |
|---|---|
| Uniqueness of SRG(112,30,2,10) "is a well-known open problem" | This is wrong. A graph with these parameters is the collinearity graph of a GQ(3,9) (Cameron, Goethals and Seidel 1978), and GQ(3,9) is unique (Dixmier and Zara 1976). SRG(162,56,10,24) is also unique (Cameron, Goethals and Seidel). Both are stated on A. E. Brouwer's pages, https://aeb.win.tue.nl/graphs/U4_3.html and https://aeb.win.tue.nl/graphs/U4_3a.html. Our notes quoted them from memory, as Gemini says, and the paper did not say how the test was done. Both are corrected, with the references |
| Theorem L1 of the notes is not in the paper | Added as a proposition, with a shorter proof, and proved in Lean (`LowDegree.lean`) |
| Loop energies | Added to the section on other matrices, and proved in Lean (`LoopEnergy.lean`) |
| README and TODO say MathSciNet was not searched | Corrected |
| References: Harangi and Virag, Balla | Page numbers and arXiv version added |
| Last sentence of the plain-language section | Rewritten |
| `StatementCheck2.lean` has an old comment | Corrected |
| Python dependencies | `requirements.txt` added |
| Companion page: internal meta tag, and 4/3 next to 28/19 | Tag removed; the marker now shows 28/19 |
| Companion page may be slow after edits of the 54-vertex graph | Not changed |
| Repository size, merging the pull request | For Steve to decide |
| Length, and separate versions for a journal | For Steve to decide |
| Sections by Steve, remaining notes | Open |

Gemini did not compile the Lean files.

---

I reviewed the repository (including open PR #1 on branch `setup-paper-and-lean`, since `main` currently holds only the initial 25-byte `README.md`), the full paper draft and appendices, the Lean 4 formalization, the computational certificates, the companion page, and the agent notes.

---

### Overall Verdict

This is a **remarkably strong, unusually disciplined, and mathematically genuine** piece of work. Two results in particular stand out as genuinely publishable mathematics in spectral graph theory / linear algebra:

1. **Theorem 1** (`\nuc{A - W} \ge \frac{4}{3}\tau(G) + \frac{1}{3}\tr W`, main.tex) together with its exact sharpness region (`prop:sharp`), equality characterization (`prop:equality`), Hermitian/oriented generalization, and **one-page human-readable proof**. I checked Section 3 line by line by hand: the min-$\delta_v$ vertex choice plus the three-bound convex combination on $B = \{u \sim v : p_u \ge 0\}$ that collapses to $\frac{k(\delta-1)^2 + (\rho-1)^2 + V/k}{3\delta} \ge 0$ is airtight and genuinely elegant.
2. **Theorem 5 (the $\frac{12}{7}$ limit theorem)** (main.tex, limit-proof.tex) — an exact, computer-free asymptotic constant for both $\LE$ and $\QE$ at large average degree, proved cleanly in Lean and on paper.

The project's **epistemic hygiene** is also a highlight: separating proved theorems from floating-point searches, avoiding `sorry` / `native_decide` across 800 Lean files, running independent statement restatements (StatementCheck.lean, StatementCheck2.lean, StatementCheck3.lean), and explicitly documenting what Lean does and does not prove (COVERAGE.md).

Below is a detailed breakdown of strengths, weaknesses, and concrete issues to fix before merging or posting.

---

### 1. Assessment of the Mathematical Results

* **What carries the paper:**
  * **Theorem 1** ($\|A-W\|_* \ge \frac{4}{3}\tau + \frac{1}{3}\tr W$) is the crown jewel: clean, sharp, short proof, immediate consequences for $\LE$, $\QE$, and (as noted in novelty-and-significance.md) loop-graph energies — actually worth mentioning briefly in Section 5 ("Other matrices")!
  * **Theorem 5** (asymptotic constant $\frac{12}{7}$) is the strongest exact statement about $\LE$ and $\QE$ themselves. The spectral split ($X = X_b + X_s$), the Schur-cube exponential-potential lemma (`lem:dense`), the weighted induction (`lem:weight`), and `lem:base` form a very respectable piece of spectral/combinatorial analysis.
  * **Proposition 6** ($GQ(2,4) \cup 3K_9$ giving $\LE = \frac{8}{5}\tau$), **Proposition 12** ($18$-vertex connected counterexample), **Proposition 13** ($\|A-W\|_* \ge 2\tau_f \ge \tau + 1$), and the **exact constants for cographs ($\frac{12}{7}$) and unicyclic / $\Delta \le 2$ ($\lambda_2 = \frac{43\sqrt{5}-15}{41}$)** are all crisp, memorable results.
  * **Theorem 8 (fractional part of average degree)** is surprisingly original — getting $\frac{8}{5}$ purely from $f \in [\frac{9}{32}, \frac{1}{2}]$ without degree bounds is a genuinely unexpected phenomenon.
  * **Proposition `prop:cubic`** in app-other.tex (generalizing Balla's eigenvalue inequality with equality at $GQ(2,4)$) is a nice standalone spectral lemma that might otherwise get buried in Appendix I.

* **Where the mathematical weight is thinner (and what a human referee will push back on):**
  * **Theorem 7 ($\frac{28}{19}$) and Theorem 9 (intervals up to $10.68$)** are technically impressive engineering (Bernstein certificates verified inside Lean's kernel!), *but* mathematically they are non-sharp incremental improvements obtained by massive case-splitting (7,658 to 80,508 boxes) along a method that you yourself note hits a ceiling around $1.52 < \frac{8}{5}$. A journal referee in spectral graph theory will respect Theorem 1 and Theorem 5 immediately, and may ask whether the 40+ pages of box-certificate appendices belong in a companion/ancillary document rather than a single monolithic paper.
  * **Unused neat result in your notes:** In exact-constant.md, "Theorem L1" gives $\LE(G) \ge (4 - 2\bar d)\tau(G)$ and the exact constant $\Lambda(c) = 4 - 2c$ for $0 < c \le 1$ in 4 lines (showing $\LE \ge 2\tau$ whenever $\bar d \le 1$). It's not in the paper, even though Question 4 asks about the best constant for a given average degree. That might be worth including (and formalizing in Lean is trivial).

---

### 2. Verification & Repo Audit (What I Ran & Checked)

* **Lean 4 static audit:**
  * Scanned all **800 `.lean` files** (`31,201` lines in top-level `lean/*.lean` plus generated certificate modules): **zero** `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, or `extern`. All certificate checks use `decide` / `decide +kernel`.
  * Read `FourThirds.lean`, `Universal.lean`, `Limit.lean`, `VertexCover.lean`, and all three independent audit files (`StatementCheck.lean`, `StatementCheck2.lean`, `StatementCheck3.lean`). The definitions genuinely match standard mathematical definitions (`G.lapMatrix ℝ`, `G.indepNum`, `vertexCoverNum`, `IsHermitian.eigenvalues`), with no hidden typeclass traps or vacuous hypotheses.
  * *(Note: `lean`/`lake` is not installed in this VM, so I did not run the 3–4 hour full rebuild; my check was static inspection plus running external checkers.)*
* **Certificate checkers tested live:**
  * Ran `bounded-degree/check.py` on `n6_c6.9` in pure Python exact rational arithmetic (`fractions.Fraction`): passed in ~20s (`EXACT OK n 6 c 69/10 2a 3/2 cells 8 roots 133 leaves 529 depth 22 max y 256.0 smallest coefficient 2.8e-07`).
  * Syntax-checked both independent C++20 verifiers (`all-graphs/check_independent.cpp` and `graph-classes/check_independent.cpp`) with `clang++ -O2 -std=c++20`: both compile cleanly with zero errors or warnings.
* **Companion page tested live:**
  * Extracted and executed the JavaScript solver in `companion/index.html` via Node.js on all 6 preset graphs. Every number matches the paper (`18`-vertex: $\tau=12, \LE=23.6136$; `20`-vertex: $\tau=16, \LE=31.6589$; `54`-vertex: $\tau=45, \LE=72$, ratio $1.6$) and runs in $\le 38\text{ ms}$.

---

### 3. Concrete Issues, Gaps, and Inconsistencies Found

#### A. Paper & Mathematical Precision
1. **Overstatement in Question 2 about strongly regular graphs (main.tex):**
   * The paper says: *"We also tested pairs made from a complete graph and a strongly regular graph, for all feasible parameters up to $1300$ vertices, and found no ratio below $\frac{8}{5}$."*
   * Checking notes/exact-constant.md (which `TODO.md` flags as unreviewed) reveals a real caveat: for parameter sets `(112,30,2,10)` and `(162,56,10,24)`, the Caro–Wei lower bound on $\alpha$ is not enough to rule out ratio $< \frac{8}{5}$, so the agent used $\alpha = 16$ (from $GQ(3,9)$) and $\alpha = 21$ (from the McLaughlin second subconstituent) and **quoted uniqueness from memory without checking**. In fact, uniqueness of $\mathrm{SRG}(112,30,2,10)$ is a well-known open problem! You should qualify that sentence to say you tested the known graphs for those parameter sets (or prove a parameter-only bound $\alpha \ge 13$ for any $\mathrm{SRG}(112,30,2,10)$).
2. **Inconsistency on MathSciNet literature search:**
   * main.tex says *"We searched MathSciNet and arXiv..."* (backed by notes/literature-mathscinet.md),
   * **but** README.md still says *"MathSciNet and zbMATH have not been searched"*, and TODO.md still lists MathSciNet as unchecked. Sync those.
3. **Unfinished sections & draft markers in main.tex:**
   * Sections 8 (*The state of research*) and 9 (*Author reflections*) are still empty prompt lists (main.tex).
   * `\showtodostrue` is still enabled (main.tex), and there are 5 `\todo{...}` blocks remaining (email/ORCID/UC Merced affiliation, reading secondary citations Fajtlowicz / Gutman et al. / So et al. / Abreu et al., reviewing `exact-constant.md`, reading Tao's posts in full, and external review).
   * Minor citation detail: in main.tex, `\bibitem{HarangiVirag}` is missing page numbers (only `no. 5` is listed), and `\bibitem{Balla}` cites `(January 2027)` — double-check the exact arXiv version number (`v5` etc.) rather than just the date so theorem numbering stays unambiguous.
   * Minor style/readability note: Section 1 (*The result in plain language*) is genuinely clear and accessible! The only slightly abrupt leap is the last sentence (*"because the amount left over is then at least a sum of squares and so cannot be negative"*), which jumps from "guards and roads" straight to "sum of squares" without a half-sentence bridge.

#### B. Structural / Positioning Question for the Paper
Right now, the paper is trying to be **two different papers at once**:
1. A **spectral graph theory paper** (with 9 technical appendices covering ~40+ pages of proofs, certificates, and Lean tables).
2. A **meta-methodology / opinion essay** on AI-assisted research (Sections 7–10: timeline, "The state of research", "Author reflections", "Use of AI", plus orange/black authorship color-coding throughout the manuscript).

My honest take:
* For a **preprint / arXiv / blog-adjacent release** (like what you're preparing with the companion page and `Hexagon` in `TODO.md`), combining both — especially with the transparent orange/black drafting attribution — is genuinely compelling and timely. People will read it *both* for the math and as a serious case study in AI-driven formal mathematics.
* If you later submit to a **mathematics journal**, you will almost certainly want a clean math-only version (no orange/black color key, compact AI-disclosure paragraph, and likely splitting off the heavy box-certificate theorems or moving them to a companion paper so Theorem 1 + Theorem 5 + exact class constants shine).

#### C. Repository & Companion Page Details
1. **PR #1 / `main` branch:** All of the project lives in open PR #1 (`setup-paper-and-lean`, +521k lines), while `main` only has the empty initial commit. Anyone landing on the GitHub URL cited in main.tex won't see the project until PR #1 is merged!
2. **Stale comment in `StatementCheck2.lean`:** Mentions a name collision on `LapEnergy.indepNum_top` between `Sharp.lean` and `Union.lean`, which has already been resolved (`Sharp.lean` now uses `indepNum_top_fin`).
3. **Python dependencies undocumented at repo root:** `scripts/check_examples.py` needs `networkx`, `sympy`, `numpy` (and `paper/figures/counterexample.py` needs `numpy`, `matplotlib`), while `all-graphs/check.py` needs `numpy`. A short `requirements.txt` or a quick dependency note in `README.md` would help reproducibility.
4. **Minor polish in `companion/index.html`:**
   * Line 4 still contains an internal `<meta name="claude:search" ...>` tag.
   * The top interactive meter (lines 47, 147) only shows the `4/3` marker (`proved: 4/3`), whereas section 3 right below highlights `28/19 ≈ 1.47` as proved in Lean. Showing both (or noting `4/3 (general) / 1.47 (LE)`) would make the page internally consistent.
   * If a user edits the 54-vertex graph (`The 1.6 graph`) by deleting edges inside the $K_9$ cliques, the exact branch-and-bound `indep()` solver loses its simplicial clique pruning and could briefly lag the UI on edits — minor, since presets run in <40ms.
5. **Repo size / git hygiene:** Checking in `paper/main.pdf` (1.1 MB) and rewriting it on every commit + 521k lines of generated certificate files in git makes PR #1 very heavy on GitHub's web UI. Not a blocker, though once finalized you might consider squashing the PR or keeping generated PDFs updated only at milestones.

---

### Bottom Line

The mathematics is **real, verified, and genuinely interesting** — especially Theorem 1 (which reads like a classic short linear-algebra gem) and Theorem 5 (the $\frac{12}{7}$ limit). The Lean verification and audit setup is among the cleanest I've seen for an AI-assisted math project. The main things standing between this draft and a polished preprint are:
1. Writing your own Sections 8–9 and resolving the open `\todo` items (especially checking the secondary references and qualifying the SRG uniqueness claim in Question 2).
2. Syncing the minor `README.md` / `TODO.md` / `companion/index.html` inconsistencies.
3. Merging PR #1 so the public repository URL matches the paper.
