# Laplacian Energy Theorems

For every finite simple graph $G$ with adjacency matrix $A$ and vertex cover number $\tau(G)$, and every real diagonal
matrix $W$,

$$\lVert A-W\rVert_* \ \ge\ \tfrac43\,\tau(G)+\tfrac13\,\mathrm{tr}\,W .$$

The constant $\tfrac43$ is best possible in this inequality. As a consequence, the Laplacian energy and the signless
Laplacian energy of every graph are at least $\tfrac43\,\tau(G)$.

This replaces a conjecture with constant $2$, which is false.

For the Laplacian energy alone, a longer, computer-assisted proof improves $\tfrac43$ to $\tfrac{28}{19}\approx1.474$. This is also proved
in Lean. The best constant is between $\tfrac{28}{19}$ and $\tfrac85$, and is open.

If the fractional part of the average degree is between $\tfrac9{32}$ and $\tfrac12$, the constant is at least $\tfrac85$, whatever the size of the
average degree. This is also computer-assisted, and it is proved in Lean. The constant is at least $\tfrac85$ as well if the average degree is at most 5.65,
or in certain intervals up to 10.5. That result is computer-assisted, and it is in Lean only up to 4.77 and where the previous result applies.

For graphs of bounded average degree, another computer-assisted proof gives better constants. For example, the constant is
$\tfrac{12}7$ for average degree at most 3.59 and $\tfrac32$ for at most 6.90. In particular the
constant is at least $\tfrac32$ for planar graphs. For maximum degree 3 it is at least $\tfrac{11}6$, and for maximum degree 2 we know
the best constant, which is about 1.979.
The bounds for bounded average degree and for maximum degree 2 and 3 are proved in Lean. The step to planar graphs (Euler's formula) is not.

There are also results for particular classes. The best constant is $2$ for split graphs and $\tfrac{12}7$ for cographs, and the
constant is at least $\tfrac85$ for triangle-free graphs. The last of these is computer-assisted. All three are proved in Lean.

As the average degree tends to infinity, the best constant tends to exactly $\tfrac{12}7$. This is proved in Lean
and uses no computer calculation.

> **Status: working draft.** The main theorem, the bounds $\tfrac{28}{19}$ and $\tfrac85$ above (except for part of the averages between 4.77 and 10.5), the limit $\tfrac{12}7$, and the main examples are checked in Lean. The paper is unfinished, and no human expert has reviewed
> it. A literature search found no earlier version of the theorem, but MathSciNet and zbMATH have not been searched.

## What is here

| Folder | Contents |
| --- | --- |
| [`lean/`](lean) | Lean 4 proofs of the main theorem and the fact that its constants cannot be improved, the bound $\tfrac43$ for both energies, the 18-vertex counterexample, the graph with ratio $\tfrac85$, the bound $\tfrac{28}{19}$ for all graphs, the limit $\tfrac{12}7$ for large average degree, the bound $\tfrac85$ when the fractional part of the average degree is in $[\tfrac9{32},\tfrac12]$, and the bounds for small average degree. [`COVERAGE.md`](lean/COVERAGE.md) lists every claim of the paper and says whether it is in Lean |
| [`all-graphs/`](all-graphs) | Proof that the Laplacian energy is at least $\tfrac{28}{19}\tau$, its certificate, two checkers and the referee reports |
| [`fractional-part/`](fractional-part) | Proof of the bound $\tfrac85$ when the average degree is not close to an integer, with certificates, an exact checker and the referee report |
| [`small-average-degree/`](small-average-degree) | Proof of the bound $\tfrac85$ for average degree at most 5.65 and in some intervals up to 10.5, with certificates, a checker and the referee report |
| [`bounded-degree/`](bounded-degree) | Proof of the bounds for small average degree, the certificates, two checkers and the referee report |
| [`large-degree/`](large-degree) | Proof that the best constant tends to $\tfrac{12}7$ as the average degree grows, and the referee report |
| [`bounded-max-degree/`](bounded-max-degree) | Results for graphs of maximum degree 2, 3 and 4, with certificates, two checkers and the referee report |
| [`graph-classes/`](graph-classes) | Results for cographs, split graphs, chordal graphs, triangle-free graphs and graphs with few cycles, with certificates, checkers and the referee report |
| [`connected-graphs/`](connected-graphs) | The search for the smallest connected counterexample, a connected graph with a small ratio, and the referee report |
| [`regular-graphs/`](regular-graphs) | Evidence that the best constant is $\tfrac85$: results on unions of regular graphs, and the search for a smaller ratio |
| [`vertex-bonus/`](vertex-bonus) | A conjecture for all diagonal matrices, and weaker statements that we can prove. Not reviewed |
| [`superseded/`](superseded) | Earlier and weaker bounds, kept as part of the record |
| [`paper/`](paper) | The paper: LaTeX source, figure and PDF |
| [`companion/`](companion) | An interactive page that explains the results. Download `index.html` and open it in a browser |
| [`scripts/`](scripts) | Exact checks of the examples in the paper |
| [`notes/`](notes) | Reports written by the AI agents, kept as they were |
| [`logs/`](logs) | Chat logs (to be added) |
| [`handoff/`](handoff) | Unfinished work: a new proof that may improve the bound for small average degree (not reviewed), and the Lean files for two more constants. See [`HANDOFF.md`](HANDOFF.md) |
| [`TODO.md`](TODO.md) | What is left to do |

## What has been checked

| Claim | How it was checked |
| --- | --- |
| Main theorem, every graph and every real diagonal $W$ | Lean: `LapEnergy.traceNorm_ge` |
| Laplacian energy $\ge \tfrac43\tau$ | Lean: `LapEnergy.lapEnergy_ge` |
| Signless Laplacian energy $\ge \tfrac43\tau$ | Lean: `LapEnergy.signlessEnergy_ge` |
| Laplacian energy $\ge \tfrac{28}{19}\tau$ | Lean: `LapEnergy.lapEnergy_ge_universal` |
| Laplacian energy $\ge \tfrac85\tau$ when the average degree has fractional part in $[\tfrac9{32},\tfrac12]$ | Lean: `LapEnergy.lapEnergy_ge_of_fract` |
| Laplacian energy $\ge \tfrac85\tau$ when the average degree is at most 5.65 | Written proof with a computer check in interval arithmetic, reviewed by a separate AI agent that wrote the checker. **In Lean only up to 4.77**, and where the fractional part is in $[\tfrac9{32},\tfrac12]$ |
| Laplacian energy $\ge\tfrac{12}7\tau$, $\tfrac85\tau$, $\tfrac{20}{13}\tau$, $\tfrac32\tau$ for average degree at most 3.59, 4.77, 5.86, 6.90 | Lean: `LapEnergy.lapEnergy_ge_meanDegree_3`, `_4`, `_5`, `_6` |
| Constants for graphs of maximum degree 3 and 4 | Lean: `LapEnergy.lapEnergy_ge_maxDegree_three`, `LapEnergy.lapEnergy_ge_maxDegree_four` |
| The best constant for graphs of maximum degree 2, and for graphs whose components have at most one cycle | Lean: `LapEnergy.lapEnergy_gt_maxDegree_two`, `LapEnergy.lapEnergy_gt_lam2_of_oneCycle`, `LapEnergy.lam2_best` |
| Results for particular classes of graphs | Lean: `LapEnergy.lapEnergy_ge_two_tau_of_components`, `LapEnergy.lapEnergy_ge_of_cograph`, `LapEnergy.lapEnergy_ge_of_triangleFree`, `LapEnergy.lapEnergy_gt_two_tau_of_sparse` and others |
| The best constant tends to $\tfrac{12}7$ for large average degree | Lean: `LapEnergy.limit_lap`, `LapEnergy.limit_signless`, `LapEnergy.limit_sharp_lap` and `LapEnergy.limit_sharp_signless` |
| $\tfrac43$ is best possible for general $W$ | Lean: `LapEnergy.sharp_iff` and `LapEnergy.sharp_trace_zero` |
| A connected 18-vertex graph with Laplacian energy below $2\tau$ | Lean: `LapEnergy.graph18_counterexample` |
| A connected 13-vertex graph with signless Laplacian energy below $2\tau$ | Exact arithmetic |
| A graph with Laplacian energy exactly $\tfrac85\tau$ | Lean: `LapEnergy.graph54_eight_fifths` |
| Connected graphs with up to 14 vertices satisfy the original conjecture | Floating-point computer search, largely repeated by a separate AI agent |
| A connected graph with Laplacian energy below $1.641\tau$ | Lean: `LapEnergy.connected_example`. An exact computation outside Lean gives the ratio 1.63672 |

The Lean files use no `sorry` and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Checking the Lean proof

Install [elan](https://github.com/leanprover/elan), then:

```bash
cd lean
lake exe cache get
lake build
```

The build takes about two and a half hours on one core, and prints the axioms used by each theorem. See [`lean/README.md`](lean/README.md) for the list of theorems.

## Checking the certificates

The first needs Python 3 and NumPy, and the second needs Clang 16 or later. Together they take about 15 minutes:

```bash
cd all-graphs
python3 check.py multipliers.txt boxes.tree                   # written by the author of the proof
clang++ -O2 -std=c++20 -o check_independent check_independent.cpp
./check_independent multipliers.txt boxes.tree progress.txt   # written by another agent from the text of the proof
```

They check the inequalities that the written proof relies on. They do not check the rest of the proof. The folder
`bounded-degree` has similar programs.

## Building the paper

```bash
cd paper
python3 figures/counterexample.py   # needs numpy and matplotlib
pdflatex main && pdflatex main && pdflatex main
```

In the paper, orange text with a line in the margin was first drafted by the author, and black text was first drafted by
Claude. Blue notes are reminders and prompts. Set `\showtodosfalse` to hide the to-do notes.

## Who did what

Stephen Williams directed the project. Claude (Anthropic) produced the proofs, the counterexample, the Lean code and
the first draft of most of the text.

Wangchaohong Ke independently disproved the original conjecture, and published first:
[doi:10.5281/zenodo.25621230](https://doi.org/10.5281/zenodo.25621230). The conjecture is entry 40 in Table 1 of
T. Cazenave, [arXiv:2611.03879](https://arxiv.org/abs/2611.03879).

## Licence

Code: [Apache 2.0](LICENSE). Text and figures: [CC BY 4.0](LICENSE-text.md).
