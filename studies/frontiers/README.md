# What can a clock reading establish?

[Open the research map](../../explainer/index.html#frontiers) · [Search the new proofs](../../explainer/index.html#library?book=frontiers&type=lean) · [Source hashes](sources.tsv) · [Checked statements](lean.tsv) · [Kernel replay](replay.json) · [Reproduced outputs](checks.json)

A clock bit can make **one ordering identifiable** in a stationary system. This is a result about what an observer can infer. The same example gives a counterexample to the idea that agreement among records, distances and responses is sufficient evidence that events took place in that order. Whether measurement can generate physical time remains open.

## Can observers intervene?

**Private choices alone leave a stationary explanation.** A shared, hidden shift of the starting time preserves every conserving prediction. With separate clock and meter preparations, [a finite list of questions](QUESTIONS.md) decides whether any stationary state can reproduce every permitted conversation on the specified hardware. In the two-level example [two agreement rates](NEAREST.md) suffice.

[One fixed test](FRONTIER.md) reaches the best possible detection probability for the two uniform entangled sources, even against joint adaptive competitors. The observers can keep the results in reversible memories. [Choose the levels and threshold](DESIGN.md) to see the six-level optimum and how the error falls with increasing dimension.

[Start with two observers](LINK_RECORDS.md). They can choose what to do after receiving clocks, before comparing them with meters. Their combined answer rules out every stationary preparation under a specific restriction on what connects the two deliveries. Try [changing the two records](../../explainer/index.html#review/links), [moving one memory level](../../explainer/index.html#review/carrier) or [undoing the readings](../../explainer/index.html#review/return). The [proof map and check command](../formal/README.md#independent-interventions) cover these extensions separately from the original frontier inventory.

### Verification of the internal interventions

The later intervention proofs live under [studies/formal](../formal/), separately from the original supplement below. At the reversible-memory checkpoint the incremental compiler outputs for 318 intervention modules and 12 dependencies were imported together. The axiom and statement audit checked 1,898 intervention lemmas and theorems (2,075 including dependencies). All 23 intervention calculations reproduced their reference outputs. Replay against external imports alone checked 5,284 logical declarations. Two generated executable recursion helpers were excluded and their logical parent definitions checked.

Lean generates three private matcher helpers twice when simplifying the same detector in different files. In one replay environment Lean drops their file prefixes for name lookup. The [replay tool](../../tools/FrontierReplay.lean) gives the second copies distinct names, keeps their types and bodies, and rejects any incoming references to the renamed declarations. This repairs a replay naming collision without changing the proofs. To reproduce with fresh project objects, use `python3 tools/verify_clock_interventions.py --jobs 3` from the repository root with the pinned Lean dependencies installed.

## Start with three labs

Give each lab a subset of the same three cells. Let A share none, B share the first and C share all three. With the dials hidden, the lamps behave like fair coins. With a dial visible, a switch at one lab can affect the observed dial–lamp correlation at another. The response from i to j is nonzero precisely when j has a cell i lacks. This rule forces A before B before C. It compares settings across stationary preparations.

Complement every membership and the ranking reverses. All pairwise distances inferred from the probes are unchanged because they count cells on which two labs differ. Give A and B different single cells and neither can come first. Of 336 ordered assignments with distinct rows, 108 pick a unique order. The [interactive model](../../explainer/index.html#overview) also lets rows coincide to show how ties arise.

The [derivation](../../processed/clock-emergence/Joint-test.md) explains the physical construction and the held-out predictions. [StaticCells.existence](../../explainer/index.html#proof/StaticCells.existence) and [StaticCells.forced](../../explainer/index.html#proof/StaticCells.forced) establish the set arguments under their stated hypotheses. The probes and the response rule share the same masks. Agreement has an explanation without successive acts of recording.

## How the investigations fit

The guide links every investigation to its finding, argument, checked part, limitations and sources. Original files are under [processed](../../processed/). Preserve their relative layout. Substitute `processed/` for `pending/` in archived instructions. The following numbers continue the [earlier chapters](../README.md).

| Study | Relationship and main conclusion | Original |
| --- | --- | --- |
| [15 · Order without dates](../../explainer/index.html#clock-emergence) | Extends relational time and Paper III. The joint test, recording cost, chronology, choice of dial, intervention and activation experiments use different assumptions. | [Index](../../processed/clock-emergence/README.md) |
| [16 · Choice and audit](../../explainer/index.html#internal-observer) | Extends internal interventions. A rule for selecting reports can imitate an actuator. A witness can certify a coupling while constraining which local acts remain possible. | [Index](../../processed/internal-observer/README.md) |
| [17 · Records and return paths](../../explainer/index.html#observer-arrow) | Extends the arrow and observer studies. A shared clock can make one order fit best even when all proposed orderings have equally weighted orthogonal branches. Exact agreement requires a separate support argument. | [Index](../../processed/observer-arrow/README.md) |
| [18 · A first tick](../../explainer/index.html#black-hole-time) | Independent finite exchange model. One excitation can identify a dial geometry while leaving its starting point and orientation undetermined. This model assumes no derivation of black-hole radiation. | [Index](../../processed/black-hole-time/README.md) |
| [19 · Geometric clock](../../explainer/index.html#jt-clock-review) | A classical corner calculation depends on which matter labels are held fixed. The external project mentioned in the note is outside this audit. | [Review](../../processed/jt-clock-review/README.md) |
| [20 · Detecting dephasing](../../explainer/index.html#jt-observer) | Under fixed gain, projecting the absolute geometric reading can leave the allowed sector. A relative interference test can detect lost coherence. A random phase can imitate the loss. | [Index](../../processed/jt-observer/README.md) |
| [21 · Autonomous comparison](../../explainer/index.html#jt-autonomy) | In the specified free theory an allowed comparison or gravitational imprint alone does not write a persistent material record. | [Index](../../processed/jt-autonomy/README.md) |
| [22 · Writing a memory](../../explainer/index.html#jt-memory) | Additional matter couplings let an existing memory acquire a quantum signal in two reduced models. The changed interaction is essential to the comparison with 21. | [Index](../../processed/jt-memory/README.md) |
| [23 · Keeping a record](../../explainer/index.html#jt-classical) | A designed contact can turn phase into stable population. Permanence, local diagonality, accuracy and accessibility to another reader are distinct. | [Index](../../processed/jt-classical/README.md) |
| [24 · Limits on reading](../../explainer/index.html#jt-capacity) | The old reader spectrum and available gravitational phase jointly limit fresh access. A known joint correlation gives a different transfer task. | [Index](../../processed/jt-capacity/README.md) |
| [25 · Information in signals](../../explainer/index.html#curve-information) | Independent information theory. Signal similarity constrains encoded information. Recovering it with one measurement and choosing an optical alphabet are separate optimizations. | [Index](../../processed/curve-information/README.md) |
| [26 · What the reader selects](../../explainer/index.html#clock-record-time) | Extends 15–17. The same stationary preparation supports incompatible composition rules. A common archive, a stationary realization and a physical readout that stays in its original sector face different tests. | [Index](../../processed/clock-record-time/README.md) |
| [27 · Optimal signal paths](../../explainer/index.html#path-capacity) | Extends 25. The new argument aims to replace arbitrary priors with a finite set of support points. A rational certificate and a numerical search answer different questions about the first transition. | [Index](../../processed/path-capacity/README.md) |

## Results worth testing independently

* **Reconstruction and direction.** With the delayed family, dimension d ≥ 3, exact overlaps and a consecutive-step promise, the [first nontrivial reconstruction length](../../processed/clock-emergence/chronology/README.md) is 2d − 3, up to reversal. [Paper III](../../papers/direction-window/) asks for a guaranteed advantage over chance between inverse steps given labelled dates in one hidden frame. The sharp worst-case window is 2d − 1. At d = 6 these are nine and eleven. Removing the spacing promise can destroy reconstruction to any positive tolerance.
* **A best fit and a perfect record.** In the [path model](../../processed/observer-arrow/history/README.md) the adjacent score gap is (z − x)λ(2 + λ)/8. Here z and x compare two clock correlations and λ is a product of cell polarizations. Swapping the axes reverses the winner. With [support-preserving records](../../processed/observer-arrow/history/Exact.md), one perfect ordering implies all orderings are perfect. The full-rank thermal example can therefore have a strict winner with imperfect agreement.
* **A conserved bit with weak access.** In the reduced, single-branch Jackiw–Teitelboim gravity model the proposed [binary supremum](../../processed/jt-capacity/gravity/Spectrum.md) is ½ + Γ sin(min{B, π/2})/2. Priors are equal. Γ is the excess eigenvalue mass of the upper half of the old reader over the lower half, B the available half phase separation. A fully mixed independent reader has Γ = 0. On the distant exterior branch B tends to zero. The [65% transfer](../../explainer/index.html#case/jt-capacity/1) instead uses a pre-existing joint correlation. The gravitational reduction and attainability construction need separate physical review.
* **Many signals at once.** The proposed [graph bound](../../processed/curve-information/Fidelity.md) reduces optimization of Holevo information for fixed priors and lower bounds on pairwise root fidelity to an entropy maximization over real Gram matrices. It includes loops. [Lean](../../explainer/index.html#proof/InformationGraph.domination) checks an exponential inequality and the [solver](../../explainer/index.html#check/curve-information/graph_solver) tests finite examples. The full optimization argument and continuum extensions are written mathematics.

The [two-display test](../../processed/observer-arrow/history/Joint.md) is a useful challenge to the idea that learning a direction creates it. At the displayed calibration one sign predicts its own clock observable with 88.21% success yet leaves both path directions tied. Together the signs select opposite winners according to their parity. The [exact matrix check](../../explainer/index.html#check/observer-arrow/history/check_joint) and the [coupled extension](../../processed/observer-arrow/history/Bridge.md) have different assumptions. In particular, coupling all cells need not preserve the exact one-display ties.

These are candidate contributions from the supplied work. No exhaustive priority review or independent human sign-off is implied. For a stronger test of temporal emergence one would need to specify what an observer can change within one physical law, keep the rest of the preparation fixed and distinguish a persistent new record from selection of an old one. A clock face, a ranking and even an observable interference signal each leave part of this problem open.

## Verification

The 13 original collections contain **328 files**. The guide organizes them into 75 investigations with 107 Markdown notes, 122 Lean sources, 57 calculation programs and 42 supporting files including verification runners, toolchain pins and logs.

* **1,088 original named proofs** include all 1,037 results with archived axiom reports and 51 additional named declarations. All 1,037 reports matched within their respective archives. The inventory contains 386 links between named results. Of the 1,088, 41 have no axiom dependencies.
* **2,409 logical constants from the original files** passed kernel replay, including definitions and auxiliary declarations. Lean generated three separate executable recursion helpers, `ClockAudit.noise._unsafe_rec`, `StationaryHistory.feasible._unsafe_rec` and `StationaryHistory.word._unsafe_rec`. Replay omits this executable code. All three logical parent definitions passed. No project axiom or admitted proof was accepted.
* **57 programs** reproduced the corresponding blocks in the supplied logs with outer whitespace stripped. The checks range from exact rational bounds to numerical solvers. A matching numerical example alone does not prove a general optimum. The [candidate search](../../processed/path-capacity/search.py) also reproduces the six-start [probe](../../processed/path-capacity/probe.txt) on its second command line. Paper III’s release check is separate.

The 26 incoming files matched their original hashes before and after archival. We checked both original runners and compiled the eight new modules together under their study paths. The numerical search is deliberately distinguished from the [rational certificate](../../processed/path-capacity/certificate.py). The latter establishes a feasible three-state advantage. Neither a finite search nor that certificate proves the exact first transition.

Follow the [environment setup](../README.md#verification) for Python and Paper I’s pinned Lake project. The new studies have a separate command, run from the repository root.

```sh
python3 tools/verify_frontiers.py --jobs 3
python3 tools/build_explainer.py --check
shasum -a 256 -c SHA256SUMS
```

The supplement verifier accepts `--only lean` or `--only checks`. Use `--write` only to refresh all four records after a reviewed change. The [reader instructions](../../explainer/README.md) cover Pandoc, Poppler and the Chrome tests. The [observer](observers.json), [gravity](gravity.json), [signal](signals.json) and [two latest collections](readings.json) maps assign source files to investigations. The reader checks digests, coverage, proof names and local note targets before embedding original text alongside the reflow.

The compiler uses Lean 4.24.0, the revisions recorded in [lake-manifest.json](../../papers/cycle-obstruction/formal/lake-manifest.json), `--trust=0` and warnings as errors. Sources receive separate module paths in a temporary directory. The [audit](../../tools/ProofAudit.lean) inspects all local constants and rejects axiom dependencies outside propositional extensionality, classical choice and quotient soundness. The [replay](../../tools/FrontierReplay.lean) checks local logical declarations over imported libraries. Compiler-generated executable recursors are counted separately. Every such entry must have its safe parent replayed.

This is a separate joint import of the additions. The verifier checks named results against the [earlier inventory](../lean-audit.tsv) for collisions. It does not rebuild the main inventory modules or the standalone Paper III extraction. A kernel check certifies implications in the encoded mathematics. Whether the hypotheses describe a physical reader, gravity or a history is a further question.
