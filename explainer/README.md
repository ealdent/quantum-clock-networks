# Quantum clock networks · Research guide

Open [program.html](program.html) for the **whole research program**. The [index](program.html#inventory) includes the reader experiments, current notes, scripts, proof inventories and time-gauge sources. Search by theorem name or filename, or filter by topic and evidence. The URL stores your search. [Papers](program.html#papers) distinguishes current copies from tagged releases. [Open problems](program.html#review) compares the actual statements and the literature, including later priority corrections.

The overview and paper list come from [PROGRAM.md](../PROGRAM.md), the research comparison from [DISCOVERIES.md](../DISCOVERIES.md), and the offline catalog from [program_reader.py](../tools/program_reader.py). The commands below build and check both pages. Keep the repository alongside the HTML to open cited files offline. Source links open the local text, which some browsers download. GitHub releases and external papers require a connection.

Open [index.html](index.html) from a local copy in a modern browser with JavaScript and MathML. The guide covers three papers and eleven companion manuscripts. It includes private working drafts. The [study map](../studies/README.md) records their sources and what each result establishes.

- Start with [the lamp and its log](index.html#overview). A clock can reveal an apparent change simply by selecting different photos. [What looks new?](index.html#review) ranks the clock findings and distinguishes an observable test from a claim about the origin of time.
- Compare [one fair guess](index.html#case/path-capacity/23) with [information over many uses](index.html#case/path-capacity/17). Try [choosing three dates](index.html#case/path-capacity/11) or [counting the failures](index.html#case/path-capacity/20). The [decision proof](index.html#review/datebit) covers mixed signals. [Change the fraction kept](index.html#case/path-capacity/31) and [compare the two sharp bounds](index.html#review/kept) when the source can fail. [Check the 80% comparison exactly](index.html#case/path-capacity/32) without using the graph's rounded values. The [entropy theorem](index.html#review/stationary) uses pure signals.
- Test the [two decisive agreement rates](index.html#review/nearest), [read the memories reversibly](index.html#review/frontier) and [choose the best spacing](index.html#review/design). These results assume a specified separation between the clock and meter preparations. A [hidden common start](index.html#review/shared) can remove the distinction.
- Vary the [size of a model universe](index.html#case/time-gauge/26) and compare [shared and independent noise](index.html#case/time-gauge/30). Follow the [two-copy calculation](index.html#review/size) to the [exact separation in Lean](index.html#proof/SizeTest.separation).
- Change the [similarity of three signals](index.html#case/signal-information/1) and see [why real pure states suffice for the finite noisy-signal bound](index.html#review/mixed).
- Check the [signal conjecture](index.html#review/signals), [detector proof](index.html#review/programming) and [other open questions](index.html#review/problems). The [inventory scan](../tools/scan_proofs.py) includes the two direction-window packages. The four additional [standalone suites](../standalone/README.md) are separate copies of selected earlier modules. Run `python3 tools/scan_proofs.py` from the root to compare source locations and counts.
- Try [three labs and no dates](index.html#overview). Hide the dial, reverse the ranking, or give two labs conflicting evidence. The [four tests](index.html#case/clock-emergence/1) explain why a stationary system passes. Compare [nine unordered snapshots](index.html#case/clock-emergence/3) with the direction experiment below.
- [Reverse a clock record](index.html#emergence/743). Keep just the second copy, undo both, then set the extra loss to 75% and tune the detector. See [when a relay can imitate every answer](index.html#emergence/745), [how to test the clock](index.html#emergence/746) and [what a stationary alternative can do](index.html#emergence/747).
- [Operate the clock from inside](index.html#emergence/748). Let the internal coin predict agreement, keep an extra record, then compare the [one-way exit](index.html#emergence/749) with the [stationary imitation](index.html#emergence/752).
- [Remove the beginning and the exit](index.html#emergence/753). Compare the effect of a hidden tick copy with a classical prediction bit. See [why a second measurement helps](index.html#emergence/755), [what a reversible command requires](index.html#emergence/756) and [what changes with fresh lab questions](index.html#emergence/757).
- [Read the undated notebook](index.html#emergence/758). Change the proposed past while holding every answer fixed. Try [switching the lamps](index.html#emergence/762), [adjust the strength of a witness](index.html#emergence/764), [compare two identical first scores](index.html#emergence/771) and see why even a [second receipt](index.html#emergence/767) leaves a question about passage. [Read one fixed cell](index.html#emergence/773) to test for a separate neighbouring record, then [compare the sample sizes](index.html#emergence/775). [Try guessing an earlier pattern](index.html#emergence/777) without reading the notebook itself.
- [Compare two undated banks](index.html#emergence/780). Keep the observed pair fixed and change only the proposed past. [Find a consistent matching](index.html#emergence/783), [try a second pair](index.html#emergence/792), [check the energy assumption](index.html#emergence/795) and [add a stack of banks](index.html#emergence/796).
- [Test which answer is new](index.html#emergence/801). Choose [local comparisons](index.html#emergence/802) for a single pair. See what [stationarity can hide](index.html#emergence/803), [recover the full flag table](index.html#emergence/804) or [compute the possible odds](index.html#emergence/806).
- Open the [research map](index.html#frontiers) for sixteen new studies. Pick a finding, inspect its limits and follow the links to complete equations, statements, executable checks and outputs. The [audit](../studies/frontiers/README.md) describes which parts are written proofs. Try [permanent records](index.html#jt-classical), [fresh access](index.html#jt-capacity), [what a reader selects](index.html#clock-record-time) or [optimal signal paths](index.html#path-capacity).
- Follow [two clock displays](index.html#case/observer-arrow/8) from the order selected by their parity to the exact matrix check. In the [binary reader calculator](index.html#case/jt-capacity/1), hold the available phase fixed while changing the old memory. A fully mixed independent memory never beats chance in this model.
- The chain and triangle lead into the fourteen manuscript chapters. The short guides identify proposed contributions, proof assumptions, experiments and open questions.
- Open the [direction paper](index.html#direction) for its [main theorems](index.html#page/direction/2), [six-level example](index.html#page/direction/3), [64 linked results](index.html#library?book=direction&type=lean) and [contribution statement](index.html#page/direction/19). In [the experiment](index.html#direction?lab=delay), shorten the window by one date, reverse the phase and compare a fourth distinct date with another copy of the midpoint.
- Use [Literature and novelty](index.html#literature) to compare the proofs with related results on orbit alignment, programmable measurements, phase cloning and distributed sensing. Search by author, paper title or arXiv number. The comparisons work offline. Opening the cited papers needs a connection.
- Open [Small-ring costs](index.html#cost) for the current proof. The 21 sections include the physical reduction, two approaches to unbounded protocols and the [six-site result](index.html#ring/15). Inspect any three-pair arrangement by its endpoint labels. Try [02 04 24](index.html#cost?layout=02+04+24). The original eight-page draft has its own page links.
- In [Relational time](index.html#time), test the [blind decoder](index.html#time?lab=records), write and undo local records, compare long rings and spin hands, or try [hidden phases](index.html#time?lab=hidden). The [derivation](index.html#emergence/1) connects the experiments to the hypotheses and proofs.
- Try [coherent orders](index.html#time?lab=bell), [internal observers](index.html#time?lab=memory) and [two physical rings](index.html#time?lab=twins). Build [six perfect ticks](index.html#time?lab=register) and find out [which energy selects the clock](index.html#time?lab=selection). Give a [third observer](index.html#time?lab=memory-copy) a budget for storing what the clocks say. [Relax perfect agreement](index.html#time?lab=triple) to see how three free clocks share a reading. [Change one of two settings](index.html#time?lab=offset) to see how a clock comparison can conceal an intervention. [Add the free clock energy](index.html#time?lab=coupling) to see when the prepared comparison stops being the lowest state.
- [Measure the flag and pointer](index.html#time?lab=flag) with and without a coherence restriction. Vary the [energy spread of a reference](index.html#time?lab=apparatus) to test which accuracy targets are ruled out. In [One detector](index.html#time?lab=universal) pick the labels that participate in a superposition and see which pairs a fixed detector can still distinguish.
- [Error tolerance](index.html#time?lab=tolerance) shows when double errors disappear and perfect identification becomes possible under a per-answer bound. [Grouped answers](index.html#time?lab=event) compares exact offset scores when different collections of answers have to pass. [Pointer and light](index.html#time?lab=monitor) seals away the input dials and measures what a completion light contributes. [Finite reference](index.html#time?lab=reservoir) finds the first ladder length that reaches a chosen score tolerance under exact conservation.
- In [28 energies](index.html#time?lab=spectrum), change the size of the clock and count how many states have each preparation energy. Follow the [block reduction](index.html#emergence/184) to see why the number of distinct energies stays fixed. The [grouped reference](index.html#emergence/191) and its [compressed representation](index.html#emergence/196) use those energies to save storage. Compare the [exact count](index.html#emergence/219) with its large-size limit.
- [Shifted energies](index.html#time?lab=storage) explains the cost of reading the completion light accurately. [Independent gaps](index.html#time?lab=arithmetic) gives six exact arithmetic checks of the exponent. Try [72 tickets](index.html#time?lab=challenge) to see why a single exam forces the same dimension law even for randomized readers. Compare [stationary readings](index.html#time?lab=stationary) with and without the correlated marker. Close the [phase triangle](index.html#time?lab=conceal) to turn a joint light off without changing either local state. Explore [time and light](index.html#time?lab=sampling) as the two answers of one conserved measurement. Inspect the [shortest span](index.html#time?lab=window) and the concentration of 745 readings. Compare [opposite trends](index.html#time?lab=recurrence) embedded in one 315-label distribution.
- [Two or many preparations?](index.html#time?lab=band) compares exact direction reading with [the same clock under different phase uncertainty](index.html#emergence/461). Try a quadratic phase and check [how much detuning matters over a finite interval](index.html#emergence/471).
- [Visible rank](index.html#time?lab=rank) counts the distinct energies in an explicit conserving reader. See [the general law](index.html#emergence/265) and [why the clock has rank 18](index.html#emergence/271). [Two fixed states](index.html#time?lab=states) suffice for the same exponent, also with equal priors.
- In [Internal interventions](index.html#internal), compare [reading a switch with forcing it](index.html#internal?lab=force), change the [weight of a hidden loop](index.html#internal?lab=loop) or [calibrate a controller](index.html#internal?lab=control).
- Press `/` or use the search field. Try `dark outcomes`, `QuantumMatching.density_matching`, `scaled signal` or `causal order`. Filter by study or type. Choose [Earlier formal extensions](index.html#library?type=lean&book=new) for just the additions. Each word must appear somewhere in one result. The URL keeps the query and filters.
- On a manuscript page, jump by heading, inspect the original TeX and follow links to related proofs and computations. In a Lean result, expand the statement for its parameters and hypotheses. Below the proof, **Uses** and **Used by** let you follow references to other named theorems. These come from Lean’s checked terms, including generated helper proofs. A source module gives the surrounding definitions.
- The generated HTML contains the reflowed manuscripts, figures, proof sources, check programs, recorded outputs, standalone explorers and searchable transcripts. No server is required. Keep the checkout layout for the original PDFs, files, movie posters and MP4s. External references need a connection.

Search across the [new notes](index.html#library?book=frontiers&type=note), [new proofs](index.html#library?book=frontiers&type=lean) or [new calculations](index.html#library?book=frontiers&type=check). For instance, search for `StaticCells.existence`, `ClockPreference.calibrated`, `OldReader.ceiling` or `InformationGraph.domination`. A program caption shows where to run it. Archived commands that still refer to `pending/` use `processed/` in this checkout.

## Rebuild and check

The page template is [src/index.html.in](src/index.html.in). Opening [src/index.html](src/index.html) forwards to the [built guide](index.html) and keeps the current chapter or search.

For the later collections, edit the [study descriptions](../studies/frontiers/) and [reader source](src/frontiers.js). The builder verifies source digests and each study’s file assignments, checks named proof references and reflows the complete Markdown notes with MathML. Follow the [supplement verification instructions](../studies/frontiers/README.md#verification) if inputs change. The browser test covers all 512 choices of three masks, then checks navigation into the proof, derivation, section links and solver. The default run checks the new views at desktop and phone sizes. Use `--all` to include every earlier view.

Edit [src/](src/), the [literature review](../studies/formal/RELATED_WORK.md), the [ring derivation](../studies/formal/RING_COST.md) or the [clock derivation](../studies/formal/EMERGENCE.md), then regenerate `index.html`. Both derivations use consecutive numbered headings. Each `**Files**` line assigns the listed Lean sources and checks to one section. Include every new ring and stationary clock file exactly once and add its row to the corresponding table in `src/`. The [Lean inventory](../studies/lean-audit.tsv) must match the sources. Recheck it with the [combined verifier](../studies/README.md#verification) after changes to Lean. The reader build used Python 3.12, Pandoc 3.15 and Poppler 26.12 (`pdfinfo`, `pdftotext` and `pdftoppm`). Other versions can produce different markup or image bytes.

From the repository root, use the following commands in the project virtual environment. The Playwright steps use an installed Google Chrome. The program test exercises saved filters, finding a theorem or calculation, expanding the result and returning to the reader offline at three screen widths.

```sh
python3 tools/build_explainer.py
python3 tools/build_explainer.py --check
python3 -m pip install playwright==1.66.1
python3 tools/test_program.py
python3 tools/test_explainer.py --channel chrome --all
```

The [later calculations](src/calculations.json) contain the output and SHA-256 of each of 207 scripts. Run `python3 -B tools/record_calculations.py` to compare with a new run. Small floating-point differences are possible across versions. Use `--write` to refresh the archive after reviewing any changes. The [78 clock-flow outputs](../studies/clock-flow/checks.json) have a [separate verifier](../tools/verify_clock_flow.py). The page builder checks coverage and reads the saved outputs. It does not run experiments or Lean. The [full census](../studies/emergence-research/verification/census.py) extends the original four-table scan to all nine inventories.

The browser test checks navigation, search, filters, playback, captions, both embedded explorers, the 64 combinations of geometry, cell and input mode, all 21 cutoff values, nine depths of an infinite record and phone-sized layouts. It exercises the clock and intervention controls, altered states, thresholds and hit rates. The `--all` option checks all 680 three-pair placements and all 6,144 input and history combinations in the six-site decoder. It also compares every proof, program, output and manuscript page with its embedded source, verifies local files and proof links in both directions, and checks for overflow. Use `--screenshots /path/to/folder` to save previews. For the direction paper it checks all dimensions on the control, the cited bibliography entries and navigation between the article, computation and Lean results. The [theorem map](../studies/direction-window/lean/theorems.tsv) supplies the paper links. The [proof](src/proofs.tsv), [program](src/checks.tsv) and [figure](src/figures.tsv) tables are editorial links between the original sources and the reader.

## The Quantum Clock Puzzle

**Start with Dobby** · [Watch the revised film](dobby/quantum-clocks-with-dobby.mp4) · [English captions](dobby/quantum-clocks-with-dobby.srt) · [How the triangle works](dobby/README.md)

At 2:29, follow the two routes between the bottom labs. You can see why a correction that worked in the chain can come too late in the triangle, and what the helper gives up to get one pair to its star.

The [earlier four-minute cut](scout/quantum-clocks-with-scout.mp4) and [its guide](scout/README.md) are still available. The original cut below spends more time on the mathematics.

## Original cut

[Watch the film](the-quantum-clock-puzzle.mp4) · [English captions](the-quantum-clock-puzzle.srt) · [Cover image](the-quantum-clock-puzzle.jpg) · [Research draft](../papers/cycle-obstruction/paper/cycle-obstruction.pdf)

Three labs share two quantum links. Add a third link and any one pair can do better with help from the remaining lab. Can two pairs reach their new targets together?

The film follows [Jason Adams’ working draft](../papers/cycle-obstruction/README.md). The full argument awaits human verification. See the [authorship and review notes](../papers/cycle-obstruction/AUTHORSHIP.md) for the contributions of ChatGPT and the scope of the checks.

## Where to jump in

| Time | What to watch for |
| --- | --- |
| 0:14 | Two arrows turning at different speeds make one quantum clock hand. |
| 0:49 | Two labs share a single photon. The timing information lives in their relationship. |
| 1:26 | A quarter-turn error earns zero points. The score averages points across all attempts. |
| 1:47 | A chain has one path between each pair. All three comparisons can reach their targets together. |
| 2:06 | A third link raises the targets. In the draft’s model, even two pairs on this triangle cannot both reach them. |
| 2:28 | Reverse all three arrows. Each lab still gets one photon. |
| 2:55 | The zero-length path illustrates the conflict at the heart of the proof. |
| 3:27 | The best three-pair average is still unknown. |
| 3:45 | More copies can shrink the gap exponentially. |
| 3:56 | Glass, magnets and starlight give three ways to think about phase. |

## What the numbers mean

The benchmark is the best average cosine of the phase error when one lab can measure all the quantum systems together. The separate labs can exchange ordinary messages, have no additional shared entanglement and must count every attempt. In the balanced triangle, each link supplies one photon in an equal superposition across its two ends. The two-pair limit allows separate calibration for each pair and measurement outcome.

| Triangle score | Value | Where it comes from |
| --- | ---: | --- |
| One chosen pair with help from the third lab | 0.603553 | Attainable, sections 5–6. The helper may give up its own clock. |
| Three-pair average from one explicit strategy | 0.559017 | Attainable with separate calibration, sections 5 and 11. |
| Proposed analytic ceiling on the three-pair average | 0.591956 | Upper bound, section 11. The best attainable value remains open. |

The film rounds these values to three decimals. The exponential curve illustrates the trend in section 7. Its points are schematic. The two arrow patterns represent terms in a superposition. Measuring each photon’s location would change the state.

## Beyond clocks

A [two-state quantum clock](https://doi.org/10.1088/2058-9565/ad9e2e) uses a phase that changes with time. Other physical quantities can also change phase.

* **Glass** changes the [optical phase of transmitted light](https://www.cis.rit.edu/class/simg455/455-Notes-20073d.pdf#page=173). With the same glass and wavelength, an extra thickness produces an extra shift.
* **Magnetic fields** can make two atomic phases advance at different rates. Researchers have [measured field differences using two separated ions](https://journals.aps.org/prx/abstract/10.1103/PhysRevX.7.031050).
* **Telescopes** can [combine starlight to distinguish fine details](https://www.eso.org/public/teles-instr/technology/interferometry/). This is an analogy. An observatory can physically combine beams, which changes the allowed measurements.

The glass and magnet examples illustrate how to pose the same mathematical problem. Section 8 applies when local phase shifts act on the same link states, the unknown phases are independent and uniform over a turn, and the measurement rules and pairwise scoring stay the same. The film makes no claim of a new experiment or a universal limit on sensor accuracy.

The illustrations, score and sound effects were generated in code. The synthetic narration uses [Kokoro](https://huggingface.co/hexgrad/Kokoro-82M).
