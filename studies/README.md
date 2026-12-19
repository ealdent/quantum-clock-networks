# Companion studies and proof record

[Open the local research guide](../explainer/index.html) · [Source register](sources.tsv) · [Lean inventory](lean-audit.tsv) · [New formal work](formal/README.md)

These are private research drafts. They extend the two papers in this checkout without changing either manuscript. Each imported folder preserves the supplied sources, checks, logs and original checksum manifest. The chapter numbers below refer to the guide. The manuscript links go to the original PDFs.

## Which findings belong together?

| Chapter | Study | Relationship and scope |
| --- | --- | --- |
| 01 | [Trees and cycles](../papers/cycle-obstruction/) | Paper I compares the joint and separated readout of multiple phase contrasts. The two-pair quantitative obstruction is a written proof. |
| 02 | [Ring readout](../papers/ring-readout/) | Paper II prices access to a joint receiver. Exact score and fixed absolute tolerance have different resource requirements. |
| 03 | [Small-ring costs](relational-time/Ring_Cost.pdf) | The [formal extension](formal/RING_COST.md) of Paper II raises the lower bound from ⌈N/2⌉ − 1 to ⌈N/2⌉ for N ≥ 4 and to four pairs for N = 6. Both exact costs are N − 2 through six. The PDF preserves the original argument. |
| 04 | [Relational time](relational-time/Relational_Time.pdf) | The manuscript studies generator identification, information with helpers, clock labels and the gap for an agreeing history. The [new derivation](formal/EMERGENCE.md) asks which histories local energies can select and what an internal reader could infer. |
| 05 | [Arrow of time](arrow-of-time/Arrow_of_Time.pdf) | Extends the stationary question with a separate ordering law. An odd signed frequency cancellation can make the branch detectable after removing the clock. Both signs occur. |
| 06 | [Clock choice](clock-choice/What_Survives_a_Clock_Change.pdf) | A counterexample narrows Chapter 05. A different readout can remove the entropy difference between opposite readings. A matching bound constrains sharp descriptions of the same records. |
| 07 | [Routes and events](causal-order/Causal_Order.pdf) | A new programmable history model. The event location and the chosen root affect whether routes admit a common order. Worst prefix leakage on the uniform rooted ring is (N − 3)/(2N − 1) after optimization. |
| 08 | [Bell boundaries](causal-order/Bell_Boundary.pdf) | Tests the original Bell ring as a process for arbitrary channels. The proposed minimum trace distance to a valid normalized process is 1 − 1/d². This is a different task from purchasing readout links. |
| 09 | [Clocks and causal loops](causal-loops/Clocks_and_Causal_Loops.pdf) | Extends the process tests to independent copies and covariant control. The bounds for many observers reading one clock have separate assumptions. |
| 10 | [Stationary observers](stationary-observers/Stationary_Observers.pdf) | A finite record model. Under a completeness assumption, repeated policy consistency identifies memory blocks and compatible listings. A diagonal-control obstruction motivates Chapter 11. |
| 11 | [Quantum feedback](quantum-feedback/Quantum_Feedback.pdf) | Strengthens the control obstruction to arbitrary local Hermitian fields with one microscopic vector per symbol. Additional program registers permit a different construction. The known three-bit process also appears in Chapter 09. |
| 12 | [Temporal dimension](temporal-dimension/Temporal_Dimension.pdf) | A conditional extension of the reuse test to a topological placement space. A quiet separator requires stable effects. Concluding one dimension needs stronger activity assumptions. Static constraint models can still match the response data. |
| 13 | [Internal interventions](internal-interventions/Internal_Interventions.pdf) | Connects the observer and feedback studies to physical settings. Identical states can have different responses to replacement. The conditions for independent interventions, a noisy loop test, path transmission and a calibrated pair of spins use distinct hypotheses. |

### What is new in this integration?

- [RingResult.lean](formal/RingResult.lean) proves a uniform loss below the threshold from the physical state and local operations. It also proves the joint ceiling, the finite upper bound and the exact costs through five stations. [The derivation](formal/RING_COST.md) explains how a compactness argument for individual rows and a forbidden single-site transition replace the draft’s limiting-support argument.
- [RingSixResult.lean](formal/RingSixResult.lean) settles six stations for finite protocols and limits of randomized scores. The [layout check](formal/check_ring_six.py) enumerates all 680 multisets of three pairs, including repeats. Lean checks coverage and proves an obstruction in every case. The loss has no numerical lower estimate here. At seven the present interval is four to five.
- [Stationary clock networks](formal/EMERGENCE.md) extend Chapter 04. Compare [reversible writing](../explainer/index.html#time?lab=flips), [long-distance effects](../explainer/index.html#time?lab=range), [record reconstruction](../explainer/index.html#time?lab=records), [relative spin phase](../explainer/index.html#time?lab=hands) and [invisible changes of state](../explainer/index.html#time?lab=hidden). Each construction identifies the order or calibration it assumes. The gap and visibility results concern model Hamiltonians.
- [Two neighboring clocks](../explainer/index.html#emergence/51) can test coherence between opposite local orders. [Internal observers](../explainer/index.html#emergence/57) add reversible choices, blank outcomes and a minimum cost of forcing. Chapter 13 clarifies why conditioning on a choice alone cannot demonstrate an intervention. Compare the [replacement test](../explainer/index.html#internal?lab=force) and the [fluctuating controller](../explainer/index.html#internal?lab=control).
- [Two rings](../explainer/index.html#emergence/65) give exact conditional quantum dynamics for suitable readings. A [pair of banks](../explainer/index.html#emergence/85) makes the readings perfectly distinguishable. The [interaction and gap](../explainer/index.html#emergence/91) give a sufficient preparation law and an invariant test. The free dynamics, selection interaction and measurements play different roles.
- A [third observer](../explainer/index.html#time?lab=memory-copy) cannot predict the common tick from an uncoupled stationary memory. An [exact bound](../explainer/index.html#emergence/101) gives the best probability with a limited interaction. The optimal construction can act across both clocks and the memory. It does not explain the local production of a durable record.
- With imperfect synchronization, [the best three-way agreement](../explainer/index.html#time?lab=triple) is attained by three identical free banks. For six ticks [Lean certifies](../explainer/index.html#proof/ClockNetwork.Witness.six_certificates) a maximum of 3/4, falling below 31% if the first pair must agree in at least 99% of trials. The two specified clock measurements are fixed, and the third memory and meter are unrestricted.
- The [controlled clock comparison](../explainer/index.html#time?lab=offset) joins the intervention test to a relative clock. The [ring experiment](../explainer/index.html#proof/ClockNetwork.Offset.experiment) has a unique preparation ground ray and gap about 0.133802 in penalty units. Forcing one input changes a written offset. The [observed separation](../explainer/index.html#emergence/116) can vanish if the other input is hidden.
- After restoring the free energy, the [optimal competitor](../explainer/index.html#emergence/118) has both banks at rest. The six-site, four-color example has [at most six ticks](../explainer/index.html#proof/ClockNetwork.Offset.six_cutoff) at unit coupling. A [unit centered norm](../explainer/index.html#emergence/122) allows two. The [limiting interval](../explainer/index.html#emergence/123) depends on the required energy margin.
- The [local readout](../explainer/index.html#time?lab=flag) has distinct sharp bounds for [guessing an input](../explainer/index.html#emergence/127) and [detecting a change](../explainer/index.html#emergence/128). Every local meter preserves free energy. At nonzero coupling, every local effect commuting with the full Hamiltonian is [a scalar](../explainer/index.html#proof/ClockNetwork.Flag.scalar_iff). Locality here means the last flag and pointer only.
- A joint measurement using an [ancillary reference](../explainer/index.html#time?lab=apparatus) can be global, provided it reproduces the same local effect on every input under one fixed law. Lean bounds the reference spread [at low signal](../explainer/index.html#emergence/139) and [near the unrestricted optimum](../explainer/index.html#emergence/141), including finite classical mixtures.
- With [one detector across interventions](../explainer/index.html#time?lab=universal), sharp settings still allow a direct reading of the source. [One additional joint setting](../explainer/index.html#emergence/148) with full support removes that signal. The [partial support rule](../explainer/index.html#emergence/149) gives both a bound and a realizing measurement. The [approximate uniform test](../explainer/index.html#time?lab=tolerance) has a matching [full operator construction](../explainer/index.html#emergence/158) at every per-answer tolerance.
- The [ring proof](formal/RING_COST.md) covers [continuous outcomes](../explainer/index.html#ring/4), [score limits and unfinished runs](../explainer/index.html#ring/13), and [measurable reports on entire histories](../explainer/index.html#ring/14) with physically realizable finite observations. [Input swaps](formal/check_ring_prefix.py) and [the achieving receiver](formal/check_ring_receiver.py) have separate computational checks.
- [ClockMatching.lean](formal/ClockMatching.lean) and [QuantumMatching.lean](formal/QuantumMatching.lean) prove the finite quantum matching bound. They cover the inverse on the support, singular density matrices, zero-weight outcomes, normalization, both marginals and any finite list of Hermitian observables. The same coupling serves the whole list.
- The [proof map](../explainer/src/proofs.tsv) ties all Lean modules to manuscript pages and states which inputs remain external. The [check map](../explainer/src/checks.tsv) links all programs to the associated arguments. Related pages can refer to part of a proof or a test of one example.

These are verification results and proposed research contributions. They establish no priority or laboratory discovery. The papers and notes credit AI assistance and require independent review. Historical scope statements in the imported PDFs and READMEs describe the original packages, before the new files here.

## Reconciliation of the 21 inputs

The original research files are in [processed](../processed/). Nine ZIP files yielded 294 files including nine checksum manifests. Every archive member matches its extracted bytes. Four separately supplied PDFs were copied beside their sources. Seven standalone PDFs also appeared inside archives. All 234 overlapping pages gave identical layout-preserving text extraction and 72 dpi pixel renders. Outlines and external link targets matched. The ZIP versions keep the original manifests valid.

| Original archive | Preserved package | PDF handling |
| --- | --- | --- |
| `Clock_Proofs_and_Checks.zip` | [Relational time](relational-time/) | Added `Relational_Time.pdf` and `Ring_Cost.pdf` |
| `Arrow_Proofs.zip` | [Arrow of time](arrow-of-time/) | Kept bundled `Arrow_of_Time.pdf` |
| `Clock_Choice_Checks.zip` | [Clock choice](clock-choice/) | Kept bundled `What_Survives_a_Clock_Change.pdf` |
| `Causal_Order_Proofs.zip` | [Causal order](causal-order/) | Added `Causal_Order.pdf` and `Bell_Boundary.pdf` |
| `Clock_Loop_Proofs.zip` | [Causal loops](causal-loops/) | Kept bundled `Clocks_and_Causal_Loops.pdf` |
| `Stationary_Observer_Proofs.zip` | [Stationary observers](stationary-observers/) | Kept bundled `Stationary_Observers.pdf` |
| `Quantum_Feedback_Proofs.zip` | [Quantum feedback](quantum-feedback/) | Kept bundled `Quantum_Feedback.pdf` |
| `Dimension_Proofs.zip` | [Temporal dimension](temporal-dimension/) | Kept bundled `Temporal_Dimension.pdf` |
| `Intervention_Proofs.zip` | [Internal interventions](internal-interventions/) | Kept bundled `Internal_Interventions.pdf` |

The remaining input, `arrow-of-time-explorer.html`, is a saved ChatGPT page. The local copy moved out of `pending/` with the other inputs. Git ignores the saved page and it is excluded from the reader, hashes and research packages. The usable standalone [arrow explorer](arrow-of-time/Arrow_Explorer.html) is in the verified ZIP, as is the separate [order explorer](causal-order/Order_Explorer.html) in its own package. The archive and PDF hashes are recorded in [sources.tsv](sources.tsv). No raw input from `pending/` is needed to run the collection.

## Verification

Run from the repository root. Python 3.12.16, NumPy 2.3.5, SciPy 1.17.0, SymPy 1.14.0, Node 22.22.3 and Lean 4.24.0 were used for the combined run. The selected Mathlib imports use [Paper I’s pinned Lake environment](../papers/cycle-obstruction/formal/lake-manifest.json). The original study modules use only the Lean distribution. Keep Python assertions enabled.

```sh
shasum -a 256 -c SHA256SUMS
python3 -m venv .venv
source .venv/bin/activate
python3 -m pip install numpy==2.3.5 scipy==1.17.0 sympy==1.14.0
(cd papers/cycle-obstruction/formal && lake exe cache get)
python3 tools/verify.py --jobs 4
```

On Linux use `sha256sum -c SHA256SUMS`. With dependencies available, `--only lean` or `--only checks` runs the corresponding part. The script verifies the original package manifests first and compiles fresh copies outside the source tree. All modules load in one Lean environment. The supplied `Feedback.lean`, `Orientation.lean`, `Locality.lean` and `Calibration.lean` files keep distinct module identities even when filenames recur. The verifier schedules imports in dependency order, including the modules under `Formal` and the original `Cover`. Use [the ring examples](formal/README.md#ring-cost) to elaborate additional statements against these imports before the temporary directory is removed. Only the project modules enter the audit inventory.

The joint import uses `--trust=0`. The audit collects axiom dependencies of **all** constants of the project modules, including definitions and private helpers. It rejects anything beyond `propext`, `Classical.choice` and `Quot.sound`. It also compares the fresh results with the packaged axiom reports. The tab-separated inventory includes the source, inclusive lines, qualified name, sorted dependencies and the statement as printed by Lean. The `uses` column follows references in the checked statement and proof through generated helper proofs to the nearest named project results. It omits definitions and external libraries. A dash means no entries in that column. Newlines within a statement are encoded as `\n`.

- **6,380 named theorems and lemmas** across 917 modules. These include 76 paper results, 1,136 from the nine supplied proof packages and 5,168 in `studies/formal/`. The additions include 1,426 for the ring proof, 27 for matching and 3,715 for stationary clocks. The fresh audit matched 1,155 archived reports. In total, 243 declarations use no axioms. Counts include helper lemmas.
- The packaged arrow audit printed 101 selected results out of 127. The two causal-order notes printed 111 out of 143. The temporal dimension log printed 147 theorem and lemma results plus the definition `IntervalClock.finiteMass`. The new inventory counts theorems and lemmas only.
- **83 computational checks** passed with assertions enabled, including two Node tests of the explorer logic. After trimming outer whitespace, 77 outputs matched exactly. The swap check printed a maximum error of `4.72e-16` here versus `4.16e-16` in the reference, both within `2e-12`. Five outputs from the interventions package also have floating-point differences within tolerance. The runner compares structured fields, counts and numerical tolerances after each program’s own tests pass. Use `--strict-output` to reject any output difference.

After a deliberate proof change, review the difference before regenerating the inventory with `python3 tools/verify.py --only lean --write-audit`. See the [reader build instructions](../explainer/README.md) for regenerating the HTML. Run optional document and figure rebuilds in a copy to preserve the distributed manifests.
