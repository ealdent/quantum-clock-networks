# What can a clock actually establish?

Take three undated photographs of a dial. You might identify the middle one, yet have no way to tell which end came first. Even after you recover that order, a stationary archive can contain the very same photographs. **Order, direction, elapsed time and evidence of a physical change are four different questions.**

The research started with a measurement problem. If several laboratories share quantum systems, what can they learn about their relative phases? We then asked which readings an observer inside a closed system could obtain, what those readings would cost and whether gravity itself could provide the clock. Two results along the way answer questions about programmable detectors and information in noisy signals.

[Browse experiments and proofs](explainer/program.html#inventory) · [Compare published questions](explainer/program.html#review) · [Find the papers](explainer/program.html#papers)

## What did the experiments show?

These are mathematical models, computational checks and proposed experiments. None of the numerical predictions below is a laboratory observation.

### 1. What can separated laboratories measure?

A helper can optimize one pair’s phase score on a cycle. Optimizing another pair can require an incompatible operation. [Paper I](papers/cycle-obstruction/README.md) proves the obstruction in its probe and readout model. Lean checks the finite matrix argument. The physical reduction is written. [Paper II](papers/ring-readout/README.md) prices extra entanglement at readout. The [later proof](studies/formal/RING_COST.md) gives exactly one, two, three and four extra Bell pairs for rings of three through six stations. **Seven sites still cost either four or five.** Try a [six-site layout](explainer/index.html#cost) or watch the [triangle film](explainer/dobby/quantum-clocks-with-dobby.mp4).

### 2. Who supplies the ordering?

[Three labs](explainer/index.html#overview) can agree on an order in equilibrium. [Changing the readout](explainer/index.html#choice) can erase an apparent entropy arrow. [Choosing a different set of operations](explainer/index.html#clock-record-time) can replace a cycle with independent flips. With a common hidden basis, a pure clock whose direction is detectable needs at most $2d-1$ consecutive dates in dimension $d$. The [delay is sharp](explainer/index.html#direction?lab=delay).

The [metric orbit theorem](studies/emergence-research/RULER.md) goes further in a different setting. If distances between readings depend only on elapsed time, a complete continuous orbit fixes a time coordinate up to origin, scale and reversal. Exact recurrence still hides the cycle count. The [spacetime studies](pending/time-gauge/PATHS.md) vary the extra structure, from a question and generator to interacting clocks, light signals, black holes and cosmology. Their [conclusion](pending/time-gauge/VERDICT.md) assumes physical laws and a class of accessible questions. The mathematical tests do not select our universe's laws.

### 3. When does a record distinguish a history?

The [intervention studies](explainer/index.html#internal) separate reading a setting from replacing it. In a [calibrated two-link test](explainer/index.html#review/links), independent resources give agreement rates of 75% and 25% where the stipulated stationary handoff requires equal rates. A hidden common start can defeat the inference. [Clock flow](studies/clock-flow/README.md) then allows a resident to test operations, clocks and memories. Opposite orders can produce the same final amplitudes. A permanent record can force distinguishable dates once a step law is supplied. The open problem is to explain how the resident gets the controls and the starting condition.

The [16 follow-up collections](studies/frontiers/README.md) include a second example. A comparison in a free reduced gravity model need not write a memory. Adding a specified matter coupling can write one. [Keeping it](explainer/index.html#jt-classical) and [making it readable](explainer/index.html#jt-capacity) impose further conditions. The [record tests](studies/emergence-research/TOPICS.md) also ask how many samples can certify a proposed clock and which hidden levels could still reverse the inference.

### 4. How much information survives imperfect readout?

At a fixed motion budget of $\pi/4$, a sender can encode a fair bit with 85.36% success. Reading only a stationary partner reaches 75% [when every trial counts](explainer/index.html#case/path-capacity/23). Keep 80% and a mixed qubit can beat 80% conditional accuracy where every calibrated pure orbit falls short. [Higher dimensions with losses](studies/frontiers/KEPT_READINGS.md) remain open. A separate [conservation law](explainer/index.html#time?lab=rank) ties reference size to the number of rationally independent gaps seen by a sharp binary question.

These problems led to **Paper IV** on how much memory programs a detector and **Paper V** on how much information survives when signals must be similar. The [literature comparison](DISCOVERIES.md) identifies an earlier result covering IV's exponents and two sharp bounds in V. Neither a large information bound nor a large detector proves an observer can access the information in one run.

### 5. Can a gravitational wave serve as a clock?

In reduced polarized Gowdy gravity the area already labels slices. The question is whether a field on a slice reveals that label. [A fixed mark can be biased](studies/emergence-research/FIXED-MARK.md) even at identical marginal states. [Changing the measurement](studies/emergence-research/JOINT-CLOCK.md) can recover the mean offset. A small average error can still hide an unreliable date. The [three drafts](papers/areal-time/README.md) separate worst-reading reliability, deliberately prepared histories and unknown fields. The principal reliability theorem is analytic. Lean checks specified estimates and reductions.

[Cosmological reconstruction](studies/emergence-research/COSMOLOGY-CLOCK.md) uses ordered two-time correlations. The [cylindrical-wave algebra](pending/time-gauge/polarized/README.md) has a positivity proof on a particular spectral domain and sign convention. In the [gravity study](pending/time-gauge/gravity/CHECKPOINT.md) two constraints at a time have the desired limits on fixed test states, yet a third can make the result diverge. A separate [field and volume test](pending/time-gauge/gravity/GowdyVolumeUVOneTest.md) resolves a residual phase in a balanced sector. Extending the dynamics to all charge profiles, controlling disturbance and representing the full constraints by composable operators remain open.

## How to read the proof record

The [census](studies/emergence-research/VERIFICATION.md) checks **35,453 table rows at 35,248 distinct source locations** in nine inventories. Some locations are fields or helpers. Equal names across packages need not mean equal statements. The separate [time-gauge verifier](pending/time-gauge/verify.py) requests **52,844 axiom reports in 10,888 files**. A request is a line asking Lean for dependencies. Adding these two numbers would overcount the mathematics.

- The [original reader](explainer/index.html#library) embeds 14 manuscripts, 21,172 proof entries and [239 checks](explainer/program.html#inventory?type=Reader+check). Its [148 experiments](explainer/program.html#inventory?type=Experiment) link findings to limits, sources and outputs. Its 811 clock sections and 21 ring sections are derivations, sometimes multiple steps of one argument. Papers III–V also have [three separate calculations](explainer/program.html#inventory?type=Paper+check).
- The [285 later calculations](explainer/program.html#inventory?type=Recorded+calculation) include [78 clock-flow experiments](explainer/program.html#inventory?type=Recorded+calculation&area=Clock+flow), [57 areal-time calculations](explainer/program.html#inventory?type=Recorded+calculation&area=Areal+time), [65 emergence calculations](explainer/program.html#inventory?type=Recorded+calculation&area=Emergence+and+inference) and 85 in the [extended time-gauge study](explainer/program.html#inventory?type=Recorded+calculation&query=pending%2Ftime-gauge). Expand a result for the actual output. A successful run tests the particular inputs it used.
- The [program index](explainer/program.html#inventory) adds later research notes, computation scripts, Lean files and searchable declaration names. **Note** means a written source, which may combine deductions and formal statements. **Lean** distinguishes a table entry from an axiom request or an unindexed source. Consult the linked file for the exact hypotheses. See [integration and verification](RECONCILIATION.md) for run boundaries.
- Clock flow carried the working number 26. Chapter 26 of the reader is the separate [What the reader selects](explainer/index.html#clock-record-time) study. The preserved [earlier time-gauge collection](processed/time-gauge/README.md) and [extended study](pending/time-gauge/README.md) also overlap. The latter's directory name reflects its history.

Jason Adams set the research direction and supplied questions and suggestions. He did not derive the proofs. ChatGPT, Codex, Gemini and Claude contributed to the mathematics, formal verification, writing or review in different combinations. The [contribution record](AUTHORSHIP.md) gives the breakdown for each paper. Independent human verification is pending.

## Manuscripts

### Network, clock and information papers

| Work | Current copy and proof scope | GitHub release |
| --- | --- | --- |
| I · Two-pair obstruction | [Draft PDF](papers/cycle-obstruction/paper/cycle-obstruction.pdf) · [Proofs](papers/cycle-obstruction/README.md) | Working draft |
| II · Entanglement cost on a ring | [Draft PDF](papers/ring-readout/paper/ring-readout.pdf) · [Proofs](papers/ring-readout/README.md) | Working draft |
| III · Hiding the direction of time | [PDF](papers/direction-window/release/direction-window.pdf) · [Proofs](papers/direction-window/README.md) | [v0.1.0](https://github.com/ealdent/quantum-clock-networks/releases/tag/direction-window-v0.1.0) |
| IV · Programming measurements | [PDF](papers/programmable-measurements/release/programmable-measurements.pdf) · [Proofs](papers/programmable-measurements/README.md) · [Prior work update](DISCOVERIES.md#paper-iv-and-a-priority-correction) | [v0.1.0](https://github.com/ealdent/quantum-clock-networks/releases/tag/programmable-measurements-v0.1.0) |
| V · Sharp bounds for Holevo information, root fidelity and block dephasing | [Revised PDF](papers/signal-information/release/signal-information.pdf) · [Proofs](papers/signal-information/README.md) | [Earlier v0.1.0](https://github.com/ealdent/quantum-clock-networks/releases/tag/signal-information-v0.1.0) |

A GitHub release packages files at a fixed tag. It does not indicate journal acceptance. The working draft of Paper V adds the graph trace comparison, the sharp bounds and an expanded formal package. The [old direction study](studies/direction-window/direction-window.pdf) is the version embedded in the reader.

### Areal-time working drafts

- [When can a gravitational field tell time at every clock reading?](papers/areal-time/paper/clock-reliability.pdf) asks whether an average resource budget protects every reading.
- [How much coherence can a readable quantum clock retain in polarized Gowdy gravity?](papers/areal-time/paper/history-reader.pdf) prices distinguishable dates near zero area on a prepared history.
- [Reading areal time from an unknown quantum state](papers/areal-time/paper/areal-time.pdf) treats estimation and unknown preparation. The [proof guide](papers/areal-time/README.md#checking-the-draft) separates formal estimates from analytic arguments for all three drafts.

### Eleven companion manuscripts

The [chapter map](studies/README.md) connects the original PDFs to the updated arguments and check programs.

| Draft | What the model establishes or tests |
| --- | --- |
| [Small-ring costs](studies/relational-time/Ring_Cost.pdf) | The [later extension](studies/formal/RingSixResult.lean) settles six sites. |
| [Relational time](studies/relational-time/Relational_Time.pdf) | Conditional evolution and what a helper can identify. |
| [Arrow of time](studies/arrow-of-time/Arrow_of_Time.pdf) | Opposite branches can remain detectable after the clock is removed. |
| [Clock choice](studies/clock-choice/What_Survives_a_Clock_Change.pdf) | A new readout can erase an entropy difference. |
| [Causal order](studies/causal-order/Causal_Order.pdf) | Event boundaries and the chosen root change which routes share an order. |
| [Bell boundaries](studies/causal-order/Bell_Boundary.pdf) | Normalization under arbitrary channels constrains the proposed process. |
| [Clocks and causal loops](studies/causal-loops/Clocks_and_Causal_Loops.pdf) | Reusing processes and controlling them covariantly are separate tests. |
| [Stationary observers](studies/stationary-observers/Stationary_Observers.pdf) | Policy consistency identifies memory blocks given completeness. |
| [Quantum feedback](studies/quantum-feedback/Quantum_Feedback.pdf) | A local-control obstruction changes when extra registers are supplied. |
| [Temporal dimension](studies/temporal-dimension/Temporal_Dimension.pdf) | Inferring one dimension requires extra activity assumptions. |
| [Internal interventions](studies/internal-interventions/Internal_Interventions.pdf) | Identical states can respond differently to a replacement. |
