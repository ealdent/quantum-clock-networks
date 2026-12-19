# Quantum clock networks

Working drafts by [Jason Adams](https://github.com/ealdent) on relative phase, time, records and causal order in quantum systems. Independent human verification is pending. See the [contribution statement](AUTHORSHIP.md).

**[Open the searchable research guide](explainer/index.html)** in a browser from a local copy of this checkout. It connects 13 manuscripts with their derivations, figures, Lean statements and proofs, check programs, reference outputs, two interactive explorers and three captioned films. Press `/` to search. The [reader instructions](explainer/README.md) include offline use and rebuild steps.

## Papers

| Paper | Question | Files |
| --- | --- | --- |
| I. [A two-pair obstruction to optimal phase estimation in quantum networks](papers/cycle-obstruction/) | When can local operations attain several joint phase bounds at once? | [PDF](papers/cycle-obstruction/paper/cycle-obstruction.pdf) · [LaTeX](papers/cycle-obstruction/paper/cycle-obstruction.tex) · [Lean scope](papers/cycle-obstruction/formal/) |
| II. [The entanglement cost of phase readout on a ring](papers/ring-readout/) | How much extra entanglement is needed to attain the joint score on every edge? | [PDF](papers/ring-readout/paper/ring-readout.pdf) · [LaTeX](papers/ring-readout/paper/ring-readout.tex) · [Lean scope](papers/ring-readout/formal/) |

Paper I studies networks with fixed-number probes and local readout. Paper II considers one balanced pair per edge on a ring and prices the additional entanglement needed at readout. Its linear resource bound concerns exactness or a sufficiently large fraction of an exponentially small improvement.

## Companion studies

The [study map and source register](studies/README.md) reconcile eleven private research notes with the papers. They are working material for review. Neither paper has been revised to adopt the proposed extensions.

- **Four extra Bell pairs are necessary and sufficient at six stations.** The [ring proof](explainer/index.html#cost) gives exact cost N − 2 for 3 ≤ N ≤ 6 and the interval ⌈N/2⌉ through N − 2 for larger rings. [Three pairs at six sites](studies/formal/RingSixResult.lean) leave a positive mean loss even in limits of randomized scores. The [derivation](studies/formal/RING_COST.md) gives the physical assumptions and explicit finite receiver. [Inspect all 680 layouts](explainer/index.html#cost?layout=02+04+24).
- **Can stationary clocks establish an order?** [Try the clock experiments](explainer/index.html#time) or read the [mathematical extension](studies/formal/EMERGENCE.md). A local rule can select coherent, ordered records on a ring. Which settings are accessible determines how much of that order can be recovered. A [two-clock test](explainer/index.html#time?lab=bell&test=neighbors) distinguishes coherent opposite orders from identical classical snapshots. A [local switch](explainer/index.html#time?lab=memory) changes a choice at a calculable energy cost.
- **What makes a physical clock?** In a [stationary pair of rings](explainer/index.html#time?lab=twins), an appropriate reading gives exact samples of the other ring’s quantum dynamics. With [five two-level rings per side](explainer/index.html#time?lab=register) six readings agree perfectly. A [static interaction](explainer/index.html#time?lab=selection) selects that state uniquely above a sharp threshold. This gives relational time in a specified model. It leaves a preferred future unexplained.
- **Who can tell the time?** An uncoupled [third observer](explainer/index.html#time?lab=memory-copy) with a stationary memory can only guess the perfectly shared reading. The [minimum interaction strength](explainer/index.html#emergence/101) needed for a perfect record is about 0.058836 in the six-tick example. If the first two may disagree, [three uncoupled banks](explainer/index.html#time?lab=triple) can all report the same tick in exactly 75% of trials. Requiring the first pair to agree at least 99% of the time lowers that optimum to about 30.95%.
- **Can an internal choice change a clock reading?** Two [private controls](explainer/index.html#time?lab=offset) write a difference between clocks while preserving free energy. A comparison is complete in one fifth of the stationary weight. Hiding a uniform second setting makes the first change invisible in the pointer labels. Reading both the pointer and the second setting recovers the first setting on every completed comparison.
- **What pays for the clock?** With the [free energy restored](explainer/index.html#time?lab=coupling), a six-site, four-color ring design supports up to six ticks at unit coupling. More rings can extend the period, but the [best limiting interval](explainer/index.html#emergence/123) at fixed strength stays positive.
- **What can a detector inside the clock read?** A [joint measurement](explainer/index.html#time?lab=flag) of a flag and pointer raises accuracy from 33.33% to 42.48% for six equally likely inputs when the second dial is known. Requiring local detector effects to commute with the [full interaction](explainer/index.html#emergence/130) limits them to chance, 16.67%.
- **Can a separate timing reference recover that information?** Under full conservation and calibration on all inputs, [both coherent optima](explainer/index.html#time?lab=apparatus) require unbounded reference variance in the limit. A [classical lottery of sharp energies](explainer/index.html#emergence/140) yields no signal.
- **Clock choice.** The [matching proof](studies/formal/README.md#a-common-distribution-for-two-descriptions) compares two positive decompositions of the same state. It constrains sharp shared records when conditional entropies differ.
- **Interventions.** Studies of routes, Bell boundaries and loops distinguish changing the event definition, testing arbitrary channels and reusing a process. The [internal interventions study](explainer/index.html#internal) tests when reading a choice predicts a physical replacement, how hidden causal loops bias settings and what a fluctuating controller actually implements.

## Reproduce the results

Each paper directory has its own README with the commands to run the checks and rebuild the manuscript. Before rebuilding, verify the distributed files from the repository root with `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS. Each paper also includes a local checksum manifest for use from its own directory. A rebuilt PDF can have a different hash because of build metadata and TeX versions.

After [installing the verification dependencies](studies/README.md#verification), run `python3 tools/verify.py` to replay all computational checks, compile the Lean modules together and compare axiom dependencies, proof links and named results with the [inventory](studies/lean-audit.tsv). The inventory includes intermediate lemmas. Each chapter explains which claims still rely on the manuscript.

The [reviewed version of Paper I before the directory move](https://github.com/ealdent/quantum-clock-networks/tree/1a0daf5dd077a209f3ccfd3b008e9645f20d2b42) preserves the original paths used in [PR #2](https://github.com/ealdent/quantum-clock-networks/pull/2). The manuscript, verification programs, logs and formal proofs are unchanged in the move.
