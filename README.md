# Quantum clock networks

Working drafts by [Jason Adams](https://github.com/ealdent) on phase estimation in quantum networks and the direction of a quantum clock. Each paper includes its manuscript, source, reproducible checks, partial Lean proofs and [contribution statement](AUTHORSHIP.md). Independent human verification is pending.

## Papers

| Paper | Question | Files |
| --- | --- | --- |
| I. [A two-pair obstruction to optimal phase estimation in quantum networks](papers/cycle-obstruction/) | When can local operations attain several joint phase bounds at once? | [PDF](papers/cycle-obstruction/paper/cycle-obstruction.pdf) · [LaTeX](papers/cycle-obstruction/paper/cycle-obstruction.tex) · [Lean scope](papers/cycle-obstruction/formal/) |
| II. [The entanglement cost of phase readout on a ring](papers/ring-readout/) | How much extra entanglement is needed to attain the joint score on every edge? | [PDF](papers/ring-readout/paper/ring-readout.pdf) · [LaTeX](papers/ring-readout/paper/ring-readout.tex) · [Lean scope](papers/ring-readout/formal/) |
| III. [How Long Can a Quantum Clock Hide the Direction of Time?](papers/direction-window/) | How many consecutive dates can conceal whether a clock took a step or its inverse? | [PDF](papers/direction-window/release/direction-window.pdf) · [LaTeX](papers/direction-window/paper/direction-window.tex) · [Standalone Lean](papers/direction-window/release/direction-lean.zip) |

Paper I studies networks with fixed-number probes and local readout. Its [Lean proofs](papers/cycle-obstruction/formal/) include the two-pair and balanced-triangle bounds given the finite matrix hypotheses. Deriving those hypotheses from the quantum model remains a written argument.

Paper II considers one balanced pair per edge on a ring and prices the additional entanglement needed at readout. Its linear resource bound concerns exactness or a sufficiently large fraction of an exponentially small improvement.

Paper III studies independent readings under one unknown change of basis. In dimension $d\ge 2$, a direction detectable by any finite schedule is detectable within $2d-1$ consecutive dates. The [proof guide](papers/direction-window/#from-the-paper-to-the-proofs) classifies the clocks that attain this delay and gives their sharp three-input score in the first informative window.

The [citation record](CITATION.cff) and [licences for Paper III](papers/direction-window/README.md#licences-and-citation) cover this paper and its companion software only. Papers I and II and the videos retain their existing terms.

## Reproduce the results

Each paper directory has its own README with the commands to run the checks and rebuild the manuscript. Before rebuilding, verify the distributed files from the repository root with `sha256sum -c SHA256SUMS` on Linux or `shasum -a 256 -c SHA256SUMS` on macOS. Each paper also includes a local checksum manifest for use from its own directory. A rebuilt PDF can have a different hash because of build metadata and TeX versions.

The [reviewed version of Paper I before the directory move](https://github.com/ealdent/quantum-clock-networks/tree/1a0daf5dd077a209f3ccfd3b008e9645f20d2b42) preserves the original paths used in [PR #2](https://github.com/ealdent/quantum-clock-networks/pull/2). The directory move itself preserved the manuscript, verification programs, logs and formal proofs.
