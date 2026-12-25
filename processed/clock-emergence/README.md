# Does measuring a quantum clock produce time?

Research notes for the quantum clock networks project · December 23, 2026 · AI-assisted mathematics and verification · Unreviewed

**A clock reading can be indispensable for discovering an order, even in a world where no clock reading is ever written in sequence.** We can prove both halves of that statement in a single model. The stronger claim that measuring a clock physically generates time remains unresolved.

Start with the [joint construction and proof](Joint-test.md). The [hidden-source calculation](causality/Source.md) gives the most direct way to challenge its explanation. The four studies below examine what can be recovered with fewer restrictions and where recovery fails. These are proposed results for review, without a claim of priority.

## One test of all four strategies

Imagine discovering three laboratories with switches, colored dials and lamps. No instrument has a timestamp. Hide the dials and the lamps look like independent fair coin flips, whatever the switches say. With the colors visible, changes to single switches predict which lamp correlations can change. Only one ordering fits. Every copy of the dial gives the same answer, even if it reports just whether the color is red, or blue, or green. Separate quantum probes yield distances along a line with the same ordering up to reflection. Single-switch data predict the full distribution for held-out combinations of switches.

This looks like strong evidence of a shared history. All those facts also hold in an equilibrium model with fixed pair interactions and local fields. The dials and lamps are conserved observables. Nowhere does one event write a record of a previous event. Each lab couples to a subset of cells. **An order exists exactly when the subsets nest.** The model allows non-nested sets too. Those give contradictions, as a useful negative control. Complement every set and the apparent direction flips while the probe distances stay fixed.

The positive result is genuine identification of an order from restricted observations, with an error margin. The negative result is failure of those observations to distinguish an enacted history from static correlations. The example does not rule out real histories with those statistics. It also does not establish that any equilibrium model describes our universe.

## Which claims survive?

| Question | What we can establish | What limits the claim |
|---|---|---|
| [1. Is measuring necessary?](recording/README.md) | In an undisturbed ground sector on a connected graph, an external memory cannot guess the clock position above chance. Under a specified cost for recording, optimal records can even reveal the graph with its labels scrambled. | On symmetric graphs a stationary alternative with conserved pointers reproduces optimal classical record statistics. Removing copies can leave the underlying relations intact. |
| [2. Can we recover chronology from unordered snapshots?](chronology/README.md) | A fit to one interval can be certified from quantum overlaps up to reversal. In the earlier manuscript's clock family, $2d-3$ snapshots suffice at the sharp nontrivial threshold under a consecutive-step promise in dimension $d$. | The interval is geometry. If gaps are unrestricted, the same finite quantum evolution can approximate every sampling order to any positive tolerance. Equal steps are extra information. |
| [3. Do the measurements force causality?](causality/README.md) | A single bit of clock information can make one ranking unavoidable under specified restrictions on the controls. With suitable independent biases on all reports and a clock that stays neutral, it cannot add any order constraint. | Changing a field compares whole preparations. An independent setting register alone does not give a lab the ability to act inside one fixed history. Another stationary family can display any of the $n!$ rankings by changing the reader. |
| [4. Is there a preferred clock?](selection/README.md) | Disjoint memories can select the finest shared projective reading on the occupied support of a fixed dial. For two fully resolving readings with 1% error each, one relabeling guarantees at least 96.58% agreement of their memory reports. | A symmetric model has perfect records and no preferred order of the symbols. Selecting a reading on one given dial leaves open which subsystem should serve as a clock. |

The examples have different assumptions. In particular the joint model uses restricted report controls. It would contradict the all-controls theorem if the same clock remained neutral under every additional bias. Its ordering is invariant under grouping a designated dial's symbols. The reader-dependent examples in study 3 use a different interaction and a larger family of measurements.

## Where an order could have entered

- **No input dates.** The joint construction starts from unordered cells, distinct subsets, a division into labs and a distinction between what can be changed and what can be read. No temporal neighbor, initial state, blank memory, schedule or ordered channel is supplied.
- **An ordering resource is present.** In the successful cases the subsets are nested. Which side of a subset couples to a switch supplies the orientation. The probe bank encodes the same memberships in another observable. Its observations can be made separately, but their physical origin is shared. Distances count cells, with no conversion into seconds.
- **A measurement has several meanings.** Access to a symbol, existence of a redundant physical copy, creation of that copy and a lab's ability to use it are different claims. The joint example needs access to a symbol to sort otherwise silent reports. It does not need creation of redundant copies for the mathematical order to exist.
- **A response is a difference of probabilities.** We test every ranking against those differences. A successful ranking permits a sequential description. Calling it the actual causal mechanism would require extra evidence. The clock stays neutral at the visible level, while the rest of the shared source can change.
- **Stronger inputs are labeled.** The consecutive-step law, a specific graph, rotation rates, local field replacements and the ability to bias reports are assumptions in separate tests. They are not deductions from measurement.

## The next physical distinction

**[Follow-up on internal interventions](intervention/README.md)** examines reversible switches inside one law, the physical access needed to implement them and the effect of including the measuring device. Its results and [verification log](intervention/verification.txt) are separate from the original checks below.

For an accessible dial and remote lamps, define a change of size $\delta$ as the largest difference in probability of any joint event between two settings at one site. A shared background feeding an unchanged remote reader must itself change by at least $\delta$ in probability distance. In the worked example the three minimum changes are $1/36$, $1/54$ and zero in the inferred lab order. A single model attains all three with fixed central couplings. [The proof](causality/Source.md) works for a wider class of response tables linear in the settings.

The useful next target is to derive from the physical constraints which changes an internal lab can implement while preserving the rest of the preparation. Two extremes already fail to answer the question. Allowing the entire equilibrium distribution to readjust permits the example here. Acting only on one part of a fixed state and averaging all outcomes leaves the rest unchanged, by the trace-preserving identity. A theory between those extremes would need to account for the availability of the choice and the distribution of its records without introducing an ordered communications channel by assumption.

## Verification

[verification.txt](verification.txt) records a successful run of [verify.py](verify.py). It checks 12 Lean source files, 62 named axiom reports and three exact calculation scripts. The scripts check synthetic examples, including all 336 assignments of three distinct subsets of three cells, 96 probabilities held out from the single-switch fit and 736,092 permutation tests in the chronology study.

The Lean files establish discrete and algebraic parts of the argument. For the joint result, [Joint.lean](causality/Joint.lean) proves the nesting criterion, forced ranking, distance additivity, nonvanishing after binary grouping and two identities for the physical realization. [Source.lean](causality/Source.lean) checks contraction and the construction attaining equality. The full reductions from Hamiltonians and quantum measurements, physical interpretations, and several analytic bounds are written proofs. Each study distinguishes these from formal results. Passing the suite establishes neither the physical assumptions nor publication priority.

Use Python 3.10 or later with assertions enabled, Lean 4.24.0 and the existing Mathlib v4.24.0 cache from the [cycle-obstruction formal project](../../papers/cycle-obstruction/formal/lakefile.toml). From the repository root, with the pinned Lean executable on the search path, run

~~~sh
python3 -B pending/clock-emergence/verify.py
~~~

Alternatively set the environment variable `LEAN` to the absolute path to the executable. The verifier reads the existing package builds under `papers/cycle-obstruction/formal/.lake/packages`. On a fresh clone the pinned dependencies and their compiled cache must first be provisioned in that project, ordinarily with `lake exe cache get` there. The verifier itself does no downloading. The selection checks use a temporary overlay for missing imports. The runner asks Lean to recheck proofs with zero trust and warnings as errors and rejects nonstandard dependencies in the printed axiom reports. No empirical data or independent peer review are included.
