# How Long Can a Quantum Clock Hide the Direction of Time?

This directory is the complete standalone **project source** for the Lean results in the paper. No parent repository, compiled project files, local paths, editor extension or external manuscript is required. Standard Lean and Mathlib dependencies are fetched separately. See [provenance and terms](NOTICE.md).

The proofs and verification code use [Apache 2.0](LICENSE). Explanatory text uses [CC BY 4.0](CC-BY-4.0.txt). Cite the manuscript for the results and the verification package for the formalization. [Citation metadata](CITATION.cff) · [BibTeX](CITATION.bib)

## Reproduce the check

Use Python 3.10 or newer, Git, an internet connection, Lean with Lake and a Unix-like shell with `printenv`. [Elan](https://github.com/leanprover/elan) can select the version in `lean-toolchain` automatically. Alternatively place the official Lean 4.24.0 distribution on your path. Run in the extracted directory.

```sh
python3 verify.py --cache --fresh
```

The first run needs write access here and several GB for the toolchain and dependencies. It retrieves the pinned checkouts, downloads the public Mathlib cache for the imports in `Direction/Imports.lean`, and builds every local module with warnings as errors. The project sources and checksums stay unchanged. Expect the audit to take longer than a small example, even with a populated cache. For later incremental checks run `python3 verify.py`. To start from scratch again, extract a new copy. The verifier never deletes existing project objects.

A conventional build is also available. After the dependencies are installed, the following commands let a reader inspect the proof terms and the checker separately.

```sh
lake build Direction
lake env lean --trust=0 -DwarningAsError=true Audit.lean
```

`--fresh` rejects previously compiled project objects in the usual source and build locations. Downloaded library objects are allowed. The wrapper unsets inherited Lean search paths, checks the local dependency revisions and refuses external library search roots except the selected Lean installation. It checks the source manifest before and after the build.

## Start with one theorem

Save this as `Look.lean` outside the package and pass its path to `lake env lean` from the extracted root.

```lean
import Direction
open ClockNetwork
#print SignWindow.Direction
#print RayFrame.Beats
#print RayFrame.Fits
#print LastWindow.clock
#print axioms ClockNetwork.LastWindow.clock
#check LastSignal.universal
#check LastForm.extremizers
#check LastSignal.shell_bound
```

The paper index [theorems.tsv](theorems.tsv) gives paper pages, statement labels, qualified names and scope. [inventory.tsv](inventory.tsv) locates each named result by module and line in this package with a signature digest and axiom list. For example, `Direction.Classification` denotes [Direction/Classification.lean](Direction/Classification.lean).

| Question | Main declarations in `ClockNetwork` |
| --- | --- |
| Can the reader ever win? | `RayFrame.criterion`, `SignWindow.identify`, `Observation.arbitrary_schedule` |
| Which clocks wait longest? | `LastWindow.clock`, `Observation.exact_threshold`, `LastWindow.selected` |
| What is determined by the observed returns? | `LastForm.classification`, `LastForm.identify` |
| For maximally delayed clocks, what is the best triple in the first window? | `LastSignal.universal`, `LastSignal.tight`, `LastForm.extremizers` |
| Why require detectability and maximal delay? | [Scope examples](Direction/Scope.lean) · `ScopeExamples.identity_example`, `ScopeExamples.without_delay`, `ScopeExamples.earlier_wins` |
| Can the maximum be reached? | `LastSignal.attain`, `LastSignal.six`, `LastSignal.asymptotic` |
| What is stable within the exact zero constraints? | `LastSignal.stability` |
| Can the source be stationary? | `UnitaryClock.physical`, `ShellSign.discrete`, `LastWindow.shell_early`, `LastSignal.shell_bound` |
| What changes with real dates? | `OddPower.classification`, `OddPower.three_iff`, `OddScore.limit` |
| How does the real precursor relate? | `ReturnTwist.predecessor`, `ReturnTwist.blind`, `ReturnTwist.example_clock` |
| What do extra inputs buy? | `RepeatDate.universal`, `RepeatDate.short`, `RepeatDate.minimum`, `FourDates.clock`, `DateLimit.bound`, `DateLimit.minimum`, `FiveDates.separation` |
| Do the tests conserve sums of identical local energies? | `LocalEnergy.criterion`, `LocalEnergy.clock`, `SharpEnergy.triple_all_H`, `LocalEnergy.five`, `LocalEnergy.average`, `LocalEnergy.promote` |

## Meaning of a successful check

- The proofs use complex matrices on arbitrary finite index types. `BasisChange` states unitarity. `Normal` states unit norms. `Fits` asks for a positive contraction commuting with sums of identical diagonal local energies. `LocalEnergy.Conserves` asks the same for the sum over ports of any one-port matrix, diagonal or not, and implies `Fits`. The tests are built from port permutations, which commute with collective changes of basis, and they satisfy `Conserves`. `LocalEnergy.average` replaces any effect by a conserving one without lowering its guarantee. `Beats` quantifies one test before the common unknown frame. The negative results allow unrestricted joint effects. In [Scope.lean](Direction/Scope.lean), `SharpEnergy.Strong` requires one sharp effect before quantifying over the local matrix and the frame. It also bounds every competing effect at some frame.
- Dates are labelled independent preparations. Repetition means another copy. The stationary construction encodes logical vectors in a joint energy eigenspace. The common start τ gives times τ+j and τ−j. Translating a label by s instead gives τ+(j+s) and τ−(j+s). For each translated five-date list, `FiveDates.shell_translate` supplies a detector uniform in τ and the frame. The fixed local marginals describe the preparation, before any additional joint scrambling.
- The cutoff, classification, attaining examples, sharp three-input and four-input scores, five-date improvement, near-equality bounds under exact early zeros, limits, and stated stationary and continuous results have Lean proofs. The checker gives no numerical tolerance for the exact orthogonality assumptions.
- `RayFrame.exact_test` uses permutations. A permutation product factors into products over its disjoint cycles. If two products differ, some cycle differs, even when overlaps vanish. Conversely a cycle extends by fixed points of weight one. For normalized vectors, matching rank-one projectors means that the vectors differ by a unit phase. These last steps are elementary deductions.
- The Lean proof propagates Gram phases. The alternative chain argument, the historical comparison, the general regular-representation trace formula, the analytic perturbation argument and the logarithm example are paper arguments or computations. So are the value formula for a general list with its Haar-averaging arguments (the optimal value exists and is unchanged by a common shift of the dates), the commutant computation for the real predecessor, and the remarks on the limits of triangle tests, the Fine–Wilf threshold and equal Haar means of continuous response functions. The small-port optima have separate Lean proofs by invariant operators. The fixed five-date detector is a lower bound on optimal success. No whole-window optimum is asserted.

## Audit and trust

[Audit.lean](Audit.lean) visits every declaration in every project module, including helper definitions and generated declarations. It rejects local axioms and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. A proof hole or a native evaluation axiom therefore fails the audit. The audit reads the compiled modules and does not check their proofs again. In Lean 4.24.0 the `--trust=0` option does not re-check imported modules. Lean's kernel checks each declaration when `lake build` compiles its module. The Python verifier then re-checks every constant of the project modules with the kernel through `Lean.Environment.replay`. The imported libraries are loaded as built and are not replayed. The Python verifier also compares named source locations, sorted axiom sets and SHA-256 digests of the Lean pretty-printed signatures against the accompanying inventory. The wrapper runs a second explicit `#print axioms` check for each paper link.

The trust base includes Lean's kernel and installed software, the pinned libraries, and the local checking code. Pretty-printed signature checks detect drift. They are not a general test of mathematical equivalence. Readers should inspect the definitions and hypotheses as well as the result names. Source hashes detect changes relative to this copy and have no external signature. No formal system here certifies priority, physical adequacy, authorship, the correspondence of all prose to the code, or the emergence of ordering itself.
