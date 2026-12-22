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
| Can the reader ever win? | `RayFrame.criterion`, `SignWindow.identify`, `SignWindow.arbitrary` |
| Which clocks wait longest? | `LastWindow.clock`, `LastWindow.threshold`, `LastWindow.selected` |
| What is determined by the observed returns? | `LastForm.classification`, `LastForm.identify` |
| What is the best three-port score? | `LastSignal.universal`, `LastSignal.tight`, `LastForm.extremizers` |
| Can the maximum be reached? | `LastSignal.attain`, `LastSignal.six`, `LastSignal.asymptotic` |
| What is stable within the exact zero constraints? | `LastSignal.stability` |
| Can the source be stationary? | `UnitaryClock.physical`, `LastWindow.shell_early`, `LastSignal.shell_bound` |
| What changes with real dates? | `OddPower.classification`, `OddPower.three_iff`, `OddScore.limit` |
| How does the real precursor relate? | `ReturnTwist.predecessor`, `ReturnTwist.blind`, `ReturnTwist.example_clock` |
| What do extra inputs buy? | `RepeatDate.universal`, `RepeatDate.minimum`, `FourDates.clock`, `DateLimit.minimum`, `FiveDates.separation` |

## Meaning of a successful check

- The proofs use complex matrices on arbitrary finite index types. `BasisChange` states unitarity. `Normal` states unit norms. `Fits` asks for a positive contraction commuting with sums of identical diagonal local energies. The construction uses permutations, so it also commutes with collective changes of basis. `Beats` quantifies one test before the common unknown frame. The negative results allow unrestricted joint effects.
- Dates are labelled independent preparations. Repetition means another copy. The stationary construction encodes logical vectors in a joint energy eigenspace. A common shift of the start time and the shared hidden frame act before detection. The fixed local marginals describe the preparation, before any additional joint scrambling.
- The cutoff, classification, attaining examples, sharp three-input and four-input scores, five-date improvement, near-equality bounds under exact early zeros, limits, and stated stationary and continuous results have Lean proofs. The checker gives no numerical tolerance for the exact orthogonality assumptions.
- The Lean proof propagates Gram phases. The alternative chain argument, the historical comparison, the general regular-representation trace formula, the analytic perturbation argument and the logarithm example are paper arguments or computations. The small-port optima have separate Lean proofs by invariant operators. The fixed five-date detector is a lower bound on optimal success. No whole-window optimum is asserted.

## Audit and trust

[Audit.lean](Audit.lean) visits every declaration in every project module, including helper definitions and generated declarations. It rejects local axioms and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. A proof hole or a native evaluation axiom therefore fails the audit. The Python verifier also compares named source locations, sorted axiom sets and SHA-256 digests of the Lean pretty-printed signatures against the accompanying inventory. The wrapper runs a second explicit `#print axioms` check for each paper link.

The trust base includes Lean's kernel and installed software, the pinned libraries, and the local checking code. Pretty-printed signature checks detect drift. They are not a general test of mathematical equivalence. Readers should inspect the definitions and hypotheses as well as the result names. Source hashes detect changes relative to this copy and have no external signature. No formal system here certifies priority, physical adequacy, authorship, the correspondence of all prose to the code, or the emergence of ordering itself.
