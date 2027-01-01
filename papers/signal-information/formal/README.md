# Sharp Bounds for Holevo Information, Root Fidelity and Block Dephasing

**[Version 0.2.0](https://github.com/ealdent/quantum-clock-networks/releases/tag/signal-information-v0.2.0) · Working draft for verification.** The `signal-information-v0.1.0` tag contains the seven core modules. This archive adds three companion collections and the sharp bounds of Section 7 and Appendices B and C. A single `import SignalInfo` loads all 177 modules. Verification needs no parent repository, manuscript, editor extension or prebuilt Paper V files.

Verify the SHA-256 digest of `signal-information-lean.zip`. From the directory containing the ZIP, run `shasum -a 256 signal-information-lean.zip` on macOS or `sha256sum signal-information-lean.zip` on Linux. Compare it with the hash on page 1 of the manuscript or the corresponding line in the release manifest.

The proofs and verification code use [Apache 2.0](LICENSE). Explanatory text uses [CC BY 4.0](CC-BY-4.0.txt). Cite the manuscript for the results and the verification package for the formalization. [Citation metadata](CITATION.cff) · [BibTeX](CITATION.bib)

## Verify the whole archive

Use Python 3.10 or newer, Git, Lean 4.24.0 with Lake and a Unix-like shell with `printenv`. [Elan](https://github.com/leanprover/elan) selects the version in `lean-toolchain`. In a fresh extraction, enter `signal-information-lean/` and run

```sh
python3 verify.py --cache --fresh
```

This first run needs an internet connection. Lake obtains the dependencies pinned in [lake-manifest.json](lake-manifest.json). The verifier requests the Mathlib cache for the imports of **all** local modules and builds the library with warnings as errors. The proofs are supplied as source. A successful run ends with `PASS  Signal information verification complete.`

For a repeat check in the same directory, run `python3 verify.py`. The `--fresh` flag rejects existing project objects. To repeat a clean build, extract a new copy.

### Offline verification

With Lean 4.24.0 already installed and a trusted, precompiled Mathlib 4.24.0 dependency tree, run this **instead** in a fresh extraction.

```sh
LEAN=/path/to/lean LEAN_PACKAGES=/path/to/.lake/packages python3 verify.py --offline --fresh
```

`LEAN_PACKAGES` points to the directory containing `mathlib/`, `batteries/` and their sibling packages. For example, it should contain `mathlib/.lake/build/lib/lean/Mathlib/`. It defaults to the extracted project's `.lake/packages`. The verifier checks Git revisions wherever checkout metadata is present. If you supply compiled libraries without Git metadata, you are responsible for their provenance. Missing Mathlib imports can be compiled from the corresponding sources in a temporary directory. This mode builds the project with `--trust=0 -DwarningAsError=true` without calling Lake or fetching dependencies.

## Finding a proof

[theorems.tsv](theorems.tsv) maps results in the paper to 137 qualified Lean declarations. Look up a declaration in [inventory.tsv](inventory.tsv) for its module, line range, sorted axiom set and SHA-256 digest of the printed signature. For example, `SignalRead.Extension.goldenRigidity` lives in [SignalInfo/Extension/GoldenRigidity.lean](SignalInfo/Extension/GoldenRigidity.lean). Module paths and declaration namespaces differ.

| Source group | Modules | Named theorems | Coverage |
| --- | ---: | ---: | --- |
| [Core and root import](SignalInfo.lean) | 7 | 108 | Gibbs and domination inequalities, pure optimization, counterexamples and capacities |
| [Mixed](SignalInfo/Mixed/) | 22 | 148 | Finite mixed optimization, replacement, graph constraints and quantitative uniqueness |
| [GMT](SignalInfo/GMT/) | 14 | 61 | Appendix A, all six implications and the finite trace bound |
| [Extension](SignalInfo/Extension/) | 109 | 427 | Operators, deficiency, both equality proofs, exact overlaps, graph families, dimension and examples |
| [Sharp](SignalInfo/Sharp/) | 25 | 127 | Weighted optimization by domination and separation, both sharp bounds, attaining families and polar proofs by exponential and variance estimates |
| **Total** | **177** | **871** | |

### Core declarations

| Result | Main declarations in `SignalInfo` |
| --- | --- |
| Matrix Gibbs variational inequality | `matrix_gibbs_variational`, `scalar_tangent`, `trace_exp_hermitian` |
| Entrywise and block-operator semigroup domination | `trace_exp_domination`, `dual_certificate`, `BlockDomination.domination`, `BlockDomination.trace_test` |
| Exact graph Holevo optimization for pure states | `jozsa_schlienz_exact`, `maximizer_pos_eigenvalues`, `maximizer_kkt` |
| Negative-off-diagonal minimum-entropy theorem | `negative_offdiag_min_entropy`, `neg_mul_log_hasSum` |
| Obstructions to the Jozsa–Schlienz deformation conjecture | `jozsa_schlienz_D1_impossible`, `jozsa_schlienz_D2_impossible` |
| Strict increase of optimized entropy under larger overlaps | `mbStates_capacity_le`, `mbStates_uniform_entropy`, `defStates_capacity_exact`, `jozsa_schlienz_capacity_increase` |
| Four-state signed 4-cycle obstruction and Gibbs-manifold optimum | `fannes_four_state_counterexample`, `fannesGibbs_entropy`, `fannes_four_cycle_gibbs_optimum` |

The [complex trace series](SignalInfo/VonNeumann.lean) is available as `complex_trace_series` even for singular densities. In [JozsaSchlienzOpt.lean](SignalInfo/JozsaSchlienzOpt.lean), `feasible_with_slack` supplies a single witness with both strict off-diagonal slack and a positive spectral lower bound. The scalar equality case is `SignalRead.Extension.scalarTangentIff` and the result for strict overlap thresholds is `SignalLab.strict_replacement`.

### Companion declarations

| Paper result | Selected entry points |
| --- | --- |
| Finite mixed states, including unit thresholds | [SignalRead.optimum](SignalInfo/Mixed/Optimum.lean), [real_signals and replace_noise](SignalInfo/Mixed/Replacement.lean), [graph](SignalInfo/Mixed/PartialGraph.lean), [loss and unique](SignalInfo/Mixed/Loss.lean) |
| Appendix A, equation (23) | [SignalRead.GMT.representFactor and represent](SignalInfo/GMT/Representation.lean), [crossNormAny](SignalInfo/GMT/Blocks.lean) |
| Proposition 3, finite graphs | [SignalRead.GMT.finiteGraphDuality and finiteTraceBound](SignalInfo/GMT/Equivalence.lean) |
| Theorem 7(a), countable orthonormal basis | [logOptimum and logReplacement](SignalInfo/Extension/LogOptimum.lean), [logTraceLimit](SignalInfo/Extension/LogTrace.lean) |
| Theorem 7(b)–(c), finite dimensions and strictly subunit thresholds | [deficiency](SignalInfo/Extension/Deficiency.lean), [rigidity](SignalInfo/Extension/Rigidity.lean), [goldenTraceIff](SignalInfo/Extension/GoldenEquality.lean), [goldenDeficiency](SignalInfo/Extension/GoldenDeficiency.lean), [goldenRigidity](SignalInfo/Extension/GoldenRigidity.lean) |
| Theorem 8, fixed positive prior | [weightedVariational, programConvex and exactLevel](SignalInfo/Sharp/Variational.lean) |
| Theorem 9, conditional mean root fidelity | [conditionalMaximum, conditionalBound and conditionalWitness](SignalInfo/Sharp/Conditional.lean), [curveInverse](SignalInfo/Sharp/Curve.lean) |
| Theorem 10, arbitrary finite blocks | [dephasingBound and dephasingWitness](SignalInfo/Sharp/Dephasing.lean), [blockMassRect](SignalInfo/Sharp/BlockRect.lean) |
| Appendix B, direct proofs | [polarObservable](SignalInfo/Sharp/Observable.lean), [momentExp and momentEntropyBasis](SignalInfo/Sharp/Moment.lean), [directInformation and directDephasing](SignalInfo/Sharp/Direct.lean) |
| Appendix C, variance | [polarVariance](SignalInfo/Sharp/PolarVariance.lean), [varianceMeasure](SignalInfo/Sharp/VarianceMeasure.lean), [slopeSumIntegral and binaryIntegral](SignalInfo/Sharp/VarianceIntegral.lean), [varianceIntegral](SignalInfo/Sharp/Variance.lean), [varianceInformation and varianceDephasing](SignalInfo/Sharp/VarianceBounds.lean) |
| Appendix C, convex separation | [weightedHalfspace](SignalInfo/Sharp/SupportPlanes.lean), [scoreRegionConvex and scoreRegionClosed](SignalInfo/Sharp/SeparationData.lean), [weightedSeparation](SignalInfo/Sharp/Separation.lean), [weightedViaGMT and weightedViaSeparation](SignalInfo/Sharp/SeparationGMT.lean) |
| Exact overlaps and dimension | [exactPairs and allPairs](SignalInfo/Extension/Prescribed.lean), [rankMaximum](SignalInfo/Extension/RankPlan.lean), [rankGap](SignalInfo/Extension/RankGap.lean) |
| Graph families and sharpness | [completeOptimal](SignalInfo/Extension/CompleteOpt.lean), [transitiveOptimum](SignalInfo/Extension/Transitive.lean), [cycleOptimal](SignalInfo/Extension/CycleOptimal.lean), [pathOptimum](SignalInfo/Extension/PathOpt.lean), [sharpDual](SignalInfo/Extension/Symmetry.lean) |
| Deformations and exact examples | [threeClass](SignalInfo/Extension/ThreeClass.lean), [tableSpectra and tableEntropy](SignalInfo/Extension/Examples.lean), [capacities](SignalInfo/Extension/Capacity.lean), [pathThree](SignalInfo/Extension/PathThree.lean) |

In equation (23), `representFactor` accepts a positive semidefinite block density with positive diagonal-block traces and any rectangular factor $X=A^*A$. It constructs both ensembles, proves $\bar\rho=AA^*$ and gives exact equalities for the Holevo quantity and the nuclear norm of every block. `represent` supplies a factor when only $X$ is given. Conversely, `canonicalFactor` constructs the block density from the unrotated square roots of any finite ensemble with positive normalized priors. The [audit](Audit.lean) tests the rectangular case on a one-row factor with two singular blocks of trace $1/2$. The [reverse implication](SignalInfo/GMT/Reverse.lean) uses the norm equality before bounding the trace pairing.

The four-state counterexample leaves the three-state conjecture open in this development. The operator result concerns the optimum and replacement. The equality classification and deficiency identity are finite-dimensional. The appendix proves the equivalence for finite graphs. The coding interpretation of the entropy maximum uses the cited coding theorem. The variance proof derives the finite comparison used here for supported distributions. The infinite relative entropy case, numerical estimates, attribution and literature claims are outside Lean.

## What verification establishes

- [verify.py](verify.py) checks source hashes before and after the run, derives the dependency order from the Lean imports and requires every module to be reachable from `SignalInfo`.
- [Audit.lean](Audit.lean) inspects every local constant, rejects local axioms and permits only `propext`, `Classical.choice` and `Quot.sound` as transitive axioms. The verifier compares named source theorems with the full inventory.
- [proof_links.py](proof_links.py) traces the six conditional reductions in Appendix A separately from the use of the established optimum to recover the trace inequality. It checks both routes to finite equality and excludes the measurement bound from the Golden–Thompson proofs. It checks the weighted optimum, both attaining families and the independence of the direct polar proofs from the graph optimum. The variance proofs use measurement and integration and exclude the exponential bound. Lean checks definitional agreement of the two rigidity statements and of the alternative proofs with the statements in Section 7.
- The separation argument takes the finite graph inequality as an explicit input in `weightedViaGMT`. The verifier excludes the mixed optimum from this reduction. It also checks that `weightedViaSeparation` supplies the local `finiteTraceBound`, whose proof does use the optimum.
- The verifier uses `Lean.Environment.replay` to check all 1,909 compiled project constants again in Lean's kernel. Some modules generate identical `congr_simp` or `eq_1` lemmas. The verifier compares the declarations, including their proof terms, and replays each extra copy under a fresh name. It independently runs `#print axioms` for each declaration in the paper index.

For interactive work after the dependencies are installed, `lake build SignalInfo` compiles the library. Use the Python command above for the inventory comparison, dependency checks, kernel replay and paper references. See the [provenance notice](NOTICE.md) for authorship, licences and review status.
