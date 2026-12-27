# Exact Graph Optimization of Holevo Information and Counterexamples to Pairwise Fidelity Monotonicity

This directory is the complete standalone **project source** for the results in the standalone proof index. The finite mixed-state proofs are a separate development in the parent repository. No parent repository, compiled project files, local paths, editor extension or external manuscript is required. Standard Lean and Mathlib dependencies are fetched separately. See [provenance and terms](NOTICE.md).

The proofs and verification code use [Apache 2.0](LICENSE). Explanatory text uses [CC BY 4.0](CC-BY-4.0.txt). Cite the manuscript for the results and the verification package for the formalization. [Citation metadata](CITATION.cff) · [BibTeX](CITATION.bib)

## Reproduce the check

Use Python 3.10 or newer, Git, an internet connection, Lean 4.24.0 with Lake and a Unix-like shell with `printenv`. [Elan](https://github.com/leanprover/elan) selects the version in `lean-toolchain` automatically. Run in the extracted directory.

```sh
python3 verify.py --cache --fresh
```

The first run retrieves the pinned checkouts, downloads the public Mathlib cache for the imports in `SignalInfo/Imports.lean` and builds every local module with warnings as errors. To check offline against a precompiled Mathlib `v4.24.0` package directory without network access, pass `LEAN` and `LEAN_PACKAGES`:

```sh
LEAN=/path/to/lean LEAN_PACKAGES=/path/to/.lake/packages python3 verify.py --offline --fresh
```

A conventional Lake build is also available after dependencies are installed:

```sh
lake build SignalInfo
lake env lean --trust=0 -DwarningAsError=true Audit.lean
```

## Main declarations

The paper index [theorems.tsv](theorems.tsv) maps paper pages and numbered statements to qualified Lean declarations. [inventory.tsv](inventory.tsv) records exact module locations, line ranges, sorted axiom sets and SHA-256 signature digests for every named theorem in the library.

| Result | Main declarations in `SignalInfo` |
| --- | --- |
| Matrix Gibbs variational inequality | `matrix_gibbs_variational`, `scalar_tangent`, `trace_exp_hermitian` |
| Entrywise and block-operator semigroup domination | `trace_exp_domination`, `dual_certificate`, `BlockDomination.domination`, `BlockDomination.trace_test` |
| Exact graph Holevo optimization for pure states | `jozsa_schlienz_exact`, `maximizer_pos_eigenvalues`, `maximizer_kkt` |
| Negative-off-diagonal minimum-entropy theorem | `negative_offdiag_min_entropy`, `neg_mul_log_hasSum` |
| Obstructions to the Jozsa–Schlienz deformation conjecture | `jozsa_schlienz_D1_impossible`, `jozsa_schlienz_D2_impossible` |
| Strict Holevo capacity increase under larger overlaps | `mbStates_capacity_le`, `mbStates_uniform_entropy`, `defStates_capacity_exact`, `jozsa_schlienz_capacity_increase` |
| Four-state signed 4-cycle obstruction and Gibbs-manifold optimum | `fannes_four_state_counterexample`, `fannesGibbs_entropy`, `fannes_four_cycle_gibbs_optimum` |

## Scope and trust

- [Theorem 2](SignalInfo/JozsaSchlienzOpt.lean#L1765-L2131) allows symmetric real thresholds below one. Its conclusion gives the maximum, uniqueness, the bound for every finite pure ensemble, zero imaginary parts for the realizing vectors and their exact inner products. Apply [maximizer_kkt](SignalInfo/JozsaSchlienzOpt.lean#L1543-L1752) for the multiplier conditions.
- The D1 and D2 declarations compare matrix entropies. The additional spectrum and purity calculations are in the paper and its rational checks. The capacity result uses separate uniform attainment and all-prior bounds. The [four-state witness](SignalInfo/FannesCounterexample.lean#L463-L569) states the equality between the entropy of the average and the signed Gram matrix. Both matrices are positive definite. The original three-state conjecture is unaffected.
- In the [parent repository](https://github.com/ealdent/quantum-clock-networks), `studies/frontiers/signal-information` proves the finite mixed optimum, including thresholds of one, by a basis measurement. Run `python3 tools/verify_frontiers.py --only lean` there. This archive includes the block-domination lemma used in the written Golden–Thompson argument. The separable limit, deficiency identity, equality classification, exact-overlap corollary and dimension example are written proofs.
- [Audit.lean](Audit.lean) visits every constant in every `SignalInfo` module and rejects local axioms and any transitive axiom outside `propext`, `Classical.choice` and `Quot.sound`. [verify.py](verify.py) then re-checks every compiled project constant directly in Lean's kernel via `Lean.Environment.replay` and runs explicit `#print axioms` checks for every entry in [theorems.tsv](theorems.tsv).
