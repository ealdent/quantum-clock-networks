# Exact Program-Dimension Scaling for Universal Programmable Quantum Measurements

This directory is the complete standalone **project source** for the Lean 4.24.0 proofs in Paper IV. No parent repository, compiled project files, local paths, editor extension or external tomography theorems are required. Standard Lean and Mathlib dependencies are fetched separately. See [provenance and terms](NOTICE.md).

The proofs and verification code use [Apache 2.0](LICENSE). Explanatory text uses [CC BY 4.0](CC-BY-4.0.txt). Cite the manuscript for the results and the verification package for the formalization. [Citation metadata](CITATION.cff) · [BibTeX](CITATION.bib)

## Reproduce the check

Use Python 3.10 or newer, Git, Lean 4.24.0 with Lake, and an internet connection for the pinned Mathlib cache on first use. [Elan](https://github.com/leanprover/elan) selects the version in `lean-toolchain` automatically. Run in the extracted directory:

```sh
python3 verify.py --cache --fresh
```

To verify offline against an existing compiled Mathlib `v4.24.0` package tree (such as `papers/cycle-obstruction/formal/.lake/packages` in this repository), set `LEAN` and `LEAN_PACKAGES` and run:

```sh
python3 -B verify.py --direct --fresh
```

A conventional Lake build is also available:

```sh
lake build ProgMeas
lake env lean --trust=0 -DwarningAsError=true Audit.lean
```

## Start with one theorem

Save this as `Look.lean` outside the package and pass its path to `lake env lean` from the extracted root:

```lean
import ProgMeas
open ProgMeas
#print IsUniversalProgram
#print IsUniversalBinaryPOVM
#print IsClassicalState
#check projective_scaling
#check yoshida_soeda_murao_conjecture
#check perez_garcia_projective
#check binary_povm_scaling
#check projective_scaling_classical
#check binary_povm_scaling_classical
#print axioms ProgMeas.projective_scaling
#print axioms ProgMeas.yoshida_soeda_murao_conjecture
#print axioms ProgMeas.perez_garcia_projective
#print axioms ProgMeas.binary_povm_scaling
```

The paper index [theorems.tsv](theorems.tsv) maps 39 key declarations to manuscript pages and statement numbers. [inventory.tsv](inventory.tsv) records exact source locations, sorted axiom sets, and SHA-256 digests of the pretty-printed Lean signatures for all 199 named theorems and lemmas across the 6 modules.

The package formalizes the definitions and the numbered lemmas, propositions and theorems of the manuscript. The manuscript's remarks and its statements about earlier work, including the comparison with the unitary-programming bound of Hashimoto, Yoshida and Murao, are not formalized.

| Module | Contents |
| --- | --- |
| [ProgMeas/Basic.lean](ProgMeas/Basic.lean) | States, POVMs, rank-`r` projective measurements, induced effects, TV distance, universal detectors, classical (diagonal) program states and the corresponding universality predicates, flag-manifold dimension identities, and effect operator-norm closeness |
| [ProgMeas/Dilation.lean](ProgMeas/Dilation.lean) | Explicit Naimark phase-kickback unitary dilation, mixed-program purification, single-query error `√(2mδ)`, coherent `s`-query telescoping, induced program POVM, and master one-use dimension bound |
| [ProgMeas/LowerBound.lean](ProgMeas/LowerBound.lean) | Cayley chart on the flag manifold, finite-algebra second-order unitary power error, elementary Bernoulli Hoeffding bound, self-contained `L`-stage adaptive zoom-in decoder, and `universal_lower_bound` |
| [ProgMeas/UpperBound.lean](ProgMeas/UpperBound.lean) | Matrix square-root chart `U(X) = √(I + X²) + X`, exact second-order Sylvester Taylor expansion, polar-decomposition local surjectivity, compactness atlas cover, coordinatewise randomized rounding with classical programs (`universal_classical_upper_bound`, and its corollary `universal_upper_bound`), and binary POVM spectral convexification (`binary_povm_classical_upper_bound`, `binary_povm_upper_bound`, `binary_povm_lower_bound`) |
| [ProgMeas/Main.lean](ProgMeas/Main.lean) | Flagship theorems `projective_scaling`, `yoshida_soeda_murao_conjecture`, `perez_garcia_projective`, and `binary_povm_scaling`, and the versions `projective_scaling_classical` and `binary_povm_scaling_classical` whose upper bounds use classical programs only |

## Audit and trust

[Audit.lean](Audit.lean) visits every declaration across all 6 project modules (583 local constants, including helper definitions and generated terms). It rejects any local axiom and any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`. Because `--trust=0` on `Audit.lean` does not re-check imported `.olean` files, [verify.py](verify.py) runs a second kernel replay step via `Lean.Environment.replay` that submits every constant of all 6 project modules back through Lean's kernel from scratch. It also checks `SHA256SUMS` before and after compilation, compares all 199 named theorems against [inventory.tsv](inventory.tsv), and runs independent `#print axioms` queries for every link in [theorems.tsv](theorems.tsv).

The trust base comprises Lean 4.24.0's kernel, the pinned Mathlib `v4.24.0` dependency tree, and the local verification script. Readers should inspect `ProgMeas/Basic.lean` and `ProgMeas/Main.lean` directly to confirm that the formalized quantifiers match their intended mathematical statements.
