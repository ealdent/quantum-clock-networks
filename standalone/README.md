# Standalone Lean 4.24.0 Proof Suites

Self-contained, independently verifiable Lean 4.24.0 (`--trust=0 -DwarningAsError=true`) proof suites for selected results. The archive index below distinguishes the formal statements from their interpretation. Every suite uses Mathlib `v4.24.0`, contains zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, and audits all flagship theorems against Lean's three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Extracted Flagship Suites (`standalone/`)

Each directory below contains a verbatim, byte-for-byte transitive dependency cone extracted from `studies/formal/`, together with its own `lean-toolchain`, `lakefile.toml`, `lake-manifest.json`, `SHA256SUMS`, `Audit.lean`, `theorems.tsv`, and `verify.py`.

| Suite | Verbatim Modules | Lines | Audited Flagships | Main Result | Verify |
|---|---:|---:|---:|---|---|
| [`standalone/quantum-matching/`](quantum-matching/README.md) | 2 | 383 | 8 | Finite-dimensional Hilbert-space & singular density-matrix matching via spectral fourth-root pseudoinverses | `python3 -B standalone/quantum-matching/verify.py` |
| [`standalone/ring-cost/`](ring-cost/README.md) | 143 | 18,774 | 14 | Quantum clock-ring synchronization cost converses, joint attainment, sequential gap, and exact thresholds for $n = 3, 4, 5, 6$ | `python3 -B standalone/ring-cost/verify.py` |
| [`standalone/phase-cloning/`](phase-cloning/README.md) | 362 | 29,321 | 17 | Optimal probabilistic phase-covariant cloning frontier, Choi-matrix uniqueness, even/odd single-Kraus separation, and rational witness certificates | `python3 -B standalone/phase-cloning/verify.py` |
| [`standalone/rank-cost/`](rank-cost/README.md) | 846 | 54,102 | 10 | Exact $\Theta(\varepsilon^{-r/2})$ quantum reference-frame dimensional scaling governed by $\mathbb{Q}$-linear transition rank $r$ (with $r = 18 \implies \Theta(\varepsilon^{-9})$ on the physical clock apparatus, extending to mixed references) | `python3 -B standalone/rank-cost/verify.py` |

## Companion Standalone Suites Elsewhere in This Repository

| Suite | Scope | Verify |
|---|---|---|
| [`papers/direction-window/formal/`](../papers/direction-window/formal/) | Paper III standalone archive: exact $2d-1$ time-direction detection window, normal-form classification, sharp three-/four-/five-date bounds, and stationary realizations | `python3 -B papers/direction-window/formal/verify.py` |
| [Time and the choice of frame](../processed/time-gauge/README.md) | What fixes an evolution law, relative order on short intervals, division counts and conditional geometric models | `python3 -B processed/time-gauge/verify.py` |
| [Programmable measurements](../processed/programmable-measurements/README.md) | Sharp dimension exponents at fixed ranks for projective measurements and for arbitrary binary measurements, uniform over targets and inputs. [Scope of the earlier questions](../studies/frontiers/EARLIER_PROBLEMS.md) | `python3 -B processed/programmable-measurements/verify.py` |
| [Signal information](../processed/signal-information/README.md) | Finite pure-state entropy optimization, two obstructions to the Jozsa–Schlienz deformation conjecture and an affirmative answer to their capacity question. [Scope and correction](../studies/frontiers/SIGNAL_PRIORITY.md) | `python3 -B processed/signal-information/verify.py` |

**A correction to the archived signal package.** The theorem named `SignalInfo.fannes_conjecture1_counterexample` disproves a proposed **four-state extension**. [Conjecture 1 of Fannes et al.](https://arxiv.org/pdf/1104.2271#page=10) concerns **three** states and is unaffected. The positive-definite matrices in the example are the weighted Gram matrix and its entrywise modulus. The four signals themselves are pure.

## Verification Notes

All `verify.py` scripts automatically locate precompiled Mathlib `v4.24.0` from `papers/cycle-obstruction/formal/.lake/packages` (or `LEAN_PACKAGES` if set). Set `LEAN=/path/to/lean` if Lean 4.24.0 is not first on `PATH`, and `WORKERS=N` to control parallel compilation.
