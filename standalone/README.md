# Standalone Lean 4.24.0 Proof Suites

Self-contained, independently verifiable Lean 4.24.0 (`--trust=0 -DwarningAsError=true`) proof suites covering the repository's flagship open-problem resolutions and standalone formalizations. Every suite uses Mathlib `v4.24.0`, contains zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, and audits all flagship theorems against Lean's three standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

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
| [`pending/time-gauge/`](../pending/time-gauge/README.md) | Emergent time from timeless constraints, gauge rigidity, discrete spacetime, relativistic covariance, curved spacetime, matter backreaction, and Riakhovskiy's division count | `python3 -B pending/time-gauge/verify.py` |
| [`pending/programmable-measurements/`](../pending/programmable-measurements/README.md) | Exact program-dimension scaling $\Theta(\delta^{-q/2})$ for rank-$(r_1,\dots,r_m)$ projective measurements, resolving Yoshida–Soeda–Murao (2024, arXiv:2401.10137), Pérez-García (2006), and all binary POVMs ($\Theta(\delta^{-\lfloor d^2/4\rfloor})$) | `python3 -B pending/programmable-measurements/verify.py` |
| [`pending/signal-information/`](../pending/signal-information/README.md) | Matrix Gibbs variational inequality, exact pure-state graph Holevo optimization (Jozsa–Schlienz 1999 §5), refutation of Jozsa–Schlienz (1999, p. 10 & §5 capacity monotonicity), and refutation of Fannes–de Melo–Roga–Życzkowski (2012, Conjecture 1) | `python3 -B pending/signal-information/verify.py` |

## Verification Notes

All `verify.py` scripts automatically locate precompiled Mathlib `v4.24.0` from `papers/cycle-obstruction/formal/.lake/packages` (or `LEAN_PACKAGES` if set). Set `LEAN=/path/to/lean` if Lean 4.24.0 is not first on `PATH`, and `WORKERS=N` to control parallel compilation.
