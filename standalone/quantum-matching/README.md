# Finite-Dimensional Quantum Calibration & Density-Matrix Matching

Self-contained Lean 4.24.0 extraction of the finite-dimensional Hilbert-space and density-matrix matching theorems from `studies/formal/{ClockMatching,QuantumMatching}.lean`. Handles arbitrary singular density matrices and zero-probability outcomes via spectral fourth-root pseudoinverses (`cfc`), without full-rank assumptions.

## Suite Summary

- **Lean toolchain:** `leanprover/lean4:v4.24.0` (Mathlib `v4.24.0`)
- **Verbatim proof modules:** 2 `.lean` files (383 lines), byte-for-byte identical to `studies/formal/`
- **Audited flagship theorems (`Audit.lean`, `theorems.tsv`):** 8
- **Axiom hygiene:** Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Flagship Theorems (`Audit.lean`)

| Declaration | Module | Summary |
|---|---|---|
| `ClockMatching.calibration` | `ClockMatching` | Exact Hilbert-space calibration identity for finite weighted vector ensembles |
| `ClockMatching.single` | `ClockMatching` | Sharp one-sided matching residual bound for two finite vector families |
| `ClockMatching.matching` | `ClockMatching` | Universal matching inequality across arbitrary finite Hilbert-space decompositions |
| `QuantumMatching.support` | `QuantumMatching` | Generalized-inverse fourth-root reconstruction without full-rank or positive-weight assumptions |
| `QuantumMatching.calibration_trace` | `QuantumMatching` | Trace-form quantum calibration for singular density matrices and zero-probability outcomes |
| `QuantumMatching.skew` | `QuantumMatching` | Skew-adjoint variance commutator identity for Hermitian observables |
| `QuantumMatching.variance_bound` | `QuantumMatching` | Sharp Hilbert–Schmidt observable variance bound via fourth-root pseudoinverse |
| `QuantumMatching.density_matching` | `QuantumMatching` | Finite-dimensional quantum density-matrix matching theorem for arbitrary PSD decompositions |

## Verification

```bash
python3 -B verify.py
```

The verifier validates `SHA256SUMS`, checks every `.lean` file for forbidden tokens, compiles all 2 modules in topological order with `lean --trust=0 -DwarningAsError=true`, and audits every flagship declaration in `Audit.lean` against standard axioms only. Set `LEAN`, `LEAN_PACKAGES`, or `WORKERS` as needed.
