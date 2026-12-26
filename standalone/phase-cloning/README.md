# Optimal Probabilistic Phase-Covariant Quantum Cloning & Witness Frontiers

Self-contained Lean 4.24.0 extraction of the probabilistic phase-covariant quantum cloning and clock-witness frontier theorems (`ClockCloning*` and `ClockWitness*`) together with their exact transitive dependency cone (362 verbatim modules). Includes Choi-matrix uniqueness of optimal probabilistic cloners, the even/odd single-Kraus separation, and floating-point-free rational frontier certificates.

## Suite Summary

- **Lean toolchain:** `leanprover/lean4:v4.24.0` (Mathlib `v4.24.0`)
- **Verbatim proof modules:** 362 `.lean` files (29,321 lines), byte-for-byte identical to `studies/formal/`
- **Audited flagship theorems (`Audit.lean`, `theorems.tsv`):** 17
- **Axiom hygiene:** Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Flagship Theorems (`Audit.lean`)

| Declaration | Module | Summary |
|---|---|---|
| `ClockNetwork.Cloning.Ensemble.frontier` | `Formal.ClockCloningEnsemble` | Exact local-vs-joint fidelity Pareto frontier for finite-Kraus probabilistic cloners |
| `ClockNetwork.Cloning.Ensemble.cost` | `Formal.ClockCloningEnsemble` | Sharp upper bound on total acceptance probability along the fidelity frontier |
| `ClockNetwork.Cloning.Unique.unique` | `Formal.ClockCloningUnique` | Uniqueness of the Choi matrix of every frontier-optimal probabilistic phase cloner |
| `ClockNetwork.Cloning.Unique.unique_map` | `Formal.ClockCloningUnique` | Uniqueness of the optimal cloning quantum instrument as a linear map |
| `ClockNetwork.Cloning.Single.bound` | `Formal.ClockCloningSingleResult` | Sharp acceptance bound for single-Kraus (pure) phase cloners, including noncovariant maps |
| `ClockNetwork.Cloning.Single.best` | `Formal.ClockCloningSingleResult` | Exact attainment of the single-Kraus phase-cloning ceiling in every dimension d |
| `ClockNetwork.Cloning.Single.strictly_less` | `Formal.ClockCloningSingleResult` | Strict separation: single-Kraus acceptance is strictly below multi-Kraus optimum for even d |
| `ClockNetwork.Cloning.Single.same` | `Formal.ClockCloningSingleResult` | Parity dichotomy: single-Kraus equals multi-Kraus optimum for every odd dimension d |
| `ClockNetwork.Cloning.six` | `Formal.ClockCloningSix` | Exact rational-certified 99% local-fidelity frontier point in dimension d = 6 |
| `ClockNetwork.Cloning.six_unrestricted` | `Formal.ClockCloningSix` | Exact unrestricted probabilistic cloning acceptance 9/11 in dimension d = 6 |
| `ClockNetwork.Cloning.Single.six` | `Formal.ClockCloningSingleSix` | Single-Kraus 99%-accuracy rational enclosure and strict gap in dimension d = 6 |
| `ClockNetwork.Witness.frontier` | `Formal.ClockWitnessExact` | Exact witness accuracy-vs-agreement tradeoff frontier for physical clock Hamiltonians |
| `ClockNetwork.Witness.interval_bound` | `Formal.ClockWitnessPriceResult` | Exact algebraic two-sided enclosure for optimal clock-witness performance |
| `ClockNetwork.Witness.ninety_nine` | `Formal.ClockWitnessPriceResult` | Floating-point-free 10⁻⁸ rational certification at 99% agreement in d = 6 |
| `ClockNetwork.Witness.six_certificates` | `Formal.ClockWitnessPriceResult` | Complete certified triple (b = 0, 0.99, 1) on the physical 6-bank clock Hamiltonian |
| `ClockNetwork.Witness.mixed_ceiling` | `Formal.ClockWitnessMixed` | Universal mixed-state witness ceiling across arbitrary finite registers |
| `ClockNetwork.Witness.exact_overlap` | `Formal.ClockWitnessSharpness` | Exact sharpness attaining the witness bound at arbitrary overlap ε |

## Verification

```bash
python3 -B verify.py
```

The verifier validates `SHA256SUMS`, checks every `.lean` file for forbidden tokens, compiles all 362 modules in topological order with `lean --trust=0 -DwarningAsError=true`, and audits every flagship declaration in `Audit.lean` against standard axioms only. Set `LEAN`, `LEAN_PACKAGES`, or `WORKERS` as needed.
