# Quantum Clock-Ring Synchronization Cost & Small-Ring Thresholds (n = 3..6)

Self-contained Lean 4.24.0 extraction of the quantum clock-ring synchronization cost theorems from `studies/formal/RingResult.lean` and `studies/formal/RingSixResult.lean` together with their exact transitive dependency cone (143 verbatim modules).

## Suite Summary

- **Lean toolchain:** `leanprover/lean4:v4.24.0` (Mathlib `v4.24.0`)
- **Verbatim proof modules:** 143 `.lean` files (18,774 lines), byte-for-byte identical to `studies/formal/`
- **Audited flagship theorems (`Audit.lean`, `theorems.tsv`):** 14
- **Axiom hygiene:** Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Flagship Theorems (`Audit.lean`)

| Declaration | Module | Summary |
|---|---|---|
| `RingResult.occupation` | `Formal.RingResult` | Exact operational occupation bound for finite ring clock synchronization |
| `RingResult.device` | `Formal.RingResult` | General quantum device converse across arbitrary ancillas and channels |
| `RingResult.procedure` | `Formal.RingResult` | Adaptive multi-round procedure converse |
| `RingResult.continuous_outcomes` | `Formal.RingResult` | Converse extended to continuous-outcome POVMs and probability measures |
| `RingResult.joint_attains` | `Formal.RingResult` | Explicit physical joint-measurement construction attaining the ring score |
| `RingResult.sandwich` | `Formal.RingResult` | Sharp two-sided sandwich between operational ring cost and geometric invariant |
| `RingResult.three` | `Formal.RingResult` | Exact closed-form synchronization threshold for the 3-node clock ring |
| `RingResult.four` | `Formal.RingResult` | Exact closed-form synchronization threshold for the 4-node clock ring |
| `RingResult.five` | `Formal.RingResult` | Exact closed-form synchronization threshold for the 5-node clock ring |
| `RingResult.no_optimal_sequence` | `Formal.RingResult` | Strict separation showing no finite sequential strategy attains the joint optimum |
| `RingResult.operational_iff` | `Formal.RingResult` | Complete operational equivalence characterizing achievable ring accuracy |
| `RingResult.six` | `Formal.RingSixResult` | Exact synchronization threshold for the 6-node clock ring |
| `RingResult.six_gap` | `Formal.RingSixResult` | Strict quantitative gap separating local and global protocols at n = 6 |
| `RingResult.through_six` | `Formal.RingSixResult` | Unified exact classification of clock rings for all sizes 3 ≤ n ≤ 6 |

## Verification

```bash
python3 -B verify.py
```

The verifier validates `SHA256SUMS`, checks every `.lean` file for forbidden tokens, compiles all 143 modules in topological order with `lean --trust=0 -DwarningAsError=true`, and audits every flagship declaration in `Audit.lean` against standard axioms only. Set `LEAN`, `LEAN_PACKAGES`, or `WORKERS` as needed.
