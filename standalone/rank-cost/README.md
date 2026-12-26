# Rational-Rank Dimensional Scaling Law Θ(ε^{-r/2}) for Quantum Reference Frames

Self-contained Lean 4.24.0 extraction of the quantum reference-frame dimensional scaling law `D(ε) = Θ(ε^{-r/2})` governed by the ℚ-linear rank `r` of visible Hamiltonian transition gaps (`ClockRankCost*`, `ClockBinaryStates*`, `ClockMixedReference*`), together with its exact transitive dependency cone (846 verbatim modules). Establishes matching lower and upper bounds for arbitrary finite Hamiltonians, identifies `r = 18` (`D = Θ(ε^{-9})`) on the physical clock apparatus, and extends the sharp lower bound to mixed reference states.

## Suite Summary

- **Lean toolchain:** `leanprover/lean4:v4.24.0` (Mathlib `v4.24.0`)
- **Verbatim proof modules:** 846 `.lean` files (54,102 lines), byte-for-byte identical to `studies/formal/`
- **Audited flagship theorems (`Audit.lean`, `theorems.tsv`):** 10
- **Axiom hygiene:** Zero `sorry`, zero `admit`, zero custom `axiom`, zero `native_decide`, zero `unsafe`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`)

## Flagship Theorems (`Audit.lean`)

| Declaration | Module | Summary |
|---|---|---|
| `ClockNetwork.RankCost.lower` | `Formal.ClockRankCostOrder` | Matching universal lower bound D ≥ c · ε^{-r/2} from ℚ-linearly independent transition gaps |
| `ClockNetwork.RankCost.upper` | `Formal.ClockRankCostUpper` | Matching universal upper bound D ≤ C · ε^{-r/2} via compressed reference-energy ladders |
| `ClockNetwork.RankCost.half` | `Formal.ClockRankCostOrder` | Exact two-sided dimensional scaling law D(ε) = Θ(ε^{-r/2}) governed by rational rank r |
| `ClockNetwork.RankCost.as_power` | `Formal.ClockRankCostOrder` | Explicit constant-trapped power-law form c / ε^{r/2} ≤ D*(ε) ≤ C / ε^{r/2} |
| `ClockNetwork.RankCost.commuting` | `Formal.ClockRankCostZero` | Rank-zero characterization: commuting observables require O(1) reference dimension |
| `ClockNetwork.RankCost.eighteen` | `Formal.ClockRankCostClock` | Exact identification of the ℚ-linear visible transition rank r = 18 on the physical clock apparatus |
| `ClockNetwork.RankCost.complete` | `Formal.ClockRankCostClock` | Full exhibition of 18 ℚ-linearly independent physical clock transitions spanning the visible space |
| `ClockNetwork.BinaryStates.even_power` | `Formal.ClockBinaryStatesClock` | Reduction of half-integer scaling √ε^{2k} to exact integer power ε^k for binary discrimination |
| `ClockNetwork.BinaryStates.clock` | `Formal.ClockBinaryStatesClock` | Unconditional two-state discrimination error scaling Θ(ε^{-9}) on the 18-transition clock bank |
| `ClockNetwork.MixedReference.clock` | `Formal.ClockMixedReferenceClock` | Persistence of the exact Θ(ε^{-9}) dimensional scaling law for genuinely mixed reference states and randomized readers |

## Verification

```bash
python3 -B verify.py
```

The verifier validates `SHA256SUMS`, checks every `.lean` file for forbidden tokens, compiles all 846 modules in topological order with `lean --trust=0 -DwarningAsError=true`, and audits every flagship declaration in `Audit.lean` against standard axioms only. Set `LEAN`, `LEAN_PACKAGES`, or `WORKERS` as needed.
