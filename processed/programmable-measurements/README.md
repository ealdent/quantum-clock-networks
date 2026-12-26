# Programmable Quantum Measurements — Lean 4.24.0 Formalization

Self-contained Lean 4.24.0 formalization of `studies/frontiers/PROGRAMMING.md`, establishing the exact program-dimension scaling for universal programmable quantum measurement devices across general projective measurement classes and all binary POVMs.

## Main Theorems (`Main.lean`)

| Theorem | Result | Reference |
|---|---|---|
| `ProgMeas.projective_scaling` | Exact scaling $D = \Theta(\delta^{-q/2})$ for rank-$(r_1,\dots,r_m)$ projective measurements on $\mathbb{C}^d$, where $q = d^2 - \sum_{j=1}^m r_j^2$ | `studies/frontiers/PROGRAMMING.md` |
| `ProgMeas.yoshida_soeda_murao_conjecture` | Exact scaling $D = \Theta(\delta^{-k(d-k)})$ for binary rank-$k$ projective measurements ($0 < k < d$) | Yoshida–Soeda–Murao (2024, arXiv:2401.10137, pp. 29–30) |
| `ProgMeas.perez_garcia_projective` | Exact scaling $D = \Theta(\delta^{-d(d-1)/2})$ for complete rank-1 projective measurements ($d \ge 2$) | Pérez-García (2006, quant-ph/0602084) |
| `ProgMeas.binary_povm_scaling` | Exact scaling $D = \Theta(\delta^{-\lfloor d^2/4\rfloor})$ for all binary POVMs on $\mathbb{C}^d$ ($d \ge 2$) | `studies/frontiers/PROGRAMMING.md` |

## Architecture

- `Basic.lean`: Density matrices (`IsState`), POVMs (`IsPOVM`), rank-`r` projective measurements (`IsProjMeas`), induced program POVM (`inducedPOVM`), total variation distance (`tvDist`), universal processors (`IsUniversalFor`), phase-kickback unitary `phaseUnitary`, and Stinespring dilation.
- `Dilation.lean`: Coherent `s`-query circuit model (`QueryCircuit`), telescoping query-error bound (`QueryCircuit.telescoping`), induced program POVM (`QueryCircuit.induced_program_povm`), and one-use Hilbert-space packing bound (`one_use_dimension_bound`: `(1/4) * |I| ≤ D` for `s`-query decoders).
- `LowerBound.lean`: Cayley chart parameterization `conjProj` of the flag manifold `U(d) / (U(r_1) × ... × U(r_m))`, exact finite-algebra 2nd-order unitary power error, elementary Bernoulli Hoeffding bound, coherent adaptive zoom-in circuit `adaptive_decoder_exists` using `O(2^L)` queries to distinguish `(2^{L-2})^q` projective measurements, and `universal_lower_bound` (`D ≥ c * δ^{-q/2}`).
- `UpperBound.lean`: Spectral functional calculus (`matFunc`), chart `chartU X = √(I + X²) + X`, exact zero-series 2nd-order Sylvester Taylor expansion (`chartU_taylor2`), explicit polar-decomposition local surjectivity (`local_chart_surjective`), compactness atlas cover (`projMeas_finite_atlas`), coordinatewise randomized rounding (`universal_upper_bound`: `D ≤ C * δ^{-q/2}`), spectral threshold convex decomposition (`binary_povm_convex_proj`), and `binary_povm_upper_bound` / `binary_povm_lower_bound`.
- `Main.lean`: Flagship theorem statements and `#print axioms` audit on all 8 core/flagship theorems.

## Verification

```bash
python3 -B verify.py
```

Checks all 5 Lean files with Lean 4.24.0 (`--trust=0 -DwarningAsError=true`), zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
