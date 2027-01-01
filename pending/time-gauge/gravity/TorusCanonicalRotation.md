# The signed free rotation and the neutral reference

Use `ADM.Quantum.Osgood.Quadratic.Canonical`. Import `TorusCanonicalRotation` for the canonical transformation, or `TorusCanonicalRotationBridge` for the carrier, convergence and supported transition results.

## Full Hilbert space and signs

For any real family θ on sites, `rotate θ` multiplies the occupation μ by exp(−i energy(θ,μ)), with a contribution θᵢ from each particle of either sign at i. All five shear labels contribute zero. The vacuum phase is one. The inverse uses the negative occupation phase. `rotate_admissible` preserves the total-number domain in both directions and the neutral subspace in both directions. `rotate_row` gives the lower coefficient exp(−iθᵢ), zero mixing and the conjugate creation coefficient. `rotate_shear` and `rotate_zero` give the unchanged slots. These statements hold on the actual infinite Fock space without an occupation cutoff.

For initial log-scale s, branch constant c and elapsed log time t, the conformal duration in these conventions is

    τ = elapsed s c t = (−4/c) exp(−s) (1−exp(−t)).

`wave s c t i` is exactly `Pair.waveAngle (Pair.gain s c i) t`, hence site frequency times τ. The algebraic formula uses Lean's total division. Its physical application assumes c ≠ 0. On the expanding branch c < 0, τ increases with t. `rotate_wave` identifies the resulting rotation on every radiative vector with the actual free Weyl flow at τ via `toAmbient`. `rotate_wave_basis` and `rotate_wave_ket` give the same answer with the angle set to zero outside A whenever the signed occupation lies inside A.

## Exact carriers and the order of approximations

For any reserve J, `encoded J R μ` is the signed-slot multiset uniquely corresponding to the encoded momentum multiset. `occupation J R μ` gives its ambient occupation, and `sites J R μ` the sites needed to include it. `occupation_charge`, `occupation_count`, `occupation_inside` and `physical_ket` prove the zero charge, payload plus reserve particle count, active support and equality to the actual physical ket. For the six-mode plan the extra count is six and the reference energy is 6R.

`rotate_physical` identifies the full rotation multiplied by exp(+i fee(R) τ) with the encoded relative evolution. `rotate_carrier_free` and `six_ket` give exact finite-set versions. For arbitrary input vectors on any compact set and bounded log times, `carrier_compact` and `six_compact` give norm approximation to the re-encoded free flow. First choose R sufficiently large. For that R, all sufficiently large finite sets A work, uniformly over the chosen inputs and times. The proof uses `only_compact`, which approximates a rotation by its finite-site truncation uniformly in the entire phase family.

## A measurable relative phase

`carrier_replace` realizes the transition from one neutral encoded ket to another by the supported matrix unit of `TorusQuadraticLetters`. The two kets use the same reserve level. If U acts by the free finite rotation up to any common scalar and L is this transition from ν to μ, `carrier_exact` gives

    L U x = exp(+i (relative(R,μ) − relative(R,ν)) τ) U L x.

The common scalar and the carrier fee cancel. The proof uses coefficients including all spectators. For isometric U, `carrier_comparison` replaces the relative energies by the two unencoded radiative energies with error at most ε times the input norm, uniformly in the bounded time interval and in all A containing the two encoded occupations, for sufficiently large R. This gives an operator estimate for the changing family of supported transitions. No uniform estimate over all payloads or claim of an undressed Fock-space limit is used. Identifying an independently calibrated interacting evolution with U requires the separate dynamical comparison.
