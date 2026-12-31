# Removing the active clips on bounded particle sectors

The namespace is `ADM.Quantum.Osgood.Quadratic`. Import `TorusQuadraticCore` for the error estimate and bounded truncations, or `TorusQuadraticCoreOperator` for the self-adjoint fixed-time Hamiltonian as well.

Fix a finite set A of wave pairs. No shear or spectator term is included in this active part. Let h be the frame's Planck parameter, and take the matched width at every site. For site i, put k = (−4/c) exp(−s) Kᵢ, aᵢ = k(exp t + exp(−3t))/2 and bᵢ = k(exp t − exp(−3t))/2. The active generator after division by h tends on the particle core to the sum of

    aᵢ (Nᵢ₊ + Nᵢ₋ + 2I) + bᵢ (aᵢ₊† aᵢ₋† + aᵢ₋ aᵢ₊).

Here the operators carrying a sign subscript denote traveling-mode ladders. Each creator multiplies the Gaussian analysis transform by the conjugate of its label. The two extra identity terms are fixed by anti-Wick ordering. In particular `core_vacuum` gives the sum of 2aᵢ even at particle cutoff zero. No time-dependent phase is discarded.

## Norm estimate

`core s c A N t` is the particle-truncated operator on full Fock space, zero on levels above N. Its shifts change total occupation by 0 or ±2 and preserve the translation charge. The coefficient formulas are `countPlus_apply`, `link_cons`, `link_adjoint`, `block_coeff`, and `core_coeff`. Theorems `core_sa`, `core_cap`, `core_neutral`, `core_stable`, `core_continuous`, and `core_bound` prove self-adjointness, support, neutrality, exact agreement above the outgoing cutoff, global norm continuity in time and the bound C(A,s,c,a)(N+1) on |t| ≤ a.

For any chart window w and width ρ, `core_error w ρ A` gives a common positive constant C for every matched frame, all |t| ≤ a, n+2 ≤ N, and any particle-capped vector x of degree at most n,

    ‖h⁻¹ (active β ρ w A 0 t).op x − core s c A N t x‖ ≤ C h (n+4)² ‖x‖.

There is no restriction on the number of spatial modes in the support of x. At a fixed positive clip radius d, the square error vanishes through radius d/2 and is at most 4r⁴/d² globally. This gives the pointwise fourth-power estimate `active_error`. The finite active set matters because radii shrink with frequency. The exact Gaussian matrix formula `core_form` and the iterated-creation bound `cap_power` integrate the estimate against any capped bra. Density gives the norm bound. The explicit price is in `core_error_at`, and `Essential.uniform_error` gives the corresponding uniform small-h statement for the unbounded operator itself.

## Domain

At each t, `Essential.Weak` is the weak adjoint graph tested against all particle-capped inputs. In `Essential.flux`, the failure of symmetry at an occupation cutoff is a current between the two adjacent two-level shells. The squared shell norms are summable, and the truncated operator norms grow at most linearly. A nonzero limiting current would give a harmonic lower bound on a summable sequence. Thus the weak graph itself is symmetric. `Essential.hamiltonian` packages the dense symmetric maximal graph in `ADM.Slice.Hamiltonian`. Taking the orthogonal complement twice in the Hilbert direct sum proves `Essential.selfadjoint_closure`, so the particle core is essentially self-adjoint. For c ≠ 0 and nonempty A, `Essential.hamiltonian_unbounded` gives unbounded growth even on neutral occupation kets.

These are fixed-time operator and common-core statements. Constructing a time-dependent propagator and removing the truncations on evolved states require additional estimates. The constants here are for fixed A, and the proof supplies no uniform removal of all spatial clips.
