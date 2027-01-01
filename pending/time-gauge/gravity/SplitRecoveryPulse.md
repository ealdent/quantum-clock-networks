# Dynamics at the original time scale

Import `SplitRecoveryPulse` and open `ADM.SplitWick.Recovery`. Let Aⱼ act on polynomial tests inside a common Hilbert space. Assume a dense Gram-preserving realization J, convergence of unscaled matrix elements on fixed tests to a finite form, and sⱼ → +∞. The operators Bⱼ = Aⱼ/sⱼ satisfy `Moments` for V > 0. This means symmetry, convergence of matrix elements of Bⱼ² to those of V times the identity, and eventual boundedness of ‖Bⱼ²u‖ for each fixed test.

`Generates` requires strongly continuous unitary groups Uⱼ whose polynomial orbits have derivative −i(Aⱼ−eⱼ) at zero for arbitrary real scalars eⱼ. It makes no domain assumption about the observed states. Existence of these groups is a hypothesis.

* `Generates.no_unitary_limit` rules out weak convergence almost everywhere on any open interval to a unitary orbit, even on one fixed nonzero vector.
* `Generates.no_survival_limit` rules out convergence of just the return probability |⟨v,Uⱼ(t)v⟩|² to that of any such limiting group almost everywhere on (0,T), T > 0, for each fixed unit v.
* `Generates.no_projective_limit` rules out fidelity tending to one almost everywhere on any open interval with a continuous unit target. The initial unit vectors may vary with j. `Pulse.no_projective` only needs right continuity of one transition probability at one interior time.
* `Moments.survival_gap` gives δ,D > 0 for each fixed unit v. At every sufficiently large cutoff, every normalized weak solution, every real shift, and every moving interval of length at least D/sⱼ have mean 1−|⟨v,ψⱼ(t)⟩|² ≥ δ. `Generates.fast_survival_loss` gives a loss bounded away from zero before D/sⱼ.

## Two proofs

`Pulse` requires continuous solutions with the Schrödinger equation tested against polynomials. Integration gives the adjoint graph identity with residual i(ψⱼ(b)−ψⱼ(a)). For bounded orbits, every strongly convergent sequence of such integrals has zero limit by `forced_zero`. Dominated convergence and differentiation then force any continuous almost-everywhere strong orbit limit to vanish. This argument also allows complex shifts. `Pulse.separation` gives uniform separation from a prescribed nonzero mean on windows of length ≥ D/sⱼ whenever 2 sup ‖ψⱼ‖/D < √V ‖v‖.

For probabilities, choose a test u with nonzero overlap with v. Write p = Ju, q = J(Bⱼu), r = J(Bⱼ²u). Along a normalized pulse the time derivative of Im(⟨p,ψ⟩ conj⟨q,ψ⟩) equals sⱼ times

    R(ψ) = Re(⟨p,ψ⟩ conj⟨r,ψ⟩) − |⟨q,ψ⟩|².

All real scalar shifts cancel. R(v) tends to V|⟨p,v⟩|² > 0. Eventually R(v) ≥ m > 0 and the three norms are ≤ M. Projection onto the v line yields

    m²/2 ≤ m R(ψ) + (m² + 8M⁴)(1−|⟨v,ψ⟩|²).

Integrating bounds the current difference by 2M². One can take D = 1 + 8M²/m and δ = m²/(4(m²+8M⁴)). The result concerns loss over intervals and allows exceptional times. It leaves open weak limits that lose norm and requires separate moment estimates for a given regulator.
