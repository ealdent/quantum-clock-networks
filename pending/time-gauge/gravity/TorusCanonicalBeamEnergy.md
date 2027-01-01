# Free radiative cost of the two-mode clock

The results live in `ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum`.
Import `TorusCanonicalBeamEnergy` for the complete statement or
`TorusCanonicalBeamEnergyDomain` for the moment and domain results alone.

Write \(H\) for the positive generator of `Fock.flow`, \(N\) for particle
count and \(x_R\) for `S.beam R`. For every real \(R\), `Scan.beam_domain`
puts the actual displaced vacuum in the strong domain of \(H\).
The bundled vector is `S.beamVector R`. The exact formulas from
`Scan.beam_energy`, `Scan.beam_second` and `Scan.beam_particles` give

\[
\langle H\rangle=\frac{1+\sqrt 2}{9}R^2,\qquad
\|Hx_R\|^2=\langle H\rangle^2+\frac{R^2}{3},\qquad
\langle N\rangle=\frac{2R^2}{9},\qquad
\langle N^2\rangle=\langle N\rangle^2+\frac{2R^2}{9}.
\]

**Proof.** `Displacement.annihilate` commutes a lowering operator through
finite powers of the driving field, then evaluates the convergent pulse
series one coefficient at a time. This avoids passing an unbounded operator
through a Hilbert-space limit. For occupation weights \(p_\mu\) the resulting
recursion is
\[
(\mu_k+1)p_{\mu+e_k}=R^2|a_k|^2p_\mu .
\]
Only the two driven modes, at frequencies \(1,\sqrt2\), have nonzero
amplitude \(a_k=-i/3\). Reindexing the weighted sums proves the first two
moments for any additive observable with these two mode increments
(`Scan.beam_moments`). Independently, `Displacement.domain_iff` identifies
the strong domain with finiteness of the second spectral moment. For the
reverse direction the diagonal energy coefficients define an actual
radiative vector and maximality of the group generator identifies its graph.

**One-system schedule.** `Scan.beam_scaled_iff` shows that
\(\hbar\langle H\rangle\to0\) exactly when \(\hbar R^2\to0\).
If also \(\hbar\to0\), then \(\hbar Hx_R\to0\) in norm by
`Scan.beam_scaled_strong`. The displacement prescribed in
`TorusCanonicalDisplaced` is \(R=(n+1)^2\). The criterion is therefore
\(\hbar(n+1)^4\to0\) by `Scan.displacement_scaled_iff`.
Given the measurement schedule's `Fires` hypothesis, `ArrayClock.beam_schedule`
selects a single diverging count that achieves both eventual `Resolved` and
vanishing scaled free energy. It uses `displacement_schedule` to impose
\(\hbar(n+1)^4<1/(n+1)\) alongside the fixed-count requirements.
No uniform rate of growth is asserted.

The unscaled mean energy and particle count both grow quartically in the
intervention count. The estimate concerns the input beam in radiative Fock
space. Carrier preparation, apparatus costs, state updates and the nonlinear
gravitational Hamiltonian are outside this energy calculation.
