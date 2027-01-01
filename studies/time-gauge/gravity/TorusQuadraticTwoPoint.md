# Two arbitrary clock readings

In `ADM.Quantum.Osgood.Quadratic.TwoPoint` let \(X_h(t)\) be the actual
nonlinear neutral-space clock unitary in a matched frame at Planck parameter
\(h\), and \(X_h(r,t)=X_h(t)X_h(r)^*\). For every admissible window \(w\)
and fixed homogeneous width \(\rho\), `uniform_limit` proves

\[
 \sup_{P\in J,\ x\in K,\ |r|,|t|\le a}
 \|X_h(r,t)^*P X_h(r,t)x-\alpha_{r,t}(P)x\|\longrightarrow 0
 \qquad (h\downarrow0).
\]

Here \(K\) is compact in the physical Hilbert space, \(J\) is norm compact
in `completed`, and \(\alpha\) is `closedDynamics`. The proof gives a common
threshold over all matched frames, in either time order. `closed_limit` is
the single-probe case. `local_limit` identifies the limit for a supported
operator directly with `transport` on its finite region.

## The comparison starts at the requested launch

Strong convergence from zero gives no uniform control on the vectors
\(X_h(r)^*x\). Instead `path_comparison` bounds the change in the overlap
from the common value at \(r\). `launch_square` compares second moments on
the **same** input at \(r\) and zero at a cost of \(\exp(8a)\). The shifted
Gronwall estimate propagates the required first and second moment bounds
through the interval. The comparison uses the clipped quadratic reference,
an auxiliary cutoff and the generator difference estimate.

For norm at most one and total occupation bounded by \(N\) at launch,
`particle_rate` bounds the 36th power of the state error against the
clipped quadratic evolution by
\(C h[L(L^3+N)]^{19}\), \(L=-2\log h\ge1\). `all_particles` allows the
cap to grow when that bound tends to zero. Density and unitarity then give
`strong_compact`.

## Passage to observables

The clipped quadratic propagator splits into commuting active and spectator
evolutions for both endpoints. Replace the active part alone by its
untruncated finite-mode limit. The spectator cancels exactly in each
supported Heisenberg test. Uniform strong convergence applies on the union
of the compact input set and its compact family of **limiting** transported
outputs. In `probe_bound` the change in error under \(P\mapsto Q\) costs
at most \(2\|P-Q\|\|x\|\). Density and a finite net in the probe algebra
finish the proof.

This is strong convergence on compact sets of vectors. It gives neither
operator norm convergence on the Hilbert unit ball nor a single infinite
Fock-space unitary implementing the limiting algebra action.
