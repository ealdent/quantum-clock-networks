# What a fixed detector sees under nonlinear vacuum evolution

**The detector has fixed Fourier support and fixed response.** It may
measure any bounded physical operation \(P\) supported on a finite set
\(A\) of gravitational wave pairs. Support means a bounded extension
commuting with all occupation matrix units in every other slot. The
states need not factor between selected waves and the rest, and
\(\|P\|\) need not be small. The model is the reduced torus vacuum
chart at the de Sitter center with matched wave widths, shear width
\(\rho\), and a fixed clock window \([-a,a]\).

Import [TorusQuadraticLocal](TorusQuadraticLocal.lean) and open
`ADM.Quantum.Osgood.Quadratic`. Write \(X_h(t)\) for the **nonlinear**
unitary `clockU` with Planck scale \(h\), and \(Z_A(r,t)\) for
`physicalU s c A r t`. For every compact set \(K\) of physical input
vectors, `local_limit` proves
\[
 \sup_{x\in K,\,|t|\le a}
 \left\|X_h(t)^* P X_h(t)x -
          Z_A(0,t)^* P Z_A(0,t)x\right\|\longrightarrow0 .
\]
This is a strong operator statement and includes every fixed vector.
For \(0\le P\le1\), taking the matrix element on a unit vector gives
convergence of its yes/no probability throughout the clock window.
The same detector is used at all scales and all readings. This differs
from the [known-time correction](TorusQuadraticTransitions.md), which
adapts the apparatus to a specified time. The limiting instrument still
acts on the joint translation-neutral Hilbert space.

## Which oscillator?

For each active pair \(i\), write \(k_i=(-4/c)e^{-s}|k_{\rm spatial}|\),
\(A_i=k_i(e^t+e^{-3t})/2\) and \(B_i=k_i(e^t-e^{-3t})/2\). The
dimensionless Hamiltonian has terms
\[
 A_i(t)(N_{i,+}+N_{i,-}+2)+
 B_i(t)(a_{i,+}^{\dagger}a_{i,-}^{\dagger}+a_{i,-}a_{i,+}).
\]
The constant two includes both anti-Wick shifts. The creation and
annihilation terms can mix different particle counts while preserving
the total momentum.

The [operator construction](TorusQuadraticCore.md) proves essential
self-adjointness on the particle core and a norm error of order
\(C_A h(n+4)^2\) for the clipped divided generator on the sector of at
most \(n\) particles. The [common-core theorem](TorusUnitaryCore.md)
then identifies the same unitary dynamics in two independent limits.

* The Galerkin operators with particle cutoff \(N\to\infty\) determine
  `propagate` on ambient Fock space, including the scalar phase. The
  two-time composition law, inverse, joint strong continuity and
  preservation of the neutral subspace hold for every real endpoint.
  Their restriction is `physicalU`.
* The active clipped propagators converge strongly to `propagate`,
  uniformly on the time window, as \(h\downarrow0\) (`clip_uniform`).
  This second approximation is independent of the choice of particle
  cutoff. The exact limiting operator contains no \(h,\rho\), clip
  function, reference state or nonlinear path.

## Restoring every other mode

Let \(S_h(t)\) be the full clipped quadratic spectator evolution. The
[nonlinear comparison](TorusQuadraticBridge.md), the
[disjoint splitting](TorusQuadraticSplit.md) and `clip_uniform` prove
\[
 d_h(x,t):=\|X_h(t)x-S_h(t)Z_A(0,t)x\|\longrightarrow0
\]
uniformly on compact input sets and the window (`hybrid_compact`).
`cancel` eliminates \(S_h\) from the Heisenberg action on \(P\).
The estimate `strong_transfer` is
\[
 \|X_h^*P X_h x-y\|\le
 \|Z_A^*P Z_A x-y\|+\|P\|\,d_h(x,t)+d_h(y,t).
\]
Choose \(y=Z_A^*PZ_A x\). These targets form a compact set by joint
strong continuity (`transport_image`). This eliminates the need for a
particle bound on the evolving states or a convergence assumption for
an inverse applied to a moving output.

The result is consistent with the
[global state obstruction](SliceWeylBare.md). It gives no spatial
localization from a finite Fourier selection. The conclusion is strong
on compact sets, and it leaves open limits with the active bandwidth
growing jointly with \(1/h\). No field outside the gravitational sector
is used. The chart clock and its origin remain inputs.
