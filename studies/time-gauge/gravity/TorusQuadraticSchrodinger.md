# Strong evolution for the quadratic graviton Hamiltonian

Import `TorusQuadraticSchrodinger`, namespace
`ADM.Quantum.Osgood.Quadratic`. Fix any finite active set A. Write U(r,t)
for `propagate s c A r t` and H(t) for `Essential.hamiltonian s c A t`.
This is the self-adjoint closure previously constructed from the quadratic
Hamiltonian on particle-capped vectors. All spectator labels remain in the
Hilbert space.

For every initial vector in `regular`, the domain of one plus total particle
number, the curve \(u(t)=U(r,t)x\) is continuously differentiable and satisfies
\[
 u(t)\in D(H(t)),\qquad i\,u'(t)=H(t)u(t) .
\]
The public theorems are `regular_mem`, `propagate_mem`,
`propagate_derivative`, `propagate_schrodinger`, and `propagate_C1`.
The derivative is strong, in Hilbert norm. The graph operator takes neutral
regular vectors to neutral vectors. `physicalU_derivative`,
`physicalU_schrodinger`, and `physicalU_C1` state the corresponding results
in the neutral Hilbert space itself.

## Why the cutoff limit solves the equation

* On every bounded time interval the truncated Hamiltonian satisfies
  \(\|H_N(t)x\|\le C\|W_Nx\|\), with
  \(W_N=1+\min(N,\mathcal N)\) and \(\mathcal N\) total particle number.
  Both pair terms and both diagonal terms obey this bound. A regular input
  can be cut off in number with arbitrarily small error in all these norms.
  On the capped part the action stabilizes exactly. The resulting strong
  limit is uniform on compact time intervals. Testing against capped vectors
  identifies it with the existing self-adjoint graph.
* The source derivative of the bounded propagator is applied to a fixed
  vector. Local uniform convergence of that derivative yields
  \(\partial_r U(r,t)x=iU(r,t)H(r)x\). Reversing the short-time propagator
  and using strong continuity gives the final-time derivative.
* The number growth bound has prefactor tending to one over a shrinking
  time interval. Combined with continuity in each bounded number sector,
  it proves continuity in the number graph norm. The relative bound then
  gives continuity of \(H(t)u(t)\).
* `Schrodinger.solves` covers arbitrary Hilbert initial vectors via the weak
  equation tested on fixed regular vectors. `Schrodinger.Solves.unique`
  proves uniqueness on any open interval among norm-continuous curves
  satisfying that weak equation. Pair with a transported regular vector
  and differentiate the pairing to obtain a constant. `Schrodinger.unique`
  applies to competing strong solutions in the full instantaneous
  self-adjoint domains, without a number bound on the competitor.

These statements require a fixed finite A. They identify a common invariant
domain sufficient for strong solutions. They do not characterize all
instantaneous self-adjoint domains as the number domain or pass to an
infinite active set. The equation is for the quadratic dynamics.
