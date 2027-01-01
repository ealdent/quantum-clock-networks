# A point split leaves the original polynomial domain

For the scalar-coupled torus model, fix the unit lapse, any admitted
interaction and any cosmological constant. The point-split normal
acts on every wave with values in the old polynomial space exactly
when periodic test functions cannot distinguish the two points.
This applies even if one allows a nonlinear map on waves.
The obstruction already occurs on the real wave
\((\operatorname{avg}\phi^2)^2\), at every sufficiently small
nonzero displacement. The coincident action is the original normal.

## Proof and scope

* `SplitLift` records each unordered kinetic contraction by an ordered
  label with the two orderings averaged at evaluation. Compressing
  these labels gives the original polynomial exactly by
  `relabel_liftH`. Evaluation without compression gives the point-split
  expression by `ev_liftH`.
* `SplitScalar` and `SplitScalarHessian` keep a chosen metric fixed while
  varying the scalar. Choose the lapse equal to that metric's volume
  density, which is one on the flat slice. The displaced pair of
  scalar-square densities is
  \(2\operatorname{avg}(\phi\,\tau_e\phi)\), where
  \((\tau_e f)(x)=f(x+e)\). Its scalar Hessian sends
  \(h\mapsto 2(\tau_e h+\tau_{-e}h)\).
  `weighted_hessian` in `SplitWeightsTest`, namespace
  `ADM.Quantum.Resonance` generalizes this to
  \(2(\tau_e(mh)+m\tau_{-e}h)\) with \(m=N/\sqrt{\det q}\)
  for a fixed arbitrary lapse.
* `SplitResonance` uses a real periodic function separating zero and
  \(e\). Subtract its value at zero and square it to obtain \(s\).
  The displaced Hessian applied to \(s^n\) remains positive at zero
  for every positive integer \(n\). Every finite-order local operator
  gives zero for large enough \(n\).
* `SplitObstruction` rules out all polynomials of integrated local
  densities. Equality would force the same Hessian, with its contact
  supported on the three translation graphs at \(0,e,-e\), to be
  the sum of an ordinary diagonal contact and a regular mixed term.
  `GraphContact.regular_zero` forces this regular graph contact to
  vanish, contradicting the scalar test above.
* `SplitDomainTest` isolates the displaced pair by subtracting the
  potential contribution and using the real part of a proposed wave
  output. The exact criteria are `same_domain_iff` and
  `same_endomorphism_iff`. The punctured-neighborhood statement
  is `no_same_domain_near`.

The result is compatible with pointwise convergence at coincidence.
It concerns preservation of one algebraic domain at nonzero separation.
It leaves open the use of a larger domain and alternative regulators.
