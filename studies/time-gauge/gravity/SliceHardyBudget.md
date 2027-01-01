# Positive-frequency clock budgets

Import `SliceHardyBudget`. All names below are in `ADM.Slice.Hardy`. This extends
`SliceHardyRate` using `SliceHardyEnergyApprox`, `SliceHardyCostSpread`,
`SliceStoneWeak` and `GowdyWeylLower`.

## One template at all durations

Write \(H\) for `GroupLaw.energy flow`, \(q\) for a homogeneous Einstein launch,
\(v>0\) for its `Readout.speed`, and \(P_x(t)\) for the probability
`Family.probability q (embed x) t`. The project uses angular frequency, with the
translation flow acting by \(e^{-it\omega}\). Here \(T\) is the duration parameter
of the launch. The two extreme readings on its inner window are \(T/2\) apart.

`budget` proves that for each allowed fractional rate loss \(\delta>0\) there
exists a finite \(B>1\) independent of all launch data. For every \(T>0\) there
is one unit state \(x_T\) in the strong generator domain. It satisfies
\[
 \operatorname{supp}\widehat{x_T}\subset[1/T,B/T],\qquad
 1/T<\langle H\rangle_{x_T}<B/T,\qquad
 \|H x_T\|\le B/T.
\]
Support here means vanishing almost everywhere outside the displayed band.
It persists under arbitrary translations. `Tracks δ T x` expresses the
following estimate simultaneously for all launches of that duration and all
times \(-T/4\le r\le t\le T/4\),
\[
 P_x(t)-P_x(r)\ \ge\ (1-\delta)v(t-r).
\]
The state works for all these launches. The binary shear effect remains the
one associated with the given launch.

`exact_budget` gives more for \(0<\delta<1\). It supplies a single normalized
template \(\xi\) with \(B=2N+1\), \(N\) a finite integer, and
\(x_T=D_T\xi\) with \(D_T f(r)=T^{-1/2} f(r/T)\). If \(\mu\) and \(\sigma\)
are its mean energy and energy standard deviation, then
\[
 1<\mu<B,\qquad (1-\delta)/8\le\sigma<N,\qquad
 \sigma^2<(\mu-1)(B-\mu).
\]
The mean and standard deviation at duration \(T\) are exactly \(\mu/T\) and
\(\sigma/T\). `orbit_budget` proves their conservation. `template_spread` uses
one actual launch from `Family.examples`. It does not assume that a launch
exists for every duration.

## What makes the bound uniform

* `dilate_fourier` uses the Weyl relation and Schur uniqueness. The Fourier
  transform of \(D_T f\) equals \(D_{1/T}\widehat f\) up to one common phase.
  `resize_band` moves both spectral edges by \(1/T\).
* `dilate_conjugate` pulls back every scalar multiplication observable through
  dilation without increasing its norm. A unit reference packet supported on
  \([-1/8,1/8]\) therefore needs only one finite-band approximation from
  `exists_band`, with tolerance \(\delta/\mathtt{rateFactor}\). Applied to the
  increment operator, this costs at most \(\delta v(t-r)\), even at
  arbitrarily short separations. The positive-frequency approximation need
  not itself be compactly supported in time.
* `resize_flow` and `rescaled_energy` establish exact covariance on the strong
  domain. `spectral_graph` and `spectral_domain` identify that domain precisely
  by \(\omega\widehat x\in L^2\), via maximality of the adjoint graph. Every
  `InBand N x` yields `h.mem_domain` and `h.expectation hn`, with strict
  endpoint inequalities for unit \(x\). `band_energy` and `band_norm` prove
  invariance and the corresponding generator norm bound.

## A restriction involving both spectral edges

For any unit input with Fourier support in \([l,h]\), `band_variance` proves
\(\sigma^2<(\mu-l)(h-\mu)\). The integral of
\((\omega-l)(h-\omega)|\widehat x(\omega)|^2\) is strictly positive because
the endpoints have zero Lebesgue measure. Combining this with the existing
`rate_cost_defect` gives `edge_cost`. If just the two endpoint probabilities
differ by at least \(d v T/2\) in the forward direction, \(d>0\), then
\[
 (d/8)^2 < T^2(\mu-l)(h-\mu),\qquad d/4<T(h-l).
\]
`tracking_cost` also gives \(T\mu\ge(1-\delta)^2/256\) and
\(T\sigma\ge(1-\delta)/8\) for any unit state in the generator domain satisfying
the rate condition for an actual launch. Thus the inverse-duration scaling at
fixed positive target fraction is necessary as well as sufficient.

The construction is existential in the tolerance, with no optimal numerical
constant or uniform cutoff as \(\delta\to0\) claimed. The energy here generates
translations of the prescribed history model. Identifying it with a
gravitational Hamiltonian would require additional physics. The result controls
Born probabilities, without single-shot time estimation assumptions.
