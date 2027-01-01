# A classically quiet 24-pair probe

Fix a reduced Einstein chart, its clipping window of radius \(a\) about
log scale \(s\), and the homogeneous width \(\rho\). For any matched wave
frame, launch a unit neutral state \(y\) at offset \(x\) and read it at
offset \(t\), with \(|x|,|t|\le a\). The state is `Edge.travel`. Its
Husimi law uses labels \(\sqrt h\,z\) on the full countable product.

## Uniform control

Suppose each mode's mean occupation is at most \(N\) at launch and
\((N+1)^8 h^{1/16}\le1\). The input, \(N\), frame, and offsets may all
vary with \(h\). Finite support and a bound on *total* occupation are
unnecessary for these conclusions.

* `quiet_energy` bounds the expected clipped energy meter by
  \(C h^{571/640}\) throughout the window. Indeed the input factor
  \((N+1) h^{9/10}\) is at most \(h^{9/10-1/128}\).
* `quiet_separation` uses the existing orbit minimum for the vacuum.
  A sufficiently small value of the meter forces the raw scaled labels
  into any fixed neighborhood \(U\) of zero. A translation acts by
  phases that preserve every coordinate norm, so the orbit estimate
  suffices before averaging over translations.
* `quiet_mass` gives \(\Pr(V)\le C_U h^{571/640}\) for every measurable
  \(V\) disjoint from \(U\). The set \(V\) may depend on resolution.
  `quiet_controls` and `quiet_localized` connect to the existing packet
  API. `quiet_husimi` gives convergence to \(f(0)\) for every bounded
  measurable real \(f\) continuous at zero, including functions that
  break translation symmetry. `quiet_strong` gives convergence in vector
  norm of each fixed physical anti-Wick detector to its scalar value
  on this family.

## Preparation cost and endpoint information

The actual input uses 24 paired sites, all with \(|k|\le4\). Each of
the two signed modes per site has occupation at most \(N\) on every
supported occupation \(\mu\). For every affordable \(N\), `input_caps`
gives the hard bounds
\[
 h\,\#\mu\le48h^{127/128},\qquad
 h\sum_{i\in\mu}|k_i|\le192h^{127/128}.
\]
The second sum includes multiplicities. `input_mean_cost` controls the
expected occupation budget, and `input_cost_vanishes` specializes to
the actual `cap h`. These are launch costs. The meter and Husimi
estimates also hold after evolution.

`quiet_endpoints` combines `quiet_input` with `ordered_endpoints` on the
same family of states. Each fixed classical test converges to its value
at zero while the resolution-dependent 24-pair observation recovers the
signed scale parameter and both ordered offsets with vanishing risk on
compact true sets off the diagonal. The calibration set is compact,
contains the true set, and omits zero signed scale. This compares two
properties of the same state. It makes no joint-measurability claim for
the classical tests and the phase detector.

The convergence uses the product topology. It gives no bound on a
resolution-dependent magnification of the raw coordinates, on total
variation distance from a point mass, or on the cost of building and
operating the measurement apparatus. The result assumes the specified
clipped dynamics and matched widths.
