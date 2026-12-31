# Energy and frequency spread needed for the shear readout

Import `SliceHardyCostSpread` for all theorems, or `SliceHardyCost` for the generator bound. The namespace is `ADM.Slice.Hardy`.

Fix any `Launch` \(q\), put \(v=\mathtt{Readout.speed}>0\), and let \(P(t)=\mathtt{Family.probability}\;q\;(\mathtt{embed}\;x)\;t\) for a normalized Hardy vector \(x\). Only the two endpoint values enter the hypothesis

\[
 P(T/4)-P(-T/4)\ \ge\ \delta vT/2,\qquad \delta>0.
\]

For \(H\) the strong generator of the actual positive-frequency translation group, `rate_cost` proves on its domain
\[
 T\,\mathrm{Re}\langle x,Hx\rangle\ \ge\ \delta^2/256.
\]
All constants are independent of the launch and of the time window. The estimate uses the uniform cap \(|\mathtt{cut}\;T\;r|\le T\) and the Lipschitz bound \(4v\) on `Signal.value` to center the shear effect within \(4vT\) of a scalar. In differences of unit-vector expectations this scalar and the identity offset cancel. `rate_distance` consequently gives
\(\delta/16\le\|U_{T/4}x-z U_{-T/4}x\|\) for every \(|z|=1\).
`flow_speed_sq` bounds the square for \(z=1\) by \(T\,\mathrm{Re}\langle x,Hx\rangle\), using \(|e^{iu}-e^{iw}|\le\min(2,|u-w|)\). `flow_speed_moment` only requires the first spectral moment.

## Why the carrier alone cannot supply the rate

Take any real central frequency \(e\). Removing its phase at the two endpoints leaves the Fourier multiplier bounded by \(\min(2,T|\xi-e|/2)\). Write \(\rho(\xi)=|\widehat x(\xi)|^2\) in the project's frequency convention. `SliceHardyCostSpread` proves the following necessary conditions.

* `rate_cost_spread` gives \(T\int|\xi-e|\rho(\xi)\,d\xi\ge\delta^2/256\) whenever this moment is finite. Choosing zero gives the energy bound on the full finite-mean sector.
* `rate_cost_defect` gives \(T\|(H-e)x\|\ge\delta/8\) on the generator domain, in particular at the mean.
* `rate_cost_tail` gives \(\int_{|\xi-e|>\delta/(16T)}\rho(\xi)\,d\xi\ge 3\delta^2/4096\), with no differentiability or moment requirement.
* `rate_cost_radius` gives \(TW\ge\delta/8\) for spectral support of radius \(W\) around \(e\). `rate_cost_band` specializes to \(TN\ge\delta/8\) for the band \([1,2N+1]\) in `exists_band_rate`.

These are necessary estimates for the specified binary Born observable. They give no optimal constants or sufficiency of high energy. The argument uses the translation generator and makes no identification of its expectation with the gravitational energy of the classical launch.
