# Wave pressure drives homogeneous torus shear

At a fixed admissible background log scale \(r\), take zero TT shape, zero homogeneous momentum and a single real TT wave of comoving momentum amplitude \(a\). Write \(k\ne0\) for its lattice vector and \(\theta=I-3kk^T/|k|^2\). The enlarged chart includes five homogeneous trace-free metric coordinates and their momenta. Its canonical evolution gives

\[
 \lim_{a\to0}\frac{\dot p_{\theta}(0)}{a^2}=\frac{8}{c}e^{-3r},
 \qquad
 \lim_{a\to0}\frac{\dot R_{\theta}(0)}{a^2}=\frac{8}{c}e^{-5r}.
\]

Here \(c\ne0\) labels the branch. Time is elapsed log scale. The dot is a derivative in time at the initial datum, and the limit is in wave amplitude. The canonical component \(p_\theta\) is the pairing of the homogeneous momentum with the coordinates of \(\theta\). The ADM reading
\(R_\theta=\langle\theta,\pi-c\,\delta V/\delta q\rangle\)
uses the spatially averaged pairing with the shifted momentum. It equals \(e^{-2(r+t)}p_\theta\) and initially vanishes. The shear test has the stated normalization, without a further unit-norm rescaling.

## Derivation

* `Chart.cubic_limit` proves the radial cubic coefficient on the joint nonlinear chart. The tangent of the momentum correction vanishes by the linearized constraints and TT orthogonality. The next correction pairs to zero with the incoming TT momentum.
* `Response.mixed_from_rays` recovers a transverse derivative from four radial expansions of a C³ function. Subtracting equal-shape rays with and without momentum cancels curvature. Centering in the metric displacement cancels the common quadratic energy. Three mean-value estimates bound the residual by \(o(a^3)\) using continuity of the third directional derivative.
* `Chart.shear_gradient` gives the result for any homogeneous TT test \(A\) and any TT momentum field \(K\) in the enlarged coordinate space. At \((r,0,aK)\), \(D_A H/a^2\) tends to \(2 e^{-3r}\operatorname{avg}(A:K^2)\). For a unit wave, \(\theta K=K\) and \(\operatorname{avg}(K:K)=1\).
* `Response.canonicalField_pair` checks both blocks of Hamilton's equations. The pullback in `Chart.canonical` fixes \(\kappa=1/\mathrm{hubble}(c)=-4/c\), so the momentum equation is \(\dot p=-\kappa\,D_xH\). `wave_restriction` recovers the original wave velocity on the embedded chart.

## Evolution and scope

The remaining results are in `ADM.Quantum.TorusModuli.Response`. Import `TorusResponse`.

* `trajectory_exists` supplies actual local trajectories on a common open time interval for sufficiently small amplitudes. The initial-value problem is unique as a germ. The three translation charges stay constant, so neutral initial data reconstruct exact vacuum ADM constraint data at every time in that interval.
* `immediate_departure` proves \(cR_\theta(t)/t>0\) for every sufficiently small nonzero amplitude and then every sufficiently small nonzero time, on either side of zero. The time neighborhood may depend on amplitude. `departure_mod_translations` excludes even equality of the shifted momentum with any translate of any finite wave-only chart datum on the same branch.
* At \(r=0\), `initial_agreement` proves that the canonical reading derivative minus the ADM shear force is \(o(a^2)\). This covers the unperturbed lapse \(-4/c\) with arbitrary shift. It also covers every amplitude-dependent lapse and shift whose metric velocity matches **some** unit-log-speed tangent of the enlarged chart. The lapse estimate uses transversality and permits homogeneous components. No matching lapse is assumed to exist in the first case.

This is a local classical calculation. Constraint preservation and leading agreement in this one projected momentum equation leave the other ADM evolution equations open. There is no claim of an exact invariant finite truncation, of invariance under all spatial diffeomorphisms, or of quantization.

## Lean dependency order

After `TorusModuli`, `LatticeChartExpansion`, `LatticeShearMode`, `LatticeChartFlowODE` and `LatticeGaugeForce`, build the modules with prefix `TorusResponse` in order of suffix
`Stencil`, `Ray`, `Expansion`, `Pressure`, `Field`, `Reading`, `Noether`, `Evolution`, `Escape`, `Gauge`, then the unsuffixed module. All were individually checked with Lean 4.24.0, two threads, trust level zero and warnings as errors. The public results use only `propext`, `Classical.choice` and `Quot.sound`.
