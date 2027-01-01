# Calibration and measurement on two Einstein trajectories

Read with [the result and its assumptions](TorusMoving.md). Notation is local to each section.

## One finite measurement for time and a continuous readout

Import `TorusMovingMeasure`. All names below live in `ADM.Quantum.Motion.Moving.OneShot`.

`measure` uses a self-adjoint contraction \(A_h\) and normalized neutral states \(Y_{h,t}\) for \(h>0\), \(|t|\le T\), \(T\ge0\). Its dynamical input is the uniform limit
\[
  \sup_{|t|\le T}\|A_hY_{h,t}-f(t)Y_{h,t}\|\longrightarrow 0
  \qquad (h\downarrow0)
\]
for a continuous strictly increasing calibration \(f\) on that interval. It does not require a derivative bound.

The prescribed `Sample.measurement` uses \(n=\lfloor1/h\rfloor+1\), with \(n+1\) outcomes. Its table `report` assigns to bin \(k\) a time \(v\) minimizing \(|f(v)-(2k/n-1)|\) on the interval. `report_inside` guarantees that \(v\) stays in range. Any continuous \(g\) can then be evaluated at that same \(v\). Neither the measurement nor the table depends on \(g\), the tolerance, or the true time.

For fixed \(g\) and \(\eta>0\), `failure` is the probability of \(|v-t|\ge\eta\) or \(|g(v)-g(t)|\ge\eta\). `born` gives its exact sum of Born weights, and `failure_range` puts it in \([0,1]\). On the compact square of times, the zero set of \(|f(v)-f(t)|\) is the diagonal. Since the nearest-bin fit has \(|f(v)-f(t)|\le2|2k/n-1-f(t)|\), `decode_radius` gives a positive raw tolerance \(\delta\). For every \(n>0\), `failure_bound` yields
\[
  \delta^2\Pr(\mathrm{failure})\le
  \|A_hY_{h,t}-f(t)Y_{h,t}\|^2+1/n .
\]
`reliable` gives a fixed resolution threshold for a requested confidence and tolerance. `consistency` allows any diverging resolution schedule and even a continuous injective decreasing calibration. `measure` proves the POVM property and uniform convergence of the failure probability to zero for the prescribed schedule. Uniformity is in time for each fixed readout. The proof supplies no common rate over all continuous readouts and assumes the stated dynamical residual.

## A nonzero helical reference path in every window

`ADM.Quantum.Motion.Moving.helix_exists w hδ` supplies a kick \(0<|p|<\delta\)
and a positive observation time \(T\) for any given clipping window. It
returns the actual `TorusAtlas.Helix.Clock u p ε Y`, a `Segment` for the lift,
its `Speed` bound and an exact vacuum initial slice. The clock witness exposes
`kick_ne`, `spacetime`, `nonzero_mode`, `negative` and `intrinsic`. No uniform
positive lower bound on \(T\) as \(p\to0\) is asserted.

`Segment.speed_of_finite` takes a fixed finite set supporting the reference
Hamiltonian differential over the observation interval. Continuity on the
closed interval bounds the sum of the five shear magnitudes and the finite
weighted sum over that set. `helix_jet_zero` uses the full projected canonical
rate identities for the lifted solution. Both wave slopes vanish outside the
fundamental ray, so the two polarization sites suffice for `helix_speed`.
The restriction concerns the reference derivatives alone. The test data and
quantum dynamics retain every mode.

The kick bound is chosen smaller than both \(\delta\) and
\(a/(4(1+\|\mathrm{oscillation}\|))\). Strict initial smallness then gives
positive observation time by continuity.

## A signed detector for the helical gravitational clock

Use the unit-scale decoded position and momentum quadratures \(X,Y\) on the fundamental helix ray. Their dot product sums both real phases in each of the two polarizations. Write \(W\) for the unit-amplitude helix template in these stored coordinates and \(w=W\cdot W\). The embedding and the Fourier support theorem imply \(w>0\).

For a known nonzero launch momentum \(p\), the detector clips the following real number to \([-1,1]\):

\[
\frac{p\,(X\cdot Y)}
 {\max\{p^2 w/2,\sqrt{p^2 w\,(Y\cdot Y)}\}}.
\]

Only four complex labels enter the formula. Simultaneous rotations preserve both dot products. The positive denominator floor gives global continuity. Thus `Moving.signal` is a bounded physical detector invariant under all three translations, for arbitrary fixed canonical widths.

On canonical helix labels of amplitudes \(x,y\), the two vectors are \(x W,y W\). If \(p y>p^2/2\) and \(|x|\le1\), the detector returns \(x\) exactly. Both conditions hold near launch. This calibrates the sign using the initial momentum. The identity concerns the detector symbol on this family of labels. Quantum concentration, monotonic evolution, and extension beyond this neighborhood require separate arguments.

## Signed proper time on the helical Einstein trajectory

With log-scale displacement \(t\), lift the clock path to \(\gamma(t)=\operatorname{lift}(Y(t))\). The calibration `Moving.duration b Y` is the signed integral

\[
\tau(t)=\int_0^t |N_b(\gamma(r),0)|\,dr .
\]

The clock fixes the time orientation by increasing log scale. On its open solution interval, the lapse is spatially constant and the shift is zero. Gauge uniqueness makes this integral the same for any normalized gauge witness on this atlas. At every spatial point the coordinate observer is normal and \(\tau'=\sqrt{-g((1,0),(1,0))}\) for the metric of the same Einstein solution.

For \(t'\ge t\) in that interval,
\[
\frac{476}{125}(t'-t)\le |c|\,[\tau(t')-\tau(t)]\le\frac{524}{125}(t'-t).
\]
Thus the elapsed proper time is strictly increasing. Its initial rate is
\[
\tau'(0)=\frac{4}{\sqrt{c^2+\tfrac{16}{3}e^{-6s}p^2}}<\frac{4}{|c|}
\]
because the helical launch momentum is nonzero. The shift-free observers and the launch data specify the calibration.

`duration_global` supplies a continuous extension for reporting. Its values outside the verified interval have no claimed geometric meaning. This calculation converts the log-scale reading to duration for the chosen solution and observers. It does not identify proper time from an uncalibrated quantum state.

## A finite curvature signal on a moving stripe

Import `TorusMovingStripeSignal` and open `ADM.Quantum.Motion.Moving`. The observable `stripeSignal β ρ w S γ` uses the original `TorusAtlas.Stripe.sensor`, with a fixed finite set of sites \(S\) containing the two polarization sites in `Stripe.stripeSites`. It evaluates the moving label at a detector scale fixed to the launch scale \(s\).

For a smooth `Segment` of the reduced Hamiltonian system, `Segment.stripe_evaluation` proves that the detector reads the curvature functional on the projected position and momentum with scale set to \(s\). The inner chart bound makes the clipping map the identity on these inputs. The launch hypotheses are \(T>0\), \(\gamma(0)=\mathrm{Stripe.data}(s,H,p)\) and \(|p|\le1/40000\), with atlas branch \(c=-4H\). The projection keeps the initial data. The full Hamilton equations and uniqueness of the transverse traceless Fourier coefficients fix the projected position velocity to `Stripe.rate p`. The derivative of the curvature reading is independent of the momentum velocity at this point.

`Segment.stripe_launch` therefore gives
\[
 b(0)=0,\qquad b'(0)=H^2 e^s \frac{6}{6+p^2/2}\,p^2.
\]
For \(p\ne0\) the derivative is positive. `Segment.stripe_smooth` gives \(C^2\) regularity at launch, so `Segment.stripe_signal` gives continuity and strict increase on some closed \([-R,R]\) with \(0<R\le T\). `Segment.stripe_scaled` permits any positive constant normalization. No assumption restricts the subsequent trajectory to these finite modes.

This is a classical calibration conditional on a smooth segment. It supplies neither a segment existence theorem nor a lower bound on its calibration interval uniform as \(p\to0\). The quantum propagation and probability estimates are separate.
