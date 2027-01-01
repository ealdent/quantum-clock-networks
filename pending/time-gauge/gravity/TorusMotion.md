# One shear reading on a moving vacuum spacetime

For any center log scale \(s\) and either nonzero sign of \(c\), there is one small window in which each of the five shear directions can serve as a clock. Choose an arbitrarily small **nonzero** momentum in one direction, launch from the round metric, and observe the state at an unknown log-scale displacement \(t\) on a closed interval \([-T,T]\) of positive length. A single measurement with finitely many outcomes estimates both \(t\) and the signed proper time from the launch slice. The classical geometry has nonzero tidal curvature relative to de Sitter. The physical quantum evolution includes all wave modes.

Import `TorusMotionClock` and open `ADM.Quantum.Motion`. The construction and probability limit are in `einstein_readout`. The geometric content of its witness `q : Launch u a j p T ε γ` is in `q.geometry` and `q.distance`.

## The probability statement

One may use the explicitly constructed normalized packet, or **any** family localized at the same initial label in the sense of `AntiWick.Infinite.Packet.Localized`. Fix the launch and widths. Write \(h\) for the semiclassical parameter. Measure the binomial POVM of a normalized bounded shear observable. For outcome \(k\) from 0 to \(n\), use the precomputed nearest calibrated reading
\[
 y_k=\operatorname{report}(k)\in[-T,T],\qquad
 \tau_k = \operatorname{clockValue}(\gamma(y_k),0)
           -\operatorname{clockValue}(\gamma(0),0).
\]
The table does not depend on the unknown observation epoch or on a choice of lapse and shift. The epoch appears in the evolution and in the scoring rule. By `Launch.consistent`, for every \(\eta>0\) and every \(n(h)\to\infty\),
\[
 \sup_{|t|\le T,\,b}
 \Pr\!\left(\max\{|y_k-t|,|\tau_k-\tau_b(t)|\}\ge\eta\right)
 \longrightarrow0,\qquad
 \tau_b(t)=\int_0^t |N_b(r)|\,dr .
\]
Here \(b\) ranges over the atlas gauges. `misses_born` identifies the event as the sum of outcome probabilities. `Launch.finite` permits choosing **one fixed** \(n\) for a given accuracy and failure target before taking \(h\) small. The schedule in `einstein_readout` has \(\lfloor1/h\rfloor+2\) outcomes.

By [the homogeneous construction](TorusHomogeneous.md) and [its curvature check](TorusRicci.md), \(\mathrm{Ric}=(3c^2/16)g\) on this segment. The reading equals the proper time integral in every gauge. Between ordered epochs its increment is the greatest duration over the timelike curves in `durations`. `Launch.calibration` bounds the proper-time error by \(524/(125|c|)\) times the log-scale error. This is why both readouts can be scored on the same event.


## Why the waves do not invalidate this limit

In comparing any nearby chart data \(d\) to \(d_0=\mathrm{low}(d)\), keep the scale and the five shear pairs fixed and erase only the wave modes. Define
\[
 R=H(d)-H(d_0),\quad X=q-q_0,\quad B=P-P_0,\quad
 Y=\|X\|_{H^2}+\|V\|_2 .
\]
\(V\) is the free comoving wave momentum. \(B\) also includes the change in the solution of the constraints. Losing control of its trace would invalidate a positive energy argument.

* [The exact subtraction](TorusMotionIdentity.md) uses the scalar constraint to remove the mean trace. [Divergence](TorusMotionDivergence.md) keeps the global translation term for charged competitors. [Curvature](TorusMotionCurvature.md), [Taylor remainders](TorusMotionTaylor.md) and [mixed terms](TorusMotionBend.md) bound the metric errors in [normalized spatial norms](TorusMotionNorm.md).
* [A trace correction](TorusMotionGauge.md) gives an approximate scalar potential for each comparison. Its Hessian contribution can be large. Integration by parts controls its energy through the divergence and the gradient of the potential. [Absorption](TorusMotionAbsorb.md) and `positive` give \(R\ge0\), \(\|\partial X\|_2\lesssim\sqrt R\) and \(|\langle F:B\rangle|\lesssim\|F\|_{H^1}\sqrt R\). [Individual Fourier bounds](TorusMotionSlots.md) follow.
* [The complementary part](TorusMotionComplement.md) and [the strong estimates](TorusMotionStrong.md) control \(B\) and its change when the shear or scale varies with \(X,V\) fixed. For a step of size \(\delta\) [the kinetic comparison](TorusMotionKinetic.md) reuses the scalar potential but updates the inverse metric. `secant` proves \(|\Delta R|\lesssim\delta Y(\sqrt R+\delta Y)\). Thus `derivative` gives the bound \(\sqrt R\,Y\) up to a constant, including at \(R=0\).

* Add the squared distance of all ten shear coordinates from the reference to form \(E\). [The Fourier tail bound](TorusMotionTail.md) and the constraint estimates cost one logarithm. `small_windows` supplies the hypotheses of [the transport proof](TorusMotionFlow.md) on every sufficiently small window. Wave contributions to the cost bracket cancel mode by mode, even when clipped. The full transport error is bounded by a constant times \(E\log(D/E)\), extended by zero at zero. This permits the Osgood propagation argument.

`Segment.propagation` gives the quantum result. Because the reference has no nonzero spatial Fourier component, its translation orbit is a point. `Segment.husimi` gives uniform convergence for each bounded continuous test of the raw labels.

## Scope

The solution is vacuum Bianchi I with positive cosmological constant. Its shear evolves and its spatial slices are flat. No material clock is introduced. The launch, branch, model and short monotonic calibration interval are known. The result concerns a specific bounded continuation of the local Hamiltonian and gives no effective threshold on \(h\). It neither removes that continuation nor establishes propagation at arbitrary spatially varying data. Recovering a duration on a reduced branch leaves the choice of that branch and the existence of a preferred time for all quantum spacetimes open.
