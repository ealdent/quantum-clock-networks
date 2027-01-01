# A relational prediction from one state

**If the displayed geometric clock reads \(s\), how likely is this scalar detector to fire?** In the conditional theory the answer for one normalized preparation is
\[
 \Pr(+\mid T=s)=\frac{1+\cos(ms)}{2}.
\]
The same detector fires with certainty at zero and with probability zero at \(\pi/m\). Both readings exist as genuine metric configurations in the chart. The measurement is a projection preserving the two limiting constraints. No preferred coordinate time or classical switching trajectory occurs in the probability.

## Assumptions

Take the [large-volume branch](Expanding.md) with shifted frequency \(m>0\) and rate \(\lambda=-3c/8\ne0\). Use a reference half-density \(u(q)>0\) whose infinitesimal derivative vanishes under the leading drift \(\dot q=-cNq/2\) and equals \(L_Y^{1/2}u\) for every spatial shift \(Y\). The drift changes \(\sigma\) at rate \(\lambda N\sigma\). Then
\(T=\lambda^{-1}\log(\sigma/u)\) advances at rate \(N\) and transforms as a scalar.

[ShapeTime](ShapeTime.md) constructs such a reference from a curvature invariant where it is everywhere nonzero. This is an open condition with explicit examples and excludes flat metrics. Every smooth time profile is realized on each such conformal orbit. [ExpandingGeometry](ExpandingGeometry.lean) checks the reference conditions and identifies \(T\) with the elapsed profile of the [conditional equation](ExpandingProfile.md). A change of reference changes what the reading means.

## The states and the measurement

Let \(|0\rangle\) be the Gaussian vacuum and \(e_u\) the one-particle field smeared with \(u\), divided by its norm \(\sqrt{I[u^2]}\). Set
\[
 e(q)=W(u(q),\sigma(q))e_{u(q)},\qquad
 b_t(q)=|0\rangle+e^{imt}e(q).
\]
[ExpandingJoint](ExpandingJoint.lean) differentiates the unnormalized packet along actual metric variations. [ExpandingPhysical](ExpandingPhysical.lean) proves conservation of inner products in every normal and spatial direction. Thus normalization preserves the equations. [ExpandingLevel](ExpandingLevel.lean) proves that \(a|0\rangle+b e(q)\) solves both for every pair of complex coefficients, with the same inner product \(\bar a a'+\bar b b'\) at every regular metric. This gives a positive two-dimensional sector with no choice of measure on conformal shapes.

The elementary detector projects onto \(|0\rangle+e_u\). It depends on the invariant shape through \(u\), which is fixed along a conformal orbit. Transporting it from the target \(\sigma_s=e^{\lambda s}u\) back to any current profile gives the rank-one projector onto \(b_s\), by [ExpandingTarget](ExpandingTarget.lean). [ExpandingVisit](ExpandingVisit.lean) exhibits the metric with \(T=s\) and proves equality with the original detector there. [ExpandingProjector](ExpandingProjector.lean) proves that projecting any other solution in the stated polynomial-valued family gives a solution. Changes of intermediate slice and spatial shift have zero first derivative on the probability.

Prepare \(b_t/\sqrt2\), keep the target \(s\) explicit and use the same projection at each target. [ExpandingBorn](ExpandingBorn.lean) gives
\[
 \Pr_t(+\mid T=s)
 =\frac{|\langle b_s,b_t\rangle|^2}{4}
 =\frac{|1+e^{im(t-s)}|^2}{4}
 =\frac{1+\cos(m(t-s))}{2}.
\]
This can be compared at two different target values in the **same** state. [ExpandingPhaseRead](ExpandingPhaseRead.lean) proves that two target settings, \(0,\pi/(2m)\), distinguish preparation phases exactly up to \(2\pi/m\). States differing by whole periods coincide. Two probabilities require an ensemble, except for the special perfectly distinguishable pair. This construction gives conditional probabilities, with no probability distribution on times and no count of completed cycles.

## Scope

The stationarity equations are infinitesimal on smooth geometries. The profile evolution and the conformal change to the target are finite and exact. The result concerns the leading theory after scale and phase subtraction. The finite-volume equation still contains curvature, scalar gradients, interactions and derivatives in the remaining metric directions. A physical inner product on its joint kernel and convergence to this conditional sector are additional problems.
