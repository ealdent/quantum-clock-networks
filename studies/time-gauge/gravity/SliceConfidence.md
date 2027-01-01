# What can one clock reading tell us?

The clock is given one unknown offset \(t\) in \([-T/4,T/4]\). A fixed
measurement must return a number within \(d\) of \(t\) with probability at
least \(1-e\), **at every offset**. There is no prior, local unbiasedness
assumption, access to a second copy or discarding of failed shots.

## Exact threshold

For any strongly continuous one-parameter unitary group \(U\) whose
generator is bounded below, and **each** normalized input \(v\), a
measurement with zero failure exists exactly when \(T\le 4d\), for \(d\ge0\).
The interval then fits within \(d\) of zero. A fixed answer suffices.
On any wider interval the failure probability has a strictly positive
worst-case lower bound for this input, even allowing all real-valued
event measurements. This includes inputs without a finite first energy
moment. The positive bound can depend on the input.

Theorem `Confidence.Harmonic.perfect_iff` in [SliceHarmonic](SliceHarmonic.lean)
uses `Event.Measurement`, positive normalized effects with finite
additivity of their measurable diagonal probabilities. A measurable
decoding can be included in the effects. `fixed_state` holds even for
[separate binary experiments](SliceConfidenceEvent.md) chosen for each
pair of candidate times more than \(2d\) apart. Each binary experiment
must use the same effect on its two possible input states.

For the [homogeneous Einstein geometry](SliceProperExact.md), the
proper-time version has the exact threshold
\[
   \tau(T/4)-\tau(-T/4)\le 2d .
\]
Here \(\tau\) measures signed normal proper time. The interval length
equals the greatest duration in the specified class of paths. The
equality case is included. Either a finite detector or a general event
measurement gives the same threshold.

## How much mean energy is needed?

Use \(\hbar=1\). Write \(K=iU'(0)\), choose a lower bound \(c\) for it
and let \(B\) bound the shifted mean of \(K-c\). The [definition by closed
quadratic forms](SliceMeanConfidence.md) includes states with finite mean
and infinite variance. For \(0<4d<T\), `Harmonic.tradeoff` gives
\[
 \exp\!\left(-\frac{2\pi d T B}{T-4d}\right)
       +\big[\max(0,1-2e)\big]^2\le1 .
\]
For \(0<e\le1/2\), `Harmonic.logarithmic` consequently requires
\[
 B\ \ge\ \frac{1-4d/T}{2\pi d}
           \log\!\frac1{4e(1-e)} .
\]
A [finite detector](SliceResolve.md) with failure below one also needs
at least \(T/(4d)\) outcomes. Covering the interval proves that counting
bound. No Hamiltonian assumption enters the count.

**A construction of the same order.** For each [vacuum shear
launch](SliceFamily.md) and \(0<d\le T/2\), \(0<e\le1\), take any
\(\alpha>0\). `Confidence.physical_clock` in [SliceConfidence](SliceConfidence.lean)
constructs a single positive-frequency state with
\[
 \langle K\rangle=\alpha+\frac{2}{d}\log\frac4e,\qquad
 \operatorname{supp}\widehat\psi\subseteq
  [\alpha,\alpha+(4/d)\log(4/e)] .
\]
A fixed detector with \(\lfloor 4T/d\rfloor+1\) outcomes achieves the
promised accuracy. Thus for \(T/d\) bounded away from 4 on the high side
and \(e\) small, resolution and confidence cost order
\(\log(1/e)/d\). The constants and the transition just above \(4d=T\)
are not claimed optimal.

The apparatus reads bins of a calibrated metric ratio. The [grid](SliceMesh.md)
costs \(d/2\) of tolerance. A [band-limited Gaussian](SliceGauss.md)
limits the chance of a packet excursion beyond the other \(d/2\) to
\(e\). Compressing the bin projections preserves their individual Born
probabilities. `event_weight` moves the unitary translation to the event
on the [marked solution quotient](SliceDirect.md). Hence the same result
can be expressed with one fixed solution and a translated family of events.
The scoring set of good bins depends on the true time. Preparation and
calibration do not.

This example uses the translation generator on the history line. Its
energy has no derived identification with the gravitational Hamiltonian,
the energy density of a material clock or a generator of normal
deformations. The history parameter, orientation, launch and calibration
are inputs. The smooth continuation away from the inner interval can
violate the vacuum field equations. The small packet tail is included
in the error analysis. [Proper-time conversion](SliceProper.md) does
not change which generator pays the energy cost.

## Proof of the lower bound

1. For lags \(2d<|t|<T/2\), apply the binary decision bound to the two
   states at \(-t/2,t/2\). Their good intervals are disjoint, so the
   return amplitude is at most \(C=\sqrt{1-[\max(0,1-2e)]^2}\).
2. On an [entire orbit](SliceHeat.md) the compensated return \(F\)
   is bounded by one in the closed right half-plane. Its boundary modulus
   at \(it\) is the return amplitude. At \(x>0\),
   [log convexity](SliceAnalyticFloor.md) gives
   \(|F(x)|\ge\exp(-x B)\).
3. Consider a general lag band \(0<a<|t|<b\). The [logarithmic
   weight](SliceHarmonicWeight.md) has boundary real part 1 on this band
   and 0 off it apart from its four endpoints.
   For \(C<e^{-L}\le1\) multiply \(F\) by \(\exp[L(W-1)]\) and
   [four contractive factors](SliceHarmonicCut.lean)
   \((z-p)/(z-p+\lambda)\) for \(p=\pm ia,\pm ib\), \(\lambda>0\).
   Those zeros give continuity at the singular points. Apply the
   half-plane maximum principle and take \(\lambda\downarrow0\) at
   fixed positive \(x\). The result is \(L\Re W(x)\le xB\).
4. Divide by \(x\) and take its right limit at zero. The exact derivative
   gives \(2L(1/a-1/b)/\pi\le B\). Hence
   \(C\ge\exp[-\pi B/(2(1/a-1/b))]\), including when testing a
   hypothetical \(C=0\). Set \(a=2d,\ b=T/2\). Gaussian smoothing
   and then short orbit averages extend the bound to the form domain.
   [Short averaging](SliceHarmonicClockAverage.lean) also gives a
   state-specific positive floor without any moment bound. Averaging
   over width \(r\) retains the amplitude cap on \((a+r,b-r)\) before
   renormalization, and the norm of the average tends to one.

An independent, less precise [rational weight](SliceConfidenceHalf.lean)
gives \(e\ge e^{-56dB}/4\) for \(144d\le T\). The direct
[positive Fourier calculation](SliceLaplace.md) cross-checks that route.
The harmonic bound above removes the extra width restriction.

## Related questions

[Meyer and collaborators](https://arxiv.org/abs/2307.06370) develop
finite-sample metrology in terms of a success probability and hypothesis
testing. [Mande and de Wolf](https://arxiv.org/abs/2305.04908) measure
phase estimation cost in queries to a unitary. Here the resource is
the mean excitation of an autonomous group.
[Facchi and Lonigro](https://arxiv.org/abs/2309.03625) discuss the
analytic obstruction to sustained exponential decay for semibounded
systems. The argument here uses a finite lag band with an explicit
energy coefficient. These references give context. No priority
claim is made.
