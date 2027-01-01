# How much information survives late expansion?

Import [`SliceHorizonCoherent`](SliceHorizonCoherent.lean). The namespace is
`ADM.Slice.GraphFlux.ProperNormal.Horizon`. We compare two horizontal
slices at proper times \(t\) and \(t+u\), \(u>0\), in the same prescribed
expanding torus geometry. All bounds concern a specified family of probes.

Write \(H=-c/4>0,\ a(t)=e^{Ht}\). The conformal time is
\(\eta(t)=-1/(Ha(t))\). The relevant separation is
\[
 L=\eta(t+u)-\eta(t)=\frac{1-e^{-Hu}}{H a(t)}.
\]
Even a very large second time has \(L<1/(Ha(t))\). We give \(L\)
explicitly so the results apply when the queried lag changes with \(t\).

## What counts as a test

Use the [mask, polarization and reference of the graph experiment](SliceFluxExperiment.md).
Choose frequency \(1\) or \(\sqrt2\), a real quadrature, rational center,
mask index and two positive reciprocal-integer advances \(s,r\). The same
setting must work on both slices. For a horizontal graph the spatial map is
the identity, and the conformal height changes by the factor
\((1-Hs)(1-Hr)\). [Admissibility](SliceHorizonFit.lean) is equivalent to
both factors being positive.
These are the affine normal steps of the graph construction, with the
lapse evaluated at the start of each step. A finite step need not trace a
proper-time geodesic.

In [the Weyl representation](SliceHorizonPair.lean), a detector pulse
\(A(x)\) has strength \(x/16\) and a reference pulse \(B(y)\) has strength
\(y/\mathrm{probeFactor}(i)\). If \(Q\) is the mean pairing of the
transported detector with the final wave, then
\[
 A(x)B(y)=e^{ixy\theta}B(y)A(x),\qquad \theta=-Q/8.
\]
The ordinary signed port reports yes with probability \(p=(1-\sin\theta)/2\).
For every setting [the two angles](SliceHorizonSignal.lean) have absolute
value below one and separation \(D=|\theta(t)-\theta(t+u)|\le L\).
The [binary probabilities](SliceHorizonLaw.lean) are in
\([1/16,15/16]\) and differ by at most \(L/2\).

One setting works for **all** sufficiently late epochs and positive lags.
Use the axial wave, second quadrature, center zero, mask index three and
equal advances with \(Hs<1/2\). Write \(b\) for the torus mean of this
mask divided by 64. Its value is strictly positive. For
\(|\eta(t)|\le1/4\), [the local slope bound](SliceHorizonLower.lean)
gives \(p(t+u)-p(t)\ge bL\), hence \(D\ge2bL\). The support of this mask
keeps the cosine of the spatial phase above \(3/4\), preventing cancellation.
## Measuring after each comparison

For any finite randomized adaptive tree with at most \(N\) binary queries on
each branch, error at most \(0<e\le1/4\) under both hypotheses requires
\[
                    16 N L^2\ge \log(1/e).
\]
The lower bound allows early stopping. The policy can use every previous
port bit to select a new setting. It can pass the disturbed field directly
to the next query. [`tally_eq`](SliceHorizonReused.lean) proves the exact
branch weights on arbitrary unnormalized field vectors. The conditional
weight of each port depends only on its setting and epoch, so this reuse
offers no improvement. The proof bounds the square of the acceptance
probability in the first geometry by the acceptance probability in the
second times \((1+8L^2)^N\) by [induction on the tree](SliceHorizonPolicy.lean).

For the fixed late setting, \(N b^2L^2\ge8\log(4/e)\) suffices with
independent identical repetitions and the nearer predicted frequency rule.
[`repetition_upper`](SliceHorizonClassical.lean) allows a calibration error up
to \(bL/4\) at each hypothesis. Thus at fixed positive lag and fixed
nontrivial error in this range the cost grows as \(a(t)^2\). The lower bound
is for the exact binary laws. Other measurements on the remaining field
are outside this tree.
## Comparing two coherent paths once

Now select one setting. Each path is a finite string of \(A(x),B(y)\)
with \(|x|,|y|\le1\). Execute from right to left. The sums of the \(x\)'s
and of the \(y\)'s must agree between the two paths. Combine the final
field vectors with a relative control phase \(\alpha\) in two ports.
For a path \(w\), let \(S(w)=\sum x\,y_{\rm prior}\), where \(y_{\rm prior}\)
is the accumulated reference displacement when the detector pulse fires.
Let \(J=S(w)-S(v)\). [Normal ordering](SliceHorizonWord.lean) and
[the port law](SliceHorizonOutput.lean) give, on every normalized input,
\[
                  p_+(\theta)=\frac{1+\cos(J\theta-\alpha)}2 .
\]
With at most \(2m\) pulses per path, [the exact least worst-case
misclassification probability](SliceHorizonMinimax.lean) under the two
hypotheses is
\[
                  \frac{1-\sin(\min\{m^2D,\pi\}/2)}{2}.
\]
To see why, center the running reference displacement of both paths by
subtracting the midpoint of their common range. The endpoint corrections
cancel. Twice the span of that range is at most the combined reference
travel. Thus \(4|J|\) is at most the product of the two total travels
and \(|J|\le m^2\). [Two opposite orders](SliceHorizonRectangle.lean) of
\(m\) repeated pulses of each type achieve any signed value in this interval.
Choose the strength so that the phase difference is
\(\min\{m^2D,\pi\}\), then center the fringe to equalize the two errors.
## What restoring the field costs

Let \(n\) count pulses on the longer path. With both endpoints required
to be zero, [each output operator is a scalar](SliceHorizonRestore.lean).
Every possible outcome preserves the input field ray. Applied separately
to the two loops the area bound gives \(|J|\le n^2/8\). At \(n=4m\)
[two oppositely oriented tours](SliceHorizonTour.lean) attain the bound.
Perfect recognition requires and, at these lengths, is achieved by
\(n^2D\ge8\pi\).

Impose one more constraint. Keep **both** running displacement coordinates
of both paths in \([-R,R]\). The oriented area \(2S-xy\) changes by at most
\(R\) per pulse. Endpoints cancel, so [\(|J|\le nR\)](SliceHorizonConfined.lean)
even if the two final displacements are equal and nonzero. At unit radius
two paths can reach adjacent corners, circle the centered square \(m\)
times with opposite orientations and return. They use \(8m+4\) pulses
each and realize \(|J|=8m\) at full strength. Shrinking the horizontal
side continuously gives [perfect separation](SliceHorizonReversible.lean)
when \(8mD\ge\pi\).

[`Reliable.lower`](SliceHorizonReliable.lean) and
[`coherent_upper`](SliceHorizonCoherent.lean) apply these laws directly to
the graph pulse operators. At fixed \(u\), perfect pairwise recognition
costs order \(\sqrt{a(t)}\) pulses per coherent path, also with return,
and order \(a(t)\) with unit running displacement. In the latter case one
can still restore the field.
## Interpretation

The paths share a calibrated reference. This is binary discrimination with
exact pulse control, including signs, real attenuations, and a final phase
designed for the two alternatives. No global time estimator follows.
The displacement cap concerns coordinates in this Weyl pair. The argument
does not bound total apparatus energy or the energy of an unknown input.
The graph labels enter the detector. [The finite chart
construction](TorusCanonicalSurface.md) distinguishes programmed
geometries. Its small-aperture limit cannot be exchanged with \(t\to\infty\)
without an additional estimate.

The displacement mechanism is established in [Zhao, Yang and Chiribella](https://arxiv.org/abs/1912.02449)
and was implemented optically by [Yin et al.](https://arxiv.org/abs/2303.17223).
[Wang et al.](https://arxiv.org/abs/2612.01666) study a cost based on generators
evaluated in the successive query states. Our cost counts pulses with explicit
bounds on their strengths and, separately, on the two accumulated coordinates.
No claim about a universal metrological limit follows. Compare also
[Du and Mann](https://arxiv.org/abs/2012.08557), who use scalar detectors for a
different de Sitter inference problem.
