# Reading the quantum volume through one shape mode

[The volume model](VOLUME.md) evolves the volume and one tensor coordinate
by a second-order Wheeler–DeWitt equation. [The oscillator](HJ-Clock.md)
uses time on a classical expanding or contracting background. How well
does an instrument calibrated with the second calculation work on the
first?

For the flat volume ordering and the quadratic truncation, one bit per
independent preparation suffices on a fixed interval \(1\le V\le T\).
The same calibration works for all sufficiently large action multipliers.
The threshold below uses the fixed normalization of the shape variable,
with \(V=1\) at the initial slice.

## Which solutions are being compared?

Fix \(c\ne0,\ k>0,\ H=-c/4\) and \(c\,\mathrm{Im}\,d>0\). Let
\(f(V,x)\) be the normalized tensor Gaussian at
\(t=\log(V)/(3H)\). Let \(\Psi_M\) be the exact solution in the
truncation with initial value \(f(1,x)\) and initial derivative
\(iMc f(1,x)\). The action multiplier is \(M>0\). The initial derivative
of the modulated Gaussian differs from this by \(f_V(1,x)\), a term
included in the estimate. The structure resembles the
[semiclassical expansion for inflationary perturbations](https://arxiv.org/pdf/1511.05545#page=9).
Here the error is proved for this particular Cauchy problem.

* [TensorEnvelope](TensorEnvelope.lean) derives the transport equation
  directly from the tensor Schrödinger equation. [TensorBounds](TensorBounds.lean)
  verifies the spatial integrability assumptions of the
  [energy estimate](ConeWKB-notes.md). The imaginary part of the Gaussian
  width has a strictly positive minimum on the slab. Differentiating twice
  produces a polynomial through degree four times the Gaussian.
* [TensorLimit](TensorLimit.lean) proves a uniform Hilbert norm error
  \(\|\Psi_M-e^{iMc(V-1)}f\|_2\le C/M\), with \(C\) given in the energy
  estimate. If \(C<M\), the **normalized conditional** position
  probabilities differ by at most \(4C/M\) on every measurable event.
* [VolumeExtension](VolumeExtension.lean) and [VolumeAll](VolumeAll.lean)
  identify the Hilbert space measurement with the classical solution for
  every \(C^2\) square-integrable initial shape. Truncated initial data
  agree on each bounded domain of dependence eventually. The bounded
  slice map gives the same limit in \(L^2\). This puts the noncompact
  Gaussian under the same joint measurement as compact packets.

## A protocol that survives the error

For \(d=i\,\operatorname{sign}(c)\), put \(s=\log V\),
\(R=k^2 e^{-2s/3}\), \(P=H^2+R\), \(r=\sqrt{k^3/(2P)}\). Count just
the samples for which \(x>1\). The limiting success probability and its
sensitivity are
\[
 p(s)=\frac1{\sqrt\pi}\int_{r(s)}^\infty e^{-u^2}\,du,\qquad
 -p'(s)=\frac{e^{-r^2}}{\sqrt\pi}\frac{rR}{3P}.
\]
[TensorSlope](TensorSlope.lean) derives this formula.
[TensorMargin](TensorMargin.lean) shows that the minimum \(L\) of the
sensitivity on \([0,\log T]\) is positive and
\(|p(s)-p(s')|\ge L|s-s'|\).

For desired log-volume error \(\delta>0\) and risk \(\rho>0\),
[one_bit](TensorRead.lean) gives a rational table indexed by the count
from \(N\) observations. Choose the tolerance between \(L\delta/16\)
and \(L\delta/8\). Sufficient bounds are
\[
 M>C,\qquad M\ge\frac{64C}{L\delta},\qquad
 N\ge\frac{64}{(L\delta)^2\rho},\quad N\ge1 .
\]
The table depends on the calibration, desired accuracy and sample count.
It is fixed before the unknown volume, action scale and outcomes. With
probability at least \(1-\rho\) its output is within \(\delta\) of the
actual log volume. [TensorSample](TensorSample.lean) controls the effect
of both sampling and model error. This is an existence and cost bound.
It does not compute optimal constants or claim that the required sample
sizes are small.

The result concerns repeated successful measurements conditioned on one
common volume. The cost excludes unsuccessful trials and preparation of
the ensemble. The conditional law alone does not specify a prior on
volume. There is no inference of a direction of expansion from the
limiting position signal, which depends on \(H^2\). The theorem gives no
uniform estimate near zero volume, over all frequencies, or in the
omitted interacting gravitational modes.
