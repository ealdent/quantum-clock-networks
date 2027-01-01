# Which continuous geometry readings become sharp?

`SliceContinuousAlgebra` works with the existing positive unital readout
\(D:C(\Omega,\mathbb R)\to\mathcal B(E)\) on a compact space. It does not
require a probability density, discrete support or commuting effects.

* `Readout.sharp` consists of the functions \(f\) for which
  \(D(fg)=D(f)D(g)\) for every continuous real \(g\).
  `mem_sharp_iff` reduces this to \(D(f^2)=D(f)^2\) via the proved
  multiplicative-domain estimate. The algebra contains constants and is
  closed for uniform convergence, including nets. If it separates points,
  real Stone–Weierstrass gives `sharp_eq_top`. Then `representation` is a
  unital real algebra homomorphism with the same self-adjoint values as
  \(D\), and `avg_commute` gives pairwise commutation.
* `sharp_on_fibers` treats a possibly nonseparating family of sharp
  readings. A continuous observable constant on every common fiber
  descends continuously to the compact Hausdorff image of the family.
  The pullback of its coordinate algebra is sharp. Applying
  Stone–Weierstrass on the image proves sharpness of the observable.
  This suffices even if the original parameter space is only compact.
* `ContinuousMeter.induced_iff_six` identifies precisely the information
  carried by the six existing `Cone.ray i j` for \(i\le j\). The inverse
  metric is tested on \(2e^i\) and \(e^i+e^j\) for \(i<j\).
  Polarization recovers the raised covectors, and inverting recovers
  `Lorentz.induced`. This step uses only that both frames admit the jet.
* `Readout.SixTilts` asks for one realized common positive tilt per
  direction with the ordered identity \(D(fg)=D(f)D(g)\) for that
  tilt's two prescribed symbols. The magnitude may vary by direction.
  `six_sharp_of_tilts` uses `Readout.metric_sharp` to obtain
  `SixSharp`. By `sharp_of_six` this suffices for every continuous
  reading determined by the spatial metric at that jet.
  `sharp_eq_top_of_tilts` gives the whole algebra if the induced metric
  distinguishes the labels. `sharp_eq_top_of_events` also suffices when
  each pair has some distinguishing ambient metric at an event where
  the six tilted tests hold. That last step uses their shared normal.

The conclusion concerns continuous functions. It does not assert that
the representation is injective, or that every continuous function
defines a projection. Sharpness here means zero multiplicative defect.
The tilt identities are hypotheses supplied by an application.
