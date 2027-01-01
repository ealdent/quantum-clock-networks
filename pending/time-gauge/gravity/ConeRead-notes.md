# Reading volume from a tensor shape

The Lean entry point is `ConeRead`. The main result is
`ADM.Cone.Volume.Read.uniform_reading`. It concerns the reduced
volume and shape equation with a known initial packet. Write
\(s=\log V\) and \(\Psi(V,x)=\sqrt V\,f(s,x)\). The initial data at
\(V=1\) are \(\Psi=g\) and \(\partial_V\Psi=i\kappa g\). Thus
\(f_s(0)=(i\kappa-1/2)g\), and
\[
 f_{ss}-v^2 f_{xx}+U f=0,\qquad
 U(s,x)=\kappa^2 e^{2s}+q e^{4s/3}x^2-1/4 .
\]
Assume \(v>0\), \(q\ge0\), and a nonzero compactly supported real
nonnegative \(C^2\) packet. The initial phase rate \(\kappa\) can be zero.

## Why the sign is observable

* **ConeFront.** For a real \(C^1\) potential the right support endpoint
  moves from \(B\) to \(B+|vs|\). The lower bound uses peaks arbitrarily
  near the edge and a characteristic integral estimate. No monotonicity
  is required. The edge result allows complex profiles and any \(C^1\)
  velocity bounded in modulus by a constant times the profile on a right tail.
* **ConeSign.** For the selected data, edge peaks force a putative
  proportionality between the forward and backward traces to have factor
  one. Integrating the oriented difference near the edge rules out equality
  of complex rays for \(\kappa\ne0\) and any real \(C^1\) potential.
  With \(U(-s,x)\le U(s,x)\) for \(s\ge0\), the real part also rules out
  proportional moduli, including at \(\kappa=0\). The displayed potential
  satisfies this inequality. Differentiating the open half-line probabilities
  recovers the normalized density. Thus the conditional position law
  distinguishes every pair of positive volumes, including reciprocal volumes.

## A finite experiment

For any compact positive volume range and resolution \(\delta>0\),
`finite_test` gives rational cuts and a common positive rational tolerance
\(\varepsilon\). Two volumes fitting the same tail frequencies within that
tolerance differ by less than \(\delta\) in log volume. Continuity follows
from locally bounded propagation and positive slice mass. A finite subcover
of the compact set of separated pairs supplies the cuts and margin.

Each of \(N>0\) position measurements supplies all \(m\) threshold bits.
`Test.Resolves.reliable` bounds the chance that the true volume fails to
fit by \(m/(4N\varepsilon^2)\). Only equal marginals and pairwise
independence across repetitions at each fixed cut enter the variance proof.
`physical_sampling` constructs one such experiment from the finite product
of the densities \(|\Psi(V,x)|^2/\int |\Psi(V,y)|^2\,dy\).

`uniform_reading` calibrates at half the requested resolution, then fixes a
rational estimate for each count vector before the unknown volume is chosen.
For risk \(0<\rho<1\), \(N\ge m/(4\varepsilon^2\rho)\) with \(N>0\)
suffices. The chance of absolute log error below \(\delta\) is at least
\(1-\rho\), uniformly over the range. `explicit_tensor_reading` supplies
a single physical history with the twice-integrated positive part at
\(1-x^2\) as its packet, for every positive action normalization and
tensor mode number.

Calibration uses compactness and choice. No numerical cuts, margin or
practical sample budget are computed. The result assumes repeated
preparations at a common volume and the specified conditional position
law. It does not derive that law from a full gravitational inner product
or establish an external time or a clock for unrestricted gravity.

[The joint measurement](VOLUME.md) realizes the conditional law on
the positive sector of the reduced equation when \(\kappa\ne0\).
Its log-volume marginal also depends on the apparatus. The finite
experiment assumes repetitions conditional on a common reading, not
independent draws of the volume itself.
