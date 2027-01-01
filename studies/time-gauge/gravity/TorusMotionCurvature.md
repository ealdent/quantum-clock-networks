# Curvature on the homogeneous comparison fibre

Import `TorusMotionCurvature` in `ADM.Quantum.Motion`. Write \(z=u.\mathrm{core}(d)\),
\(X=\mathrm{waveQ}(d)\), and \(\rho(z)=v(z)R(z)\) for scalar curvature
times the normalized volume density. Averages are taken with respect to
the flat torus measure of mass one.

`curvature` holds near the centre of each atlas. Its bounds are
\[
 \frac{G(X)^2}{8} \le -\mathrm{action}(z) \le \frac{G(X)^2}{2},
 \qquad L(\rho(z)) \le C H_2(X),
 \qquad |\mathrm{avg}(f\rho(z))| \le C G(X) W(\nabla f)
\]
for every mean-free test \(f\). The proof takes \(C=1\,263\,600\).
The numerical constant simply counts terms in the coordinate formulas.

`curvature_diff` compares any two nearby inputs with the same \(X\).
Writing \(z'=u.\mathrm{core}(d')\), it gives, with another common constant,
\[
 |\mathrm{action}(z)-\mathrm{action}(z')|
       \le C\|d-d'\|G(X)^2,\qquad
 L(\rho(z)-\rho(z'))\le C\|d-d'\| H_2(X).
\]
There is no equality requirement on the momentum waves. The estimates
include zero wave and coincident inputs.

## Proof

* The low metric is spatially constant. The full metric therefore has
  gradient \(\nabla X\). Apply `TorusStaticCurv.action_eq` at parameter
  one and `bounds_of_metric` at the full metric with entrywise radius
  \(1/256000\).
* `Curvature.smeared` applies the Palatini identity to the connection
  itself. It expresses the tested density as
  \(\mathrm{avg}(f\,\mathrm{contract}(v b,\Gamma,\Gamma))
  -\mathrm{avg}(\nabla f\cdot\mathrm{current}(\Gamma))\).
  Bound one connection factor uniformly and the other in \(L^2\).
  Poincaré and Cauchy–Schwarz then give the mean-free test estimate.
* `Curvature.Control` tracks both pointwise magnitudes and their
  difference under sums, products and contractions. The joint analytic fields
  in `TorusMotionFields` make the inverse metric \(b\) and densitized
  inverse \(v b\) locally Lipschitz in the atlas variables, uniformly
  in space. The common first-kind connection is linear in \(\nabla X\).
  The integrated connection formula keeps both gradient factors in
  the action difference.
* For the strong estimate, metric compatibility expresses \(\partial b\)
  through \(b\) and \(\Gamma\). Differentiating the raised connection
  leaves one first or second derivative of \(X\) in each term after
  bounding the other factors uniformly. The mean of the pointwise sum
  of squares of these derivatives is \(G(X)^2+J(X)^2\le H_2(X)^2\).
  Neither estimate divides by the size of the wave or by the distance
  between the inputs.
