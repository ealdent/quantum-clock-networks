# Metric dilation in the massless Einstein–scalar phase equations

[HJScale.lean](HJScale.lean) uses \(E\) for the real metric variation
\((\delta q_{ij},\delta\phi)=(q_{ij},0)\). In Lean its action on an
integrated density label is `metricDilation.S`. There is no quantum
factor of \(-i\) in this convention. All equalities below hold after
evaluating the integrated labels at any smooth configuration \(z\) of
the three-torus, with an arbitrary fixed smooth lapse \(N\).

Write \(V=\int\sqrt q\), using the project's normalized coordinate
integral. Denote by \(U_N\) the integrated curvature and scalar-gradient
potential with zero interaction and zero cosmological term. Then
\[
 E V=\tfrac32 V,\qquad E U_N=\tfrac12 U_N .
\]
The first equation reuses the volume derivative. In the second,
the raised variation is \(q^{-1}\). It has zero covariant divergence
and trace three, so no derivative of \(N\) remains in the integrated
variation. Each of the curvature and gradient contractions contributes
weight \(-1\) in addition to the volume weight.

For the integrated ADM kinetic pairing, `dilation_gamma` proves
\[
 E\Gamma_N(a,b)=-\tfrac32\Gamma_N(a,b)
     +\Gamma_N(Ea,b)+\Gamma_N(a,Eb).
\]
At fixed momenta the metric block has weight \(2-3/2\) and the scalar
block has weight \(-3/2\). The two metric arguments each supply a
subtraction of one. Symmetry of the functional Hessians cancels their
remaining contributions. Consequently the pairing of homogeneous
terms with weights \(3/2-i\) and \(3/2-j\) has weight \(3/2-i-j\).

These identities isolate the scaling of the phase recursion. The
cosmological term is separate and proportional to smeared volume.
There is no assumption here that a series of phases converges.
