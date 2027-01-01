# The oscillator limit of the exact volume equation

Import `ConeWKB` and open `ADM.Cone.Volume.WKB`. Fix a forward slab
\(1\le V\le T\), a real \(c\ne0\) and a frequency \(k\). For action
multiplier \(M>0\), take \(v^2=8M/3\), \(\kappa=Mc\) and
\(q=2Mk^2/3\). The exact solution \(\Psi_M\) is the Cauchy history
with \(\Psi_M(1,x)=f(1,x)\) and \(\partial_V\Psi_M(1,x)=iMc f(1,x)\).

The type `Envelope c k T f` requires \(C^2\) regularity on the positive
volume half-plane and the first-order equation on the slab
\[
  2ic f_V-\frac{8}{3V^2} f_{xx}+\frac{2k^2}{3}V^{-2/3}x^2 f=0 .
\]
The type `Bounds T f J K` requires integrable spatial functions
\(J(x)\ge |f_V(1,x)|^2\) and \(K(x)\ge |f_{VV}(V,x)|^2\) for all
volumes in the slab. Keep these data fixed as \(M\) varies.

## Estimate

Write \(P_M(V)=\exp(iMc(V-1))\), \(w=\Psi_M-P_M f\).
`Envelope.error_residual` and `Envelope.initial_dt` give exactly
\[
 w_{VV}-\frac{v^2}{V^2}w_{xx}
 +(\kappa^2+q V^{-2/3}x^2)w=-P_M f_{VV},
 \qquad w(1,x)=0,\quad w_V(1,x)=-f_V(1,x).
\]
Thus the initial energy density is \(|f_V(1,x)|^2\). The potential
is bounded below by \((Mc)^2\), and both coefficients decrease in
volume. A smooth change of argument below \(3/4\) leaves the slab
unchanged. The existing moving cone estimate applies with speed
bound \(v\). Bounding the initial and forcing integrals independently
of cone radius, then exhausting the line, proves integrability and
\[
 \|w(V,\cdot)\|_{L^2(\mathbb R)}
 \le \frac{C}{M},\qquad
 C=\frac{\sqrt{e\left(\int J+T(T-1)\int K\right)}}{|c|}.
\]
See `Envelope.integral_bound`, `Envelope.sqrt_bound` and
`Envelope.L2_bound`. No compact support is assumed.

If the start belongs to L², so do both waves at every volume on the
slab. `Envelope.uniform` proves uniform convergence of
\(P_M^{-1}\Psi_M\) to \(f\) as Hilbert-space vectors. For a unit
envelope slice and \(C/M<1\), `Envelope.event_bound` proves that
both normalized position measures are probabilities and differ by
at most \(4C/M\) on every measurable event. `Envelope.tail_bound`
specializes this to all open half-line clock readings.

This argument is conditional on the stated envelope and majorants.
The nonzero phase rate provides the coercive mass term. The bound
covers a fixed forward interval and does not control the singular
volume limit, arbitrarily growing intervals, or modes outside this
reduced volume and tensor system.
