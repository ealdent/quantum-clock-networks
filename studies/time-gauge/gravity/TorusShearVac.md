# Particle number at fixed spatial cutoff

Import `TorusShearVac`. All theorems below are in `ADM.Quantum.TorusShearVac`.

For every finite wave set \(S\), even \(S=\varnothing\), choose any fixed
frame with \(d=\mathtt{b.unit}>0\), \(\hbar=d^2\), any fixed positive
homogeneous width \(\rho\), either branch \(c\ne 0\) and any real log
scale \(r\). The result concerns the existing Bargmann prescription for
the reduced scale Hamiltonian. One diagonal homogeneous shear suffices.
The entries from vacuum to \(n\) quanta of this shear exceed every fixed
exponential envelope infinitely often. The wave cutoff has no effect on
these entries.

## The exact real sector

Use \(x,y\) on the first homogeneous polarization with chart coordinates
\(\sqrt{2}x,\sqrt{2}y\), and set every other mode to zero. Every point
inside the chart solves the vacuum and momentum constraints
(`line_vacuum`). Translations fix the line, so the complementary momentum
correction is constant and isotropic (`orbit_line`, `line_isotropic`).
Let \(P=\pi-c\,dV\) be the shifted momentum. With \(a\) the isotropic
correction after scaling, the exact fields obey

\[
 q=e^{2r}\operatorname{diag}(1+x,1-x,1),\qquad
 e^{2r}P=\operatorname{diag}(a+y,a-y,a).
\]

The core spatial curvature vanishes. The volume is
\(e^{3r}\sqrt{1-x^2}\) (`volume_line`). For \(x\ne0\) it is strictly
smaller than at zero shear at the same \(r\). The chart reads the
coordinates back from the physical data (`recover_line`, `line_injective`).
Removing the exact \(c\,dV\) contribution from the pulled-back ADM one-form
leaves \(2y\,dx+P_r\,dr\) (`canonical_line`). These checks establish
a genuine canonical degree in this reduction. They do not establish
observability under all refoliations or classify discrete changes of the
torus cycles. In particular the log scale is the chosen chart time.

Write \(\kappa=(c/2)e^{3r}\), \(G=3a+2xy\). Direct calculation of the
ADM kinetic term and use of the scalar equation give (`chart_H`, `unsquared`)

\[
 H=\tfrac c2G,\qquad
 K=(2x^2-\tfrac32)a^2+2xya+2y^2
   =\kappa\sqrt{1-x^2}\,G .
\]

For \(p=y/\kappa\), \(v=\sqrt{1-x^2}\), set
\(A=2x^2-3/2,\ B=2xp-3v,\ C=2p^2-2xpv\).
Continuity and \(a(0,0)=0\) select the following real germ (`near_root`,
`reduced_germ`, `momentum_axis`)

\[
 a=\kappa\,\frac{-B-\sqrt{B^2-4AC}}{2A},\qquad
 H(0,y)=\tfrac{3c\kappa}{2}
 \left(\sqrt{1+\tfrac43(y/\kappa)^2}-1\right).
\]

## Creation jet and radius

`particles S n` is the neutral occupation with \(n\) copies of
`Sum.inl 0`. Denote its vacuum matrix element by \(M_n\) (`amplitude`).
`amplitude_empty` proves it agrees with the empty wave set. Simultaneous
reflection of \(x,y\) and Bargmann character selection give \(M_n=0\)
for every odd \(n\) (`amplitude_odd`).
The holomorphic series `series` has the normalization

\[
  F(t)=\sum_{n\ge0} M_n\,t^n/\sqrt{n!},\qquad
  0<\operatorname{rad} F\le T=2\rho/d .
\]

`raw_bound` and `entry_bound` turn real analyticity into
\(|M_n|\le C_0 A_0^n\sqrt{n!}\) for some positive constants.
`series_germ`, `series_sum` and `finite_radius` use the actual complex
power series and its convergence radius.

The creation derivative is \((\partial_{\Re z}+i\partial_{\Im z})/2\).
Its pure jet evaluates \(x=dt/(2\rho),\ y=i d\rho t/2\).
The exponential Bargmann mask has constant pure jet on that axis.
`Reads` and the Cauchy product carry values and first Euler derivatives
through the polynomial identity \(K^2=\kappa^2(1-x^2)G^2\). If both sums
converged absolutely at \(T\), then \(x=1,\ y=i\rho^2\ne0\).
The identity forces \(K=(a+2y)^2/2=0\), hence \(G=-4y\ne0\).
Its Euler derivative would give \(0=-2\kappa^2G^2\) (`pole`, `singular`).
This argument uses only identities of local germs. It requires no physical
chart at determinant zero. The nearest singularity could be closer.
`outside` excludes even convergence of the terms to zero for \(|t|>T\).

For every \(D>0\), `factorial_growth` gives infinitely many positive \(n\)
with \(|M_n|>D\sqrt{n!}/(n^3T^n)\). For the weaker exponential
test, `even_escape` exceeds any \(B A^n\), \(A>0\), infinitely often on even
levels. No monotone growth is assumed.

## Consequences of lifting the occupation ceiling

* `response_limit` gives the short-interval probability coefficient
  \(((-4/c)/d^2)^2 |M_n|^2\) for vacuum launch in every block \(N\ge n>0\).
  `detector` supplies arbitrarily large such coefficients. Each detector
  also has a suitable physical preparation giving locally injective
  probabilities in that finite block.
* `divergent_speed` gives divergence to infinity as \(N\to\infty\), even
  after adding an arbitrary multiple of the vacuum to each velocity.
  `infinite_speed` and `no_tangent` rule out any norm-differentiable curve
  reproducing these infinitesimal transition probabilities at \(r\). Only
  unit test vectors orthogonal to the initial state are required. They
  need not be mutually orthogonal. Subtracting any complex multiple of the
  initial state cannot bound the difference quotients.
* For each fixed \(S\), `form_escape` excludes a uniform quadratic-form
  estimate for any positive weight normalized on the vacuum whose square
  root grows at most exponentially on this shear. It allows an arbitrary
  cutoff-dependent real subtraction determined by component intensities.
  In particular `no_relative_bound` covers all squared-norm weights
  \((1+n)^p E^q A^{2n}\), \(p,q\in\mathbb R,\ A>0\), with \(E=1+\sum |k|\)
  counting only waves. A superposition of vacuum and one number state is
  enough to violate the bound.

This leaves open dynamics without a differentiable vacuum, altered
quantization, stronger test topologies, and regulators that change the
frame with the occupation ceiling. These results concern the specified
reduced theory. They provide no general no-go statement about gravity.
