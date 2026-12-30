# A local reading for every positive value of Planck's constant

Import `TorusUniversalClock`. The namespace is
`ADM.Quantum.TorusAtlas.Clip.Universal`. This theorem uses the
[specified modewise continuation](TorusClip.md) of the vacuum energy.

Fix any reference scale \(s\), branch \(c\ne0\) and the corresponding
[full torus chart](TorusAtlas.md). There exists a single radius \(a>0\)
such that, for **every** positive \(\hbar\), arbitrary positive oscillator
widths and any of the five homogeneous shear directions, a measurement
using only the occupations \(0,\ldots,4\) of this shear resolves the log
scale locally. All other modes are in their vacuum in the preparation
and the rank-one test. They remain in the Hamiltonian and the evolution.

`all_units` gives a projection onto \(p\) and an initial state
\(x=(p+\zeta q)/\sqrt{2}\) with \(\zeta\) either \(1\) or \(i\). The
orthonormal \(p,q\) come from a finite list of number states and balanced
real sums or differences with the vacuum. With \(U\) the exact physical
propagator, \(P(t)=|\langle p,U(s,t)x\rangle|^2\) satisfies
\(P(s)=1/2,\ P'(s)=v\ne0\).
The [same calibration](TorusRead.md) works on one closed subinterval
about \(s\) at every sufficiently large spatial cutoff. In particular,
for a desired log-scale tolerance \(\eta>0\), the error probability
is at most \(4/[N(v\eta)^2]\) for \(N>0\) independent preparations
once the cutoff is sufficiently large. The choice from the list, slope,
certified interval and cutoff threshold can depend on the widths and
\(\hbar\). There is no uniform claim of affordable precision.

## 1. A classical sign uniform over the other modes

Let \(P_g\) be the unit momentum direction of shear \(g\), with the
other entries zero. Comparison with the exact finite constrained
Hamiltonian and the orthonormal tensor pairing give
\[
 \lim_{t\to0}\frac{H((s,0,0)+tP_g)-H(s,0,0)}{t^2}=e^{-3s}.
\]
`kinetic` and `center_value` therefore give
\(D^2H(s,0,0)[P_g,P_g]=2e^{-3s}>0\). By continuity, all five
second derivatives are positive on a common **closed** ball of radius
\(a\) contained in the chart (`curved_exists`). This choice precedes
quantization. For fixed values of the other variables, write
\[
 F(t)=H(p_g=t)+H(p_g=-t).
\]
Then \(F\) is strictly increasing on \([0,a]\) by `rising`. This
comparison holds at every reference time in \([s-a,s+a]\), including
every possible choice of the other saturated amplitudes.


## 2. A sign test that survives saturation

Write \(Y=\Im z_g,\ \sigma=\sqrt{2\hbar}\,\rho\), so the raw momentum
is \(\sigma Y\). Put \(R(y)=|C_a(\sigma y)|\) for the absolute value
after saturation and set
\[
 b=\min(1/2,a^2/(4\sigma^2)),\qquad
 W(y)=(3/4-b^2)(y^2-1/2)+(b-1/2)(y^4-3/4).
\]
This real Gaussian has variance \(1/2\) and fourth moment \(3/4\).
`scaleTest_zero` proves the exact zero mean of \(W\). Its factorization is
\[
 W(y)=(y^2-b)\{3/4-b/2-(1/2-b)y^2\}.
\]
With all other coordinates fixed, the decisive inequality is
\[
 W(y)\left[F(R(y))-F(R(\sqrt b))\right]\ge 0 ,
\]
strict for \(y^2<b\). For \(y^2<b\) the two radii are in the
identity region and \(R(y)<R(\sqrt b)\). For \(y^2\ge b\) the
saturation rule gives \(R(y)\ge R(\sqrt b)\). The braces are positive
if \(b=1/2\) or \(y^2\le1\). The remaining case has \(b<1/2\) and
\(y^2>1\). There \(R(y)=a/2=R(\sqrt b)\), so the negative part of the
polynomial at large \(y\) causes no cancellation. This is why degree
four is useful at large oscillator width. See `factor_weight`, `lower`,
`plateau` and `nonneg`.

The full Gaussian law factors between this imaginary component and
**all** other variables, including the real part of the same label.
`Quadrature.centered` removes the second term in the integral.
`mirror_law` turns the first into twice the integral for the original
symbol. Since \(\Pr(0<Y<\sqrt b)>0\), `signal` proves, with
\(f_t(z)=H(t,C(z))\),
\[
                 \int W(Y) f_t(z)\,d\gamma(z)>0 .
\]
No expansion in the width or in \(\hbar\) is involved.

## 3. Why five number states suffice

If the energy compressed to the span of those five states were scalar,
every matrix element in the expansion of \(W\) in \(z_g,\bar z_g\)
would equal that scalar times the corresponding entry for the identity.
Its integral would be zero. `scaleTest_transition` and `transition`
turn this contradiction into a nonzero off-diagonal entry at **every**
\(t\) of the chosen window. A difference of diagonal entries also works
after a change to the two balanced vectors. `detects` converts the
matrix element at \(s\) to a probability derivative and a calibration.

This result uses a homogeneous shear. The [separate interaction
witness](TorusSignal.md) tests an inhomogeneous wave and has a quantitative
small-\(\hbar\) lower bound. Both use a particular choice at large
amplitudes. [Changing that choice](TorusChoice.md) can change a measured
probability even while keeping all local classical derivatives fixed.
