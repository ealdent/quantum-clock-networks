# Orientation from the signed radial law

Import `SliceSignedBoundary` in `ADM.Slice.Signed.Band`. Let p be a band
with nonzero signed rate r and \(0<b<a\le1\). Let m be a positive
normalized mean with the upper endpoint attained on its support. Write
\(Q=(1-at)(1-bt)\), \(s=(a-b)^2/4\), \(d=r\sqrt Q\) and \(F=m(d)\).
The hypotheses are \(F(1)=0\), a fixed lower bound
\(F(t)^2\ge c(1-t)\) with \(c>0\), and the signed radial law
\(F(t)m(G)=m(X)\) for \(0<t<1\), where
\(G=rs/Q^{3/2}\) and \(X=r^2s/Q\).

## Support at the upper endpoint

The weighted Cauchy inequality `cauchy` is proved by applying the mean to
a nonnegative quadratic expression. Put \(\delta=1-t\) and \(u=1-at\).
Since \(a-b\le1-bt\) and \(0<\delta\le u\le1\), the radial row obeys

\[
 (2\delta G)^2 \le X(\delta/u)^2
 \le X(1-t(1-a)).
\]

Apply weighted Cauchy, multiply by \(F^2\), and use the radial law.
Since \(m(X)>0\), this gives
\(4\delta^2m(X)\le F^2(1-tm(1-a))\).
Rationalizing the secant gives the pointwise estimate

\[
 (d(t)-d(1))^2\le 4\delta^2 X + \delta^2\frac{4r^2}{1-b}.
\]

Here \(Q(t)-Q(1)\le\delta(a-b+2bu)\), and the difference
between \((a-b+2bu)^2\) and \((a-b)^2\) is
\(4bu(a-b+bu)\le4u\). The constant four keeps the leading terms
identical. The secant, ordinary Cauchy, and \(F(1)=0\) imply

\[
 ct\,m(1-a)\le\delta\,m(4r^2/(1-b)).
\]

Continuity at one forces \(m(1-a)=0\). Positivity then gives
\(a=1\) throughout the support in `endpoint_support`.

## Rescaled limit

On this support divide d by \(\sqrt\delta\) and multiply G by
\(\delta^{3/2}\). Both rescaled rows have continuous extensions in the
uniform norm. At one their values are \(P=r\sqrt{1-b}\) and \(P/4\).
The radial law becomes \(m(P)^2=m(P^2)\). Thus `boundary_constant`
gives a single nonzero value of P on the support, and `boundary_orientation`
gives one sign making r strictly positive there.

The sign can depend on m. This argument uses no representing measure,
endpoint atom, or regularity of a density. The three input hypotheses
must be supplied by the preceding coefficient and geometric arguments.
