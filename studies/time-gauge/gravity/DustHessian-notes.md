# The potential Hessian detects every nonzero lapse

`DustHessian.lean` works on the existing smooth torus configuration space.
Write \(H_N(a,b)\) for the Hessian of the actual smeared ADM potential
in pure scalar directions \((0,a),(0,b)\), holding the metric fixed.
Let \(v=\sqrt{\det q}\), \(b^{ij}=q^{ij}\), and use the project's
normalized torus integral.

The interaction record supplies a first variation only. Symmetry of
the second variation of its local value implies
\(D_a u'=aD_1 u'\) pointwise. Differentiating the integrated first
variation on the scalar slice then gives
\[
 H_N(a,c)=\int Nv\big[(D_1u')ac + b^{ij}\partial_i a\,\partial_j c\big].
\]
This holds at every admissible background, with any interaction in
the record and any cosmological constant.

The product rule and symmetry of the inverse metric give
\[
 2H_N(Nf,f)-H_N(Nf^2,1)-H_N(f^2,N)
 =2\int N^2v\, b^{ij}\partial_i f\,\partial_j f .
\]
The interaction and all derivatives of \(N\) cancel. At a point where
\(N\ne 0\), a translated sine has nonzero gradient. Positive definiteness
of the inverse metric and positivity of the volume density make the
integrand positive there and nonnegative everywhere. Thus one of the
three pairings must be nonzero, even if the lapse changes sign.

`potential_hess_ne_lapse` proves the scalar witness and
`potential_hess_ne` specializes to the unit lapse on the full field
space. Nonvanishing allows null directions and stationary backgrounds.
It supplies no positivity of the complete Hessian, physical inner product,
or choice of time.
