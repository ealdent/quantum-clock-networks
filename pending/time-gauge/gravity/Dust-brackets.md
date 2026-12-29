# The polarized dust bracket

Write \(G(a)=-iH(a)\) for a local lapse \(a\) and \(P(X)=iD(X)\)
for a prescribed spatial vector \(X\). These act on the underlying
real vector space of complex polynomial waves. In
[DustGenerators.lean](DustGenerators.lean), `transport_gen` gives
\[
  P(X)G(a)\psi=G(a)P(X)\psi-G(c)\psi
\]
whenever \(X(a)=c+D_q a[\mathcal L_X q,X\phi]\), with the derivative
taken on the full metric and scalar configuration.

For ultralocal local coefficients \(w,r\), let
\[
  C(w,r)=[G(Tw),G(fr)].
\]
The equal-weight bracket uses \((-i)^2=-1\), hence the order \(f,T\)
of the lapses in the final shift. The derivatives of the common
coefficient cancel in
\((fw)\,d(Tw)-(Tw)\,d(fw)=w^2(f\,dT-T\,df)\).
[Spatial evaluation](DustSpatial.lean) freezes the resulting vector
at the configuration \(z\) only after computing the operator bracket.
[Polarization](DustPolarized.lean) at \(w+r,w,r\) gives
\[
 (C(w,r)\psi)(z)+(C(r,w)\psi)(z)
 =2\left(P\big((wr)(z)\,q(z)^{-1}(f\,dT-T\,df)\big)\psi\right)(z).
\]
No constraint equation on \(\psi\) enters this calculation. It
identifies the sum of the two crossed commutators. A separate formula
for either term alone does not follow.

[The coefficient sum](DustSummed.lean) applies the identity to
\(w=W_i,r=W_j\) over \(i+j=n\). The involution swapping \(i,j\)
doubles the original sum, so one recovers precisely the coefficient
\(\sum_{i+j=n}W_i W_j\) of the convolution square in the shift. All
sums are finite and the coefficient sequence is arbitrary subject
to ultralocality at each order.
