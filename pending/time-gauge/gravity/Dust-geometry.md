# The irrotational dust weight on the smooth ADM domain

Let \(T\) be a smooth periodic dust profile and \(q\) an arbitrary
positive definite spatial metric on the three-torus. The ADM scalar
field remains a separate variable. In [DustGeometry.lean](DustGeometry.lean)
the local quantities are
\[
  \operatorname{dot}(T,f)=q^{ij}\partial_i T\,\partial_j f,\qquad
  B(T)=\operatorname{dot}(T,T).
\]
With \(T\) fixed, `velocity_b` differentiates the inverse relation
\(q^{-1}q=I\) along genuine ADM variations. It gives
\(D_q B[h]=-q^{ik}h_{kl}q^{lj}\partial_iT\,\partial_jT\).
`B_ultra` proves that multiplication by a smooth function commutes
with this derivative. The profile calculation uses the exact identity
\[
  B(T+r f)=B(T)+2r\operatorname{dot}(T,f)+r^2 B(f).
\]
The two derivatives enter the transport equation in different places.
Writing \(X(T)=X^i\partial_i T\), `B_spatial` gives
\[
 X(B(T))=D_q B[\mathcal L_Xq]+2\operatorname{dot}(T,X(T)).
\]
For \(S(f,T)=q^{-1}(f\,dT-T\,df)\), `shift_T` proves
\(S(f,T)(T)=f B(T)-T\operatorname{dot}(T,f)\).

[The positive branch](DustSpeed.lean) uses positivity of
the actual inverse metric to define \(w(T)=(1+B(T))^{-1/2}\) globally.
`speedInv_sq` proves \(w^2(1+B)=1\) and `speedInv_const` gives \(w=1\)
for constant profiles. The metric variation is ultralocal, so this
same weight can be used for both lapses in `common_HH`. The identity
in `speedInv_transport` is
\[
 X(w)=D_q w[\mathcal L_X q]-w^3\operatorname{dot}(T,X(T)).
\]
[Profile variations](DustVariation.lean) identifies the final term as
the actual derivative of \(w\) in the profile direction \(X(T)\).
The derivative is controlled after any fixed finite number of spatial
derivatives. The exact radial value is
\(w(tT)(z,x)=(1+t^2 B(T)(z,x))^{-1/2}\) for every real \(t\).
This identity alone makes no assertion about the convergence of a
radial wave expansion.
