# Volume phase on complex polynomial waves

[HJWaves.lean](HJWaves.lean) uses the common ADM vector space of
complex-valued polynomial functions on smooth metric and scalar
configurations. The seed is the constant function \(1\).
\(M_a\) multiplies by the integrated atom \(a\). \(K_N\) is the
negative mixed Hessian with zero multiplication term. This is the
same contact subtraction as in the original ADM normal.

The commutator is \([A,B]=AB-BA\).
[HJProducts.lean](HJProducts.lean) gives, for arbitrary smooth
lapses, shifts and local labels,
\[
  K_N1=K_N a=D_X1=[K_N,M_a]1=0,\qquad
  [[K_N,M_a],M_b]=-2 M_{\Gamma_N(a,b)},\qquad
  [D_X,M_a]=-i M_{\delta_X a}.
\]
Multipliers commute. A third commutator of the normal with any three
multipliers therefore vanishes. The double commutator identity is on
the full wave space, including products of arbitrarily many atoms.

Let \(V_N\) denote the smeared volume, \(V=V_1\) and \(U_N\) the
curvature plus scalar-gradient term. [HJTilt.lean](HJTilt.lean) proves
\[
 H_{\Lambda,N}=K_N+M_{U_N}+2\Lambda M_{V_N},\qquad
 [[H_{\Lambda,N},M_V],M_V]=\tfrac34 M_{V_N}.
\]
For real \(c\) such that \(3c^2/8=2\Lambda\) the finite bracket
polynomial is exactly
\[
 H_{\Lambda,N}+ic[H_{\Lambda,N},M_V]
 +\tfrac{(ic)^2}{2}[[H_{\Lambda,N},M_V],M_V]
 =K_N+ic[K_N,M_V]+M_{U_N}.
\]
The identity holds for either sign of \(c\). The spatial generator
commutes with the total volume multiplier. With the gradient potential
omitted the shifted operator annihilates the constant wave for every
lapse. Restoring the gradient potential leaves the residual \(U_N\).

This is the algebraic volume phase shift. No action of \(e^{icV}\) on the polynomial space,
exponential convergence, or completion of the space is assumed.
