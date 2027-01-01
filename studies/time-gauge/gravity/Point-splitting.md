# What the single-action point split proves

Fix a smooth configuration \(z\) on the three-torus with period \(2\pi\).
Write \(F\) for a real polynomial in integrated local densities. Let
\(H_F\) denote its full second variation, as a map from test variations
to smooth covector fields. The existing [variation calculus](FunctionalJets.lean)
proves that this map differentiates the tested gradient along actual
configuration curves. Write \(H_F=D_F+M_F\), where \(D_F\) differentiates
one local factor twice and \(M_F\) differentiates distinct factors.

## Identifying the smooth kernel

[SplitContact](SplitContact.lean) proves that for \(v,w\) with pointwise
disjoint nonzero sets across all components,

\[
  \langle H_F v,w\rangle=\langle M_Fv,w\rangle.
\]

The proof works even if the closed supports touch. Multiplication by any
component of \(w\) kills \(v\). Each commutator with this multiplication
then multiplies the value of \(D_Fv\) by the negative of that component.
A high enough commutator is zero by finite differential order. Wherever
the component is nonzero, \(D_Fv\) must vanish.

[SplitKernel](SplitKernel.lean) constructs smooth periodic rows \(K_F(x,i)\)
with
\[
  (M_F v)_i(x)=\sum_j\int K_F(x,i;y,j)\,v_j(y)\,d\mu(y).
\]
Here \(\mu\) is the normalized period-cell measure. The kernel is symmetric
under interchange of the two indexed points, jointly smooth and independent
of the polynomial expression representing \(F\). Products contribute both
orders of the two gradients. A single integral contributes no regular row.

[SplitUniqueness](SplitUniqueness.lean) proves a stronger uniqueness
statement. Any integral kernel with smooth rows representing \(H_F\) modulo
a finite-order contact map must agree everywhere with \(K_F\), including at
coincidence. The competing kernel need not have finite rank. It suffices
that an iterate of the commutator with multiplication by \(\sin(x_0)\)
kills the residual. On each row, that commutator multiplies the input by
\(\sin(y_0)-\sin(x_0)\). The sine multiplier has no nonzero smooth
eigenfield. This proves uniqueness **under the stated contact condition**.
The disjoint-test identity is proved separately.

## Taking a punctured limit

[SplitKinetic](SplitKinetic.lean) integrates the kernel after applying the
kinetic map in its second variable. For the Einstein-scalar symbol,
[ADMSplit](ADMSplit.lean) proves that this map commutes with all smooth
multipliers, so it is pointwise. In components the resulting expression is

\[
  \mathcal K_d F(z)
   =\sum_{i,j}\int A_{N,ij}(z;x+d)\,K_F(x,i;x+d,j)\,d\mu(x).
\]

The symbol acts on the second gradient before translation. In particular,
for a product of two local integrals with momenta \(p,r\), the integrand
summed over \(i\) is
\(p_i(x)(A_N r)_i(x+d)+r_i(x)(A_N p)_i(x+d)\).
The two terms need only coincide after integration at \(d=0\).
Continuity under all three integrations follows from joint continuity
on a compact cell. [SplitPaths](SplitPaths.lean) uses a periodic probe to
distinguish the two torus points for all sufficiently small nonzero \(d\).

[SplitOperator](SplitOperator.lean) makes
\(-\mathcal K_d F(z)+U_N(z)F(z)\) a well-defined complex-linear functional
on the complex wave domain at each \(z,d\). For the actual Einstein-scalar
generator, `splitNormal_path` proves
\[
  \lim_{d\to 0,\,d\ne0}\widehat H_{N,d}\psi(z)
       =(\widehat H_N\psi)(z)
\]
along any family of constant spatial displacements tending to zero through
nonzero vectors. The theorem `splitNormal_axis` specializes to
\(d=\epsilon e_0\) from either side.

[SplitExample](SplitExample.lean) checks a nonconstant finite-separation
case on every configuration. Choose the lapse \(N=v(z)\) at the test
configuration and hold this spatial function fixed. For
\(F=(\int \sin(x_0)\phi(x)\,d\mu(x))^2\) the answer is
\(\mathcal K_d F(z)=\cos(d_0)/2\). Every \(0<|\epsilon|<2\pi\)
on the first axis changes the finite-separation value from its limit.

## Scope

This is a pointwise limit at fixed configuration and wave. Components at
different points are compared in the chosen periodic coordinate frame.
The proof does not claim a covariant finite-distance regulator, a unique
choice among all counterterm prescriptions, or convergence in an operator
topology. A finite-separation functional need not belong to the original
wave domain. No products or commutators of finite-separation operators are
taken, so no simultaneous regulator limit for two actions follows.
