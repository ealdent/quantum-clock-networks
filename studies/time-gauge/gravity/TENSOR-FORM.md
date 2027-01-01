# A nonlocal graviton boundary response on the full torus

The [interacting ground series](INTERACTING-UV.md) fails a second-derivative test at finite volume. The [local boundary candidates](HELICITY.md) have a sign problem. A different initial datum works at **quadratic order in the gravitational perturbation**. It treats every nonzero lattice momentum, gives the same damping to both helicities and reproduces the known normalized mode wave. The construction changes the datum. It does not sum the original constant-datum series.

Use `ADM.Quantum.TensorForm`. The two proofs meeting here are the [ADM tensor calculation](LatticeTT.md) and the [Euclidean action criterion](REGULAR-END.md). Each is independent of the scalar white-noise interpretation.

## A convergent bilinear form

For one representative of each pair \(p,-p\in\mathbb Z^3\setminus\{0\}\), use the first nonzero component positive. Take two real polarizations and both sine and cosine. Write \(e_j\) for the resulting unit perturbations in the original smooth fields, \(k_j=|p|\) and \(v_j=\langle e_j,v\rangle\). At the flat unit torus let \(L=2U''_1\) act by the actual integrated ADM potential Hessian. Then
\[
    Le_j=k_j^2 e_j,\qquad
    \sum_j k_j^4 v_j^2\le C(v),\qquad C(v)=\langle Lv,Lv\rangle.
\]
[TensorFormBessel](TensorFormBessel.lean) and [TensorFormBasis](TensorFormBasis.lean) prove this by applying the finite projection estimate to \(Lv\). It does not require completeness of the Fourier basis in an unspecified metric measure.

For \(\Re z\ge0\) define
\[
    B_z(v,w)=\sum_j\frac{k_j^3 v_jw_j}{1+k_jz}.
\]
[TensorFormMajorant](TensorFormMajorant.lean) and [TensorFormLimit](TensorFormLimit.lean) prove absolute convergence on all smooth tests and the estimates
\[
   |B_z(v,w)|\le \tfrac12[C(v)+C(w)],\quad
   |B_z(v,w)-B_y(v,w)|\le \tfrac12 |z-y|[C(v)+C(w)] .
\]
This includes the imaginary axis and \(z=0\). It is stronger than passing to the limit at each fixed \(k\). The rate is uniform on sets of bounded \(C\).

[TensorFormPositive](TensorFormPositive.lean) and [TensorFormBilinear](TensorFormBilinear.lean) prove symmetry, real bilinearity and strict positivity of the real part on the quotient by tests with all \(v_j=0\). Spatial gauge directions, pure trace and scalar tests are invisible. This quotient omits homogeneous tensor moduli. It is an explicit space of measured transverse trace-free data. It is not asserted to be the whole space of gravitational perturbations modulo coordinate changes.

[TensorFormStanding](TensorFormStanding.lean) proves the action at arbitrary phase on every transverse trace-free polarization. [TensorFormHelicity](TensorFormHelicity.lean) verifies that the actual Chern Hessian has eigenvalues \(\pm k^3\) while \(B_0\) assigns \(+k^3\) to both. [LatticeTTAbsolute](LatticeTTAbsolute.lean) proves uniqueness as a positive square root on finite tensor sums. [LatticeTTResponse](LatticeTTResponse.lean) rules out representing even the real diagonal response by a finite differential Hessian with smooth coefficients. That last obstruction needs only two quadratures on one ray, with **no** extra naturality assumption about coverings.

## The phase matters

For the background \(q=e^s I\), \(a=e^{s/2}\), \(H=-c/4\), let \(z=i/(Ha)\). First shift out the homogeneous volume momentum as in [the symbol calculation](HJ-TENSOR-SYMBOL.md). Define
\[
  Q_{c,s}(v,w)=i\,s_0''(q)[v_s,w_s]
                  -\frac{B_z(v,w)}{2H^2},\qquad
  W_{c,s}(v)=\exp[Q_{c,s}(v,v)/2],
\]
where \(s_0=4U_1/c\) is the [first Hamilton–Jacobi correction](HJPhase.lean) and \(v_s\) is the metric-stretched variation. On a tensor at frequency \(k\) the first term contributes \(k^2/(2H^2z)\) times the pairing. [TensorFormPhase](TensorFormPhase.lean) verifies its sign and obtains
\[
 Q_{c,s}(e_j,w)=iK_{k_j}(a)\langle e_j,w\rangle,\qquad
 iK_k(a)=\frac{1}{2H^2}\left(\frac{k^2}{z}-\frac{k^3}{1+kz}\right).
\]
At \(s=2Ht\), [`matches_wave`](TensorFormWave.lean) proves \(\psi_k(t,x)=\psi_k(t,0)W_{c,s}(xe)\) for each real unit standing tensor, where \(\psi_k\) is the normalized oscillator solution. The remainder after subtracting the curvature phase differs from its boundary value by at most \([C(v)+C(w)]/(4|H|^3 a)\). [TensorFormDamping](TensorFormDamping.lean) gives
\[
 \log |W_{c,s}(v)|=-\frac{\Re B_z(v,v)}{4H^2}.
\]
The modulus is strictly below one exactly for a visible tensor component. The formula is a wave **ratio on smooth tests**. An infinite product of normalizations is neither needed nor claimed. See [the Hilbert-space construction](DeSitterFlow.md) for what exists as a vector.

The local constraint recursion for polynomial waves does not automatically act on this nonlocal function. In particular, the full interacting Wheeler–DeWitt problem would require a definition and control of second-derivative contractions for such data and of the non-quadratic terms.
