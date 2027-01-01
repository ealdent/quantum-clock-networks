# The classical tensor Hamiltonian from the ADM symbol

At unit lapse let \(A_z\) be the existing kinetic kernel,
\(V(z)\) the total volume and \(U(z)\) the integrated curvature and scalar
gradient potential with zero scalar self-interaction. The classical
symbol uses the same ADM potential as the polynomial operator.
In the normalization of this project it is
\[
  H_\Lambda(z,\pi)=\langle\pi,A_z\pi\rangle+2\Lambda V(z)+U(z).
\]
The brackets here are the real integrated contraction of metric and
scalar fields. No Hilbert space measure enters.

## Exact shift before expanding

At every admissible configuration let \(D_z=(q,0)\) be the metric
dilation. The ADM identities \(A_z dV=-D_z/4\) and
\(\langle dV,A_z dV\rangle=-3V/8\) give, for \(c^2=16\Lambda/3\),
\[
 H_\Lambda(z,c\,dV(z)+P)
    =\langle P,A_zP\rangle+U(z)-\frac c2\langle P,D_z\rangle .
\]
This is `characteristic_shift` in `HJCharacteristic.lean`.
The definition `movingADM` adds back \(c\langle P,D_z\rangle/2\).
The momentum shift has derivative \((v,p)\mapsto p+cV''v\) in its
momentum component. Symmetry of \(V''\) cancels the extra contribution
to the canonical alternating pairing, as proved in
`movedMomentum_deriv` and `characteristic_canonical`.

## One normalized gravitational polarization

Write \(a=e^{s/2}\), \(z_s=(a^2\delta,0)\). Use a positive integer
frequency \(k\) along the first torus coordinate, and a real
transverse trace-free sine mode \(v\) with plus and cross amplitudes
\((b,d)\), \(b^2+d^2=1\). Its scalar slot vanishes. Put
\(v_s=a^2v\) and \(P_s=a^{-2}v\). Both off-diagonal tensor slots
contribute to the normalization. The tested identities are
\[
 \langle P_s,v_s\rangle=1,\qquad A_{z_s}P_s=a^{-3}v_s,\qquad
 \tfrac12\langle U''(z_s)v_s,v_s\rangle=\tfrac14ak^2.
\]
The first two follow from the rescaled determinant, reciprocal volume
and index lowering in `HJTensorKinetic.lean`. The third uses finite
dilation of the full Hessian in `HJTensorQuadratic.lean`. The dual
annihilates the prescribed infinitesimal spatial shifts at \(z_s\).
The canonical pairing on mode variations \((x,p),(y,r)\) is
\(xr-yp\), including the momentum translation.

## A limit of the actual symbol

Along the admissible line \(z_\epsilon=z_s+\epsilon x v_s\) near zero
let \(P_\epsilon=\epsilon p P_s\). Then \(\langle P_\epsilon,
D_{z_\epsilon}\rangle=\epsilon^2px\) exactly. In `HJTensorSymbol.lean`,
`tensor_symbol_limit` proves the two-sided limit
\[
 \lim_{\epsilon\to0}
 \frac{H_\Lambda(z_\epsilon,c\,dV(z_\epsilon)+P_\epsilon)
       +\tfrac c2\langle P_\epsilon,D_{z_\epsilon}\rangle}{\epsilon^2}
   = a^{-3}p^2+\tfrac14ak^2x^2 .
\]
Without compensation the limit has the additional term
\(-cpx/2\), by `tensor_symbol_with_drift`. The proof uses the mean
value inequality and tested derivatives of the integrated functionals.
It requires no analyticity or expansion of an infinite mode sum.

This is a classical quadratic calculation on the specified directions.
It does not establish a nonlinear constraint reduction, a quantization
of these modes or an inner product on the gravitational wave space.
