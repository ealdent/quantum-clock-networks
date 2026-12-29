# ADM coefficients for the operator calculation

All definitions are in `ADM.Symbol`. A `Field R` is a pair `Tensor R × R`.
Write \(p=(P,\rho)\) for a tensor and scalar momentum density and
\(h=(H,a)\) for a metric and scalar perturbation. The metric indices in
\(H=\delta q\) are down. The contraction \(P^{ij}H_{ij}+\rho a\) already
has density weight one. Write \(\langle p,h\rangle\) for its integral,
implemented by `test L p h`.

[ADMSymbol](ADMSymbol.lean) defines \(v_X=(\mathcal L_X q,X\phi)\)
and \(B_X h=dv_X[h]=(\mathcal L_X H,Xa)\). The shift is fixed during
differentiation. The exact derivative `dv_exact` has no remainder.
Theorem `adjoint_test` applies Stokes to give
\(\langle p,B_X h\rangle=\langle B_X^*p,h\rangle\), where `adjoint` is
**minus** the Lie derivative of the two weight-one momenta. The sign in
`shift_commutator` is \(B_X v_Y-B_Y v_X=v_{[X,Y]}\).

[ADMKineticMap](ADMKineticMap.lean) uses \(w=1/\sqrt{\det q}\),
\(\tau_P=q_{ij}P^{ij}\) and \(K(P)=qPq-\tau_Pq/2\). The map
\(A_Np=Nw(K(P),\rho/2)\) gives half the configuration velocities.
With \(\delta w=-w q^{ij}H_{ij}/2\), `kinetic_derivative` checks the
constant and linear terms of the same expression modulo \(\epsilon^2\),

\[
 dA_N[h]p=N\delta w(K(P),\rho/2)
  +Nw\left(HPq+qPH-\tfrac12(P^{ij}H_{ij})q-\tfrac12\tau_P H,0\right).
\]

The map is independent of \(a\). Theorem `ultralocal_map` gives
\(dA_M[A_N r]q'=dA_N[A_M r]q'\) pointwise, before contraction with
any test momentum. The maps `ALinear` and `dALinear` are linear and
bilinear over the spatial algebra. The integrated pairing and the shift
actions `pairing`, `shiftLinear` and `adjointLinear` are real linear
in each argument they act on.

[ADMCovariance](ADMCovariance.lean) derives the pointwise law
`adjoint_map` for symmetric transported tensor momentum \(r.1\),

\[
 dA_N[v_X]r-B_X(A_Nr)-A_N(B_X^*r)=-A_{X(N)}r .
\]

Symmetry of the kinetic pairing and the adjoint identity give
`kinetic_covariance`,

\[
 \langle p,dA_N[v_X]r\rangle-\langle p,B_X(A_Nr)\rangle
 -\langle r,B_X(A_Np)\rangle=-\langle p,A_{X(N)}r\rangle .
\]

Theorem `massless` gives \(dU_N[v_X]=-U_{X(N)}\) with arbitrary
cosmological constant. Theorem `potential_covariance` permits any local
scalar potential satisfying the chain rule. Theorem `bridge_test`
restates the [two-normal potential identity](ADMBridge.lean) using
the same pair type, with test momentum independent of the fixed state.

All identities refer to the classical coefficients. They do not by
themselves define products of singular functional derivatives or prove
that a quantization represents the full constraint algebra.
