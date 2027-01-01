# A local gravity calculation without spatial symmetry

[The combined theorem](ADMComplete.lean) derives all three classical hypersurface deformation brackets for general relativity coupled to a scalar on a smooth three-torus. Its inputs are an arbitrary symmetric metric with positive determinant, symmetric momentum, scalar field and momentum, smooth scalar potential, cosmological term, two lapses and two shifts. Every positive definite spatial metric in these coordinates is included. The theorem holds before imposing the constraints.

[Smooth vacuum data](ADMVacuum.lean) and [smooth scalar data](ADMScalar.lean) satisfy both constraints everywhere. Changing the kinetic trace coefficient or giving matter a different propagation cone can still produce a nonzero bracket on those data. [The kinetic and potential identity](ADMBridge.lean) isolates the first-order term a candidate quantum calculation must reproduce.

## Conventions and result

Use \(16\pi G=1\). The canonical coordinates are \(q_{ij},\phi\), with symmetric momentum density \(P^{ij}\) and scalar momentum density \(\rho\). Set \(b^{ij}=q^{ij}\), \(v=\sqrt{\det q}\), \(w=1/v\), \(\tau=q_{ij}P^{ij}\). A full contraction counts both off-diagonal entries and pairs symmetric tensors with the symmetrized canonical delta. With constant real coefficients \(\lambda,A,B,\Lambda\), take

\[
 \begin{aligned}
 H[N]&=\int N\left[
 w(P_{ij}P^{ij}-\lambda\tau^2)
 +v(2\Lambda+V(\phi)-R)
 +\frac{A w\rho^2+Bv b^{ij}\partial_i\phi\,\partial_j\phi}{2}
 \right],\\
 D[U]&=\int(P^{ij}\mathcal L_U q_{ij}+\rho\,U^i\partial_i\phi).
 \end{aligned}
\]

The scalar convention agrees with [Kuchař and Romano, Eqs. (8)–(11)](https://arxiv.org/pdf/gr-qc/9501005#page=3) at \(A=B=1,V=0\). The bracket order agrees with [Loll and Pires, Eqs. (17)–(19)](https://arxiv.org/pdf/1407.1259#page=8). Their Lagrangian parameter \(\lambda_L\) gives our **Hamiltonian** coefficient \(\lambda=\lambda_L/(3\lambda_L-1)\) by [their Eq. (9)](https://arxiv.org/pdf/1407.1259#page=5). Thus the Einstein value here is \(1/2\). Integrating the trace term below by parts reproduces the sign and coefficient in [their Eq. (30)](https://arxiv.org/pdf/1407.1259#page=10).

For \(W_i=N\partial_i M-M\partial_i N\) and \(S^i=b^{ij}W_j\), the result is

\[
 \begin{aligned}
 \{D[U],D[V]\}&=D[[U,V]],\\
 \{H[N],D[U]\}&=-H[U^i\partial_i N],\\
 \{H[N],H[M]\}&=D[S]+2(1-2\lambda)\int S^i v\,\partial_i(\tau/v)
 +(AB-1)\int S^i\rho\,\partial_i\phi .
 \end{aligned}
\]

[The normal bracket](ADMBracket.lean) retains both residuals. [The scalar equations](ADMCharacteristics.lean) independently derive \(AB\,b^{ij}\partial_i\partial_j\phi\) as the only term with second spatial derivatives of the scalar in its unit-lapse, zero-shift acceleration. The lower-order terms include the changing volume. The product \(AB=1\) fixes this principal coefficient. Positivity of the scalar kinetic and gradient energies would separately require positive \(A,B\).

## Where the derivatives come from

The general algebraic proof uses three commuting spatial derivations on a real commutative algebra and a linear integral that annihilates each total derivative. [PeriodicSpace.lean](PeriodicSpace.lean) supplies the smooth periodic functions and proves Stokes' formula by actual integration over the period cell. Its normalized average fixes the common measure used both for the generators and their canonical pairing. A domain with a boundary would need the surface terms or appropriate boundary conditions. No assertion about arbitrary spatial topology follows from this instantiation.

* [ADMDeterminant](ADMDeterminant.lean), [ADMLevi](ADMLevi.lean) and [ADMGeometry](ADMGeometry.lean) construct the inverse, positive volume and Levi-Civita connection, including their first variations. In the abstract identities, compatibility, a parallel volume and a torsion-free connection enter as geometric hypotheses. In the concrete torus theorem, they are proved from the input metric.
* [ADMHamiltonian](ADMHamiltonian.lean) evaluates the original density with fields \(a+\epsilon\,\delta a\), retaining the constant and linear coefficients modulo \(\epsilon^2\). The spatial derivations act on both entries. For \(T^{ij}=b^{ik}b^{jl}\delta q_{kl}\) we have \(\delta b^{ij}=-T^{ij}\). [ADMPalatini](ADMPalatini.lean) differentiates the coordinate Ricci expression. Its connection contribution obeys

\[
 v b^{ij}\delta R_{ij}
 =\partial_k\!\left[v\left(\nabla_j T^{jk}
                -b^{ki}\partial_i(q_{jl}T^{jl})\right)\right].
\]

* [ADMVelocity](ADMVelocity.lean) computes the actual momentum derivatives. No spatial derivatives of momenta occur in the density. The normal bracket can therefore be evaluated by differentiating each generator in the configuration direction of the other. Stokes moves the curvature divergence onto the lapse. Products of two lapse gradients cancel by symmetry. [ADMMomentum](ADMMomentum.lean) identifies the resulting divergence with the original Lie-derivative generator. In three dimensions trace reversal leaves the factor \(1-2\lambda\).
* [ADMShifts](ADMShifts.lean) varies the shift generator and proves its bracket. [ADMTransport](ADMTransport.lean) and [ADMCurvature](ADMCurvature.lean) check the connection and curvature rates, including cancellation of second and third derivatives of the shift. [ADMMixed](ADMMixed.lean) derives the weight-one density law for the Hamiltonian and hence the mixed bracket. Only the spatial chain rule \(dV=V_\phi\,d\phi\) enters here. [ADMComplete](ADMComplete.lean) proves that rule for every smooth real potential.

The differential calculation is a first-order algebraic variation of local expressions and their integrals. It does not assert Fréchet differentiability on a completed space of distributions or the existence of a quantum measure.

## Two tests on the constraint surface

[ADMTorus](ADMTorus.lean) proves off-shell equality with the metric shift for every test exactly when \(\lambda=1/2,\ AB=1\), without a restriction on \(\Lambda\) or \(\lambda\). For the **on-constraint** necessity result take \(\Lambda=0\), \(V=0\) and the indefinite kinetic regime \(\lambda>1/3\). Both examples have \(q_{ij}=\delta_{ij}\) and use \(N=1,\ M=f=\sin x^1,\ c=\cos x^1\). The mean of \(c^2\) is \(1/2\).

1. Set \(\phi=\rho=0\). Choose real constants \(D,u,t\) satisfying
   \[
   1-2\lambda+u^2-t^2=0,\qquad
   (1-2\lambda)(1-3\lambda)D^2+t^2/2=0.
   \]
   [ADMVacuum](ADMVacuum.lean) constructs such constants for every \(\lambda>1/3\). Set \(P^{11}=(1-2\lambda)D\), \(P^{22},P^{33}=\lambda D+(1\pm u)f/2\), \(P^{23}=P^{32}=tc/2\), and the remaining components to zero. The divergence vanishes and the kinetic energy is zero. The trace is \(D+f\), and the bracket is \(1-2\lambda\).
2. Now set \(\lambda=1/2\), \(\phi=f,\rho=2\) and \(d=2+f>0\). Use
   \[
   P=\mathrm{diag}\left(d,\,\frac{d^2+4A+Bc^2}{4d},\,
                           \frac{d^2+4A+Bc^2}{4d}\right).
   \]
   [ADMScalar](ADMScalar.lean) verifies smoothness, both constraints and bracket \(AB-1\). At \(A=B=1\) the scalar gradient is timelike throughout the slice.

Consequently requiring the bracket to vanish on **all** initial data satisfying the two original constraints already enforces both coefficients in this regime. These tests do not exclude other theories with additional constraints, a restricted lapse, extra derivative couplings or a different phase space. In particular, constant mean curvature removes the trace residual on the restricted data.

## The coefficient for quantization

[ADMBridge](ADMBridge.lean) uses \(\lambda=1/2,\ A=B=1\). Let \(U_N\) be the potential obtained by setting \(P=\rho=0\). Define the map giving half the kinetic velocities by

\[
 A_N(P,\rho) =
 \left(Nw(qPq-\tfrac12\tau q),\,\tfrac12 Nw\rho\right).
\]

The pairing with a second momentum is symmetric under interchange. The derivative \(dU_N[h,a]\) is a real linear functional on covariant metric and scalar variations. On symmetric \(h\) it agrees with the directly varied second-order density. The checked identity for arbitrary momenta is

\[
 2\left(dU_N[A_M(P,\rho)]-dU_M[A_N(P,\rho)]\right)
 =\int\left(P^{ij}\mathcal L_S q_{ij}+\rho\,S^i\partial_i\phi\right).
\]

This is the contracted first-order identity. It follows by cancellation of the local kinetic variation and the previously derived normal bracket. A quantum implementation still has to control coincident functional derivatives, lower-order terms, the common domain, possible anomalies and the physical inner product.
