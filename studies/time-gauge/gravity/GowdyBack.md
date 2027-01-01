# Finite-mode quantum reconstruction in polarized Gowdy vacuum

Import [GowdyBack.lean](GowdyBack.lean). The namespace is `ADM.Gowdy.Back`. Time \(t>0\) is the areal coordinate, \(x\) has period \(2\pi\), and \(\hbar=1\). The scalar and metric normalization follows [GowdyGeometryFields.lean](GowdyGeometryFields.lean). The result concerns the reduced field and the constraint primitive \(\Gamma\) associated with the classical \(\gamma\).

## The operator primitive

Take any finite family of smooth real periodic wave solutions \(u_i\) and fixed operators \(A_i\) in a real algebra. Let \(G(u)\) be the classical reconstruction normalized at \((1,0)\) from [GowdyGeometryPotential.lean](GowdyGeometryPotential.lean). Define

\[
 \Phi=\sum_i u_i A_i,\qquad
 \Gamma=\frac12\sum_{ij}
 \big[G(u_i+u_j)-G(u_i)-G(u_j)\big]A_iA_j .
\]

[Polarization](GowdyBackPolar.lean) and [ordered products](GowdyBackPacket.lean) give `Packet.wave_eq`, `gamma_t` and `gamma_x`. Under every algebraic real linear functional the actual derivatives satisfy

\[
 \Phi_{tt}+t^{-1}\Phi_t-\Phi_{xx}=0,\qquad
 \Gamma_t=\frac t2(\Phi_t^2+\Phi_x^2),\qquad
 \Gamma_x=\frac t2(\Phi_t\Phi_x+\Phi_x\Phi_t).
\]

These functionals separate algebra elements. This constructs a simultaneous primitive of both sources with no assumption of commutativity. Multiplication in a mode truncation keeps all products, including spatial frequencies beyond the chosen set. There is no projection of the quadratic source back onto the original modes.

## Translation and periodicity

[The real frame](GowdyBackFrame.lean) allows any finite set of distinct positive integers and also includes the homogeneous mode. Its orthonormal functions for \(dx\) are \(1/\sqrt{2\pi}\), \(\cos(kx)/\sqrt\pi\), and \(\sin(kx)/\sqrt\pi\). `Cutoff.first n` chooses \(1,\ldots,n\). The independent initial operators \(Q_i,P_i\) propagate by the two real fundamental solutions with \(P_i=t\,\partial_t Q_i\). [The integrated constraints](GowdyBackCharge.lean) give the jump of \(\Gamma\) at every positive time.

On the common domain \(\mathbb C[X_i]\), \(Q_i=X_i\), \(P_i=-i\partial_{X_i}\). [The polynomial representation](GowdyBackPolynomial.lean) and [the Wronskian calculation](GowdyBackEvolution.lean) prove the canonical commutators, including at arbitrary positive time. Equations `angular_J` and `field_translates` give

\[
 J=\int_0^{2\pi}\Gamma_x\,dx
   =\sum_k k(Q_{k,s}P_{k,c}-Q_{k,c}P_{k,s}),\qquad
 i[J,\Phi]=\Phi_x,\qquad
 \Gamma(t,x+2\pi)-\Gamma(t,x)=J .
\]

[The sign](GowdyBackAngular.lean) corresponds to the positive \(x\)-derivative. `Polynomial.periodic_iff_physical` proves that \(x\mapsto\Gamma(t,x)\psi\) is periodic exactly when \(\psi\in\ker J\). The output need not belong to the kernel. In [the one-pair counterexample](GowdyBackLocal.lean), the input \(1\) belongs to the kernel, while \(\Gamma_t(1,0)1=X_{1,s}^2/(2\pi)\) does not. Differentiation proves that some positive time has periodic \(\Gamma(t,\cdot)1\) with \(\Gamma(t,0)1\notin\ker J\).

## A physical mean and its time dependence

The position-independent change of the mean is

\[
 M(t)=\frac{1}{2\pi}\int_0^{2\pi}[\Gamma(t,x)-\Gamma(1,x)]\,dx,
 \qquad M'(t)=\frac{H(t)}{2\pi},
 \quad H(t)=\int_0^{2\pi}\Gamma_t(t,x)\,dx .
\]

[The spatial and temporal integral identities](GowdyBackMean.lean) remove the additive integration constant. [Skewness of spatial differentiation](GowdyBackGauge.lean) gives \([J,M(t)]=0\), so [`meanObservable`](GowdyBackPhysical.lean) acts within the polynomial constraint kernel. The same [Hamiltonian](GowdyBackHamiltonian.lean) gives \(\partial_t Q_i=i[H,Q_i]\), \(\partial_t P_i=i[H,P_i]\) by `position_evolution` and `momentum_evolution`.

For every nonempty cutoff, `mean_separates` proves \((M(s)-M(t))1\ne c\,1\) for distinct positive \(s,t\) and \(c\in\mathbb C\). The proof tests \(A\) by the real part of \((A1)(\mathbf 1)-(A1)(\mathbf 0)\). For \(A=H(t)\) this equals

\[
 \frac t2\sum_i\left[(p_i^0(t)/t)^2+k_i^2(q_i^0(t))^2\right],
\]

where \((q_i^0,p_i^0)\) starts at \((1,0)\). The Wronskian makes the sum strictly positive when a positive frequency is present. Hence [the tested mean is strictly increasing](GowdyBackMonotone.lean). The test annihilates scalar operators and survives scalar shifts of the primitive.

This last statement separates operators algebraically. Bare polynomials, including \(1\), are not normalized Schrödinger states on Lebesgue space. The test is not a positive quantum expectation or a clock measurement. There is no claim here of self-adjointness, unitary implementation, an infinite-cutoff limit, or satisfaction of a quantized nonlinear metric equation beyond the stated reduced reconstruction identities.
