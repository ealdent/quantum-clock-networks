# Exact spatial invariance and kinetic action

[InvariantPhase.lean](InvariantPhase.lean) proves `ADM.Quantum.InvariantPhase.trial_properties` on the smooth three-torus ADM configuration space. The metric is any admissible positive definite metric, and the real scalar is unrestricted. Write \(v=\sqrt{\det q}\) and \(I[a]\) for the existing normalized spatial integral. For every integer \(n\ge 1\) the same polynomial wave \(\psi_n\) satisfies
\[
 D_X\psi_n=S_{N,M}\psi_n=0,\qquad K_N\psi_n=I[Nv],\qquad
 |\psi_n(q,\phi)|\le \frac{I[v(1+\phi^2)]^2}{3n^2}.
\]
These equalities hold for all shifts \(X\) and all lapses \(N,M\). Here \(S_{N,M}\) uses the field-dependent inverse-metric shift. Spatial invariance here means membership in the joint kernel of the stated infinitesimal generators. The convention is \(K_N=-\mathrm{HJ.gravK}_N\), so the kinetic term in the quantum normal operator sends \(\psi_n\) to **minus** the smeared volume. This calculation uses the mixed Hessian prescription on polynomial waves. It supplies neither a configuration measure nor a solution of the full normal constraint.

## Local phase and its derivatives

[InvariantPhaseLocal.lean](InvariantPhaseLocal.lean) defines \(f=1+\phi^2\), \(c=f^{-1/2}\), \(s=\phi c\) and the pair \(c_n,s_n\) by repeated real multiplication representing \((c+i s)^n\). Set \(C_n=f c_n\) and \(S_n=f s_n\). The local density algebra already contains all these functions. [InvariantPhaseDerivative.lean](InvariantPhaseDerivative.lean) proves the chain rule for both spatial derivatives and arbitrary configuration variations. For any real algebra derivation \(\delta\),
\[
 \delta(C_n,S_n)=(2\phi c_n-ns_n,\ 2\phi s_n+nc_n)\,\delta\phi.
\]
Writing \(C'_n,S'_n\) for this row, the identities `norm_sq`, `dot`, `slope_sq` and `wedge` give
\[
 C_n^2+S_n^2=f^2,\quad C_n C'_n+S_n S'_n=2\phi f,\quad
 (C'_n)^2+(S'_n)^2=4\phi^2+n^2,\quad
 C_n S'_n-S_n C'_n=n f.
\]

## ADM kinetic map and spatial shifts

For a local weight \(a\) with \(\delta a=a'\delta\phi\), [InvariantPhaseSymbol.lean](InvariantPhaseSymbol.lean) derives the actual momentum of \(I[va]\) and its image under the ADM kinetic map,
\[
 A_N dI[va]=(-Na\,q/4,\ Na'/2).
\]
[InvariantPhaseSpatial.lean](InvariantPhaseSpatial.lean) pairs the momentum with \((\mathcal L_X q, X\phi)\). For weights also obeying the spatial chain rule, the two contributions cancel by integration by parts on the torus. This calculation works separately at each configuration and allows the shift to depend on that configuration.

[InvariantPhaseKinetic.lean](InvariantPhaseKinetic.lean) uses the corresponding bilinear identity
\[
 K_N(I[va]I[vb])=I[Nv(a'b'-3ab/4)].
\]
The factor \(-3/4\) comes from the three-dimensional DeWitt trace and the two orders of the mixed derivative. In particular,
\[
 W_n=I[vC_n]^2+I[vS_n]^2,\qquad
 K_N W_n=I[Nv(4\phi^2+n^2-3 f^2/4)].
\]
Thus \(\psi_n=(W_{2n}-W_n)/(3n^2)\) cancels both field-dependent terms exactly.

[InvariantPhaseWaves.lean](InvariantPhaseWaves.lean) bounds the Euclidean length of the integrated pair by \(I[vf]\) using pointwise Cauchy–Schwarz followed by positivity of the torus average. Since both squared lengths are in \([0,I[vf]^2]\), their difference has absolute value at most \(I[vf]^2\). The resulting convergence is pointwise in the ADM configuration. Any extension to a norm on configuration space needs separate hypotheses.
