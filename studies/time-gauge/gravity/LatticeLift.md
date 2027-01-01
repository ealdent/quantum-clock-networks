# Lifting finite TT data through the nonlinear vacuum constraints

Take the flat three-torus, zero scalar data, \(c\ne0\) and \(\Lambda=3c^2/16\). Put \(h=F_S(x)\), \(k=F_S(p)\) for the real transverse trace-free (TT) synthesis in [LatticeCharge](LatticeCharge.md). The three charges are \(Q_j=\langle k,\partial_jh\rangle\), the sums of signed angular momenta weighted by the lattice components. The parameter \(t\) measures perturbation amplitude.

## Checked in Lean

In `ADM.Quantum.LatticeLift`, `all_orders_iff` in `LatticeLiftCriterion` proves that \(Q=0\) is **necessary and sufficient** for one sequence of symmetric momentum coefficients with the prescribed first term and the following property. For every \(n\ge0\), take
\[
 q(t)=\delta+t h,\qquad
 \Pi_n(t)=c\,dV(q(t))+P_n(t),\qquad
 P_n(t)=\sum_{\ell=0}^n t^{\ell+1} A_\ell,\quad A_0=k .
\]
Then \(H[N]/t^{n+1}\to0\) and \(D[X]/t^{n+1}\to0\) for every smooth lapse and shift, using the full ADM functionals. The path uses the configuration region's fallback outside its chart and agrees with the displayed metric near zero. The test `SolvesOrders` contains no auxiliary condition on charges or means. `second_necessary` needs only the second truncation. `finite_fourier_iff` gives finite real Fourier corrections orthogonal to every nonzero-frequency TT mode. No fixed cutoff on the generated frequencies is imposed.

For vanishing charge, `lift` gives a stronger certificate. `Stage.identities` proves exact factorization of the actual constraints by \(t^{n+2}\) on a neighbourhood of zero. The energy remainder is jointly smooth there by `Taylor.smooth` and has a finite Fourier value at zero. The momentum remainder is independent of \(t\). `Lift.smooth_extension` in `LatticeLiftExtension` places every truncation in the same smooth `LatticeCharge.Extension` class used for necessity. In particular the momentum derivative is \(cV''(\delta)h+k\).

## How the construction works

Let \(v=\sqrt{\det q}\). For the shifted momentum the scalar density and vector source are
\[
 E=v^{-1}\left(P^{ij}q_{ia}q_{jb}P^{ab}
      -\tfrac12(q_{ij}P^{ij})^2\right)-\tfrac c2 q_{ij}P^{ij}-vR(q),\qquad
 B_j(q,P)=P^{ab}\partial_j q_{ab}-2\partial_a(P^{ab}q_{jb}).
\]
`initial_energy` in `LatticeLiftEnergy` verifies the first identity. `initial_shift` in `LatticeLiftFlux` verifies \(D[X]=\operatorname{avg}(X^j B_j)\) by periodic integration by parts, including cancellation of \(c\,dV\). In particular \(B(\delta,P)=-2\operatorname{div}P\). `scalar_quadratic` derives \(R(\delta+th)=t^2G(t)\) using the actual Levi-Civita variation. `Taylor.peel` divides a vanishing expression by \(t\) while retaining a regular quotient, using \(v-1=(\det q-1)/(v+1)\) at the square root.

At order \(m\ge2\), write \(E=t^m F(t)\) and \(B=t^m B(h,A_{m-2})\). Add \(t^m A_{m-1}\) to the shifted momentum. The required equations are
\[
 \operatorname{tr} A_{m-1}=2F(0)/c,\qquad
 \operatorname{div} A_{m-1}=\tfrac12 B(h,A_{m-2}).
\]
The mean on the right vanishes by \(Q=0\) at \(m=2\) and by TT orthogonality thereafter. `right_inverse` solves the finite Fourier problem. For a nonzero frequency \(p\), trace \(\tau\) and radial target \(b=A p\), choose
\[
 r=\frac{p\cdot b}{|p|^2},\quad a=\frac{\tau-r}{2},\quad
 u=\frac{b-(r+a)p/2}{|p|^2},\qquad A=p u^T+u p^T+aI .
\]
The zero frequency can use a pure trace. `Stage.extend` proves the exact induction step, including the quadratic momentum terms.

## Analytic local existence argument

For the checked existence proof with a common amplitude interval, see [LatticeExact](LatticeExact.md). It uses uniform Fourier estimates and a direct iteration. The following complementary argument explains the role of the implicit function theorem and the choice of complement.

This argument is separate from the `LatticeLift` Lean results. Fix \(\sigma>0\). Use real periodic functions with conjugate-symmetric Fourier coefficients and norm \(\|f\|_W=\sum_p e^{\sigma|p|}|\hat f_p|\). Give \(W_{-1}\) the additional factor \((1+|p|)^{-1}\) in the sum. Both are Banach by weighted absolute summation. The triangle inequality makes \(W\) an algebra, and differentiation is bounded \(W\to W_{-1}\). All derivatives of elements of either space converge uniformly, since the exponential dominates each polynomial in \(|p|\). Use these spaces componentwise.

Let \(\mathcal C\) be the closed subspace of symmetric \(W\)-tensors with each nonzero frequency coefficient in the complexification of the space \(p u^T+u p^T+aI\), and the constant coefficient pure trace. Set \(P=t k+Z\) with \(Z\in\mathcal C\). Consider the map
\[
 \mathcal F(t,Z)=\big(E(\delta+t h,P),\ (1-\operatorname{avg}) B(\delta+t h,P)\big)
 \quad\text{in } W\times(W_{-1}^{\,3})_0 .
\]
The subscript means zero mean. Near zero \(q\) is positive and the determinant near one in \(W\), so reciprocal and square root converge by scalar power series. Eliminate derivatives of \(q^{-1}\) by the inverse rule. Then \(R\) uses only \(q^{-1},\partial q,\partial^2 q\), analytic in \(W\) since \(h\) is finite Fourier. For \(B\) one differentiates \(qP\) after multiplication in \(W\). Thus the map is real analytic near zero.

The partial derivative in \(Z\) there is \((-c\,\operatorname{tr} Z/2,-2\operatorname{div} Z)\). At \(p\ne0\) the displayed inverse applies with \(\tau=-2\hat E/c\), \(b=i\widehat B/2\) in the convention \(e^{ip\cdot x}\). It respects conjugate symmetry and gives \(|A|\le C(|\tau|+|b|/|p|)\) with a dimension-only constant. Since \(|p|\ge1\), this bounds the inverse in the required norms. The kernel is zero because a kernel coefficient is TT and in its orthogonal complement. At zero the trace fixes the pure trace. Also \(\mathcal F(0,0)=0\) and \(\partial_t\mathcal F(0,0)=0\) by the TT identities.

The analytic implicit function theorem gives a locally unique small \(Z(t)\in\mathcal C\), with \(Z(0)=Z'(0)=0\), solving \(\mathcal F=0\). The discarded mean is exactly \(t^2Q\) since \(\partial_j h\) is TT with zero mean and \(Z(t)\) is orthogonal to it. Thus \(Q=0\) gives genuine nearby smooth vacuum initial data solving **all** constraints. Conversely [the translation test](LatticeCharge.md) excludes a general smooth extension if \(Q\ne0\). The analytic solution's Taylor coefficients are finite Fourier by the same recurrence and the coefficientwise inverse. The Lean predicate `Correction` leaves the constant traceless part unrestricted, so this argument makes no claim of convergence for every arbitrary choice satisfying that weaker predicate.

This local classical constraint result establishes neither nonlinear spacetime evolution nor a quantum state, and it does not cover the time-symmetric branch \(c=0\).
