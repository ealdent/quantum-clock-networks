# A positive quadratic bound for the smooth ADM normal

Fix a smooth configuration \(z\), a smooth lapse \(N\), a scalar interaction
and \(\Lambda\). Let \(K_p^{ij}(x,y)\) be the regular part of the Hessian
of a complex polynomial wave, as in [KernelControlWave.lean](KernelControlWave.lean).
The indices cover the metric and scalar components. Use normalized torus
means in both spatial arguments and define

\[
 E_z(p)=|p(z)|^2+\sum_{i,j}\sum_{S\subseteq\{0,1,2\}}
    \operatorname{avg}_x\operatorname{avg}_y
      |\partial_{y,S}K_p^{ij}(x,y)|^2 .
\]

The empty set gives the kernel itself. Each coordinate occurs at most once
in a derivative. The energy uses no samples on a prescribed graph in the
two-point space.

Write \(A_{ij}\) for the actual kinetic matrix of [ADMSplit.lean](ADMSplit.lean)
and \(V\) for the averaged potential density, both evaluated at \(z\).
[KernelTrace.lean](KernelTrace.lean) proves for **every** separation \(d\)

\[
 |p(z)|^2+|(H_{N,d}p)(z)|^2\le
 \left[1+V^2+(1+2\pi)^3\sum_{ij}\operatorname{avg}(A_{ij}^2)\right]E_z(p).
\]

At \(d=0\) this is the original unsplit normal. The coefficient is
independent of the wave and the separation. In Lean these statements
are `split_graph` and `normal_graph` in `ADM.Quantum.KernelTrace`.

## Proof

For \(T=2\pi\), integrate the derivative of \((t-T)f(t)^2\) from zero to
\(T\). Its integral is \(T f(0)^2\), while the derivative is bounded above
by \((1+T)(f^2+(f')^2)\). Applying this in the three coordinates and
translating a full cell proves the point estimate with factor
\((1+T)^3\) in [KernelTraceTorus.lean](KernelTraceTorus.lean).
Apply the estimate to the second argument of each row, at \(y=x+d\).
Cauchy–Schwarz for the normalized mean controls the contraction with
\(A_{ij}(x+d)\). Translation preserves its squared mean. A second
Cauchy–Schwarz step sums over the entries and the potential term.
See [KernelTraceKinetic.lean](KernelTraceKinetic.lean).

The regular rows are finite sums of separated local products with
integrated polynomial coefficients. This class is closed under spatial
differentiation and products. Both means can therefore be evaluated
within the polynomial domain. [KernelTracePolynomial.lean](KernelTracePolynomial.lean)
and [KernelTraceEnergy.lean](KernelTraceEnergy.lean) prove this for both
the energy and its coefficient. They also establish nonnegativity and
the amplitude bound. [KernelTraceQuadratic.lean](KernelTraceQuadratic.lean)
proves the parallelogram and complex scaling identities.

## Scope

At a fixed configuration the energy is a Hilbert seminorm squared.
[KernelTraceNull.lean](KernelTraceNull.lean) identifies its null space
by vanishing of the value and all regular rows there. Convergence of
\(E_z(p_n-p)\) to zero implies convergence of the split outputs
uniformly in the separation. Any sequence \(d_n\to0\) therefore recovers
the unsplit output on \(p\).

This gives continuity from a stronger quadratic input to a scalar output.
It does not assert closability in the original configuration-space
\(L^2\) norm, invariance of a completion under the normals, or existence
of physical states solving the constraints.
