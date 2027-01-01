# What survives measuring the Einstein interaction over time?

There is a distinction between the physical response to a smooth experiment and a state at the instant the experiment is interrupted. In the free representation of the nonzero transverse tensor modes on the flat expanding or contracting torus, **the first-order response to a smooth window exists in norm**. Driving bounded windows to a sharp interval sends that norm to infinity. Both claims use the same Einstein vertex and the same free states.

The namespace is `ADM.Quantum.HJ.TensorCubic.Window`. Import `TensorCubicPulse`, `TensorCubicGate` and `TensorCubicMatrixBound`. Use the conventions and perturbative qualifications of [TensorCubic](TensorCubic.md) throughout. Here \(s<t,\ H=-c/4\ne0,\ a(r)=e^{Hr},\ \eta(r)=-1/(Ha(r)),\ z(r)=-i\eta(r)\). The measurement time \(u\) labels the free basis used for the output. A `Bump` is smooth and vanishes on a neighborhood of each endpoint. Its values outside the interval do not enter.

## The order of operations

For a finite set \(K\) of wavevector-polarization sites, let \(C_K\) be the spatial cubic in the ADM action without the factor \(a\). [EinsteinKinetic](EinsteinKinetic.md) supplies the cancellation of the other cubic terms in these coordinates. [EinsteinCollinear](EinsteinCollinear.md) and `cubic_quadrature` give the finite expression for \(C_K\) as position products. Parallel momenta vanish, including the equal-ray Wick contractions. Every surviving triangle has a unique representative with the two positive sites ordered. The six permutations are already included in \(V_g\).

Act on the free vacuum \(\Omega_r\) and evolve each contribution freely to \(u\). With \(\hbar=1\) the first-order vector is
\[
 \Xi_K(f;u)=\int_s^t i f(r) a(r)\,U(u,r) C_K\Omega_r\,dr.
\]
`finite_sum` is an equality of Bochner integrals and finite sums in the space fixed by all three torus translations. `Bump.limit` proves
\[
  \lim_{K\uparrow\text{all sites}}\Xi_K(f;u)
   =\Xi(f;u)=\sum_{g} B_g(f)(|g,+;u\rangle-|g,-;u\rangle),
 \qquad
 \|\Xi(f;u)\|^2=2\sum_g |B_g(f)|^2.
\]
The limit is in Hilbert norm over the directed set of all finite cutoffs. The right side uses [DeSitterBurst](DeSitterBurst.md). `Bump.evolves` changes \(u\) by the free propagator. `Bump.read` tests either ordering of the first pair. For \(S=k_1+k_2+k_3,\ P_2=\sum_{i<j} k_i k_j,\ P_3=k_1 k_2 k_3\),
\[
 B_g(f)=i V_g M_g\int_s^t f a
 (1+S z+P_2 z^2+P_3 z^3)e^{iS\eta}\,dr,\qquad
 |M_g|^2=2H^6/P_3^3 .
\]
The sign uses the Hamiltonian term \(-a C_K\). The limit does not require an instantaneous vector \(C_\infty\Omega_r\). In fact `instant_diverges` and `counterterm_diverges` exclude that vector, even after scalar subtraction.


## Why the sum converges

1. `V_bound` proves \(|V_g|\le D S^2\) uniformly in angles, momentum ratios and the choice of basis polarization. The proof bounds the continuous trilinear angular contraction on a compact set and scales both derivative covectors. Every lattice frequency is at least one.
2. Since \(\eta'=1/a\), multiplication by frequency inside the integral is the operation \(D_c w=i(a w)'\) on its smooth weight. `Bump.transfer` and `Bump.rapid` iterate this identity with the endpoints checked at every step. In particular `Bump.decay` yields \(|B_g(f)|\le C_m S^{-m}\) for every \(m\).
3. The two positive sites determine the third momentum, leaving only a finite polarization choice. The fourth-power sum in three dimensions applied to each positive site gives \(\sum_g S^{-8}<\infty\). Thus \(m=4\) suffices with no angular cut.
4. In a channel that annihilates quanta with total frequency \(L\), the phase uses \(X=S-2L\). There is no uniform oscillatory gain at \(X=0\). `Bump.channel_bound` proves instead
\[
 S^m |A_{g,j}(f)|\le C_m (2+4M)^{m+5}\quad(L\le M).
\]
Indeed for \(S>2+4M\) one has \(X>S/2\). Otherwise a direct integral bound suffices. The signed mode products and complex conjugations are computed in `instant_wave`. For real \(f\), `hermitian` gives \(A_{g,-j}=-\overline{A_{g,j}}\), where the minus sign accounts for the opposite circular orientation. `Bump.pure` gives \(i A_{g,+++}=B_g\). These estimates apply to any fixed finite incoming occupation and need no assumption about a phase at resonance.

## Sharp windows

`escape` is a lower bound on *any* sequence or net of physical vectors whose tested components approach the unswitched integrals. If their norms did not escape every finite bound, Bessel's inequality on finite subsets would imply square summability of the limiting components on the 3–4–5 family. That contradicts [the endpoint obstruction](TensorCubic.md).

`unbounded` applies dominated convergence one component at a time. In particular take \(0\le\chi\le1\) smooth with \(\chi(x)=0\) for \(x\le0\), \(\chi(x)=1\) for \(x\ge1\). `gate_diverges` uses the explicit Mathlib transition and
\[
 f_n(r)=\chi(n(r-s)-1)\chi(n(t-r)-1).
\]
Although \(f_n\to1\) at every interior point, \(\|\Xi(f_n;u)\|\to\infty\). This holds on every nondegenerate interval. The norm concerns the first derivative in coupling. It is not a transition probability, and no convergence of a perturbation series in coupling follows.

[Recovering a temporal profile](TENSOR-TIMING.md) asks what information remains in the finite response.

[Endpoint data](ENDPOINTS.md) treats every smooth profile and proves the sharp criterion for finite partial responses. [The vacuum phase](EinsteinLoop.md) tests the time-ordered second-order coefficient.
