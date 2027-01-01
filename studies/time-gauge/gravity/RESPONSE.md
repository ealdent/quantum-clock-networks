# What survives repeated normal commutators?

**Result.** Work on the full smooth Einstein–scalar configuration space on the three-torus with the contact prescription of [LORENTZIAN](LORENTZIAN.md). At zero cosmological constant, every **fixed** nested normal response of a scalar probe has an oscillator limit. The normalized constraint itself generally has a divergent curvature term. The estimate holds on every polynomial wave after the specified change of variables. No choice of state or positive inner product is used.

The Lean namespace is `ADM.Quantum.Response`. The main theorems are in [ResponseNormal](ResponseNormal.lean) and [ResponseLaw](ResponseLaw.lean). The admitted field potential is
\[
 u(\phi)=\kappa\phi^2/2+b\phi^3/6+d\phi^4/24 ,
 \qquad \kappa,b,d\in\mathbb R .
\]
The earlier quartic family has \(\kappa=m^2,b=0\). Negative squared frequency and zero frequency are both allowed.

## Comparing the same half-density probe

Write \(v=\sqrt{\det q},\ \sigma=\sqrt v,\ \nu=1/\sigma,\ h=\sigma\phi\) and \(I=\int_{T^3}d^3x/(2\pi)^3\). Use \(t\) as a scale parameter and \(\epsilon=e^{-t}\). Pull back configurations and polynomial waves by
\[
 F_t(q,\phi)=(e^{4t/3}q,e^{-t}\phi),\qquad \Pi_t p=p\circ F_t .
\]
Then \(\sigma_t=e^t\sigma,\ h_t=h\). The label \(t\) in this comparison has no elapsed-time meaning. A prescribed lapse profile \(r\) has weight one half. The ordinary lapse after normalization is \(L_r=r/\sigma\), a function of the metric. Put
\[
 \mathcal H_{t,r}=\epsilon^{-1}\Pi_t H'_r\Pi_{-t},
 \quad Q_f=M_{I[fh]},\qquad P_f=-i\partial_{\phi}[\nu f].
\]
Here \(H'_r\) is the actual half-lapse normal. Its coefficient is inside the operator, including when another normal differentiates it. \(M\) denotes multiplication by the indicated function. The derivative is at fixed metric. The arguments \(f\) below can themselves depend on the metric.

[ResponsePull](ResponsePull.lean) proves closure of the full local-density language under this substitution, including every admissible inverse square root and spatial derivative. [ResponseConjugate](ResponseConjugate.lean) proves the inverse and commutator law on actual functions. [ResponseMomenta](ResponseMomenta.lean) differentiates the pullback in every field direction. The metric and scalar covectors pick up factors \(e^{4t/3}\) and \(e^{-t}\), respectively.

## Exact normal form

Let \(K_{\phi,r}\) be the scalar block of the contact-subtracted kinetic energy. Its symbol is \(\Gamma_\phi(A,B)=I[r\nu^3 A_\phi B_\phi]/2\) on integrated local atoms. Here \(A_\phi\) is a variational gradient for the pairing \(I\). The kinetic operator kills a single atom and has product cross term \(-2\Gamma_\phi\). Let \(K_{q,r}\) be the full kinetic minus that block. This difference uses metric derivatives at fixed \(\phi\). In particular \(K_{q,r}\) can differentiate the \(\sigma\) inside \(Q_f\).

The theorem `normal_eq` on the common wave domain gives
\[
\begin{aligned}
 \mathcal H_{t,r}={}&
 \epsilon^{-2} M_{I[2\Lambda r\sigma]}
 +\epsilon^{-2/3}M_{R_r}+G_r
 +\epsilon M_{I[r\sigma b\phi^3/6]}\\
 &+\epsilon^{4/3}M_{I[r\sigma q^{-1}(d\phi,d\phi)/2]}
 +\epsilon^2\left(K_{q,r}+M_{I[r\sigma d\phi^4/24]}\right),\\
 R_r={}&-I[r\sigma\,{\rm Scal}(q)],\qquad
 G_r=K_{\phi,r}+M_{I[L_r\kappa h^2/2]} .
\end{aligned}
\]
The equality holds at every finite \(t\). [ResponsePair](ResponsePair.lean) and [ResponseKinetic](ResponseKinetic.lean) prove the two kinetic powers using the mixed Hessian of arbitrary real and imaginary polynomial presentations. [ResponseSpatial](ResponseSpatial.lean) separates curvature and gradient. [ResponseParts](ResponseParts.lean) checks the remaining powers.

## Why repeated curvature terms do not invalidate the limit at \(\Lambda=0\)

Give an operator metric order at most \(n\) when \(n+1\) successive commutators with arbitrary metric-only integrated multipliers vanish. Metric-only means the integrated value agrees for every scalar at fixed metric. Their momenta are independent of the scalar and have vanishing scalar component. Their kinetic pairing is metric-only as well, by [ResponseGeometry](ResponseGeometry.lean).

In a bracket, the gravitational kinetic term increases order by at most **one**. Its double commutators are metric multipliers. Jacobi moves one metric commutator at a time through the bracket, and an extra commutator with such a multiplier lowers the order again. The singular curvature multiplier lowers the order by one and vanishes on order zero. All other terms preserve the bound. See `Degree.second` in [ResponseOrder](ResponseOrder.lean) and [ResponseFiltered](ResponseFiltered.lean).

Thus in a nonzero nested term starting from order zero, the number of curvature multipliers cannot exceed the number \(j\) of gravitational kinetic insertions. Their combined power of \(\epsilon\) is at least \(4j/3\). The induction in [ResponseError](ResponseError.lean) reserves \(2/3\) against each unused metric derivative. This avoids assuming boundedness of any of the operators.

Write \(W(H,A;\mathbf r)\) for the iterated action \(i[H_{r_1},i[H_{r_2},\ldots A]]\). For every order-zero \(A\) and every fixed list of length \(n\), [ResponseLaw](ResponseLaw.lean) proves
\[
 W(\mathcal H_t,A;\mathbf r)-W(G,A;\mathbf r)
  =\epsilon^\alpha(B+o(1)),\qquad
 \alpha=\begin{cases}4/3&b=0,\\1&b\ne0.\end{cases}
\]
A single operator \(B\) works for all test waves and all smooth configurations. The little-oh refers to evaluation on each such pair. The proof gives a finite sum of exact powers with operator coefficients. \(B\) may vanish. For \(A=Q_f\) with prescribed \(f\), the left word is exactly \(\epsilon^{-n}\Pi_t W(H',Q_f;\mathbf r)\Pi_{-t}\).

## What the limit says about clocks

[ResponseTranslation](ResponseTranslation.lean), [ResponseProbe](ResponseProbe.lean) and [ResponseDynamics](ResponseDynamics.lean) prove
\[
 [Q_f,P_g]=iM_{I[fg]},\qquad
 i[G_r,Q_f]=P_{L_r f},\qquad i[G_r,P_f]=-\kappa Q_{L_r f}.
\]
Coefficients must be constant along vertical scalar variations. At a chosen evaluation metric set \(r=\sigma(q)\) after commutation. The second response tends to \(-\kappa Q_f\) on every wave at that metric. This is `proper_second`. The direct finite-scale measurement and metric correction are in [Retarded](Retarded.md). The two calculations concern an operator word here and a derivative of the potential on the seed there.

Taking the earlier stationary quotient first removes the response one wants to retain. [Oscillator](Oscillator.md) constructs positive implementations of the limiting relations with additional assumptions. The result here alone supplies no convergence of exponentials, no positive finite-volume norm, and no statement uniform in wavelength, in the smooth data, or in the number of commutators. The \(\epsilon^{-2}\) term at \(\Lambda\ne0\) costs more than the available order estimate. That case requires a new calculation.
