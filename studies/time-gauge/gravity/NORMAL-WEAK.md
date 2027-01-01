# A bounded two-probe test of the metric kinetic term

This strengthens the [common-domain obstruction](NORMAL.md) in a different direction. It tests one state using two fixed metric functionals, at ordinary unit lapse. It needs no repeated action of the generator, no momentum operators, no field moments in the phase version, no matter, and no spatial covariance. The price is a weak chain rule on two **bounded** functions of each selected Fourier coordinate. One functional still involves a first spatial derivative.

## Exactly which observation fails?

Use the normalized torus integral, \(y=(\det q)^{1/4}\), \(Y_f=\int f y\), \(X_n=Y_{\sin(nx^1)}\) and \(Y=Y_1\). On every positive metric \(|X_n|\le Y\). A probability law with these finite readings has
\[
 m=\mathbb E\frac1{1+Y^2}>0.
\]
For \(j=0,1,\ldots\) fix \(n=(j+2)^2\). Put \(f=\sum_j n^{-2(j+1)}\sin(nx^1)\), a single smooth smearing, and write \(c_n=2\int f\sin(nx^1)=n^{-2(j+1)}\). Define two **fixed** functionals
\[
 A=-\tfrac83\int|\partial y|^2,\qquad B=-\tfrac{32}3 Y_f.
\]
For an ordinary ADM principal part, the symbol \(D_F G=2\Gamma(F,G)\) is the rate in the mixed double commutator. [NormalHalfSymbol](NormalHalfSymbol.lean) and [NormalWeakMetric](NormalWeakMetric.lean) give
\[
 D_A X_n=n^2 X_n,\qquad D_B X_n=c_n .
\]
The sign of the gravitational trace term is included. No curvature or potential terms enter this principal identity.

Set \(t=n/c_n\). Ask for the chain rule only on
\[
 G_j(x)=\frac{\log(1+t^2 x^2)-\log(1+x^2)}{2 n^2},
 \qquad K_j(x)=\frac{\arctan(t x)}{n}.
\]
Their suprema in absolute value are at most \(\epsilon_j=(2+\pi/2)/(j+2)\to0\), but the derivatives obey an exact pointwise identity
\[
 n^2 x G'_j(x)+c_n K'_j(x)=\frac1{1+x^2}.
\]
The first term measures the difference between two resolutions, the second supplies the omitted part near zero. Thus
\[
 \mathbb E D_A G_j(X_n)+\mathbb E D_B K_j(X_n)
   =\mathbb E(1+X_n^2)^{-1}\ge m .
\]
The rates stay bounded even when the position itself has no finite moments. See [the derivatives](NormalWeakPair.lean), [the fixed frequencies and uniform bounds](NormalWeakSequence.lean) and [the expectation inequality for any outcome space](NormalWeakLaw.lean).

## Three vectors in the domain of one normal

Take a unit vector \(\psi\), an ordinary symmetric normal \(H\), and configuration multiplication in that state's law. Write \(F=A,B\) and \(G=G_j(X_n), K_j(X_n)\) respectively. We test only the matrix element appropriate to the mixed symbol, in units \(\hbar=1\). There are two separate versions.

* **Real multiplier.** Require \(\psi,A\psi,B\psi\in\operatorname{Dom}H\) and the weak identity
  \[
  \mathbb E D_F G=2\operatorname{Re}\left(
    \langle H(F\psi),G\psi\rangle-\langle H\psi,G(F\psi)\rangle\right).
  \]
  This is the negative of the weak double commutator. It does not require \(H(G\psi)\) or \(F(H\psi)\).

* **Bounded phase.** Instead require \(\psi,e^{iA}\psi,e^{iB}\psi\in\operatorname{Dom}H\) and the corresponding weak identity
  \[
  \mathbb E D_F G=-2\operatorname{Im}\langle d_F,G\psi\rangle,\qquad
  d_F=e^{-iF}H(e^{iF}\psi)-H\psi .
  \]
  The inner product is linear on the right. On a stable domain this comes from conjugating the second-order operator by the phase. Here the displayed equality itself is the hypothesis.

Both right sides are bounded by a fixed constant times \(\epsilon_j\) by Cauchy–Schwarz. Their sum must tend to zero. The lower bound \(m>0\) rules out each version separately. [NormalWeakGraph](NormalWeakGraph.lean) proves both contradictions even for arbitrary candidate graph vectors obeying the norm comparisons, so no self-adjointness assumption is hidden. The graph theorems use the cylinder law of the smooth configuration space. The preceding expectation argument applies on any probability space with the stated finite readings and domination. It therefore applies directly when the same identities are postulated on less regular configurations. Extending the principal identity to such configurations remains a physical assumption.

The obstruction is quantitative. For any fixed bound \(C\) on the response divided by \(\epsilon_j\), the **sum of absolute errors** of the two predicted rates eventually exceeds every \(\eta<m\), uniformly for all candidate responses with that bound. This is [the defect theorem](NormalWeakMetric.lean). It does not forbid convergence at each fixed frequency with graph norms growing without bound. Tests that renormalize \(A\) must specify whether their weak symbol and domains survive this check. The proof makes no claim about a different principal symbol or a construction in which only distribution-valued metric variables exist.
