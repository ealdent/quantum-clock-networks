# The first spatial derivative still cannot supply the bracket

The [two-lapse obstruction](LapsePair.md) persists with a merely measurable volume and a spatial response that can differentiate the test once. In particular, atomic currents and distributional derivatives of finite measures are allowed when they meet the stated bound.

## Result and assumptions

Let \(M\) denote normalized spatial mean on the three-torus and \(\rho(z)=\|\psi(z)\|^2\) for the fixed tested state in a complex \(L^2\) space of arbitrary fiber multiplicity. Take a jointly measurable nonnegative volume \(v(z,y)\), \(a=(1+v)^{-1}\), and real position insertions \(F_p\) by multiplication by \(A_z(p)=M(a_z p)\) for smooth real \(p\). Use the first rows \(U_l(p)=H_l F_p\psi\) and velocities \(V_l(p)=U_l(p)-F_pH_l\psi\) of [LapseMatchNext](LapseMatchNext.md).

For fixed smooth lapses \(l,m\), assume the following.

1. The tested common domain and real readout of `One.Readout` hold. On the diagonal for each lapse the contact is
\[
 -2\operatorname{Re}\langle V_l(p),F_p\psi\rangle
 =\tfrac34\kappa\int M(lp^2 v a^4)\rho\,d\mu,\qquad \kappa\ne0 .
\]
2. The velocities match, \(V_m(p)=V_l(r)\) when \(mp=lr\). A projected alternative is given below.
3. The signed real cross form \(B(p,r)=\operatorname{Re}\{\langle U_l(p),U_m(r)\rangle-\langle U_m(p),U_l(r)\rangle\}\) satisfies the integrated spatial law
\[
 B(p,r)=\tfrac\beta2\int[A_z(p)D_z(r)-D_z(p)A_z(r)]\rho(z)\,d\mu(z)
\]
with integrable right-hand integrand before the constant factor. The response is real linear and of order at most one. On a common full-measure set,
\[
 |D_z(p)|\rho(z)\le b(z)\max(\|p\|_\infty,\max_i\|\partial_i p\|_\infty)
 \quad\text{for all }p,\qquad b\in L^1(\mu).
\]
No sign restriction on \(\beta\) is needed.

Then [`rough`](LapseFirstSupport.lean) gives, for almost every \(z\) with \(\psi(z)\ne0\), almost everywhere on \(v(z,y)\ne0\),
\[
                         l\,dm-m\,dl=0 .                         \tag{1}
\]
If the state is nonzero and \(v>0\) almost everywhere there, continuity gives (1) everywhere. More starkly, testing \(\cos y_i,\sin y_i\) alone forces zero volume almost everywhere under the state.

For a smooth positive metric, [`actual`](LapseFirstMetric.lean) uses the true shift \(X=q^{-1}(l\,dm-m\,dl)\). Since \(\delta v=X\cdot dv+v\operatorname{div} X\), integration by parts gives
\[
 D(p)=-M(a X\cdot dp)-M(p\,a(2-a)\operatorname{div} X).
\]
The [ADM calculation](LapseFirstADM.lean) and [weak formulation](LapseFirstFlow.lean) give the required estimate from a finite state expectation of \(\sum_i M(|X^i|)+M(|\operatorname{div}X|)\). The latter formula for \(D\) can also be taken as a weak law when \(v\) has no derivatives. The theorem does not construct a rough metric or postulate that a particular regulator has that law.

## Why differentiation does not defeat the test

Each separate harmonic now costs order \(n\) in the spatial estimate. To control their signed sum, keep the phases until after integration. On a signed patch with varying \(b_0=m/l\) use the [rotor](LapsePhaseRotor.lean) \(e^{i\theta}=(1+i b_0)^2/(1+b_0^2)\) with a smooth local extension and the window \(w=(\partial_i\theta)^2 e\) of [LapsePhaseWindow](LapsePhaseWindow.lean). Use **the square** \(W=w^2\) as the window in the actual probes. This preserves the signed patch and its nonzero set.

Write \(C_n=W\cos n\theta,\ S_n=W\sin n\theta\), \(C_n^+=C_n+C_{n+1}\), and similarly for \(S_n^+\). For a sequence \(u\) define
\[
 T_N u=\sum_{j<N}\left(\sum_{n<j}u_n+\sum_{n<j+1}u_n\right).
\]
Test the bracket by \(P_N=T_N[B(S_n^+,C_n^+)/(n+1)]\). By the [integrated identity](LapseFirstIntegral.lean), \(P_N\) equals \(\beta/2\) times the state integral of \(D_z\) applied to
\[
 G_N=T_N\left[\frac{A_z(S_n^+)C_n^+-A_z(C_n^+)S_n^+}{n+1}\right].
\]
[`all_bounds`](LapseFirstUniform.lean) gives \(\|G_N\|_{C^1}\le C N\) uniformly over all \(0\le a_z\le1\), using the maximum norm above. Here are the two steps of the estimate.

* Differentiating the numerator gives the principal term
\(-\partial_i\theta\, [A_z(S_n^+)S_n^++A_z(C_n^+)C_n^+]\) after division. Window derivatives and the difference of one between the frequencies leave a bounded residual times the same \(A_z\) factors divided by \(n+1\). The Bessel estimate on the coefficients and \(\sum(n+1)^{-2}<\infty\) bound the absolute sum of these remainders uniformly. The values of the probes have the same bound. Applying \(T_N\) therefore costs at most \(O(N)\) for both.
* Set \(u_n(x)=(\cos n\theta(x),\sin n\theta(x))\) and \(E_n(x,y)=(u_n+u_{n+1})(x)\cdot(u_n+u_{n+1})(y)\). The [edge identity](LapseFirstEdge.lean) is
\[
 T_N E=E_0(x,y)\left|\sum_{j<N}e^{ij(\theta(y)-\theta(x))}\right|^2 .
\]
The principal term integrates this kernel against \(w(y)^2 a_z(y)\) and multiplies by \(w(x)^2\) and a bounded speed. The square is nonnegative, so \(|E_0|\le8\) and the original synthesis bound with the **unsquared** \(w\) give \(O(N)\) again. Taking absolute values separately before summing would lose the bound.

Consequently \(|P_N|\le C'N\). On any patch carrying state and volume the [contact inequality](LapsePairRise.lean) forces the single partial sums \(\Phi(j)=\sum_{n<j}B(S_n^+,C_n^+)/(n+1)\) to exceed every fixed multiple of \(1+h_j\) eventually, where \(h_j=\sum_{n<j}1/(n+1)\). Since \(P_N=\sum_{j<N}(\Phi(j)+\Phi(j+1))\), the two bounds contradict each other. Exchanging lapses and taking a [countable subcover](LapseFirstCover.lean) gives (1).

## Removing exact matching and testing a family

With real symmetry on the first rows, let \(Q\) project onto the closed real span of the velocity differences that should vanish under matching. The [projection argument](LapseMatchNext.md) gives matching and the same contact on the retained part. Its partial sums divided by \((1+h_j)^2\) tend to \(+\infty\). Thus on an active patch [`forced`](LapseFirstSplit.lean) requires the discarded part, formed by projecting both **hits**, to satisfy for every \(C>0\) eventually
\[
 P_{2N,Q}-P_{N,Q}<-C N(1+h_N)^2.
\]
Bounding the discarded **velocities** on each sup-norm ball makes that impossible. [`projected`](LapseFirstSplit.lean) therefore gives (1) with this condition in place of matching. The [counterexample](LapseMatchNext.md) explains why disjoint supports just on the initial state do not imply the required bound.

Finally suppose all pairs in a family obey (1) at the same state, and the family is stable under \(L_X^w f=X\cdot df+w f\operatorname{div}X\) for all smooth shifts. Then on the support in (1), for each member \(f\),

* \(w=0\) forces \(df=0\). Apply (1) to \(\cos y_i\,\partial_i f\) and \(\sin y_i\,\partial_i f\) to obtain \((\partial_i f)^2=0\).
* \(w\ne0\) forces \(f=0\). For \(D_i(f,g)=f\partial_i g-g\partial_i f\), form \(D_i(f,L_{a e_i}^w f)\) for \(a=\cos y_i,\sin y_i,1\). Their linear combination with multipliers \(\cos y_i,\sin y_i,-1\) is \(-w f^2\).

These are [finite identities](LapseFirstAxis.lean) for each \(f\), requiring no uncountable intersection of probability-one sets. On a nonzero state with positive volume, [`rigid`](LapseFirstFamily.lean) leaves only constants at weight zero and only zero at every other weight. For metric-dependent rescalings of the normal see [LapseDress](LapseDress.md).
