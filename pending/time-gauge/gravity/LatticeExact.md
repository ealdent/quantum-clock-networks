# Exact nearby vacuum data for finite TT perturbations

**The translation test is sufficient as well as necessary.** In vacuum Einstein theory on the flat three-torus with \(\Lambda=3c^2/16\) and \(c\ne0\), every finite TT pair passing the three tests lies tangent to a smooth family of genuine nonlinear constraint solutions. No Fourier cutoff is imposed on the solution.

Import `LatticeExactVacuum`. The namespace is `ADM.Quantum.LatticeExact`. The Lean theorem `exact_iff S x p hc` says there are a configuration curve \(z(t)\) and canonical data \(W(t)\) with `LatticeCharge.Extension 0 c S x p` and `Vacuum c (z t) (W t)` for all sufficiently small \(t\), **if and only if**
\[
 Q_j=\sum_{(\ell,\lambda)\in S}\ell_j(x_{\ell\lambda,s}p_{\ell\lambda,c}
   -x_{\ell\lambda,c}p_{\ell\lambda,s})=0,\qquad j=1,2,3.
\]
The two slots \(s,c\) here denote the sine and cosine quadratures of the [real modes](LatticeTT.md). The perturbation parameter \(t\) is independent of physical evolution time.

`Vacuum` asserts zero scalar, momentum of the scalar, scalar potential and its derivative. The metric and momentum obey the actual ADM energy equation and covariant momentum divergence equation **pointwise**. Every smooth prescribed lapse and shift also gives zero smeared constraint. `strong_momentum` obtains the divergence from shift tests by using the inverse metric and testing one component against itself.

Necessity uses [the translation test](LatticeCharge.md), which allows arbitrary smooth higher-order corrections to both metric and momentum. For sufficiency `exact_pencil` gives a stronger conclusion. Write \(h=F_S(x), k=F_S(p)\), \(dV(q)=\tfrac12\sqrt{\det q}\,q^{-1}\). For some \(\delta>0\) and jointly smooth symmetric matrix family \(Z\), the construction gives
\[
 q(t)=I+t h,\qquad
 \Pi(t)=c\,dV(q(t))+t k+t^2 Z(\arcsin(t/\delta)).
\]
The field \(Z\) has absolutely summable real Fourier records with an exponential weight in the auxiliary angle and space. The angle gives one smooth family on a common interval. In the original canonical variables the tangent momentum is \(cV''(I)h+k\).

## Checked convergence argument

1. `Cost` bounds a joint expansion by the sum of \(|a|\exp(|m|+\sum|\ell_i|)\) over records \(a\sin(ms+\ell\cdot y+\theta)\). `Weak` divides each of these weights by \(1+\sum|\ell_i|\). Both control pointwise values. `Cost.mul` uses the real product-to-sum identity. `Cost.d` sends the strong bound to the weak one. `realize`, `Series.d` and `Series.avg` in the realization modules justify summing, differentiating and integrating the records.
2. `Safe` combines the strong entry bounds with symmetry and \(\operatorname{avg}B(h,Z)=0\), where \(B\) is the flux in [LatticeLift](LatticeLift.md). `Safe.complete` proves closure under summable corrections with geometric bounds. `Source` requires a strong scalar bound and a weak, zero-mean vector bound.
3. `inverse` solves \(LZ=(\operatorname{tr} Z,\operatorname{div} Z)=y\) within `Safe` with bound \(400\) times the `Source` budget. The four lifts use one scalar and three vector entries. The vector inverse gains exactly the missing spatial derivative in the estimate. The mean condition is checked by integrating each TT-orthogonal correction against the prescribed TT perturbation's derivative. The numerical constant is only an upper bound.
4. Set \(t=\delta\sin s\). Use the exact energy remainder \(E(q,tk)=t^2 F(t)\) from `residual_start`. The map in `system` adds \(t^2Z\) to the shifted momentum and removes the scalar factor \(-ct^2/2\) and the vector factor \(-2t^2\) algebraically. Its linear part at zero amplitude is \(L\). No division by a vanishing amplitude is needed. `taylor_cost` supplies uniform bounds for \(F\) and the inverse volume at all sufficiently small \(\delta\).
5. `source_step` bounds the nonlinear error after one increment by \(1/800\) times that increment's budget, uniformly on the chosen ball. The product with the inverse estimate is \(1/2\). `solve` and `periodic_solution` sum the resulting corrections and prove that the limit has zero residual. The zero-mean requirement uses exactly \(Q=0\) at the start and the constraint on `Safe` afterwards. `from_periodic`, `converged` and `lift_smooth` return to the original parameter.

This proves convergence of a residual-correction iteration. It does not depend on convergence of an arbitrarily chosen coefficient sequence from `LatticeLift`. This is a **classical initial-data** theorem for finite first-order TT input about the nonzero-expansion, unit-scale background. It gives no statement of full nonlinear spacetime evolution, quantization, or uniqueness among nonlinear completions.

## Relation to earlier results

The obstruction is an instance of linearization instability on compact spatial slices. [Arms, Marsden and Moncrief](https://www.cds.caltech.edu/~marsden/bib/1982/03-ArMaMo1982/) study the local cone of solutions at backgrounds with several Killing fields. [Altaş and Tekin](https://arxiv.org/abs/1903.11982) derive the second-order integral constraints in cosmological gravity. [De Vuyst and collaborators](https://arxiv.org/abs/2411.19931) discuss their interpretation in perturbative quantization. The proof here constructs the small-data correction directly for the expanding or contracting torus and fixes the metric pencil exactly. It uses no general spacetime linearization-stability theorem. The subsequent projection onto [translation-invariant quantum states](DeSitterPhysical.md) concerns the quantized linearized modes. The classical converse alone gives no inner product on nonlinear quantum solutions.
