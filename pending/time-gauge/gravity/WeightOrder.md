# What the two spatial constraints require of a state

Consider the complex polynomial test algebra `domain G` of functions on the smooth ADM configurations used here. Write \(V[f]=\operatorname{avg}(fv)\), \(V=V[1]\) and \(W=\operatorname{avg}(w)\), where \(v=\sqrt{\det q}>0\) and \(w=1/v\) in the fixed torus chart. The reference average has mass one. The test \(W\) is chart dependent. The argument concerns the order on the entire test algebra prior to imposing physical constraints.

## A finite geometric witness

On every configuration and for every real \(a\),
\[
  0\leq \operatorname{avg}\big((v-a)^2/v\big)=V-2a+a^2 W.
\]
Taking \(a=V>0\) gives \(VW\geq1\). The product of the two averages is crucial. The pointwise product of the densities is already one. The inverse density has weight \(-3/2\) under metric dilation, so both the odd-weight algebra and the enlarged Chern–Simons algebra contain \(W\).

Let \(s=\sin x^0\) and \(c=\cos x^0\) for the first spatial coordinate. Define the two quantum shift images
\[
  P_s=D_{c e_0}(V V[s]),\qquad P_c=D_{-s e_0}(V V[c]).
\]
With the convention \(D=-i\delta\), integration by parts gives \(P_s+P_c=iV^2\). A complex linear functional \(\ell\) annihilating these two images has \(\ell(V^2)=0\). These two images, \(V\), and \(W\) suffice. Assuming all smeared volumes belong to the algebra guarantees the required membership. No normal constraint, Hilbert space, boundedness or continuity enters this identity.

## Two positive cones

Positivity on Hermitian squares means \(\ell(\bar p p)\) lies on the nonnegative real ray for every complex polynomial \(p\). Applying this bound to \(p+tV\) and \(ip+tV\) for all real \(t\) then forces \(\ell(Vp)=0\) for every \(p\). Consequently
\[
  F=VW-1\geq0\quad\text{on every configuration},\qquad
  \ell(F)=-\ell(1).
\]
Requiring only \(\operatorname{Re}\ell(F)\geq0\) in addition to square positivity forces \(\ell(1)=0\), hence \(\ell=0\) by the same null-vector argument. Every normalized square-positive solution assigns \(-1\) to this witness. Its existence proves that \(F\) cannot be any finite sum of Hermitian squares in that algebra. The odd-weight solution and every Chern–Simons character supply such solutions.

For a linear realization \(j\) into a complex inner product space with \(\|jp\|^2=\ell(\bar p p)\), one has \(j(Vp)=0\) and \(j(Fp)=-jp\). If the image is dense, any adjoint value of the volume multiplier vanishes by testing against the image. In particular no vector in the domain of a symmetric extension can detect nonzero total volume. This conclusion about volume needs only the two shift tests and square norms, independently of \(W\).

## Approximate constraints

For any normalized functional respecting the pointwise order, even before imposing the shifts, let \(A=\ell(V^2)\) and \(B=\ell(W^2)\). The nonnegative tests \((W-tV)^2+2t F\) for \(t\geq0\) give \(B+t^2 A\geq 2t\), hence \(AB\geq1\). Equivalently
\[
 \big(\operatorname{Im}\ell(P_s)+\operatorname{Im}\ell(P_c)\big)
     \operatorname{Re}\ell(W^2)\geq1.
\]
Thus the two residuals cannot both tend to zero while the inverse-density second moment stays bounded.

## Lean entry points

All declarations are in `ADM.Quantum.Weight`.

* `WeightOrderGeometry` proves `inverse_eigen`, `odd_inverse`, `volume_inverse_bound`.
* `WeightOrderSquares` defines `SquarePositive` and `OrderPositive` and proves `SquarePositive.radical`.
* `WeightOrderShifts` proves `spatialProbe_sum`, `TwoShifts.volume_square`, `TwoShifts.volume_ideal` and the bridge `Stable.two_shifts`.
* `WeightOrderQuotient` proves `Realizes.volume_null` and `Realizes.volume_adjoint`.
* `WeightOrder` proves `order_zero_of_gap`, `order_zero`, `TwoShifts.not_sum_squares` and `Realizes.gap_action`.
* `WeightOrderStates` proves `odd_gap`, `chern_gap` and the zero-functional result for either algebra.
* `WeightOrderBounds` proves `OrderPositive.moments` and `OrderPositive.probe_bound`.

The result excludes a particular combination of spatial annihilation and positivity on the full geometric test algebra. Physical constructions with positivity required only on invariant observables, or with a different action of constraints on states, need separate analysis.
