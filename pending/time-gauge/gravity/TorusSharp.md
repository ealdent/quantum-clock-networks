# What a quantum clock can certify about shear

A clock can report the correct geometry with probability approaching one while its error in mean square grows without bound. This happens **even at the least wave energy compatible with the vacuum constraints**. An extra preparation condition on five homogeneous modes closes the gap. It can be imposed at the initial slice.

Everything here uses the [moving Einstein chart](TorusMoving.md), with its marked three-torus, positive cosmological constant, neutral physical Hilbert space and chosen log-scale time. Shear refers to the five trace-free homogeneous shape coordinates and their conjugate momenta. The argument keeps the interacting clipped Hamiltonian and the entire wave sector. It does not require a free material field.

## A necessary and sufficient preparation condition

Take a smooth reduced path \(\gamma\) in the inner quarter of a chart of radius \(a\), with \(0\le T\le a\), \(T<\varepsilon\). Assume `Segment` and `Corresponds` from [the moving construction](TorusMovingPropagation.lean). The latter controls bounded observations along this path. The speed estimate there suffices. It holds for the [helical example](TorusMovingClock.lean). The [stripe example](TorusMovingInhomogeneous.lean) still requires an appropriate development. The charge condition selecting the vacuum will enter separately.

Fix a frame and width \(\rho>0\). Write \(X_h(t)\) for the evolving unit vector from a neutral family localized at the initial orbit. Denote its classical shear labels by
\[
 Z_i(t)=(\rho q_i(t)+i p_i(t)/\rho)/\sqrt 2,\qquad 1\le i\le5.
\]
The letter \(i\) multiplying \(p_i\) denotes the imaginary unit. For every \(h>0\) require finite means of the five initial occupation numbers \(n_i\). In addition require
\[
 \limsup_{h\downarrow0} h\sum_i \langle n_i\rangle_{X_h(0)}
             \ \le\ \sum_i |Z_i(0)|^2. \tag{1}
\]
This dimensionless occupation sum is separate from the Hamiltonian and from the budget on wave modes.

[`mean_iff`](TorusSharpMeanCriterion.lean) proves that these two requirements are equivalent to **sharp tracking**. All the scaled closed operators act on \(X_h(t)\) for every \(h>0\) and every time, and for each pair
\[
 \sup_{|t|\le T}\left(
 \|(Q^{\rm phys}_i-q_i(t))X_h(t)\|
 +\|(P^{\rm phys}_i-p_i(t))X_h(t)\|\right)\longrightarrow0 .
\]
The domain requirement includes values of \(h\) away from zero. No rate of convergence is assumed. Under localization one can replace (1) by equality of the limit [`exact_iff`](TorusSharpRaw.lean). A fixed bound on \(h\) times the *total* particle count on the launch support is [sufficient](TorusSharpCompatible.lean). A bound on an expectation alone need not give that support bound.

Here are the essential steps.

1. [`count_iff_graph`](TorusSharpNumber.lean) identifies simultaneous position and momentum domains in a slot with finiteness of its occupation mean. The physical pair is \(k_q(a_i+a_i^\dagger)/2\) and \(-ih(a_i-a_i^\dagger)/k_q\), where \(k_q=\sqrt{2h}/\rho\).
2. On the joint Husimi sample \(w=\sqrt h\,z\), \(\mathbb E|w_i|^2=h(1+\langle n_i\rangle)\). For a fixed label \(Z\), the [bounded continuous score](TorusSharpScore.lean)
   \[
    \min\{|Z|^2,\ |w_i|^2-|w_i-Z|^2/2\}
   \]
   tends in expectation to \(|Z|^2\) at launch by localization. Subtraction from the raw second moment [bounds the centered loss](TorusSharpExcess.lean). All five losses are nonnegative. Condition (1) makes each vanish.
3. The [exact Husimi identity](TorusSharpPropagation.md#reading-the-five-shear-pairs-with-one-phase-space-sample) gives
   \[
     \mathbb E |w_i-Z_i|^2
       =\tfrac{\rho^2}{2}\|(Q_i^{\rm phys}-q_i)X\|^2
       +\tfrac{1}{2\rho^2}\|(P_i^{\rm phys}-p_i)X\|^2+h/2 .
   \]
   The measurement adds \(h/2\). The total minimum is \(h\). [`joint_iff`](TorusSharpCalibration.lean) equivalently tests the initial finiteness and uniform decay of the sum of these losses along the motion.
4. Differentiating the actual clipped Hamiltonian gives bounded shear rates. The [closed graph evolution](TorusSharpEvolution.lean) and the [centered error estimate](TorusSharpResidual.lean) transport each initial error by the same unitary, up to a vector tending uniformly to zero on the interval. This step uses the classical equations and bounded correspondence. In the reverse direction the sharp result already at time zero forces the required raw moments.

For proofs of the force identities, the graph equation and the noise of the projected launch see [Shear dynamics and measurement errors](TorusSharpPropagation.md).

## Vacuum cost and finite tests

At matched launch widths the infimum of admissible limsup budgets \(B\) on scaled mean wave energy, **including** sharp tracking, is attained and equals
\[
 B_{\min}=\operatorname{freeAt}(\gamma(0))+
                    |\operatorname{charge}_u(\gamma(t))|_2,\qquad |t|\le T .
\]
[`calibrated_threshold` and `calibrated_vacuum`](TorusSharpVacuum.lean) combine the charge conservation and [launch threshold](TorusMovingFlow.lean) with a joint support construction. The free cost suffices exactly on a vacuum path. The energy comparison concerns preparation. It provides no later ultraviolet bound.

The quantifiers matter. Given a vacuum path, choose **any** finite copy count \(m(h)\), any tolerance \(\delta(h)>0\) and any error threshold \(R(h)\). These may vary arbitrarily with \(h\). [`vacuum_contrast`](TorusSharpContrast.lean) supplies two localized families at this same minimum cost, propagated by the same dynamics.

* The first tracks all ten sharp values.
* For the second, at every \(h>0\), every \(|t|\le T\), and **each** of the ten scaled observables \(A\),
  \(\|(A-z)X_h(t)\|>R(h)\) for every complex \(z\). The vectors lie in the domains. Taking \(R=1/h\) forces diverging fluctuations even after optimal centering.
* Even a joint test on up to \(m(h)\) independent preparations, taken at arbitrary times, changes any event probability by at most \(\delta(h)/2\). Equal-prior discrimination succeeds with probability at most \(1/2+\delta(h)/4\). [`Test.Hidden`](TorusSharpTest.lean) uses normalized joint pure inputs whose overlap magnitude is the product of the individual overlaps. [`Bound.event` and `Bound.success`](TorusSharpTestPure.lean) give the constants. This model permits a common isometry before measurement. It assumes no access to a label identifying the source.

A small component on very high *homogeneous* occupations can have arbitrarily large shear variance. The perturbation is small in norm and does not increase the wave budget. Unitarity preserves closeness. Bounded rates limit how quickly the initial spreads can change. The second family depends on the prescribed experiment. This result rules out a uniform certificate over the whole preparation class. It does not prevent discrimination of two fixed alternatives with sufficiently many copies.

For a projected coherent launch, [`probability_without_moments`](TorusSharpSeparation.lean) exhibits a competitor with accurate joint readings in probability and arbitrarily poor sharp errors. A shrinking probability of an extreme reading can still dominate the mean square.

## Can the metric generate translations?

A bounded reading and a canonical coordinate require different operator statements. [`no_metric`, `no_normalized_metric` and `no_slice_drift`](TorusSharpMetric.lean) test the [canonical rule for the metric](TorusShearLift.md). Suppose a common invariant domain contains a representative of the physical vacuum and intertwines one shear with the bounded physical clipped detector. The unit-rate commutator is incompatible with a symmetric momentum there. This remains true with the stated commuting correction, and with a variable scale satisfying the ratio and commutation equations. The test works directly on the domain. It needs no exponentiated translation law.

The key estimate applies to moments \(m_n\) in the vacuum after a positive affine normalization of the reading into \([0,1]\). A canonical commutator and an adjoint witness at this vector force
\(\sum_n(n+1)m_n<\infty\), hence \((n+1)^2m_n\to0\). Transforming the one-mode anti-Wick operator to multiplication turns this into a Gaussian integral. A finite Lipschitz peak gives too much mass near the endpoint. Even without a finite peak, an exact positive plateau of the symbol gives a deficit bounded above by \(C e^{-t^2/4}\) in the positive tail, which violates the series condition. See [Canonical translations and the bounded detector](TorusSharpObstruction.md) and the [endpoint theorem](TorusSharpEndpoint.lean).

Using an unbounded sharp coordinate directly as a globally normalized linear metric component also fails. The positive metric cone bounds each normalized traceless mean, while adjacent occupation superpositions have unbounded sharp means of either sign. [`variable_zero`](TorusSharpCone.lean) covers a commuting scale preserving the finite core. Nonlinear parameterizations and weaker domain assumptions require a separate test.

## Recovering sharp values from a bounded meter

For **fixed** \(h>0\), replace the detector symbol by the more tightly saturated linear symbol \(\operatorname{clamp}(kx,-a/2,a/2)\) **before** anti-Wick quantization. Here \(x\) is a real or imaginary quadrature, \(k=k_q\) or \(k=\sqrt{2h}\rho\). This is an additional measurement choice. The calculation does not apply that nonlinear function to the original quantized detector.

The smeared scalar multiplier is strictly increasing onto \((-a/2,a/2)\). Invert it up to radius \(n\), extend by clipping and approximate the resulting continuous function on the closed meter range by a real polynomial with uniform error at most \(1/(n+1)\). Applying this polynomial to the bounded operator and multiplying by \(k/2\) gives a sequence of bounded sensors. [The reconstruction proofs](TorusSharpReconstruction.md) identify its convergence domain with the full closed graph of the sharp quadrature. Outside that domain the norms diverge. On the common form domain, [`decoded_canonical`](TorusSharpCanonical.lean) yields
\[
  \lim_{m,n\to\infty}\langle x,(P_n Q_m-Q_m P_n)y\rangle
                  =-ih\,\langle x,y\rangle .
\]
The two indices may grow independently. There is no exact bounded canonical pair here.

As \(h\downarrow0\), use the baseline setting \(n_0=\lceil (a/4)/(k/2)\rceil\). At that setting the sensor is within \(2k\) in operator norm of a meter saturating at \(a/4\). [Every localized family passes this test](TorusSharpFiniteReports.lean). With graph membership, accuracy for **every** schedule \(n(h)\ge n_0(h)\) is [equivalent to (1) with finite means](TorusSharpCalibration.lean). It gives [uniform control](TorusSharpSchedules.lean) over all those settings. For any prescribed finite band \(n_0(h)\le n\le n_0(h)+b(h)\), [`no_finite_budget`](TorusSharpBudget.lean) constructs a counterexample to the corresponding inference. The decoder index controls approximation error and range. It supplies no bound on polynomial degree or measurement cost.

## Relation to earlier work

The one-mode argument uses a standard fact about horizontal Toeplitz symbols, as reviewed by [Esmeral, Rozenblum and Vasilevski](https://arxiv.org/pdf/1904.00162#page=4). Here the transform, normalization, transfer to neutral spectators and estimates are proved for these precise detectors. The distinction between a commutator on a restricted domain and a translation law for exponentials is consequential in [Galapon's analysis](https://arxiv.org/pdf/quant-ph/9908033#page=7). The domain and vacuum assumptions above are explicit so the obstruction can be checked without invoking a general prohibition on bounded canonical observables.
