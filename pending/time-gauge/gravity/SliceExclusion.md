# An energy obstruction to moving geometric readings

Let \(U(t)\) be a strongly continuous unitary group on one complex Hilbert space. Write \(H=iU'(0)\) on the vectors where that derivative exists, \(Y\) for a bounded self-adjoint reading and \(Z(t)=U(-t)YU(t)\). Frequencies are in units with \(\hbar=1\). The choice of \(U\) matters. This is the generator of the **physical clock orbit**. A constraint annihilating physical states has a different role.

## The theorem

Suppose
\[
 \lim_{s\downarrow0}\frac{\|[Y,Z(s)]\|}{s}=0. \tag{1}
\]
If \(Z\) changes at all, then for **every** \(e\in\mathbb R\) there is a unit vector \(x\in D(H)\) with
\[
 \langle U(t)x,H U(t)x\rangle=e\qquad(t\in\mathbb R).
\]
See [`GroupLaw.all_histories`](SliceExclusion.lean). This conclusion concerns mean energies. It allows gaps between spectral values. It makes no eigenvector assertion. Conversely, the omission of a single expectation forces \(Z(t)=Y\) for all \(t\). A moving reading in a semibounded model must have \(\|[Y,Z(s)]\|\ge\epsilon s\) for some fixed \(\epsilon>0\) at arbitrarily small positive separations, by [`frequent_of_miss`](SliceRigid.lean). No derivative of \(Z\) is required.

For a spatially distributed reading, (1) follows from a quite different hypothesis. Suppose a set of times of positive Lebesgue outer measure admits the [graph and metric tests](OperatorMetric.md) on a common box, together with the `SquareFits` or `WeakFits` comparison for the physical \(Z(t)\). This includes spatial integrals with square-integrable operator bounds, local functions passing the commutant test, and limits with uniformly controlled comparison costs. There may be countably many choices of the common event fields. For any of these fixed choices, operators at events separated by a suitable spacelike graph commute. The volume within distance \(O(|s|)\) of a spatial point is \(O(|s|^3)\). The [contact estimate and difference-set argument](SliceQuiet.md) give
\(\|[Y,Z(s)]\|^2\le C|s|^3\) near zero. [Vectorwise integration](SliceWeakIntegral.md) removes operator-norm measurability. The conclusion for the point fields themselves, including the quantifier order of exceptional sets, is in [SlicePatch](SlicePatch.md).

Thus even a positive-measure fit is impossible for a moving clock with semibounded generator. In [`Orbit.square_null`](SliceExclusion.lean) the admissible times for any such moving reading have outer measure zero. Equal-slice commutation alone, arbitrary independently chosen models at each time, and closure only after restriction to solutions do not give this result.

## Where the unbounded generator enters

The normalized numerical range is an interval by [SliceNumerical](SliceNumerical.lean). If it omits one value, the form is bounded on one side. Reverse time if necessary and write \(K=H-c\ge0\), \(q(x)=\langle x,Kx\rangle\). The [generator domain](SliceStone.md) is dense. A bounded \(Y\) need not send a vector of finite energy into \(D(H)\), which prevents a direct differentiation argument.

1. Set \(W=e^{iaY}\), \(R=W^*\), for arbitrary \(a\in\mathbb R\). The [phase estimates](SlicePhase.md) bound the corresponding commutator of \(R\) and \(U(-s)WU(s)\) by \(a^2\|[Y,Z(s)]\|\).
2. Use \(B_\delta x=\delta^{-1}\int_0^\delta U(s)x\,ds\). The [averages](SliceAverage.md) lie in the domain for every input. The continuous functions on the full Hilbert space
   \[
   q_\delta(x)=q(B_\delta x)=-\frac{2}{\delta^2}\int_0^\delta
          \operatorname{Im}\langle x,U(s)x\rangle\,ds-c\|B_\delta x\|^2
   \]
   approach \(q(x)\) on the domain, where \(0\le q_\delta(x)\le q(x)\).
3. The [pulse balance](SliceBalance.md) gives \(q_\delta(Wx)+q_\delta(Rx)\to 2q(x)\) on that domain. Smooth the arguments again, use the contraction of each average on domain vectors, and take the extra scale to zero. [SliceMixedEnergy](SliceMixedEnergy.lean) obtains
   \(q_\delta(Wx)+q_\epsilon(Rx)\le 2q(x)\)
   at **independent positive scales**.
4. [Induction](SliceContraction.lean) now gives \(n q_\delta(Wx)\le (n+1)q(x)\) for every natural number \(n\), hence \(q_\delta(Wx)\le q(x)\). Positivity on \(B_\delta W x-y\) and passage to the limit yield
   \(2\operatorname{Re}\langle Ky,Wx\rangle\le q(x)+q(y)\).
   Replace \(x\) by \(x+B_\epsilon R y\) and use the reverse contraction. [The resulting inequality](SliceSupport.lean) replaces \(q(y)\) on the right by \(2\operatorname{Re}\langle Kx,Ry\rangle\). Scaling \(y\), then using \(iy\), gives [the complex identity](SliceFormPair.lean)
   \(\langle Hy,Wx\rangle=\langle y,WHx\rangle\).
5. Maximality of the generator now **proves** domain invariance under the pulses. Differentiating their matrix elements along the group and using density gives commutation for every \(a\). Differentiation in \(a\) at zero gives [the assertion for \(Y\)](SliceFreeze.lean).

## Operational consequences and scope

There is a second result for bounded, potentially time-dependent Hamiltonians. If every effect of one fixed finite POVM admits a geometric representation almost everywhere on the interval, [the outcome probabilities are constant](SliceProbability.lean). For any fixed normalized input and squared error in estimating time on \([-T,T]\), [the minimax risk is exactly \(T^2\)](SliceMinimax.lean). Returning zero for every outcome attains it. This theorem does not cover a different instrument selected using the unknown time.

[The clipped gravitational clock](SliceMeter.md) supplies a moving bounded reading in the translation-neutral Hilbert space. [The noise identity](SliceNoise.md) and [the penalty estimate](SlicePenalty.md) quantify what changes upon dilating that space. Care is needed about which system carries the group, the commutators, the geometric reading and the positive energy bound.

For context, [Farrales and Galapon](https://arxiv.org/abs/2409.03364) study a bounded time operator with a canonical relation on a specified domain for certain semibounded discrete systems. The present theorem uses (1) and no canonical relation. [Fedida](https://arxiv.org/abs/2510.00786) studies weak continuity and equal-time canonical relations for pointwise fields. Here the spatial argument tests commutation on different spacelike graphs. Operator-valued distributions can fall outside the bounded local hypotheses. [Bostelmann](https://arxiv.org/abs/2001.00538) discusses related domain and localization issues for quantum fields. None of these articles supplies a premise to the Lean proofs.
