# When does a positive-energy clock preserve the hypersurface bracket?

**The answer depends on the states used to test the bracket.** A detector that splits histories into two half-lines has a nonzero error on every nonzero vector for a suitable fixed off-shell test. That error tends to zero for each fixed packet as the carrier rises. Over a whole band \([B,B+w]\), it tends uniformly to zero exactly when \(w/B\to0\).

These are statements about local changes of a spacelike embedding in a specified family of vacuum metrics. The energy in this result generates translations of the history label. No bound on the ADM energy of a spacetime is inferred.

## What is being compared

Use the same lapse and shift pair \(a=(N,\mathbf B)\) for each sample of a history. Let \(G_i(a)\) differentiate a test section along the deformation using the normal of sample \(i\), including the factor \(-i\hbar\). The weighted generator is \(G(a)=\sum_i P_i G_i(a)\). Form the predicted right side \(H(a,b)\) by composing each pair of deformations with that sample's induced inverse metric and **then** summing the resulting generators with weights \(P_i\) and factor \(i\hbar\). The bracket error is

\[
   \mathcal A(a,b)=[G(a),G(b)]-H(a,b).
\]

Orthogonal projections for the cells of any finite measurable partition give exact closure on the entire algebraic test domain. For an arbitrary binary pair of effects \(Q,1-Q\), let \(\Delta G=G_0-G_1\). The [ordered product calculation](SliceBinaryGen.md) gives

\[
   \mathcal A(a,b)=-\operatorname{post}(Q-Q^2)
      [\Delta G(a),\Delta G(b)] .
\]

Here `post` acts on the value of a section. A naive replacement of each projection by an effect changes ordered products. The independently constructed right side still uses each effect only once.

## Detecting the error on an Einstein segment

Fix \(\hbar\ne0\), a launch, any permitted gauge, an event \(t\) with \(|t|\le T/2\), and offsets \(r_0<r_1\) with \(|t+r_i|\le T/2\). The offsets are samples inside the uncut time window of one solution. The volume scale separates their metrics. Tests use the spatial origin, a constant lapse against one of three positive periodic pulses, and zero shifts. In [`passes_iff`](SliceSampleCriterion.lean) these three identities force \(Q^2=Q\) as soon as the metrics differ at a common admissible jet. The proof varies the slope of the immersion, keeping the event fixed. Testing only exactly horizontal surfaces can miss the error.

Let \(P\) be multiplication by \(\mathbf1_K\) on \(L^2(\mathbb R)\), \(J\) the inclusion of the positive Fourier subspace, and \(Q=J^\dagger P J\). [`binary_partition`](SliceSamplePartition.lean) proves failure exactly when both cells have positive measure. This criterion concerns equality of operators.

There is a stronger state-by-state result when both cells contain open intervals.

1. [`Cyclic.vanish`](SliceCyclic.md) proves interval uniqueness under a lower bound on the generator. The argument uses analytic continuation of smoothed coefficients and works with arbitrary Hilbert vectors. This is the interval mechanism in [Hegerfeldt's localization theorem](https://arxiv.org/pdf/quant-ph/9806036#page=2). No claim of a new localization principle is intended.
2. [`noHole`](SliceBinaryCellLocal.lean) applies this result to translates of an interval projection. Countably many rational translates cover the real line. If a positive-frequency vector is zero almost everywhere in an open interval, it is zero.
3. If \(PJx\) were still in the positive sector, it would vanish on the other cell and hence vanish identically. On the first cell this forces \(Jx=0\), and uniqueness applies again. Thus [`Gate.strict`](SliceBinaryCellStrict.lean) gives
   \[
      \operatorname{Re}\langle x,(Q-Q^2)x\rangle
        =\|(1-JJ^\dagger)PJx\|^2>0
        \qquad(x\ne0).
   \]

[`state_test`](SliceSampleState.lean) finds arbitrarily small slope perturbations where a single choice of pulse and coordinate probe gives the vector
\(A x=k(Q-Q^2)x\) with \(k\ne0\). The geometric choice precedes the partition and the input vector. This is a test of generators **before** imposing the constraints. It would be meaningless to infer a nonzero action on every physical solution.

## Fixed packet versus uniform recovery

For the half-line detector \(K=(-\infty,0]\), [`sharp_threshold`](SliceSampleWindow.lean) takes the very same \(A\) and proves

\[
  \sup_{\substack{\|x\|=1\\ \mathrm{supp}\,\widehat{Jx}\subset[B,B+w]}}
       \|A x\|\longrightarrow0
  \quad\Longleftrightarrow\quad w/B\longrightarrow0 .
\]

The formal statement uses eventual bounds for all such unit vectors, with \(B>0\) and \(w\ge0\) eventually. This also covers vacuous zero-width bands. No relation between the two limits and a change in \(\hbar\) is assumed.

* The [upper estimate](SliceBinaryNarrow.md) is \(\|A x\|\le |k|\sqrt{2w/B}\). Demodulate, average over time \(1/B\), and bound the negative frequencies created by the spatial cut.
* The [converse](SliceBinaryDilation.md) uses the scale symmetry of the half-line. Every fixed \(R>1\) admits smooth unit vectors with a fixed positive defect in **each** \([B,RB]\). Any proposed uniform bound above a lower cutoff, tested even on finite-band vectors, bounds the full operator norm. Those vectors change shape as the cutoff rises.

By [`Gate.small`](SliceBinaryCellPacket.lean), boosting and normalizing any one fixed unit envelope always suppresses the defect for that envelope. This statement also holds for measurable cells without interior assumptions.

## Recovering actual generators

For arbitrary finite partitions, [`boosted_closure`](SliceSampleAnomaly.lean) proves vanishing bracket error after promoting a fixed full-space section by \(J^\dagger e^{im\eta}\). Tests include evaluation at any fixed surface and evaluation after fixed admissible directional derivatives. The argument moves these operations through bounded fiber maps. It never bounds a differential generator by its value on a single surface.

For a continuous family, [sample the symbolic section](SliceSampling.md) on a finite mesh and then promote it. Under the [pointwise mesh hypothesis](SliceSampleLimit.md), [`recover_gen`, `recover_gen_mul` and `recover_raised`](SliceSampleRecover.lean) recover the direct generator, each ordered product and the independently raised right side on each symbolic tensor. In [`regime`](SliceSampleRegime.lean), for every accuracy target all sufficiently fine meshes work, and for each such mesh every sufficiently large carrier works. The carrier threshold may depend on the mesh. The vector comparison is to the lifted direct result, and `Recovers.norms` gives the norm of the original result in the limit. An arbitrary concurrent choice of the two indices would require another estimate.

The binary necessity result above fixes a pair of distinct samples. Refining the spacing between those samples could shrink the geometric contrast itself. No such shrinking is used in the bandwidth criterion.

## Can the band still carry a reliable clock?

Yes, with a specific cost. Require a clock to estimate an unknown offset in \([-T/4,T/4]\) within \(d\) with failure at most \(e\). For \(T>4d>0\), \(0<e\le1/2\), [`width_both`](SliceBandwidthLower.md) proves that even separate binary tests for each pair of sufficiently separated times require
\[
  w \ \ge\ \frac{T-4d}{\pi d T}\log\!\frac1{4e(1-e)} .
\]
One applies the harmonic continuation bound to the spectrum measured from **each** edge. Their mean distances add to \(w\). Boosting a narrow band cannot buy confidence by itself.

[`Bandwidth.criterion`](SliceBandwidth.lean) combines this result with the fixed half-line test. Suppose eventually \(B>0,\ 0<8d\le T,\ 0<e\le1/64\). The following three conditions are equivalent along the chosen limit.

* Some band starting at \(B\) admits a unit clock state passing the pairwise tests, and the bracket error vanishes uniformly over all unit states in that band.
* \(\log(4/e)/(dB)\to0\).
* The [explicit finite shear clock](SliceBandwidthBuild.lean) with \(\lfloor4T/d\rfloor+1\) outcomes meets the single-shot target and the same uniform bracket requirement. Its bandwidth is \(4\log(4/e)/d\), and its mean frequency is \(B+2\log(4/e)/d\).

The constants in these ranges simplify the comparison of logarithms. They are sufficient conditions for the equivalence. The quantifier over the **entire band** matters. A requirement only on a particular packet is weaker. The theorem concerns a calibrated history clock and one nonzero geometric test. It does not establish a universal energy requirement for gravity.
