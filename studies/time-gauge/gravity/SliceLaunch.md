# When does a finite quantum measurement preserve changes of slicing?

A quantum clock can assign weights to several candidate geometries. Can we use the same weights to average both their deformation generators and the metric on the right of the gravitational bracket?

**Yes, exactly when distinct oriented normal fields occupy orthogonal sectors.** This statement holds for any finite list in the embedding representation below. The individual effects need not commute. The fiber Hilbert space may be infinite-dimensional.

The result rules out one direct way to build a fluctuating spatial metric. An unsharp measurement that mixes different geometries can be a useful detector and a poor choice of coefficient for the constraint operators. [An explicit vacuum counterexample](#a-test-that-passes-at-launch-and-fails-off-shell) separates the two roles.

## Exact statement

Fix a finite family of smooth spacetime frames \(F_i\). Each provides its own metric \(g_i\), oriented unit normal \(n_i\) and inverse induced metric \(q_i^{-1}\) on an open set of spacelike immersion jets. A jet \(z=(y,J)\) specifies an event and the three tangent vectors to the slice there. Write \(\Omega\) for the intersection of all the open sets. A label is the **whole function** \(n_i|_{\Omega}\). Coordinates, points and spatial markings are shared. Two different parametrizations of a family can carry the same label.

Let \(P_i\) be fixed bounded positive self-adjoint operators on the same complex Hilbert space, with \(\sum_iP_i=I\). They are independent of the embedding and of the lapse and shift. On the common domain in [Multi](SliceMulti.md) use
\[
 G(N,B)=\sum_i P_iG_i(N,B),\qquad
 R(N,B;M,C)=\sum_i P_i R_i(N,B;M,C).
\]
Here \(G_i\) differentiates test sections along the deformation specified by lapse \(N\) and shift \(B\). Each \(R_i\) is built independently using that frame's own inverse spatial metric and the convention for \(i\hbar\) in [the algebra](SliceBracket.md). Fix \(\hbar\ne0\).

The following conditions are equivalent.

1. \([G(N,B),G(M,C)]=R(N,B;M,C)\) for all admissible test data on every finite set of sites, as an operator equality before imposing the constraints.
2. The equality holds at the single site \(0\), with both shifts zero, \(N=1\) and \(M=2+\sin x^k\) for each of the three spatial axes.
3. \(P_iP_j\ne0\) implies \(n_i|_\Omega=n_j|_\Omega\).
4. For each label the sum of the effects carrying it is an orthogonal projection.

See [`three_tests` and `exact_iff`](SliceConeClassification.lean), [`grouped`](SliceConeBlocks.lean) and [`weighted_self`](SliceConePositiveBase.lean). The three tests in (2) are operator identities on all test sections. They include neighborhoods of admissible slopes. Three numerical expectation values do not suffice. If \(\Omega\) is empty the label criterion is vacuous.

Under these conditions, overlapping effects also force **the same spacetime metric at the event of every common jet**. Oppositely oriented normals require separate labels even if the metric agrees. If the labels are distinct, each individual \(P_i\) must be a projection and \(P_iP_j=0\) for \(i\ne j\).

## Why three tests suffice

**Keep the product order.** Evaluate the commutator on an affine coordinate centered on the chosen surface and multiplied by an arbitrary vector. Its second derivative vanishes. The derivative of the inner normal remains. The [ordered probe calculation](SliceLaunchMixed.md) keeps \(P_iP_j\) in the same order in the two lapse combinations. Swapping these factors would add a commutation assumption.

At one \(z\in\Omega\), choose \(e=n_{i_0}(z)\), a time covector \(\alpha\) and a spatial projection \(\pi\) such that \(v=\alpha(v)e+J\pi(v)\). For nonzero spatial \(\ell\), set
\[
 r_i=\alpha(n_i),\qquad u_i=\ell(\pi n_i),\qquad
 m_i=\ell(q_i^{-1}\ell)>0 .
\]
The \(r_i\) are nonzero and can have either sign. Tilt \(J\) to \(J_t=J+t e\ell\) without moving the event. Its conormal is \(\beta_t=\alpha-t\ell\pi\). With \(d_i(t)=\beta_t(n_i(y,J_t))\), [the Gram identities](SliceConeOblique.lean) give
\[
 d_i^2=(r_i-tu_i)^2-t^2m_i,\quad
 d_i^2\,\ell(q_{i,t}^{-1}\ell)=m_i r_i^2,\quad
 \frac{d_i}{d_j}=-g_j(n_j(y,J_t),n_i(y,J_t)).
\]
These formulas hold on a common neighborhood of zero, with \(d_i r_i>0\). The conormal and its dual can both move. No shared shift or time orientation is assumed.

Put \(a_i=u_i/r_i+\sqrt{m_i/r_i^2}\) and \(b_i=u_i/r_i-\sqrt{m_i/r_i^2}\). Write \(Q_i=(1-ta_i)(1-tb_i)\), \(w_i=r_i^2(a_i-b_i)^2/Q_i\) and \(W(f)=\sum_i f_iP_i\). Then \(d_i=r_i\sqrt{Q_i}\) locally and \(w_i\) is four times the tilted inverse reading. Linearity in the three input covectors and contraction with \(\ell\pi\) give [the analytic equation](SliceConeCharacteristic.lean)
\[
                         W(d)\,W(w/d)=W(w).
\]
All divisions in these weights are scalar. We never invert the operator \(W(d)\).

**Extract a variance at the first characteristic direction.** Take \(M=\max_i a_i\) on the current nonempty set of indices. Parameterize a neighborhood of \(t=0\) by
\[
 D=s^2+M(1-s^2),\quad t=(1-s^2)/D,\quad s\simeq1 .
\]
Let \(H_i=s^2+(M-b_i)(1-s^2)\). If \(a_i=M\) put \(L_i=s,\ R_i=1,\ C_i=\sqrt{H_i}\). Otherwise put \(L_i=1,\ R_i=s,\ C_i=\sqrt{H_i[s^2+(M-a_i)(1-s^2)]}\). Thus \(L_iR_i=s\), \(C_i>0\) on \([0,1]\) and \(Q_i=L_i^2 C_i^2/D^2\) near 1.

After rescaling, [`LocalLaw.regular`](SliceConeAngle.lean) proves \(W(U)W(V)=W(Z)\) near 1, where
\[
 U_i=r_i L_i C_i,\qquad
 V_i=r_i(a_i-b_i)^2 R_i^3/C_i^3,\qquad
 Z_i=r_i^2(a_i-b_i)^2 s R_i^2/C_i^2 .
\]
The factors multiplying \(d,w/d,w\) are respectively \(D,s^3/D^3,s^3/D^2\). The three displayed **regular** functions are real analytic on a neighborhood of the whole interval, even if \(D\) vanishes somewhere. Only the identity between these regular functions continues to the endpoint. No extension of the spacetime, the states, the domain of spacelike slices or the original tilt parameter is used.

Define \(p_i=r_i\sqrt{M-b_i}\) for \(a_i=M\), zero otherwise. At \(s=0\), [the coefficient derivatives](SliceConeCoefficients.lean) are \(U'=V=p,\ V'=0,\ Z'=p^2\). [Differentiating the identity](SliceConeDerivative.lean) gives
\[
                         W(p)^2=W(p^2).
\]
This step also handles opposite time orientations, for which an argument assuming all the weights \(d_i\) are positive would fail.

For \(A=W(p)\), the variance is the sum of the positive terms \((A-p_i I)P_i(A-p_i I)\). Its vanishing forces \(P_iP_j=0\) for \(p_i\ne p_j\). On subsequent steps, extend the readings on the selected set by zero to all omitted indices, so the original normalization still applies. [`variance_iff`](SliceConePositive.lean) and [the compression lemma](SliceConeRestrict.lean) make this precise.

Each maximizing index has nonzero \(p_i\). It is now orthogonal to every remaining index. Compress the original local equation to the remaining set and repeat. [Finite induction](SliceConePeel.lean) gives \(a_i=a_j\) whenever \(P_iP_j\ne0\). Reversing \(t\) exchanges \(a,b\) with \(-b,-a\), giving \(b_i=b_j\). Equal readings in the maximizing group then imply equal signed \(r_i\), and the two speeds give equal \(u_i,m_i\).

**Recover the metric.** Take the six covectors \(e^k+e^l\), \(k\le l\). The diagonal choices give all components of the spatial projection of the normal. Together with \(r_i\) these determine the normal. The six inverse readings give the inverse induced metric by polarization. Together with a common unit normal, they determine the ambient metric by the tangent and normal decomposition. See [`overlap`](SliceConeRigid.lean) and [metric reconstruction](SliceConeRecover.md).

**Converse and physical consequence.** In the ordered expansion, all surviving pairs have identical normal fields throughout the patch, so the corresponding derivatives agree. Summing the other weight gives the identity operator. [Sufficiency](SliceConeSuffices.lean) needs only normalization and this support rule. For a complex function \(f\) of the label, the operator \(A_f=\sum_i f(n_i|_\Omega)P_i\) satisfies
\[
 A_fP_j=P_jA_f=f(n_j|_\Omega)P_j,\qquad A_f A_g=A_{fg}.
\]
[`central`](SliceConeObservable.lean) places these readings in the center of the algebra generated by the effects. This leaves room for other operators, including ones that detect phase between sectors. Neither commutation with all physical observables nor a classical mixture of the entire state follows.

## A test that passes at launch and fails off shell

For the homogeneous vacuum launches, the [initial rate calculation](SliceLaunchRate.md) gives a common spatial metric \(e^{2s}\delta\) and the positive rate
\[
 r_i^2=c^2/16+e^{-6s}p_i^2/6 .
\]
Here \(p_i\) denotes the initial shear momentum and \(s\) the initial log scale. At the initial horizontal slice take one centered coordinate probe on the same axis as the pulse. Test every fiber vector. The equation reduces to \(W(r)W(1/r)=I\). The [reciprocal variance](SliceLaunchJensen.md) shows that equality separates exactly the distinct \(|p_i|\) groups. The [converse](SliceLaunchInitialBlocks.lean) holds for any normalized effects with the corresponding zero products.

* **Distinct magnitudes.** This single probe suffices for full closure by [`exact_iff_initial`](SliceLaunchInitial.lean). [`many`](SliceLaunchMany.lean) constructs as many candidates as desired in any positive momentum window.
* **Equal magnitudes.** For any two distinct marked kicks, the [metric separation proof](SliceLaunchGap.md) distinguishes their metrics at every sufficiently small nonzero time. Thus full closure for pairwise distinct slot and momentum pairs requires a sharp measurement by [`all_kicks`](SliceLaunchAll.lean).
* **Concrete false positive.** [`slots`](SliceLaunchSlots.lean) starts all five shear directions with exactly the same nonzero \(p\), as small as desired, in one propagation window. [`blind`](SliceLaunchBlind.lean) takes the same bounded shear meter calibrated at \(p,0\) in slot zero, with four repetitions and five count outcomes. All three initial coordinate tests pass. At least one of the one-site operator identities fails. This holds for every gauge witness, positive packet width as specified by the model and nonzero action scale. The test uses the outcomes as proposed generator weights. It does not claim the five bins identify the five histories accurately.
* **All finite resolutions.** [`detector_iff`](SliceLaunchDetector.lean) proves that a strictly overlapping count detector works as the coefficient of an exact bracket only if all its candidate normal fields agree. Arbitrarily good approximations on prepared states remain possible, as in [the frequency-band results](SliceSample.md).

These comparisons use a common marked basis and do not classify spacetimes up to isometry.

## Scope and references

The argument deals with fixed weights in a finite sum of embedding derivatives. It does not address a continuum of outcomes, weights that vary independently along the embedding, extra terms in the constraints, or canonical metric and momentum fields with their own commutators. A separate [isolated pair argument](SliceLaunchIsolation.lean) drops positivity and Hilbert structure when [two indices already have zero products with all other indices](SliceLaunchPair.md). It gives no general classification of signed operator weights.

For the classical geometry see [Blohmann, Fernandes and Weinstein](https://arxiv.org/abs/1003.2857). For the distinction between off-shell deformations and a canonical spacetime interpretation see [Bojowald, Duque and Shah](https://arxiv.org/abs/2410.18807). The exponentiated generators in [Thiemann's \(U(1)^3\) quantization](https://arxiv.org/abs/2207.08302) address a different representation and signature. The operator equality question has a much older literature including [Petz on equality in operator Jensen inequalities](https://consensus.app/papers/petz-on-the-equality-in-jensens-inequality-for-operator/w:cf7a738b-bf29-4666-9dbd-d28e0f13eb69/). The variance and reciprocal identities used here are proved directly in Lean. The comparison establishes no priority claim.

The main Lean entry points are `SliceConeClassification`, `SliceConeBlocks`, `SliceConeObservable` and `SliceLaunchMany`. The last imports the preceding results via the vacuum example. AI-assisted research and proof development, local and unreviewed.
