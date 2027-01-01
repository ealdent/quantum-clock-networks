# Can the same quantum state supply a clock and a metric?

Yes in a restricted sense. Two homogeneous Einstein histories can be resolved with one shear meter. On the prepared states the inverse metric read by a second detector agrees in the semiclassical limit with the coefficient extracted from **two constraint operators**. Replacing the ideal branch projection in the constraints by a finite sign vote breaks the exact bracket. There is also a measurable relative phase that all pointwise, exactly commuting extensions miss.

These results use **two calibrated candidate spacetimes** and a prescribed quantum dynamics. They test their consistency and give conditions for rejecting a proposed detector. They leave the construction of the spacetimes from unrestricted quantum gravitational data open.

## The two histories

Take a nonzero cosmological branch parameter \(c\), an initial log scale \(s\), a shear slot \(j\), one atlas and a common window. [Distinct launches](SliceDistinct.md) have the same initial spatial metric and different shear momenta. Arbitrarily small kicks work on either sign of \(c\). The initial speeds satisfy \(0<v_2<v_1/8\). The marked spatial metrics separate at nonzero common times. A periodic relabeling with the specified smooth right inverse cannot undo the separation at positive times. [The two frames](SliceMultiVacuum.md) solve the vacuum Ricci equations with \(\Lambda=3c^2/16\). The proof does not classify all spacetime diffeomorphisms.

A concrete starting point is `Branch.examples` in [SliceBranchRealize](SliceBranchRealize.lean). For the interval used below, use `Geometry.calibrated q₁ q₂ (Distinct.kicks_ne hs)` in [SliceBranchSymbolTrack](SliceBranchSymbolTrack.lean). This gives \(D>0\) inside both Einstein windows with `reads`, `split` and the two momentum plateaus. Keep the packet families, wave bounds and quantization data fixed as \(h\downarrow0\). The embedding variable is an immersion \(R\) with specified finite test sites. Choose the horizontal slice at scale time zero as the mark.

## What is measured

The [meter](SliceBranchMeter.md) \(K_h\) is the neutral anti-Wick quantization of half the sum of a momentum flag and a clamped shear. A fixed measurement with \(n+1\) outputs uses the binomial effects of \((1+K_h)/2\). A nonnegative report selects the first launch. [Calibration](SliceBranchDecode.md) then recovers log-scale time and elapsed proper time, with the same proper-time report in every allowed gauge. In `Multi.vacuum` the first frame has index `false`. The decoder uses the Boolean `true` for “first”. The reported indices in the measurement law follow the decoder.

For every \(n(h)\to\infty\), take two admissible localized families \(x_h,y_h\), and normalize the one preparation \(z x_h+v y_h\) with \(|z|^2+|v|^2=1\). [Branch.probabilities](SliceBranchQuery.lean) applies to **every** solution with that initial value. For any fixed positive clock tolerance, uniformly on \(|t|\le D\) and in the amplitudes,

* the two correct-launch, correct-time events have probabilities approaching \(|z|^2,|v|^2\),
* the probability of missing both tends to zero,
* the whole bin law approaches the weighted mixture in ℓ¹.

This is an unconditional statement, including arbitrarily small branch weights. The proofs use [separation of the two arms](SliceBranchBorn.md) and [uniform risk estimates](SliceBranchRisk.md). The calibrated direct measurement does not take the actual launch or time as input.

## Exact constraints and recovery of the inverse

Use the [nonnegative spectral projection](SliceBranchSharp.md) \(P_h\) of the same meter, with zero assigned to the first launch. Write \(P_1=P_h,\ P_2=1-P_h\). Work on [the intersection of the two open jet domains](SliceMulti.md). Let \(U_R=U_h(0,(Rx)_0)\) be the supplied neutral propagator at the event selected by a fixed point \(x\). Dress a test by \(\Psi(R)=U_R\Phi(R)\). Write \(d_i=N n_i+R_*B\).


[Transport.gen_event](SliceMultiTransportEvent.lean) computes
\[
 G(N,B)\Psi(R)=\sum_i U_R P_i U_R^\dagger
 \left[-ih\,\partial_{d_i}\Psi(R)
 +(d_i(x))_0 H_h((Rx)_0)\Psi(R)\right].
\]
In particular the coefficient on the evolved state is transported. A fixed projection in the moving frame need not give this operator. [Transport.bracket_iff](SliceMultiTransport.lean) preserves and reflects the algebra before imposing the equations. Each frame raises the bracket covector with its own induced metric. [Branch.propagate_all and equation](SliceBranchTransport.lean) give existence at every \(h>0\), agreement of **all** solutions on the horizontal slab with the same initial value, and their strong evolution equation. The [marked quotient](SliceMultiPhysical.md) and [transport of observables](SliceMultiTransportMark.lean) identify the physical state with that initial neutral vector. The positive inner product comes from this identification. No common self-adjoint realization of all embedding generators is assumed or proved.

Now take the singleton test site at the origin. Use the normal lapses \(1\) and \(2+\sin x^k\), both with zero shift. Denote their generators by \(J,M_k\). Multiply \(\Psi(Y)\) by the difference of the \(i\)-th spatial coordinates at \(Y(0)\) and \(R_t(0)\), where \(R_t\) is horizontal. Call the result \(X_i\Psi\). [Reading.extract](SliceMultiReadingExact.lean) proves, for every section,
\[
 \mathcal B_{ik}(t)\Psi =
 h^{-2}\big([J,M_k](X_i\Psi)\big)(R_t)
 = U_{R_t}\left(q_1^{ik}(t)P_h+q_2^{ik}(t)(1-P_h)\right)U_{R_t}^\dagger\Psi(R_t).
\]
The displaced section probes a derivative. Simply commuting the generators on a solution would give zero.


Independently, quantize a continuous function of the canonical shear data using the calibration of the two launches. [Branch.inverse_from_bracket](SliceBranchInverse.lean) proves
\[
 \left\|\widehat q_h^{ik}\Psi(R_t)-\mathcal B_{ik}(t)\Psi\right\|
   \longrightarrow 0 .
\]
The small-\(h\) threshold is uniform over \(i,k,t\), the amplitudes, the gauge, the event point and the choice of solution with that preparation. The [detector construction](SliceBranchSymbol.md) uses ten shear coordinates, ignores all nonzero Fourier modes in its classical input and infers the scale from the calibrated shear. The propagator acts on the full neutral Hilbert space. Homogeneity of the two trajectories is essential. This is a statewise comparison of two constructions with shared calibration.

[Tracking](SliceBranchTensor.md) and [ordered products](SliceBranchHistory.md) cover all 27 ordered entries of the spatial metric, its inverse and the connection component used for extrinsic curvature. For every fixed word length bound, the limiting expectations keep the same branch throughout each word. For instance two shear readings at fixed nonzero times have a nonzero connected correlation when both amplitudes are nonzero. A classical mixture has the same limit. These products do not specify a sequence of invasive measurements.

## Exact failure of the finite substitute

In the generator replace \(P_h\) by \(E\), a sum of bins of the **direct** meter. The off-shell defect factors as
\[
 -\mathrm{post}(E-E^2)
   [G_1(N,B)-G_2(N,B),\,G_1(M,C)-G_2(M,C)]
\]
before transport. Here \(G_i\) acts on frame \(i\) only. [Strictness](SliceBranchStrict.md) and [positive bin probabilities](SliceBranchFaithful.md) imply
\(\langle u,(E-E^2)u\rangle>0\)
for every nonzero \(u\) and every nonempty proper event.


[Branch.common_probe](SliceBranchEvery.lean) selects an arbitrarily small tilt near any nonzero horizontal time in the common slab and a pulse axis **before** the detector width, resolution, event and test vector. At \(h\ne0\) this witnesses failure on a coordinate test carrying any nonzero vector. These are tests of the operator identity on the invariant domain, not violations by a solution of its own equations.

For the [sign vote](SliceBranchVote.md), [Branch.obstruction](SliceBranchObstruction.lean) proves \(\|E-E^2\|\ge3/16\) and distance at least \(1/4\) from every orthogonal projection for \(n>0\). Odd \(n\) gives \(1/4\) for the defect and distance at least \(1/2\). The numerical bounds concern **the coefficient**, since the full commutator also contains a differential factor and \(h^2\). The global estimate uses the full signed clamp outside the calibration window. [Vote.limit](SliceBranchVoteLimit.md) nevertheless gives convergence to the ideal action and vanishing defect on the prepared planes as \(h\downarrow0,\ n(h)\to\infty\).

## What an observer can distinguish

For a late bin effect \(B_k\) at a specified query time \(t\), the initial-space effects
\[
 P_i\,U_t^\dagger B_k U_t\,P_i
\]
give a joint branch and bin measurement. They commute with the branch split. [Branch.query_valid](SliceBranchQuery.lean) verifies the two marginals and exact commutation of their transported actions with every constraint. The law is independent of where it is evaluated on the marked component. [Pinching](SliceBranchPinch.md) and [its limit](SliceBranchPinchLimit.md) control the ℓ¹ difference from the direct law with a sign inferred from its own bin. The comparison concerns probabilities. It proves neither equality of output states nor an implementation of the ideal spectral cut using finitely many bins. This family of relational observables has a query time as a parameter.


A bounded initial operator \(L\) can act on solutions without commuting on every test. [Branch.extension](SliceBranchLocal.lean) characterizes the additional restriction. An exactly commuting extension whose output at each connected surface depends only on the section value there exists **if and only if** \([L,P_h]=0\). It may depend on the surface. Commuting with the constraints first fixes its action on solutions. Pointwise dependence then fixes it on all sections in that component. The [first derivative](SliceMultiLocalGerm.lean) can be tested inside the same component. A nonzero mixing term would contradict the [nearby tilt test](SliceMultiLocal.lean). For a fixed transported operator the unit lapse and three positive pulse lapses already suffice by [Transport.tested_iff](SliceMultiTransportCommute.lean).

[Branch.distinguish](SliceBranchDistinguish.lean) gives two physical preparations differing by a relative sign, with a common phase adjustment chosen from their known overlap. At each sufficiently small \(h\) a projection onto the plus state distinguishes them perfectly. It preserves solutions. It admits no such commuting extension. Every finite measurement whose effects do admit one gives laws approaching one another in ℓ¹, uniformly even over the number of outcomes. [The unadjusted signs](SliceBranchCoherent.md) give limiting contrast one as well. This restricts a class of extensions, and leaves open the status of genuinely nonlocal intertwiners.

## Comparison with the literature

The distinction between an algebra of embeddings and canonical gravity is central here. [Blohmann, Fernandes and Weinstein](https://arxiv.org/abs/1003.2857) give a groupoid account of the gravitational bracket. [Bojowald, Duque and Shah](https://arxiv.org/abs/2410.18807) analyze off-shell deformations and the further conditions needed for a spacetime interpretation. The calculation above uses the explicitly supplied smooth metrics and a chosen unitary evolution. No claim of uniqueness, priority or a derivation of the full quantum Einstein equations follows.
