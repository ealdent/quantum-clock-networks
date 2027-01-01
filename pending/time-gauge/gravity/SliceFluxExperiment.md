# Finite pulse tests on genuinely displaced detectors

In the marked radiative model of [SliceFlux](SliceFlux.md) and [SliceFluxRecord](SliceFluxRecord.md), two different candidates \((c,\tau)\) and \((d,\sigma)\) have a **single separating binary test**. The test comes from a fixed countable list. It uses two positive displacements, one fixed nonzero pulse strength and a smooth, nonnegative, localized mask. It works for every normalized radiation input, even with different inputs in the two hypotheses. Candidate-dependent graph data still enter the physical pulse generators.

The Lean entry point is [`finite_experiment`](SliceFluxExperiment.lean) in `ADM.Slice.GraphFlux.ProperNormal`. Here the time graph is periodic, smooth and strictly spacelike. \(H=-c/4\), \(T=\eta_c(\tau)\) is conformal time, \(W=1/a(T)\), \(W'=-H\), and \(W>0\). This includes the flat convention at \(H=0\). Each comparison uses the same marked coordinate system, calibrated proper normal displacement rule, fixed-frame rescaled curvature components and signed reference pulse.

## What changes when the detector moves

Write \(n=dT,\ \rho=\sqrt{1-|n|^2}\). For a lapse \(M\) and shift \(X\), put
\[
 b=WM\rho,\qquad V=WMn/\rho+X,\quad
 T_s=T+s b,\qquad \psi_s(x)=x+sV(x).
\]
This specifies the entire nearby step. Its initial velocity is a proper normal displacement plus a tangent. It need not follow a normal geodesic at finite \(s\). To compose, recompute the scale and the slope at \(T_s\). Carry the next instruction and the test density by
\[
  J_s\circ\psi_s=N,\qquad Z_s\circ\psi_s=D\psi_s\,Y,\qquad
  F_s(\psi_s x)\det D\psi_s(x)=F(x).
\]

The [mark](SliceFluxMarked.md) and [density](SliceFluxDensity.md) results verify a smooth inverse and the orientation of the Jacobian. All eighteen slots are densities for spatial labels. The tetrad stays fixed.

[`sample_path`](SliceFluxPath.lean) differentiates the quantum field vector along paths with only a first variation at zero in each finite spatial jet. The proof fills in the difference quotient at the proposed derivative and asks for joint continuity there in parameter and position. In particular it needs no analytic dependence of the path on the parameter. Here is why the infinite frequency sum causes no additional error.

1. For \(D_T\) equal to two applications of the normal evolution operator in conformal coordinates, Bessel's bound gives \(\omega_i^6|c_i(F)|\le\sqrt{\mathrm{flux}_T(D_T^3 F,D_T^3 F)}\). Summing the creation and annihilation estimates uses \(\sum_{p\ne0}|p|^{-4}<\infty\) in three spatial dimensions. The [constant](SliceFluxActionBound.lean) in this strong bound depends on the finite-particle vector and works for every spacelike graph.
2. Subtract the affine approximation to the test and height. The remainders have zero initial values and zero first variations in every spatial derivative. This remains true when multiplied by any function taking values in \([0,1]\). For the test, inverting the flux and iterating evolution preserves this property. Its [rescaled energy](SliceFluxSmallEnergy.lean) tends to zero.
3. Join affine and actual endpoints by a segment at each \(s\). A bad sequence of intermediate points would give a forbidden choice of fractions in step 2. The [uniform bound on the derivative](SliceFluxPathError.lean) along this segment and the [mean value inequality](SliceFluxIntegratedError.lean) control the extra difference divided by \(s\).

Consequently [`Reads.exchange`](SliceFluxCarryTwice.lean) holds for the field on any finite-particle vector and for the slope of the binary probability. The mixed derivative means first differentiating the **second** step at zero, then the first. Subtract the result with exchanged instructions. This gives the first derivative for the single instruction
\[
 (Y\cdot dM-X\cdot dN,\quad q^{-1}(N\,dM-M\,dN)+Y\cdot\nabla X-X\cdot\nabla Y).
\]
The earlier formulas for reading the inverse metric apply to these actual paths. The calculation is on observables with a prescribed background and does not construct an off-shell gravitational Hamiltonian.

## A fixed list of settings

Choose a signed momentum from \((1,0,0)\) and \((1,1,0)\), one of two quadratures, a rational mark \(q\in\mathbb Q^3\) and three natural numbers \(\ell,n,m\). Set \(a_j=1/(j+1)\). Use the smooth [mask](SliceFluxMask.lean)
\[
 f(x)=\mathrm{smoothTransition}\left(2-4\sum_j(1-\cos(x_j-q_j))/a_\ell\right)
\]
times the known plane polarization pair. The mask is one at the center and vanishes beyond the sublevel \(a_\ell/2\). Advance the graph and the detector twice with \(M=N=1,\ X=Y=0\), first by \(a_n\) and then by \(a_m\). The controls remain constant under transport. Along both segments [`Safe`](SliceFluxAllowed.lean) checks the spacelike and positive-scale conditions, inverse, positive determinant and density formula at all intermediate step sizes. These checks apply in the two candidate geometries.

At the endpoint perform the [two-order pulse experiment](SliceFluxPort.lean) at strength \(1/16\). With \(A\) the mean pairing of the final detector with the chosen final wave, the yes probability is
\[
 P=(1+\sin(A/8))/2.
\]
The initial bound \(|A|<8\) follows from the polarization normalization and mask bound. It persists on a nested tail of sufficiently small steps. [Decoding](SliceFluxDecode.lean) there is injective, and [both probabilities](SliceFluxSetting.lean) lie in \([1/16,15/16]\).

If the two candidates agreed on these binary laws for all sufficiently fine masks and small enough steps, limits along the positive reciprocal integers would give equal baseline, first and mixed derivatives. This uses the nested quantifiers \(m\) large after \(n\), and \(n\) large after \(\ell\). It makes no assertion about a diagonal choice \(n=m=\ell\). Masks at rational centers separate smooth functions because a nonzero value has constant strict sign in some neighborhood. An arbitrarily small mask can sit in it and have [strictly nonzero integral against the function](SliceFluxMaskDetect.lean).

The baseline fixes \(T\) by the two-frequency argument in [SliceFluxRecord](SliceFluxRecord.md). At fixed \(T\), the first axial derivative fixes \(W\). With these fixed, the difference of the repeated normal derivatives is an axial response linear in the change of \(W'\). [`Matches.second`](SliceFluxMatch.lean) recovers \(W'\). Hence both \(c\) and \(\tau\) agree. The contrapositive supplies a **strictly positive** absolute probability gap, with all three natural-number indices at least any prescribed cutoff.

## What repetitions buy

Let \(p,q\) be the two predictions for a separating setting, \(\Delta=|p-q|\), and let the actual yes probability be within \(\delta<\Delta/2\) of its prediction. With \(r>0\) independent trials and the same law each time, choose the nearer prediction to the observed frequency and count ties as errors. [`Setting.pair_budget`](SliceFluxExperiment.lean) bounds the error under each hypothesis by \(e\) if
\[
 2 r(\Delta/2-\delta)^2\ge\log(4/e).
\]
At the exact probabilities, [`cost_lower`](SliceFluxCost.lean) shows that any two disjoint success events of probability at least \(1-e\), \(0<e\le1/4\), require \(64 r\Delta^2\ge\log(1/e)\). These statements use the [finite independent-trial proofs](TorusCanonicalTesting.lean). Neither the choice of setting nor the gap has a uniform bound here.

This is pairwise identification in a calibrated family. It is a mathematical existence proof with a prescribed list of controls. It does not show that one finite data set reconstructs an arbitrary smooth graph. A physical implementation must provide the displacement rule and the reference, including the pulse programmed by the actual surface. Substituting a different precomputed generator under each hypothesis would not constitute an independent test of unknown geometry.
