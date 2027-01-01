# Hilbert completion and finite-time position observations

All names below lie in `ADM.Cone.KG.Observe`. Use [ConeHilbert.lean](ConeHilbert.lean) to import the complete result.

## What completes

Let \(v\ne0\), let \(U\) be real and \(C^1\), and select \(C^2\) solutions of \(f_{tt}=v^2f_{xx}-Uf\) with compact spatial support uniform on compact time strips and \(f_t(0,x)=(i\kappa-1/2)f(0,x)\). The charge norm requires \(\kappa\ne0\), of either sign. Writing \(P_s f=f(s,\cdot)\), `position_charge` in [ConeHilbertTrace.lean](ConeHilbertTrace.lean) proves

\[
  \frac{\int_{\mathbb R}\big(\bar f\,g_t-\overline{f_t}\,g\big)(s,x)\,dx}{2i\kappa}
  =\langle P_0 f,P_0 g\rangle_{L^2(\mathbb R,dx;\mathbb C)}.
\]

The initial trace realizes every compact \(C^2\) datum by [ConeUnique.lean](ConeUnique.lean). An \(L^2\) vector orthogonal to this range annihilates every smooth compactly supported real test, hence vanishes almost everywhere. Thus `position_dense` and `completion` in [ConeHilbertDense.lean](ConeHilbertDense.lean) give a dense isometric embedding. The theorem `completion_equiv` in [ConeHilbertEquiv.lean](ConeHilbertEquiv.lean) constructs a surjective complex linear isometry from the uniform completion in the charge norm to `H`, agreeing with \(P_0\) on all selected solutions. This choice of uniform structure matters because a field also has a pointwise topology.

## What extends

Assume in addition \(U+1\ge1/2\) and \(|\partial_t U|\le2(U+1)\), the remaining hypotheses of `Regular`. The estimate in [ConeObservation.lean](ConeObservation.lean) gives the unique bounded complex linear operators in [ConeHilbertOperator.lean](ConeHilbertOperator.lean) satisfying

\[
  T_sP_0 f=P_s f,\qquad T_0=I,\qquad
  \|T_s\|\le \sqrt{(1+2|i\kappa-1/2|^2)e^{3|s|}}.
\]

These are `T_position`, `T_zero`, `T_norm_le` and `T_unique`. They apply also to \(\kappa=0\) if one starts directly from initial \(L^2\) data.

On compact data, `position_continuous` in [ConeHilbertContinuity.lean](ConeHilbertContinuity.lean) reduces the squared difference to a continuous integral on a fixed spatial window. Density and the locally uniform operator bound extend this to arbitrary amplitudes. `T_continuous` and `T_joint` in [ConeHilbert.lean](ConeHilbert.lean) give strong continuity and joint continuity of \((s,w)\mapsto T_sw\). They do not assert operator-norm continuity, a unitary time evolution, injectivity on completed data or classical regularity of arbitrary completed solutions.

## Why zero position still means zero data in this model

[ConeInject](ConeInject.lean) goes further for potentials quadratic in
space, including the volume potential. Injectivity on a dense domain by
itself would not justify injectivity on its completion. The proof smooths
the current at scale \(h\) with the weight \(30r^2(1-r)^2\) on \([0,1]\)
and cuts it off in space at a radius of order \(1/h\). The quadratic
potential gives a bound on its change under a displacement of size \(h\)
on that support. At each **fixed** \(h\), the smoothed terminal charge
is bounded by a multiple of the terminal position norm times the norm of
the initial data. The separate bound on the charge form is uniform as
\(h\) tends to zero. Density, followed by removal of the smoothing on
compact data, forces any vector in the completed kernel to have zero
initial norm. No uniform bound on the unsmoothed velocity is assumed.

[VolumeObserve](VolumeObserve.lean) checks the potential hypotheses for
\(q\ge0\). [VolumeJointLaw](VolumeJointLaw.lean) uses this injectivity to
show positive detection probability for every nonzero input and every
log-volume reference probability when \(\kappa\ne0\).
