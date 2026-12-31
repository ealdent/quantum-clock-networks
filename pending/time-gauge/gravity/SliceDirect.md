# Constraints on superposed Einstein histories

Moving a hypersurface is gauge. Moving probability amplitude between
histories is a physical operation in this model. Two orthogonal states
can have identical probabilities for all the specified metric readings.

## The common representation

In `ADM.Slice.Direct`, a `Bundle` supplies a smooth family of spacetimes
\(g_a\) over a compact parameter band \(K\) and a continuous map
\(p:\mathbb R\to K\). Use the common open set of admissible immersion jets.
For a finite set of spatial probes \(S\), `full b S` consists of finite
sums of sections
\[
  \Psi(R)(\eta)=T(p(\eta),R)\psi(\eta),\qquad\psi\in L^2(\mathbb R,d\eta).
\]
Here \(R\) is an embedding variable. A `Symbolic` test is smooth along
the prescribed plots, including joint dependence on the parameter.
`Symbolic.delta` proves stability under differentiation. Equality at each
\(R\) initially allows a different null set in \(\eta\).
[SliceCommonNull](SliceCommonNull.md) gives a single exceptional set
for all evaluations. This makes the differential action independent of
the expansion of a section.

For lapse \(N\) and shift \(B\), set
\(K(N,B)=-i\hbar\,\delta_{Nn+R_*B}\). With the conventions of
[SliceBracket](SliceBracket.md), `hypersurface` proves
\[
 [K(N,B),K(M,C)]=i\hbar K\left(B[M]-C[N],
 [B,C]+q_R^{-1}(N\,dM-M\,dN)\right).
\]
The right side is the field action `raised`. Its metric depends on both
\(R\) and \(p(\eta)\), as `raised_ae` checks. This holds on every section
in the domain before imposing the constraints. `leibniz` computes the
commutator with an embedding coordinate. `atlas_covers` supplies the
conormal and seven lapse tests from [SlicePair](SlicePair.md) for
\(\hbar\ne0\). These are algebraic statements on a common invariant domain.
They do not give self-adjoint extensions or exponentiation of all lapses.


## Solving the equations and reading the clock

`Solution.iff_connected` characterizes simultaneous solutions for
\(\hbar\ne0\) by constancy on the specified components. `physical`
identifies the quotient by solutions vanishing at a marked embedding
with \(L^2(\mathbb R)\). Every vector has a constant representative.
`atlas_connected` puts the horizontal slices in one component.
[SliceDirectKernel](SliceDirectKernel.md) gives the precise connectivity
relation and [SliceDirectObservable](SliceDirectObservable.md) proves
that fixed bounded multipliers descend to the quotient.

For `atlasBundle` from [SliceFamily](SliceFamily.md), the event observable
at \(t\) is independent of the embedding on which the constraints act.
`dirac_clock` constructs **one** normalized physical state with a strictly
increasing binary shear probability for all \(-T/4\le r<t\le T/4\).
The increase is at least \(v(t-r)\) for launch speed \(v>0\). On its
support the metric has the vacuum Einstein germs of the given segment
throughout this window. The smooth extension outside need not be vacuum.
The construction assumes a segment and a choice of event labels.
Solving the embedding equations neither selects a vacuum history nor
generates translation of the history coordinate.

## Can a coupling restore phase information?

[SliceInterference](SliceInterference.md) constructs two orthogonal packets
\((\xi\pm U(d)\xi)/\sqrt2\), with \(d=T/16\) and \(\xi\) supported in
\([0,d/2]\). Their geometric statistics coincide, even for the specified
sequential branches. A bounded translation observable gives \(3/4\)
versus \(1/4\), and a support-dependent recombination projection separates
them perfectly.

`Correction` tests a concrete way to introduce that access. Add bounded
fiber operators \(A(R)\) and \(B_k(R)\) to the unit lapse and six periodic
lapses. Require the same fields to act on every singleton probe domain.
Require the difference of the new and old brackets to commute with the
four embedding coordinates at each probe. This preserves the tested
first-order symbol while allowing a zeroth-order discrepancy. The class
has examples (`multiplier_correction`).


1. `Correction.matches_normal` relates the two normal commutators by
   the lapse factor. `matches_graph` passes to the squared conormal.
   [SliceCoupling](SliceCoupling.md) uses distinct probes, the Jacobi
   identity and a self-adjoint multiplier to get commutation.
2. The action on constant sections gives norm control along smooth
   plots by [SliceDirectPlotBound](SliceDirectPlotBound.md). Tilting
   periodic graphs through a fixed event recovers commuting inverse
   components by [SlicePencil](SlicePencil.md).
3. `Correction.commute`, `read`, `weak` and `shear_read` pass this
   commutation to geometric readings at a horizontal slice. `blind`
   gives equal expectations in the two packets at the launch. `select`
   preserves the shear protocol and `excludes_fuse` rules out the
   perfect recombination operator in the tested correction family.

To recover this phase through the proposed corrections one must therefore
change at least one hypothesis. The result leaves open unbounded couplings,
changed principal symbols and dynamical metric degrees of freedom.
