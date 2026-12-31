# Local measurements in moving Hilbert coordinates

Import `SliceTrivialize` in `ADM.Slice.Trivialize`. The main result is
`inputs`. It constructs the hypotheses of `Events.Paired`,
`Events.Marks.Exact` and `Events.Marks.Weak` from operators acting on
sections in moving coordinates. The converse construction `gauge_inputs`
takes an existing action into every such representation.

## Geometric assumption

A unitary \(T(A,G)\) takes data represented at surface \(G\) into the
fiber at \(A\). All comparisons use a single transport satisfying

\[
 T(A,G)T(G,C)=T(A,C).
\]

`Transport.ofGauge` gives this law for \(W(A)W(G)^{-1}\) with an arbitrary
unitary family \(W\). Conversely `Transport.gauge` recovers a family from
the law by choosing any anchor. In Lean the anchor is the zero surface.
It need not be admissible. The coordinate changes are defined for
all surfaces, but the measurement and generator identities are required
only on the indicated patch and test domains.

`Transport.Coherent` asks that measurements of the same event intertwine
under transport, even at different sites of different admissible surfaces.
`Transport.event_apply` proves that picking any representative gives
a well-defined positive normalized event readout on reached events. The
arbitrary extension elsewhere carries no conclusion. For \(A\in U\),

\[
 D(Ax)(p)=T(0,A)M(A,x)(p)T(A,0).
\]

`Transport.event_sharp_iff` and `Transport.event_commute_iff` transfer
sharpness and same-surface commutation back to the original operators.
`Transport.event_cross_iff` compares different fibers by first transporting
the second operator into the first.

## Directional action and brackets

The generator rule `Action` applies whenever a family of first variations
factors as a continuous real function of the history label times one vector
in the initial fiber. It uses the derivative at zero of

\[
 t\mapsto T(A,A+tZ_\xi)\Psi(A+tZ_\xi).
\]

`parallel_iff` uses only a fixed unitary acting on this derivative.
`Transport.coord` sends the entire invariant domain to its image, and
`Transport.gen` conjugates the actual endomorphisms on these spaces.
`Transport.bracket` and `Transport.defect` therefore transfer operator
products as well as single applications. No derivative of \(T\) is used.

* `Paired.fixed` uses transported products of two centered evaluation
  factors. The commutator is only required to kill sections vanishing with
  their first derivatives. `flat_curve` shows that this condition survives
  even discontinuous unitary changes, since at such a zero the norm of the
  section is \(o(|t|)\). Both plateau corrections may vary with the surface.
* `Marks.fixed_test` identifies the full centered commutator defect in the
  two coordinate systems. `Marks.diagonal_iff_exact` recovers the vector
  condition from its complex diagonal matrix elements by polarization.
  `Marks.diagonal_of_local` also permits a defect that only depends on the
  value of the input section at that surface. The test is blind to
  zeroth-order anomalies, so its vanishing does not establish the full
  constraint algebra.
* `ZeroRegular` tests only sections vanishing at the base surface, along
  spatially constant translations \(A+d\), on the covector-zero local
  domains. `Marks.fixed_strong` subtracts a permitted parallel constant
  **from the generator output**. The difference vanishes at the base
  point. Its norm is the norm of the difference in fixed coordinates.
  This proves `Marks.fixed_weak` without assuming any uniform bound on
  the surface-dependent plateau correction. Each correction is a bounded
  operator at its own surface. The argument never multiplies a vanishing
  scalar by an uncontrolled family of correction operators.

## Converse and scope

`Transport.mount_marks` and `Transport.mount_paired` construct the moving
domains and generators from the original ones. `Transport.mount_test`
gives equality of every centered test after return to the anchor, and
`Transport.mount_weak_iff` preserves the original weak output condition
without requiring whole-domain norm continuity at zeros. Thus the
sufficient `ZeroRegular` hypothesis in the forward theorem is avoidable
for realizations built directly from a known fixed-coordinate action.

This is a pure gauge result. Path dependence, nontrivial holonomy,
curvature of a Hilbert bundle, or measurements that vary independently
at different representatives of one event are outside its hypotheses.
A generic curve in a moving fiber provides no assertion about its ordinary
derivative. No regularity of the underlying choice of coordinates or
separate continuity assumption on the event readout is used.
