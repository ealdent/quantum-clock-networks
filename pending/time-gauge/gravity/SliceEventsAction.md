# Tests at the marked spacetime events

`ADM.Slice.Events` allows an arbitrary map `D : V → ContinuousMeter.Readout Ω E`. Continuity is required for the *frame* rows in the compact label space, with no measurability or continuity required of the assignment of readouts to events. The geometric input `LocalAction.ClassData U F` supplies smoothness, common jets and membership of sufficiently short periodic deformations in U. The action computations use only those three fields of the class data. The basic results also have versions at a single surface that use just the indicated local hypotheses.

## One site

`pulses_exist x l` constructs two smooth periodic lapses. The plateau Q equals one near x. The gradient pulse P vanishes at x with derivative l. Both vanish near a common separated site. The construction multiplies a translated periodic sine pulse by Q.

The three operators in `Acts` act on a common invariant linear domain for each chosen pair of pulses. They are attached to the marked site x. Their rank-one rules evaluate the actual normal or raised-shift deformation using the readout at the current event A x. The plateau operator can also include any surface-dependent order-zero term. `Marks` allows the domain and all three generators to depend on the site and the covector. This does not impose incompatible global unit-lapse rules on one generator.

For a centered coordinate mark on A the gradient pulse leaves A x unchanged, even on the whole short straight deformation. Its derivative changes the immersion by \(l\otimes n\). Consequently only the geometric normal row is differentiated in `Acts.cross_along`. Both the term of order zero and the other composition vanish on the relevant germs. For factor rows X,Y and the raised row W, `Acts.bracket` computes exactly
\[
  h^2\bigl(D(Ax)[X]D(Ax)[Y]-D(Ax)[W]\bigr)v .
\]
For nonzero h, `Marks.at_iff` equates vanishing of all these tests at A,x with `LocalAction.LawAt F (D (A x)) (jet A x)`. The converse uses the checked geometric normal factorization, allowing mixed orientations. `Marks.lawAt` and `Marks.exact_iff` apply this at every marked point of every admissible surface.

## Two sites

`Paired` allows different periodic plateaus and a separate common domain for each ordered pair of separated sites. Its first and second actions read at A x and A y respectively. Each may have its own order-zero term. The only commutator assumption is that it vanishes on sections flat to first order at the given admissible surface. In particular this applies to the centered two-coordinate product probe.

The outer pulse at x vanishes on a neighborhood of y, which fixes both the event and the full jet at y. The reversed order fixes the corresponding data at x. Thus `ordered` computes both ordered products without differentiating either readout. `Paired.commute_at` gives commutation of the two normal readings for every pair of observing covectors, with no equality assumed between the two readouts.

The results are implications for operators satisfying the stated action rules. They do not assert existence of such a representation for every discontinuous assignment, or commutation across unrelated surfaces. The one-site converse concerns the specified mark tests.
