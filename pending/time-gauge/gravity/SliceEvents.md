# Local metric measurements from surface deformations

The question is whether assigning a separate measurement to each spacetime event lets the measured metric evolve quantum mechanically while obeying the tested hypersurface brackets. This step determines which pairs of records must commute. The [projection argument](SliceReduction.md) is a separate step comparing them to a particular dynamics.

## Inputs

Fix a nonempty compact family of labels, a smooth family of geometric frames in the sense of `ContinuousMeter.SmoothFamily`, and a common periodic patch. Use the class `LocalAction.Torus.EU` of smooth equivariant lifts with admitted jets and positive lower Lipschitz bound. Assume it contains the horizontal lift at the reference epoch \(b\). A smooth frame family here has the specified joint regularity of the normal and its derivative on the common patch. The compact labels themselves require no differential structure.

For each event \(p\), `D p` is a positive normalized real-linear measurement on the continuous functions of those labels. A single event must use the same readout when one changes the tangent of a surface through it. Readouts at different points can differ. They need not form a common joint measurement.

At nonzero deformation parameter, `Events.Tested` packages the following operational assumptions.

* [Paired actions](SliceEventsAction.md) give the separated two-site tests. Their domains include the product probes. The one-site generators act on centered affine marks and have the stated normal and shift rules, including the allowed correction. `Marks.Exact` imposes the specified bracket tests on these marks.
* [Weak regularity](SliceEventsRegular.md) concerns generator outputs on affine sections under small translations of the surface. No continuity of the full family of instruments is assumed.

These hypotheses test a particular realization of changes of slicing. They do not follow from the existence of a reduced Hamiltonian.

## Result

On a surface \(A\), the local data at \(x\) are the ambient metric at \(A(x)\) and the chosen normal of the jet there. A continuous function of the labels is local if it is constant whenever these data agree. The normal is included so the two time orientations may coexist.

1. `Marks.weak_EU` derives precisely the continuity needed to move the second normal measurement toward a fixed first event. [Weak limits and the signed-slope theorem](SliceEventsLimit.md) give sharpness on the local data there.
2. At distinct sites modulo the period lattice, [independent jet variation](SliceEventsReach.md) holds on actual embeddings. `Paired.normal_near` freezes both events while independently tilting their tangent planes. The [algebra argument](SliceEventsCommute.md) then makes every pair of local functions commute across the two sites (`Marks.separated`).
3. [Quantitative interpolation](SliceConeSpan.md) yields a positive \(k\) such that whenever
   \[
    |r-b|<k,\qquad |t-r|<k\,\max_i|\sin((x_i-y_i)/2)|,
   \]
   any local functions on the horizontal jets at \((r,x)\) and \((t,y)\) have commuting readouts. `Events.cone` obtains the constant from the geometry alone. This is an explicit sufficient condition for a joint surface, with no claim to find the null boundary.
4. `Tested.local_reading` also obtains a uniform operator norm bound on a possibly smaller time band, for any fixed spatial bilinear component. The proof recovers the induced form by inverting the raised form, proves joint continuity along horizontal jets, uses compactness of the time band, period box and labels, then applies positivity and normalization. The total definition `component` uses a fallback value off its continuity domain. `component_eq` rules out that fallback on the admitted band.

For [path-independent changes of Hilbert-space coordinates](SliceTrivialize.md), `transported` recovers these hypotheses in one fixed space. `cross` transfers commutation back to the original fibers after conjugating the second reading by transport to the first. The assumptions include consistency on shared events. A connection with nontrivial holonomy needs additional analysis.

## The comparison with the quantum clock

Take the single spatial entry \(q_{01}\), in the marked axes. [Its physical quantization](SliceNeutralPoint.md) loses all point dependence through translation reduction. [The restart theorem](SliceRestart.md) gives a nonzero lower bound on the commutator of that physical reading at **any** two sufficiently close distinct epochs near the origin. Hence direct identification of the two local readouts on this same physical space fails for the separated pairs above.

One must handle measurements on a larger space separately. In particular [the full Fock implementation](SliceSpatialAction.md) has a nontrivial translation action. Commuting full-space observables may have noncommuting compressed values. The relevant comparison uses [translated grids](SliceSiteGrid.md) and exact fixed-space reduction.

The question concerns literal marked metric entries on a compact torus. [Donnelly and Giddings](https://arxiv.org/abs/1607.01025) study gravitational dressing with asymptotic structure. [Goeller, Höhn and Kirklin](https://arxiv.org/abs/2206.01193) study localization relative to dynamical frames. Neither supplies the operational hypotheses above. Changing to physical rods or a dynamically specified frame changes which observables are being compared.
