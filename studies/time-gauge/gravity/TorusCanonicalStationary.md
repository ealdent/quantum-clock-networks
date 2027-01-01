# One stationary experiment for several readings

`TorusCanonicalStationary` uses `ADM.Quantum.Osgood.Quadratic.Canonical.Stationary`.
A detector is constructed from the prescribed operation `P`, the atlas window
and two integer resolutions. The polynomial degree `n` sets the list of
calibration nodes. The pointer size `m` selects a finite band of sites.
The detector has no time argument, incoming frame, state, or Planck parameter.
The actual Heisenberg pull `actual` depends on time through the nonlinear
clock evolution alone.

For a common finite wave support `A` and sufficiently distant pointer band,
the detector uses only `A ∪ Pair.band m`. It is complex linear and unital.
It respects adjoints, self-adjointness, positivity and completeness of any
finite POVM. These assertions hold exactly at each such resolution. Its
operator norm is bounded by that of the original operation. For contractions
the two norms approach equality as first the degree and then the pointer
size increase. The lower bound tests a single near-maximizing vector at
the origin, where the calibrated target has the original norm.

The comparison uses the preparation `dial s c A 0 x` and the target
`free s c P t = observe (light s c t.val) P.val`. The proof of `exact_step`
first removes the reference rotation on every occupation. It then applies
`install_exact` to the calibrated operation at each internal time.
`one` combines that identity with the nonlinear clock limit for a stationary
Bernstein detector. `two` and `ordered` compare ordered products acting on
the prepared input. The first letter acts last. Readings may coincide,
may be out of temporal order, and may be chosen independently. The ideal
outputs of every suffix belong to a compact family, by strong continuity
of the rotation on the compact reading interval. The head is contractive,
so suffix errors add without growth.

`menu` chooses common resolutions for a finite family of such words.
For each compact input set and tolerance, the quantifiers are eventual
degree, then eventual pointer size, then sufficiently small positive
Planck parameter. The error is uniform over matched frames, choices on
the menu, inputs in that set and times in the window. `transitions` gives
the complex matrix elements against any bra in the unit ball. The
commutator estimate compares both orderings at the same resolution.
`noncommuting` transfers any specified noncommutation to the actual clocks.

All comparisons concern products of the bounded pulled operators. They
do not assign a joint probability to incompatible measurements. The
result gives strong convergence on compact sets of states. It does not
assume or imply uniform approximation on the full unit ball of inputs,
multiplicativity of the detector map at finite resolution, or a prescribed
simultaneous scaling of the three limits.
