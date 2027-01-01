# The kinetic test on a fixed position wave

Import `TorusMotionBend` for `test_small`, `test_diff`, `diffK_small` and
`diffK_diff` in `ADM.Quantum.Motion`. The first two concern the complete
test from `waveTest_pair`. The last two concern `lowDiff`, the change of
the kinetic density with both momenta fixed at the homogeneous state.

Write \(X=\mathrm{waveQ}(d)\). Each scalar of interest, including each
entry of the test, equals \(C(d):X\) near the centre. The coefficient is
jointly analytic in the atlas input and spatial point and vanishes as a
field at the centre. The product rule for differences reduces the metric
terms to single entries of \(X\). For the inverse volume the identity is
\[
 w-w_0=-\frac{w w_0}{v+v_0}(\det q-\det q_0).
\]
Both volumes are positive, including at coincident metrics. Each bend
coefficient difference carries a momentum entry that vanishes at the
centre. The trace correction uses the spatial constancy of the low bend
to replace its average by the field itself.

Uniform smallness of \(C\) and its first spatial derivatives, the product
rule, and \(M(X)\le G(X)\) give the smallness estimates. For two inputs
with equal \(X\), the difference is exactly \((C(d_1)-C(d_2)):X\).
Uniform Lipschitz control of the coefficient then gives the two difference
bounds. No equality of momentum waves is required.
