# Moving the background in the wave kinetic energy

In `ADM.Quantum.Motion`, `kineticTerm u d` is the inverse background volume density times the averaged unweighted DeWitt form of the actual momentum wave \(B\). It is exactly the first summand of `waveEnergy`. Write \(m=\mathrm{waveSize}(d)\), \(y=\sqrt{H(d)-H(\mathrm{low}\,d)}\), and \(\delta=\|e-d\|\). The theorem `kinetic` gives one constant \(C>0\) on a neighborhood of the homogeneous center such that
\[
 |T(d)|\le C ym,\qquad |T(e)-T(d)|\le C\delta m(y+\delta m).
\]
For the difference, the two free waves in position and momentum must agree. The low variables, including the scale coordinate, can change. The estimate uses actual corrected momenta on both sides.

* `TorusMotionKineticBase` chooses a mean-free potential at the base point alone. Its Hessian is controlled by \(m+\eta\) using the strong momentum estimate. The corrected momentum and the gradient of the potential are controlled by \(y+\eta\) using `Absorbed.choose`.
* `TorusMotionKineticEstimate` applies the two bounds to the two copies of the corrected momentum in its quadratic form. For the difference it freezes the potential, moves the inverse background metric in the correction, and invokes `gauge_kin_uniform`. The tolerance goes to zero only in real inequalities. No continuous choice of potentials is needed.
* `TorusMotionKineticWeight` adds the change of inverse volume. This costs the low displacement times the base bound.
* `TorusMotionKinetic` supplies all local metric, weight, and divergence estimates from the atlas by composition with the low projection. The remaining inputs are the neighborhood conclusion `Absorbed`, a strong bound \(\|B\|_2\le K m\), and its same-wave difference bound \(\|B(e)-B(d)\|_2\le K\delta m\).

The result concerns the kinetic contribution to a classical relative energy. It makes no claim of positivity for that contribution by itself, or of a quantum limit without the remaining terms. All four files passed individual Lean 4.24 checks with two jobs, zero trust and warnings as errors. The printed axioms were `propext`, `Classical.choice` and `Quot.sound`.
