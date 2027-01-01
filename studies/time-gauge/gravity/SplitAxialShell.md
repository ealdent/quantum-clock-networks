# Solving every lapse and shift on an axial family

At each grid size let \(a,b\) be **arbitrary real profiles of the first coordinate**. Fix a nonzero constant \(p\) and let \(\lambda\) vary through zero. Use the spatial metric and canonical momentum density
\[
 q=I,\qquad P=\lambda\begin{pmatrix}
 p&0&0\\
 0&v/2+a&b\\
 0&b&v/2-a
 \end{pmatrix},\qquad
 v=\frac p2+\frac{2(a^2+b^2)}p .
\]
These are initial data. The parameter \(\lambda\) labels different data and is not a time coordinate.

* [`onGrid_iff`](SplitAxialShell.lean) solves both curvature prescriptions for every lapse and the nodal spatial generator for every shift simultaneously. For nonzero \(\lambda\) the displayed \(v\) is necessary and sufficient within this ansatz. The [local normal](SplitAxialData.md) is \(\lambda^2[p^2/2-pv+2(a^2+b^2)]\). The [spatial equations](SplitAxialShift.md) reduce to discrete divergence. Only the first coordinate varies, and the corresponding momentum row is constant.
* [`full_vacuum`](SplitAxialVacuum.lean) proves the continuum ADM vacuum constraints for arbitrary smooth periodic longitudinal profiles against **every** smooth lapse and shift. For the shift this follows by an exact evaluation on every grid and uniqueness of the limit for a fixed smooth field. Every pair of finite axial profiles also [lifts to smooth continuum solutions](SplitAxialLift.lean) with exactly those samples. The interpolating smooth profiles may depend on the grid. This is an existence theorem, with no uniform derivative estimate.

## Why the derivative of the test field matters

The original spatial generator samples the smooth derivative of each shift component separately from the values of that component. A [smooth periodic test](SplitNodeJet.md) can vanish at every node while its sole nonzero sampled derivative is a unit entry at \(x\). Its generator evaluates to
\[
 \frac{2}{N^3}\,[q(x+8h e_0) P(x)]_{ai}.
\]
Here \(q,P\) are the symmetric parts of the nine raw entries. Thus if every metric is invertible, the original spatial constraints at a fixed grid are [equivalent to zero symmetric momentum](SplitJetDefect.lean), for any metric profile. In particular, [`old_iff`](SplitAxialShell.lean) forces \(\lambda=0\) on this family. There is no contradiction with convergence for each fixed smooth test. These particular test fields change with resolution.

The [nodal generator](SplitNodeShift.md) differentiates the sampled shift by the same centered difference used on fields. [`restriction`](SplitJetRestriction.lean) realizes it as the original generator with a particular smooth interpolant of the first derivatives. All original constraints imply the nodal ones, and the data above show the implication is strict. Both choices give the same limits of the three quantum pair brackets.

Satisfying the classical constraints at one slice does not ensure that their flows preserve the constraint surface. That requires testing their Poisson brackets **on** the solution, a separate calculation from the continuum limit at fixed smearings.
