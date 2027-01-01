# Wave energy near a moving homogeneous background

In `ADM.Quantum.Motion`, `absorb` works for every atlas and every single point satisfying `AbsorbData`. Let \(Q\) denote the constant background metric, \(B\) the corrected momentum difference, \(x=\|\partial X\|_2\) the gradient norm of the metric wave, and \(R=H(d)-H(\mathrm{low}\ d)\) the actual Hamiltonian difference. The metric and the background both have entrywise distance at most \(1/256000\) from the identity. The remaining assumptions are small pointwise coefficient and gradient bounds, small divergence and averaged remainder estimates, and a uniform bound on the scalar source against mean-free tests. The precise hypotheses appear in `TorusMotionAbsorbBase`. Their validity on a common neighborhood is a separate step.

For \(A\ge1\), any \(\varepsilon\ge0\) with \(A\varepsilon\le10^{-8}\) works. The proof uses the frozen correction \(U=B-D_f\), where \(f\) has mean zero and centers the trace to accuracy \(\eta>0\). Put \(a=\|U\|_2\), \(b=\|\nabla f\|_2\), and \(\mu=\langle Q:B\rangle\). Testing the actual scalar equation first by one and then by \(f\) gives
\[
 |\mu|\le\varepsilon x+11664\varepsilon(a+b),\qquad
 b\le2(Ax+20412\varepsilon(a+b)+\eta).
\]
The C¹ coefficient error is used on the *test* \(f(Q-T)\). This avoids requiring strong control of \(B\) at the same derivative order. The coercivity estimate for \(U\), the integrated scalar curvature bounds, and the exact identity \(R=e^r\theta\,\mathrm{waveEnergy}\) now give
\[
 x^2+a^2\le32A R+48\eta^2,\qquad R\le18e^r(x^2+a^2+\eta^2).
\]
The optional import `TorusMotionAbsorbUpper` provides both estimates on one witness via `excess_sandwich`.

Sending only the real tolerances to zero gives \(R\ge0\), \(x\le8A\sqrt R\) and
\[
 |\langle F:B\rangle|\le27540 A^2\|F\|_{H^1}\sqrt R
\]
for every smooth tensor. For each positive tolerance the chosen corrector still satisfies \(a+b\le85A^2(\sqrt R+\eta)\). No convergence of the correctors is needed. No upper bound on \(\|B\|_2\) by \(\sqrt R\) follows here. The result is a classical energy comparison at one point. Dynamics and the quantum limit require additional arguments.

The checked dependency order is `TorusMotionAbsorbBase`, `Test`, `Fields`, `Scalar`, `Limit`, the unsuffixed module, then `Upper`. The checks used Lean 4.24, two jobs, zero trust and warnings as errors. The reported axioms were `propext`, `Classical.choice` and `Quot.sound`.
