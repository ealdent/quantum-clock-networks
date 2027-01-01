# A fixed lapse separates sampling error from weak loss of the constraint

Use [SplitWaveOrigin](SplitWaveOrigin.lean), [SplitWaveWeak](SplitWaveWeak.lean) and [SplitEdgeDefect](SplitEdgeDefect.lean). The first two import [SplitWaveTest](SplitWaveTest.lean). Names below are under `ADM.Split`. The data, ordering and normalization are those of the [mixed test](SplitMixed.md).

## What was measured

Take \(q=I,\ P_{00}=1,\ P_{11}=1/4+u^2+u,\ P_{22}=1/4+u^2-u\) with no off-diagonal entries. The smooth function \(u\) depends only on \(x_0\). Write \(h=2\pi/N\), \(a\) for its samples, \(T\) for the forward shift by one cell along \(x_0\), \(D_+=(T-I)/h\) and \(\langle\cdot\rangle_N\) for the grid mean. Let \(J\) denote the expectation of the commutator of the unshifted nodal translation generator and the normal generator, divided by \(i d^2\), in the displaced Wick vacuum centered on these data. For **either** spatial curvature stencil and any \(d\ne0\),
\[
 J_N(u,f) = -\langle (D_+ f)(Ta-a)^2\rangle_N .
\]
Here the lapse inside a finite difference denotes its samples. `WaveTest.measured` identifies the complex matrix element with the real cost. `EdgeDefect.cost_eq` follows by discrete integration by parts. The identity holds before imposing the axial restriction on \(u\). That restriction places the data on the vacuum constraint surface.

Thus a fixed smooth lapse gives a vanishing response whenever the mean square increment goes to zero. A bounded mean square forward derivative suffices. For fixed smooth inputs the leading coefficient is
\[
 \lim_{N\to\infty} h^{-2} J_N(u,f)=-\operatorname{avg}(\partial_0 f\,(\partial_0 u)^2).
\]
See `WaveTest.recovery` and `smooth_coefficient`. The increment condition is also necessary for the test \(f=2+\sin x_0\) if every changing edge starts where \(\cos x_0\ge m>0\) (`EdgeDefect.slab_iff`). Without that sign restriction, cancellation matters. At fixed resolution the response vanishes for **all** smooth lapses exactly when squared edge increments are invariant under \(T\) (`all_zero_iff`).

## An exact origin test

Set \(k=j+10,\ N=2k+1,\ u=A\cos(kx_0),\ f=2-\sin x_0\). For \(|A|\le 1/2\) these are admissible bounded data with the same strictly positive lapse at every resolution. At the reference origin
\[
 J_N=\frac{2A^2}{h}\sin(h/2)\sin^2(kh/2)\longrightarrow A^2.
\]
The quadratic response pairs the second harmonic with the lapse. Here \(2k+1=N\), so sampling sees the sum of these frequencies as zero frequency. `AliasCost.exact_cost`, `WaveTest.coarse` and `fine` give the limit and **exact zero on every finer grid for that same pair of functions**. This remains true for every choice of nonzero fluctuation scale at each resolution.

Translate **both** functions by \(\delta\) in \(x_0\), leaving the grid fixed. The coarse response becomes \(J_N\cos(N\delta)\) (`AliasPhase.joint` and `WaveTest.shifted`). Half a cell reverses the sign from any origin. Averaging those two origins cancels this particular response. Although \(h/2\to0\), the shifted expectation tends to \(-A^2\) (`WaveTest.half_shift`). This effect depends on the sample origin and cannot identify a regulator-independent anomaly. No result here claims that averaging two origins fixes the algebra.

## A distinct continuum obstruction

Test each component of the same smooth initial data against any smooth torus function, without sampling. As \(k\to\infty\), \(u\) tends weakly to zero and \(u^2\) tends weakly to \(A^2/2\). The limiting momentum is
\[
 P_*=\operatorname{diag}(1,1/4+A^2/2,1/4+A^2/2).
\]
Every member solves the vacuum constraints for every shift and lapse. The smooth limit satisfies all momentum constraints but \(H_*[g]=-A^2\operatorname{avg}(g)\). For nonzero \(A\) no subsequence with diverging frequencies can have a smooth unit-lapse vacuum limit in this topology. `WeakAxial.weak`, `lapse_limit` and `no_vacuum_limit` prove these statements. `WaveTest.separate` puts the residual and the finer-grid zero in one result.

This is a statement about weak convergence of **initial data**. A spacetime calculation also requires control of evolution and geometry, as in [Green and Wald, section III](https://arxiv.org/pdf/1304.2318#page=7), [Huneau and Luk](https://consensus.app/papers/huneau-luk-highfrequency-backreaction-for-the-einstein/w:b3b4a3d7-be7c-4f19-ac19-86df7fae1fd7/?utm_source=chatgpt) and the distinct [directional solution in this project](GowdyDefect.md). The quantum calculation here uses kinematic vectors with vanishing first moments of the constraints. It does not project them onto a common physical kernel.
