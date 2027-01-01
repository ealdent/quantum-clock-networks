# Which placements of the metric preserve spatial constraints?

Keep momentum at its site and shift the metric and its derivative. Test brackets **at common zeros** of all the constraints. These tests distinguish a failure of preservation from a difference off the constraint surface.

## Averaging helps in only one direction

Use the [linear combination](SplitEvenNode.md) of the displacements \(+8,-8\) along axis zero with weights \(r,1-r\). For each fixed \(r\), the three pair limits on fixed polynomial inputs survive. At identity metric with constant \(P^{00}\), the [longitudinal block](SplitAxialEven.md) is exactly \(2r-1\) times the old one. Equal weights cancel it.

For an independent test set \(p=t=1,b=0\) in [the exact vacuum data](SplitAxialShell.md), with profile \(a(x_0)\). Then \(P^{11}=c=(1/2+a)^2\). Use transverse shifts \(X=c w e_1\), \(Y=w e_1\) with \(w=w(x_1)\). Write \(D_1\) for the centered difference and \(T\) for the forward translation by eight sites. Even allowing different weights \(r,s\) for the shifts, [`bracket`](SplitCrossBracket.lean) gives
\[
  \{D_r[X],D_s[Y]\}=\operatorname{mean}\big[(c-Tc)^2(D_1 w)^2\big].
\]
The [metric variation](SplitShiftFlow.md) is applied before setting the metric to the identity. Summation by parts in direction one reduces the two terms to weighted first derivatives. Reversing the offset leaves their difference unchanged.

For the **same smooth functions** \(a=1/2+\cos x_0,\ w=\sin x_1\) at every resolution, the bracket is strictly positive for \(N\ge21\). The displaced vacuum expectation of the operator commutator divided by \(i d^2\) is exactly the same number. [`signal_limit`](SplitCrossWave.lean) gives \(80h^2+o(h^2)\), even with grid-dependent real weights and nonzero \(d\). The [coefficient](SplitTransverseWave.lean) is \(64\) times the continuum average of \((\partial_0 c)^2(\partial_1 w)^2\).

## A sharp test of every signed longitudinal kernel

Now allow any finite list of axial displacements with real weights summing to one. They may include repeated offsets, negative weights and a local term. Use one layer of data with \(a=\mathbf1_{x_0=0}-1/2\), so \(P^{11}=\mathbf1_{x_0=0}\). These grid-dependent samples admit a smooth vacuum lift at each size. No uniform smoothness is assumed.

* Replace the first transverse shift by \(f(x_0)w(x_1)e_1\). [`response`](SplitCrossKernel.lean) recovers \(f(0)-\sum_i b_i f(k_i)\), multiplied by a strictly positive normalization, for every axial array \(f\) and displacements \(k_i\) modulo \(N\).
* Thus if all spatial brackets vanish on just this solution, the kernel must act exactly as the unshifted generator on **every** configuration. [`classify`](SplitCrossRigidity.lean) also proves the converse. [`PointDD.dd`](SplitPointDD.lean) shows the unshifted spatial brackets vanish throughout the axial family for arbitrary smooth shifts.
* [`quantum_classify`](SplitCrossQuantum.lean) proves the same equivalence for the displaced vacuum. If every active displacement is nonzero modulo \(N\), \(f=\mathbf1_{x_0=0}\) gives the same positive response for every such kernel.

This class uses the same metric displacement in the undifferentiated term and the differentiated one. Nonlinear modifications and other discretizations remain possible.

## Residuals even when a bracket vanishes

In the displaced vacuum, \(H[1]+D_r[X]\) on the exact family leaves a vector of norm at least \(|d|\,|tp|\) after subtracting **any** complex scalar, for [either normal prescription](SplitShiftNoise.lean). The area rate is \(-tp\). The [spatial bound](SplitShiftNoiseSpatial.lean) for the squared residual is \(d^2/2\) times the mean squared strain \(\sum_{ij}(D_iX^j+D_jX^i)^2\). These bounds use only the degree-one component. They restrict this choice of states at nonzero fluctuation scale. They do not settle the physical joint kernel.
