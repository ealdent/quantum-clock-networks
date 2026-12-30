# Constraint propagation on the full torus atlas

Import `TorusNoether`. In `ADM.Quantum.TorusAtlas.Noether`,
`HamiltonOn u γ U` asks for the atlas ball and the differentiable reduced
Hamilton equations on \(U\). It imposes no vacuum or charge condition.
These are the scale, all five shear equations and every wave equation
from `Homogeneous.Rate`. They allow arbitrary spatial dependence.

* `HamiltonOn.conserved` proves that each residual translation charge is
constant on a connected open time interval. Differentiability in the
atlas space suffices.
* `HamiltonOn.vacuum_iff` propagates the exact ADM vacuum constraints in
both directions. The comparison slice can be an endpoint in the ball
at which the trajectory is only continuous from within the interval.
* `HamiltonOn.adm` and `HamiltonOn.einstein` assume smoothness on the open
interval. With just that one vacuum slice, the trajectory satisfies
the full ADM equations and its spacetime obeys
\(\mathrm{Ric}=(3c^2/16)g\) throughout the interval for every normalized
atlas gauge. `HamiltonOn.of_charge` instead takes the three zero charges
at one interior event. The equations at an endpoint itself require
separate regularity.

## Why the infinite limit works

Let \(x_{ib},p_{ib}\) denote the actual standing coefficients, including
the atlas envelope. The residual translation charge is the continuous
bilinear expression
\[
  J_j=\sum_i k_{ij}(x_{i0}p_{i1}-x_{i1}p_{i0}).
\]
Absolute summability of its coefficient weights follows by evaluating
the existing field charge formula at a pair saturating opposite
quadratures at every site. The derivative of \(J_j\) is therefore the
bilinear product rule, including on curves with infinitely many modes.

For a finite set \(S\), let \(d_S\) be the cutoff state and \(Y_S\) the
translation velocity of those waves, with scale and shears held fixed.
For \(\kappa=-4/c\), the Hamilton equations give the contribution of
\(S\) to \(\dot J_j\) as \(-\kappa\,DH(d)Y_S\). Finite translation
covariance gives \(DH(d_S)Y_S=0\). Crucially, the derivative here is at
\(d_S\) while the rates are evaluated at \(d\).

Writing \(H=h\circ W\) for the atlas weakening, the difference is
bounded by
\[
  |DH(d)Y_S|\le
  \|Dh(Wd)-Dh(Wd_S)\|\,\|d\|.
\]
Indeed \(W\) divides each wave by its fourth frequency power, so
\(\|WY_S\|\le\|d\|\). Operator convergence after weakening gives
\(Wd_S\to Wd\) and analyticity of \(h\) gives continuity of its
derivative. Thus the bound tends to zero over all finite subsets.
This avoids assuming convergence of the cutoffs in the original
supremum norm or differentiability of the full translation orbit there.

The result is conditional on a reduced trajectory. It supplies neither
existence of inhomogeneous solutions nor a quantum constraint theorem.
The curvature calculation and metric convention are in `TorusSpacetime.md`.
