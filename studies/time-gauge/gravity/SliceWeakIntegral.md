# Vectorwise spatial measurements and small commutators

Import `SliceWeakIntegral` and open `ADM.Slice`. For a strongly continuous unitary group `hu : GroupLaw U`, a bounded self-adjoint meter and its orbit `ho : Orbit U Y Z`, the theorem `Orbit.quiet_weak hu ho hf` gives `GroupLaw.Quiet U Y Y` from
\[
0<\operatorname{vol}^*\{s:\mathrm{WeakFits}(G,g,s,Z(s))\}.
\]
No time derivative or measurability of the set of fit times is required. The underlying hypotheses on common event fields, spatial contact, and exact unitary group evolution remain. The variants `Orbit.quiet_weak_on` and `Orbit.quiet_weak_countable` allow a specified subset of times and a countable cover by systems of fields, respectively.

## What Lean verifies

For each fixed vector \(v\), require \(x\mapsto F(x)v\) to be a.e. strongly measurable. A scalar envelope \(a\) satisfies \(\|F(x)\|\le a(x)\) a.e. and has integrable first and second powers. The operator norm need not be measurable. On a finite cell a uniform a.e. cap suffices by `WeakDensity.bounded`. For the cell instance use `letI := cell_finite` if needed.

* For `h : WeakDensity μ F a`, `h.mean` is a bounded operator acting by \(v\mapsto\int F(x)v\,d\mu\), with norm at most \(\int a\). Theorems `mean_apply`, `inner_mean`, `dual`, `left`, `right`, `commutator`, `mean_patch` and `mean_eq` establish the vector, scalar, fixed-operator, restricted and ordinary Bochner formulas.
* `WeakFits.mean`, `.bounded` and `.patch` realize such means with the box and graph hypotheses and a pointwise `LocalRead`. The comparison weight is \(\int a^2\). The class extends to sums, products, ratios with bounded left inverse, and weak operator limits with a common comparison bound. `SquareFits.weakFits` covers every earlier square-integrable Bochner realization.
* If the exceptional inner region has measure at most \(m\) for almost every outer point, `WeakDensity.contact_sq` gives
  \[
  \|[\overline F,\overline H]\|^2
  \le 4\mu(\alpha)m\left(\int a^2\,d\mu\right)\left(\int b^2\,d\nu\right).
  \]
  First test each integral on a vector, then use the indicator of the exceptional region and Cauchy–Schwarz on its scalar envelope. No product measurability of contact regions or operator fields enters. For constant caps \(A,B\ge0\), `WeakDensity.contact_bounded` gives the sharper **unsquared** norm bound \(2AB\mu(\alpha)m\). Theorem `GraphLaw.weak_bounded` makes this cubic in time separation.
* `WeakFits.bound` and `.controlled_part` yield a common cubic squared bound on a subset of positive outer measure. Theorem `Orbit.cubic_weak` uses `Orbit.cubic_of_part` from `SliceQuiet` to transfer it to a neighborhood of zero. Consequently \(\|[Y,Z(d)]\|/d\to0\) as \(d\downarrow0\).

## Products and adjoints

`WeakDensity.measurable_apply` uses simple approximations to a vector field. Thus bounded pointwise products work even on nonseparable spaces. General products require integrable first and second powers of the product envelope. Multiplying point fields before integrating and multiplying the integrated observables are different operations.

`WeakDensity.adjoint_inner` proves the adjoint formula in matrix elements on any Hilbert space. For a pointwise a.e. self-adjoint field, `mean_selfAdjoint` suffices. For general fields, `adjoint` asks for vectorwise measurability of the adjoints. In a separable Hilbert space, `of_matrix` and `adjoint_separable` recover this from scalar matrix elements by expanding in a countable Hilbert basis.

The distinction is necessary in general. On \(\ell^2([0,1])\), let \(F(x)v=v_x e_0\). Each fixed vector has countable support, so \(F(x)v=0\) a.e. But \(F(x)^* e_0=e_x\) has no essentially separable range. This example and the following one are analytic explanations outside the formal proofs.

## Why the broader comparison is needed

On \(L^2([0,1])\) set \(P_u=M_{\mathbf 1_{[0,u]}}\), \(u=(1+\cos x_0)/2\). This is a periodic strongly continuous family. For instance a diagonal inverse event metric with entries \((-1,I+P_u,I,I)\) has inverse with entries \((-1,I-P_u/2,I,I)\). All entries commute between any two events, so the graph commutation test holds on any admissible reference frame.

At each point the double commutant is \(\mathrm{span}\{I,P_u\}\). A local section \(a_x I+b_xP_u\) which is Bochner measurable in operator norm must be scalar a.e. Indeed, for distinct interior thresholds \(u,v\), its value at threshold \(u\) differs in norm from every value at threshold \(v\) by at least \(|b_x|/2\), by comparing the two constant pieces on either side of \(u\). On an essentially separable range, \(|b_x|\ge1/n\) can therefore occur at only countably many thresholds. Each threshold has zero spatial measure.

Thus all original local Bochner means are scalar. By `Controlled.central`, the former comparison cannot produce a noncentral observable there. Yet the normalized vectorwise mean of \(P_u\) is multiplication by \(r\mapsto\arccos(2r-1)/\pi\), which is nonconstant. The direct contact estimate resolves this problem without hypothesizing norm-measurable local approximants.
