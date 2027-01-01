# Order-positive ADM states at infinite volume

Fix a set B of constant scalar values and choose c ∈ B. For each finite
s the configuration used by `Escape.path c s` has smooth positive metric
exp(s) δ and scalar c. On the domain below,

    χ_c(p) = lim_{s → ∞} p(exp(s) δ, c).

This gives a normalized complex-linear multiplicative character preserving
conjugation and positive on every pointwise nonnegative test.
The limit theorem is `ADM.Quantum.Escape.limit` in `EscapeState.lean`.
`consistent` descends through all polynomial identities on actual
configurations. The mean scalar belongs to the domain and has value c,
so distinct c in B give distinct characters on a common domain.

## Domain and constraints

Take the unital complex polynomial algebra of the integrated labels in
`Escape.Allowed B`. Weights refer to the infinitesimal metric dilation of
the integrated functional. `path_weight` uses `HJ.finite_weight`, proved by
differentiating the rescaled metric path, to obtain the exact factor
exp(d s) for weight d. The allowed labels are

* all labels of strictly negative weight,
* weight zero if metric-independent at each constant scalar in B,
* weight 1/2 if equal there, for every metric, to one fixed smeared
  zero-interaction, zero-cosmological-term potential U_N,
* weight 3/2 if their full first variation vanishes there for every metric.

The second positive-weight class has zero value on those slices by
Euler's identity. The first vanishes on the flat path because the curvature
and scalar gradient vanish. Tangent transport preserves the classes and
kills the weight-zero values. The metric-dependent shift lowers weight
by one. Kinetic contraction adds weights and subtracts 3/2. A critical
argument makes the contraction vanish on each slice, and two critical
arguments also make its first variation vanish.

For a fixed interaction u and Λ, require u + 2Λ and its scalar slope to
vanish at every constant scalar in B (`Stationary`). This includes the
free theory with B = ℝ and Λ = 0, and arbitrary mass and quartic coupling
at B = {0} and Λ = 0. The effective volume-weighted term then belongs to
the critical class. `normal_silent`, `tangent_silent`, and `deform_silent`
prove both domain preservation and annihilation by χ_c for every lapse
and shift. `solves` gives the normal equation in the existing API.

## Boundary of the result

The integrated inverse density W is strictly positive at every smooth
configuration and χ_c(W) = 0. Thus no nonzero countably additive sampling
of such configurations with integrable W realizes this moment
(`no_sampling`). Mean volume V diverges on the path. No order-positive
linear extension even to a subspace adding V is possible. Indeed
V − 2a + a² W ≥ 0 for every real a would force Re χ_c(V) ≥ 2a for every a.
`no_volume_extension` uses no dynamical hypotheses on the extension.

These characters are nonfaithful. Each character alone gives a
one-dimensional quotient by its null ideal. They establish existence of
positive dual solutions on this restricted algebra. They supply neither
a normalizable state on finite smooth geometries nor a changing
relational clock or a solution on the unrestricted ADM test space.
