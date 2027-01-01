# A critical scale for the divided three-normal measurement

Import `SplitSemiCritical` and open `ADM.Split.Semi`. Fix a cutoff j, write
n = W.index j, M = count n, h = mesh n, and let ℏ = d² with d real and nonzero.
The three lapse labels in `Three.normalTree` are c, 1, c with c = cos(x₀).
`criticalTree` uses the zero-background displaced Wick fields and divides
both commutators by ℏ.

## Finite grid

`criticalTree_pair` gives d¹⁶ times the unscaled inner commutator for
arbitrary lapse labels. Kinetic densities at different sites commute and
those at the same site coincide. Potential densities contain metric letters
only, so all pairs of them commute. The surviving mixed terms carry
d¹⁰d⁸ before division by d².

For this tree the outer potential contribution vanishes at trace order 22,
as an operator on the full polynomial domain (`outer_potential_vanish`).
Only trace orders 7 and 15 can contribute to that term. The seventh
coefficient of the cosine-smeared potential is transverse, while the
fifteenth coefficient of the inner pair uses only longitudinal momentum.
The remaining kinetic factor is d¹⁰/d². Thus `critical_operator` gives
d²⁴ times the unscaled order-22 coefficient on every algebraic vector.

`critical_value` proves that the vacuum expectation of this divided
coefficient is −3 d²⁴ M (sin(h)/h)². The division by 22! is included.
`physicalTrace` uses the trace momentum d times the original momentum
and the same commutator divisor d². It generates the original trace
direction on the scaled fields (`physicalTrace_field`). Its 22-fold
iteration contributes d⁻²², giving the physical measurement

    critical j d = −3 ℏ M (sin(h)/h)².

See `critical_physical` and `critical_eq` for the exact identities.

## Limits of this measurement

For any eventually nonzero real amplitude sequence, `critical_limit_iff`
gives convergence to −3 L exactly when ℏ M tends to L.
`critical_zero_iff` specializes to zero, and `critical_bottom_iff` gives
divergence of the real part to −∞ exactly when ℏ M tends to +∞.
These equivalences concern this single trace measurement at zero background.
They do not establish convergence or closure of the full constraint algebra.
