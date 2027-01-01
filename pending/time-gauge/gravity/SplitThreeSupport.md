# Vanishing of the sixth coefficient in the antisymmetrized inner bracket

Import `SplitThreeSupport` and open `ADM.Split.Three`. For every cutoff in
the ADM sequence use `six_cancel (W.index_ge j) h f g`. The result is the
exact vacuum cancellation

    vacuum [K8(h), [K8(f), H6(g)] − [K8(g), H6(f)]] = 0,

where each bracket includes the factor −i and each smearing uses the same
normalized grid sum. Here K8 and H6 are divided trace derivatives.

## Proof

Trace differentiation deletes one letter. At a site x different from the
center y of H6, a monomial involving x must have come from the potential.
Its original degree was at most eight and x appeared at most once. After
six trace derivatives such a monomial has at most two letters.

The first momentum derivative at x must remove that one occurrence. A
second derivative at z leaves a scalar and vanishes if z = x. This is
`six_scalar`. For a pair of momentum products, the commutator product
rule leaves scalar multiples of vacuum momentum pairs. When z differs
from x the two-point function of each pair is zero. The two cases give
`six_off` for the full leading kinetic coefficients.

Consequently only x = y can contribute after smearing. At that site the
two lapse weights multiply symmetrically, and subtraction gives zero.

## Range of the result

The formal assumption is 20 ≤ n, inherited from the existing support
certificate `fit_normal`. It holds at every `W.index j`. On very small
periodic grids distinct radii can alias. In particular the displacements
+1 and −2 coincide modulo three, so the off-center multiplicity argument
does not cover arbitrary n. The cancellation concerns the indicated
vacuum term in the trace expansion, without asserting that the full
operator vanishes.
