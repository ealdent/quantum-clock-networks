# Gram matrix of the separated metric tests

Import `SplitFlatGram` and open `ADM.Split.FlatPair`. The definition-only
module `SplitFlatGramBase` depends on `SplitFlatPairBase` and supplies
`test` and `packet`. At site x the test is the transverse traceless
polarization Q₁₁(x) − Q₂₂(x) for axis 0. A packet is the product of that
test at x and x + 3e₀ applied to the vacuum.

Write M = count n. The test covariance is M times the site delta by the
two diagonal covariances M/2. `test_four` proves the three pairings by
Wick recursion. For n ≥ 20 the jump has neither fixed points nor cycles
of length two. The pairing within each packet and the reversed matching
both vanish. Thus `packet_gram` gives M² times the site delta.

`packet_orthonormal` normalizes every embedded packet by M⁻¹. For every
vector v in the completed occupation space, `packet_bessel` bounds the
sum of squared unnormalized overlaps by M²‖v‖². If each overlap with a
polynomial vector v is the same real b, the M equal summands give
b² ≤ M‖Finite.embed v‖² by `packet_bound`. Determining b for a specific
generator is a separate calculation.
