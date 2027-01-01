# Uniform stationary comparison for a bank of operations

Import `TorusCanonicalBank` in
`ADM.Quantum.Osgood.Quadratic.Canonical.Stationary`.

**One fixed carrier and label set.** For any reserve law `J`, level `R`,
finite signed occupation set `L`, and finite set of sites `A` containing
`carrierSites J R L`, the theorem `bank_bound ρ w J R L C hs hK he` holds
simultaneously for every radiative operation of norm at most \(C\).
The inputs range over a compact subset of the physical Hilbert space.
The matched frame and the observation time in the chart can be chosen
after the thresholds. The limits are in the order of growing Bernstein
degree, growing auxiliary band disjoint from \(A\), then small positive
Planck parameter. `bank_one` specializes to contractions.

The error vector is complex linear in the instrument. The encoded
operation has at most \(|L|^2\) matrix entries multiplying physical
letters of norm one. Each entry is bounded by the input operator norm.
Thus a uniform error \(d\) on those letters costs at most
\(|L|^2 |C|d\) on the whole ball. This argument never treats the
infinite-dimensional operator ball as norm compact.

**Moving apparatus.** `bank_exists ρ w J L A hs cost` takes arbitrary
level-dependent lists and sites with the same inclusion at each level.
It chooses functions \(N(h), n(h), m(h)\) tending to infinity as
\(h\downarrow0\). At level \(k=N(h)\), the reserve is \(J_k\), the list
is \(L_k\), and the dial uses \(A_k\). The auxiliary band is disjoint
from \(A_k\) and \(h\,\mathrm{cost}(N(h))\to0\) for the prescribed
finite real cost at each level. `BankSchedule.close` works on every
compact set of radiative inputs, embedded by the moving isometry.
`BankSchedule.close_bound` allows any fixed finite bound on operation
norms with this same schedule.

For each level, the apparatus is chosen on the first \(k\) members of a
dense sequence at tolerance \(1/(k+1)\). A diagonal choice including the
cost threshold and a common two-Lipschitz bound in the input give the
compact-input claim. No speed of cutoff growth is asserted.

The comparison is to the free evolution of the **same encoded operation**.
Recovering the original radiative operation needs a separate label-limit
argument. Uniformity over the full operator ball here does not imply uniform
finite-rank approximation of arbitrary bounded operations on radiative inputs.
