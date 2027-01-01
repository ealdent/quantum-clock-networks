# Composition in microscopic time

Import `SplitPath` and `SplitPathTail` from the separate mixed-tail package.
The results live in `ADM.Split.Finite`. Here `D f j t = U f 0 j (t / Moment.speed j)`
acts on the occupation Hilbert space `Space` for the common compressed generators.

* `compose` and `compose_time` prove norm convergence of the difference between two consecutive translations and one translation for the weighted sum of their lapses, on every fixed vector.
* `pathOp p j` multiplies a finite list of lapse-duration pairs in written order. The rightmost operation acts first. `effective p` is the sum of duration times lapse. `path_limit` replaces the product by `D (effective p) j 1` with vanishing norm error on each vector. `path_moving` allows norm-convergent inputs and `path_uniform` gives uniformity on compact input sets.
* `path_matrix` and `path_matrix_uniform` give the limiting matrix element, the initial inner product times exp(−variance(effective p)/2), uniformly over compact sets of test and input vectors. `path_overlap` uses the difference of effective lapses for two paths.
* `path_distance_sq` gives the limit of the squared distance for the same input x as twice ‖x‖² times one minus that Gaussian factor. For any nonzero x, `path_eq_iff` and `path_ray_iff` identify equality of effective lapses as necessary and sufficient for asymptotic agreement, even allowing an arbitrary unit phase at each cutoff. `path_closed` proves strong return for zero effective lapse.

The proof truncates both Taylor series at a common total degree. Unitarity leaves a remainder controlled by ordered products of that degree on the original test vector. Left and right multiplication commute exactly, allowing binomial sorting. The error between the sorted and unsorted finite series tends to zero by the joint permutation estimates in arbitrary fixed word contexts. The mixed factorial bound controls the remainder by first choosing a degree and then taking the cutoff large. Density and unitarity extend the result to all vectors.

Lapses, durations and the number of factors are fixed. Compactness results concern Hilbert vectors. The comparison unitary still depends on j. These statements do not establish an operator-norm limit, nor do they assert strong convergence of the individual translations at nonzero effective lapse.
