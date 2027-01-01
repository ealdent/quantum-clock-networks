# Direct sums of auxiliary responses

Import `SliceDirectSum` and open `ADM.Slice.FiberSum`.
The fiber sum `Space ι K` is \(\ell^2(\iota,K)\). For maps \(a_i:E\to K\)
whose squared operator norms sum to a finite number, `lift a ha` sends one
input \(v\) to the family \((a_i v)_i\). The proofs `lift_norm_sq` and
`lift_dist` give
\[
 \|\mathrm{lift}(a)\|^2\le\sum_i\|a_i\|^2,\qquad
 \|\mathrm{lift}(a)-\mathrm{lift}(b)\|^2\le\sum_i\|a_i-b_i\|^2 .
\]
`summable_dist ha hb` proves summability of the second majorant.

`diag ι U d` applies the same isometry \(U(d)\) to every component.
`diag_zero`, `diag_add`, `diag_fixed` and `diag_continuous` transfer the
identity, composition, absence of nonzero invariant vectors and strong
continuity separately. The squared norm of the change on the \(i\)-th
component is bounded by \(4\|v_i\|^2\). This summable bound gives continuity
without assuming norm continuity of the isometries. `diag_lift` turns
pointwise covariance into exact covariance of the assembled maps.

Only `separable ι K` requires a countable index and a separable fiber.
Finite partial sums of single-coordinate vectors are dense. The remaining
claims work for arbitrary index types.
