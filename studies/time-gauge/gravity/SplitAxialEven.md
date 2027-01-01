# Cancellation of the longitudinal spatial bracket

Import `SplitAxialEven` and open `ADM.Split.AxialLie`. At the identity metric assume that projected longitudinal momentum \(P^{00}=c\) is constant across the grid. The shift vectors point along coordinate zero, with samples \(U,V\) depending only on that coordinate.

For any offset \(o\), the directed generator evaluated on the metric variation from the second shift is
\[
2c\,\operatorname{mean}\left((DU) T_o (DV)\right),
\]
where \(D\) is the centered radius-one derivative and \(T_o\) the lattice translation. This follows by periodic summation by parts. Changing from the forward eight-cell displacement to its negative exchanges the roles of the two shifts.

Write \(B_{r,s}\) for the actual grid Poisson bracket when the two forward weights are \(r,s\), with complementary backward weights. Theorems `blend_mixed` and `blend_bracket` give
\[
B_{r,s}=(r+s-1)B_{1,1},\qquad B_{r,r}=(2r-1)B_{1,1}.
\]

The full longitudinal block vanishes exactly when the weights sum to one, \(c=0\), or the grid side divides sixteen (`blend_mixed_zero_iff`). On odd grids of side at least three with \(c\ne0\), the unique common weight that cancels this block is one half (`blend_zero_iff`). Every other common weight leaves exactly the constant sampled profiles in the radical (`blend_radical`).

This is a finite-grid statement restricted to the longitudinal block and the stated momentum condition. It does not establish cancellation for arbitrary spatial shifts, mixed normal brackets, or varying longitudinal momentum.
