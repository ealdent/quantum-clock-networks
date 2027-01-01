# Separated event tests force commutation of a spatial mean with its rate

Import `SliceMeanCompact` and, for periodic labels, `SliceMeanPeriodic`. All names are in `ADM.Slice`.

For components \(R_i\) in a real normed algebra, `NearReads R t` asks for \([R_i(t,x),R_j(s,y)]=0\) for \(s\) near \(t\) whenever \(x\ne y\). The neighborhood can depend on \(i,j,x,y\). `DenseReads R t` only requires such \(x\) to be dense for each \(i,j,y\). Use `NearReads.dense` in Euclidean coordinates or `DenseReads.of_periodic` when the tests are valid at points separated modulo \(2\pi\). The latter uses `separated_dense`.

`DenseReads.velocity` differentiates the identity in \(s\) at separated locations, then takes the spatial limit in the first factor. This needs spatial continuity of \(R_i(t,\cdot)\) and pointwise time derivatives. The velocity need not be spatially continuous. `commute_velocities` gives the stronger velocity–velocity result under the separate two-time neighborhood hypothesis and spatial continuity of both velocities.

For finitely many components and moving real weights,
\[
Y(s)=\int\sum_{i\in I} w_i(s,x)R_i(s,x)\,d\mu(x),\qquad
Y'(t)=\int\sum_{i\in I}(w_i\partial_tR_i+(\partial_tw_i)R_i)(t,x)\,d\mu(x).
\]
`DenseReads.mean_commute` proves cross-commutation of the two integrals, even with different component selections, weights and measures. `DenseReads.mean_deriv` proves the derivative formula and `Commute (Y t) (deriv Y t)` for measurable integrands with an integrable local bound on the derivative. `DenseReads.compact_mean` derives these conditions from joint C¹ on an open time strip for any compact integration cell and measure finite on compact sets. `DenseReads.operator_mean` specializes to bounded complex-linear operators and an independently defined \(Y\) agreeing with the mean near \(t\). `commute_limit` passes commutation to simultaneous norm limits of pairs.

This is a necessary condition in a common frame. Equal-time commutation alone gives no separated time neighborhood. The proof does not infer this hypothesis from constraint closure, handle distributional contact terms, or transport commutation through compression.
