# Gaussian moments of the regulated normal

Use the notation in [the second-moment calculation](SplitMoment.md). [normal_limit](SplitTotal.lean) gives, for every fixed smooth real lapse, nonnegative integer \(k\) and polynomial pair \(u,v\),

\[
  \lim_j\langle u,(H_j/s_j)^k v\rangle
   = g_k(\sigma_f^2)\langle u,v\rangle,\quad
  g_0(z)=1,\quad g_1(z)=0,\quad g_{k+2}(z)=(k+1)z g_k(z).
\]

These are the moments of a real centered Gaussian. Both kinetic and curvature terms enter the regulated operator. The order \(k\) stays fixed while the grid grows.

For an ordered tuple of \(k\) sites with \(r\) isolated entries, the [local estimate](SplitAllCell.md) replaces the matrix element by the vacuum kinetic moment times the external Gram product with error \(O(1/(NS^r))\). [Packing](SplitPack.md) bounds the number of such tuples by a constant times \(S^{(k+r)/2}\). The \(k\) normalized weights contribute another \(S^{-k/2}\). The sum of errors is \(O(1/N)\). [compare_order](SplitTotalCompare.lean) proves this statement before taking a limit.

In the comparison vacuum the [kinetic site variables](SplitKineticRow.md) commute and factor on disjoint supports. The [finite-row estimate](SplitIID.md) applies because the largest weight vanishes and the total variance converges by periodic Riemann summation. No spectral measure or self-adjoint extension is needed for this conclusion.
