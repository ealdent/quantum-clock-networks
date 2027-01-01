# Flat stationarity with nearest-neighbor pure derivatives

Import `SplitFlatStation` and open `ADM.Split.Laplace`. All identities hold on every finite grid, with unrestricted raw metric and momentum variations.

At `diagStep n`, the identity metric with zero momentum, the edge normal has zero value at each site for every lapse (`flat_site`, `flat_zero`). For unit lapse its first variation vanishes after summation (`flat_linear`). The degree-zero and degree-one conclusions are available both as polynomial evaluations (`constant_eval`, `linear_eval`) and after Wick ordering for any family (`constant_wick`, `linear_wick`).

The common proof uses `SecondStencil`. Each second derivative vanishes on the flat metric, its first variation sums to zero by periodic translation, its linearization acts directly on the variation, and the metric slots are symmetric. Both the centered and the edge stencils satisfy these conditions. The linearized curvature at site \(s\) is

\[
  R_L(v,s)=\sum_{i,k}\big((L_{ii}v_{kk})(s)-(L_{ik}v_{ik})(s)\big)
\]

with symmetrized metric entries. For arbitrary lapse the normal's first variation equals the grid mean of \(f(s)R_L(v,s)\) (`SecondStencil.linearization`). The sum cancels for constant sampled lapse (`SecondStencil.lapse_cancels`). A nonconstant lapse weights the translated sites differently.

Only the pure derivatives of transverse diagonal metric entries with \(i\ne k\) can change this weighted response between the two stencils (`flat_linear_change`). In particular, all variations with vanishing metric diagonal give the same response for every lapse (`flat_linear_agrees`).
