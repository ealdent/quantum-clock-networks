# A separated transverse curvature coefficient

Import `SplitFlatPair`. In `ADM.Split.FlatPair`, `pulse x` changes the
metric by diag(0,1,−1) at x. The second pulse is at `jump x`, three
periodic steps along axis 0. The reference configuration `diagStep n`
has identity metric and zero momentum.

For 20 ≤ n, `mixed_eval` gives the following twice-differentiated value
of the full, spatially averaged, unit-lapse normal.

\[
  D_{\mathrm{pulse}(x+3e_0)} D_{\mathrm{pulse}(x)} H_n(I,0)
  = \frac{3}{8\,\mathrm{count}(n)\,\mathrm{mesh}(n)^2}.
\]

`mixed_value` proves that the two-pulse answer minus the two single-pulse
answers plus the flat value equals this constant times the product of the
two amplitudes. The flat value vanishes. `pair_coefficient` specializes
to equal amplitudes and proves the degree-two coefficient directly.

For any profile u vanishing at the evaluation site, the central metric is
flat. `normal_flat` gives the exact local density
\(D_{1,2}^2 u-D_{1,1}^2 u-\tfrac32(D_{1,0}u)(D_{2,0}u)\), where the first
subscript denotes the radius and the second the axis. The linear terms
cancel under mixed subtraction. At each pulse site the opposite pulse
lies outside the whole stencil. The remaining two intermediate sites each
supply \(3/(16\,\mathrm{mesh}(n)^2)\) before averaging. The result concerns
the classical lattice coefficient. It makes no assertion about a quantum
limit.
