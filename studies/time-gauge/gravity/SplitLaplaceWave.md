# The replacement normal on the high-frequency axial sequence

Import `SplitLaplaceWave`. In `ADM.Split.Laplace`, `read_pure` evaluates the composed forward and backward steps on the symmetrized metric. For every site and every axis it gives the two neighbors minus twice the center, divided by $h^2$. The mixed derivatives remain unchanged. The theorem `along` proves the required `SecondAlong` identity for every axial metric profile and every momentum profile.

For in-band modes with $N\nmid 2k$, `edge_phases` evaluates the quadratic block of `grid n (normalEdge 1)` as $(b^2+\mathrm{newSq}(h,k)a^2)/4$. The theorem `edge_bounds` gives its two-sided principal-band estimate.

The capstone `nyquist m δ` uses the actual odd grid $N=2j+21$ and signed integer frequency $k=j+10-m$. For fixed $m$ and arbitrary phases $\delta_j$, it compares the original and replacement degree-two coefficients on the same unit cosine metric profile with zero momentum. The original coefficient tends to $7(m+1/2)^2/4$. The replacement coefficient tends to infinity, with $h^2$ times this coefficient tending to $4$. These are finite classical axial tests. Other profile sectors and quantum evolution require separate arguments.

Replay `SplitLaplaceWaveBase`, `SplitLaplaceWaveMode`, then `SplitLaplaceWave` after the updated lattice operator definitions, `SplitLaplaceBase`, `SplitDispWave` and `SplitNyquist`.
