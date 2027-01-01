# Quadratic balance with a homogeneous momentum

Import `SplitTraceWave` and open `ADM.Split.TraceWave`. On the flat background let $T=\operatorname{diag}(0,1,-1)$, with metric variation $uT$ and momentum variation $vT/2+P$ for a constant symmetric tensor $P$. The profiles are $u=a\cos(kx_0+\delta)$ and $v=b\cos(kx_0+\varepsilon)$, with independent phases and $n+1\nmid 2k$.

Theorems `old_tensor` and `edge_tensor` compute the uniform normal's degree-two coefficient on the original and nearest-neighbor grids. With their respective frequency squares $\omega^2$, the coefficient is
$$\frac{b^2+\omega^2a^2}{4}+P:P-\frac{(\operatorname{tr}P)^2}{2}
=\frac{b^2+\omega^2a^2}{4}+P_0:P_0-\frac{(\operatorname{tr}P)^2}{6},$$
where $P_0=P-\operatorname{tr}(P)I/3$. The cross term for general axial profiles is $(P_{11}-P_{22})\operatorname{mean}(v)$ with zero-based indices. It vanishes for these modes.

For $P=\tau I$, `old_phases` and `edge_phases` give the correction $-3\tau^2/2$. Thus $6\tau^2=b^2+\omega^2a^2$ is equivalent to zero quadratic charge. Theorems `old_balanced` and `edge_balanced` exhibit the nonnegative root. A nonzero wave requires nonzero trace for any constant symmetric balancing tensor. These conclusions concern only the uniform quadratic charge. Local constraints and existence of a nonlinear solution curve require separate arguments.

Replay `SplitTraceWaveBase`, `SplitTraceWaveMetric`, `SplitTraceWaveKinetic`, `SplitTraceWaveGrid`, `SplitTraceWaveModes`, then `SplitTraceWave` after the updated `SplitLaplaceWave`.
