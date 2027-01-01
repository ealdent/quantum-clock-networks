# The local probability current of the volume clock

The [crossing law](GowdyVolumeCrossing.md) is **absolutely continuous for every state**, including in a single orientation. In particular, no state has a crossing supported on a Lebesgue-null set. For a dense linear domain we can read off the density pointwise, without choosing point values of an arbitrary $L^2$ function.

Write $X_b=U(0,b)X$ in the [signed-scale model](GowdyVolumeFlow.md). First take $X$ with finite upper bandwidth $|k|\le R$ and $Z=X/k$ square integrable. The propagated $Z_b$ still satisfies $kZ_b=X_b$. At a fixed log volume $c$ the density per unit log area is

$$
 J(b,c)=\frac34\big\|\widehat X_b(c)\big\|^2+
 \operatorname{Re}\langle\widehat Z_b(c),C(b)\widehat Z_b(c)\rangle .
$$

The hat denotes the unitary Fourier transform in scale momentum, with phase $e^{-ikc}$. Both terms are nonnegative. The wave momentum $P$ acts locally in $c$ and drops out of the instantaneous flux, even when it fails to commute with $C$. It can affect $X_b$ and hence the density at later readings.

* [`VolumeTrace`](GowdyVolumeTraceBase.lean) realizes the finite-band trace as a bounded linear map with norm $\sqrt{R/\pi}$ for nonzero fibres and $R\ge0$. [Different bandwidths](GowdyVolumeTraceNorm.lean) that contain the packet give the same answer. [Operator differentiability](GowdyVolumeTraceOperator.lean) holds for the two-sided band compression of a weighted half-line measurement.
* [The boundary calculation](GowdyVolumeCurrentBase.lean) replaces the infinitesimal translation of a half-line with the derivative of its integral against a continuous representative. [`cumulative_rate`](GowdyVolumeCurrentRate.lean) then gives $\partial_b \Pr_b(G\le c)=-J(b,c)$ on this domain.
* [`density` and `flux_total`](GowdyVolumeCurrentDensity.lean) prove $\mu_c^X(S)=\int_S J(b,c)\,db$ for all Borel $S$ and $\int_{\mathbb R}J(b,c)\,db=\|X\|^2$. The proof uses finite intervals first, then measure uniqueness.
* If $S$ has measure zero, its spectral projection kills the [dense domain](GowdyVolumeCurrentCore.lean). Continuity makes the [operator vanish identically](GowdyVolumeCurrent.lean), and the same holds after sign compression. This argument extends absolute continuity without assigning pointwise Fourier traces to unrestricted states.
