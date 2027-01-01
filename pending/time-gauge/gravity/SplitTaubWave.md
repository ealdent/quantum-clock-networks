# Which waves can be tangents to constrained data?

Fix a grid and the identity metric with zero momentum. Let \(C\) be its **uniform** normal constraint. Both stencils have \(C(z)=0\) and derivative zero in every direction at these data \(z\). [Stationarity](SplitFlatStation.md) includes the change in pure second differences.

For every differentiable curve \(y(0)=z\), \(y'(0)=v\), [the polynomial tangent theorem](SplitTaub.md) gives
\[
 \lim_{t\to0,\ t\ne0}\frac{C(y(t))}{t^2}=Q_2(v).
\]
No second derivative of the curve is needed. Thus \(Q_2(v)=0\) is necessary even for zeros accumulating at zero. It also follows for a residual of order \(o(t^2)\), the condition used in [`Allows`](SplitTaubWaveBase.lean). A curved path cannot repair the nonzero quadratic coefficient by adjusting its acceleration.

Take \(T=\operatorname{diag}(0,1,-1)\), a nonaliased integer \(k\) with \(N\nmid2k\), and independent phases. Prescribe
\[
 q'=a\cos(kx_0+\delta)T,\quad
 p'=\frac b2\cos(kx_0+\epsilon)T+P
\]
with any constant symmetric momentum \(P\). Write \(P_0=P-\operatorname{tr}(P)I/3\). By [the tensor calculation](SplitTraceWave.md), a necessary equality is
\[
 2(\operatorname{tr}P)^2=3(b^2+\omega^2 a^2)+12\,P_0:P_0.
\]
For \(P=\tau I\) this reads \(6\tau^2=b^2+\omega^2a^2\). The frequency is the [actual symbol](SplitLaplace.md) of the chosen stencil. [`no_pure` and `trace_required`](SplitTaubWave.lean) exclude both a pure wave and compensation by a traceless homogeneous momentum. The trace measures the expansion or contraction component. Its sign is still free.

Two consequences distinguish regulators. At the same finite resolution, the [two tangent tests](SplitTaubWave.lean) cannot both hold for the same data when \(a\ne0\). For the nearest-neighbor rule, along **any** principal-band sequence with \(|k|\to\infty\), bounded homogeneous trace [forces the metric amplitude to vanish](SplitTaubWaveBound.lean).

The compact-space constraint on extending linearized solutions is the motivation for this calculation. See Higuchi and Schmieding [[1]](https://consensus.app/papers/higuchi-schmieding-supergravity-on-a-threetorus-quantum-linearization/w:d2851ae0-a3e6-4ad4-947e-a05a7ad74548/?utm_source=chatgpt) [section 4](https://arxiv.org/pdf/1912.12246#page=18) and Altaş [[2]](https://consensus.app/papers/altas-linearization-instability-in-gravity-theories/w:eac5e032-bf22-4b60-aa92-ef391085a3fc/?utm_source=chatgpt) for the continuum discussion. The grid result is proved from its own discrete polynomial. Passing this one averaged test does not solve the other lapse or shift equations or construct a nonlinear evolution.
