# One logarithm for the wave excess

[TorusMotionTail.lean](TorusMotionTail.lean) proves `ADM.Quantum.Motion.waveSize_le_log`
and `wave_bounds`. The latter takes the prescribed window, nonnegativity,
gradient, free momentum, slot and low derivative hypotheses. The estimates
hold on the closed domain throughout.

Write \(R=\mathrm{excess}\ u\ d\), \(X=\mathrm{waveQ}\ d\),
\(L=\max(1,\log(D/E))\) and \(T=\mathrm{tailTotal}\ a\).
For \(D\ge1\) and \(E>0\) with \(R\le E\), split each squared second
derivative coefficient at frequency \(L\). Below the split it costs at
most \(L^2\) times its squared gradient coefficient. Above the split,
`static_parameter` and `weighted_tail` give a summable majorant.
Summing with the two Parseval identities gives
\[
 J(X)^2\le L^2G(X)^2+T E\le (K^2+T)E L^2.
\]
Since \(M(X)\le G(X)\), take \(B=2K+\sqrt{K^2+T}\) and
\(C=B+K(1+B)\). The free momentum estimate then gives
\(\mathrm{waveSize}(d)\le C\sqrt E\,L\), uniformly in both \(D\) and \(E\).

For \(E\le D/e\), the low derivative is bounded by
\(KC E L=KC\,\mathrm{phi}(D,E)\) via `log_cost`. At \(E=0\), nonnegativity
forces \(R=0\), so the original derivative estimate gives zero directly.
The slot and nonnegativity bounds pass through unchanged.
