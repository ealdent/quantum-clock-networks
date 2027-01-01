# A family of oscillating lapse tests

[SplitWeakWave](SplitWeakWave.lean) uses the existing smooth modes \(w_n(x)=\sin(n x_0)\) from [HJModes](HJModes.lean). For each fixed smooth density \(a\), integration by parts and the double-angle identity in [HJWeakModes](HJWeakModes.lean) give
\[
\operatorname{avg}(a w_n)\to0,\qquad
\operatorname{avg}(a w_n^2)\to\tfrac12\operatorname{avg}(a).
\]
The lemmas `avg_wave` and `avg_wave_sq` expose those two limits. The weighted product lemma `avg_wave_pair` gives the same second limit with two independent smooth envelopes \(b,c\) and an additional density \(a\), yielding \(\tfrac12\operatorname{avg}(abc)\).

For a fixed envelope \(a\), the family \(a w_n\) therefore has limiting variance \(\operatorname{variance}(a)/2\) and vanishing covariance with every fixed smooth lapse. Applying [the weak limit criterion](SplitWeakGNS.md) gives
\[
\langle x,T(a w_n)y\rangle\longrightarrow
e^{-\operatorname{variance}(a)/4}\langle x,y\rangle
\]
for all fixed vectors in the minimal dilation. Here \(n\) indexes a lapse frequency after the dilation has been constructed.
