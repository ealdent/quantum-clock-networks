# The probability of leaving the vacuum has a cusp

Take a fixed signed scale momentum $k\ne0$ and initial log area $A$. The balanced radiation starts in its vacuum $\Omega$. Write
$$
 p(k;A,B)=|\langle\Omega,S(k;A,B)\Omega\rangle|^2
$$
for the probability of finding the vacuum again at $B$, with $S$ the full [infinite tower](GowdyVolumeUVSum.md). The [two-sided limit](GowdyVolumeUVCusp.lean) is
$$
 \lim_{h\to0}\frac{1-p(k;A,A+h)}{|h|}=\frac{|k|e^{-A}}{32}.
$$
Every scalar phase drops out of this experiment. In these units the coefficient is $\pi |k|$ times the [logarithmic displacement coefficient](GowdyVolumeUVSpeed.md). Fixed momentum is a statement in a single fibre of the direct integral.

For a **fixed finite list** of oscillators the pair amplitudes grow at most linearly with $|h|$, giving a quadratic upper bound on loss. The full sum contains an increasing number of appreciable contributions as $h$ shrinks. Taking the short-step limit before including the rest changes the order of the answer.

## How the coefficient is fixed

1. Translate the launch to zero by replacing $k$ with $ke^{-A}$. At launch zero put $\gamma=8\pi/k$. For $\omega=\gamma(n+1)$, the exact pair amplitude satisfies
   $$
     v(h)=hF(\omega h)+E,\qquad
     F(s)=\tfrac12\int_0^1 e^{is(u-1)}du,\qquad
     |E|\le e^2(1+|\omega h|)|h|^2
   $$
   for $|h|\le1$. The [estimate](GowdyVolumeUVFirstScale.lean) is useful on each bounded interval of scaled frequencies. The [large-frequency bound](GowdyVolumeUVProfile.lean) handles the remaining modes.
2. For $h=\pm1/m$, [a convergent Riemann sum with tail control](GowdyVolumeUVRiemann.lean) gives $m\sum_n |v_n(h)|^2\to\int_0^\infty |F(\pm\gamma s)|^2ds$. The [Plancherel calculation](GowdyVolumeUVParseval.lean) gives $\pi/(4|\gamma|)=|k|/32$. Each $|v_n|^2$ is the [mean pair number](GowdyVolumeUVAmp.lean).
3. The vacuum probability is the [limit of finite products](GowdyVolumeUVCuspBase.lean) of $(1+|v_n|^2)^{-1}$. With $Y=\sum_n|v_n|^2$, the [bounds](GowdyVolumeUVSurvive.lean) $Y/(1+Y)\le1-p\le Y$ transfer the coefficient to the actual probability.
4. Pull all vacuum rays back to a [common slice](GowdyVolumeUVCuspOverlap.lean). Their distance $\sqrt{1-p}$ obeys the [triangle inequality](GowdyVolumeUVCuspDistance.lean). Its square on a compact time and momentum window is bounded by a constant times the step size, from the earlier complex overlap estimate. [Interpolation](GowdyVolumeUVInterpolate.lean) between neighboring reciprocal steps gives the limit along arbitrary signed steps.
