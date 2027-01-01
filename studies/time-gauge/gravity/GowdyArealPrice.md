# The price of resolving log area

For the [two-sign energy clock](GowdyArealCovariant.md), let $\delta>0$ be the tolerated absolute error in log area. Fix a failure target $0<\eta<1/2$. The relevant energy is the homogeneous term

$$
\mu=\int d\ell\int dp\,\frac{p^2}{4\pi e^\ell}\|X(\ell,p)\|^2.
$$

This positive quantity omits the radiation energy and the orientation sign. It is the natural generator scale of this particular clock. We have not bounded the total energy of a universe.

## The same order from both sides

[Price](GowdyArealPrice.lean) proves that success at every real log area is equivalent to localization in the initial time distribution. For every unit input meeting that accuracy,

$$\mu\ \ge\ \frac{(\sqrt{1-\eta}-\sqrt{\eta})^2}{2\delta}.$$

The lower bound also applies to any upper cutoff $K$ on the clock energy. It allows arbitrary correlations with the log scale and the radiation, and both momentum signs. [Speed](GowdyArealSpeed.lean) compares the initial distribution with a translation by $2\delta$. A central event and its complement both contribute to the distance. In the Fourier representation the squared displacement is bounded above using the phase change at each energy. [Momentum](GowdyArealSpeedMomentum.lean) identifies the extended mean with the original momentum integral and establishes the ordinary real integral when finite.

Conversely [Scaling](GowdyArealScaling.lean) dilates one positive-frequency pulse. For each fixed $\eta$ there exists $C_\eta>0$ so that **every** $\delta>0$ admits a normalized clock with $K=C_\eta/\delta$ and hence $\mu\le C_\eta/\delta$. It works for every normalized input of scale and radiation through the same launch map. This fixes the inverse-error power. It does not optimize the constant or its dependence on $\eta$.

## Why it is a generalized measurement

For any nonzero radiation space, [Gap](GowdyArealGap.lean) gives a Borel event $S$ whose effect $A_S$ obeys $\|A_S-A_S^2\|\ge 1/16$. For any smaller lower bound, a bounded Borel set suffices. Neither statement specifies a connected interval. [Hardy](GowdyArealHardy.lean) identifies the defect with leakage out of positive energy under a time projection. The [norm comparison](GowdyArealGapNorm.lean) verifies that including both sign channels and quantum scale leaves the defect norm unchanged. The effect is positive, but it cannot in general be a projection on the physical slice space.

The lower-bound strategy is related to [Margolus and Levitin](https://arxiv.org/abs/quant-ph/9710043) and [work on arbitrary fidelity](https://consensus.app/papers/hörnedal-sönnerborn-margoluslevitin-quantum-speed-limit-for-an/w:a128bea6-16c9-4e4b-8a29-3b17fd2e7278/?utm_source=chatgpt). The specific estimates here concern a clock error event. The pulse construction and the compression test use the same half-line energy support.
