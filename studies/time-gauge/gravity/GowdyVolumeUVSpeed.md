# A fixed detector, a fixed packet and a divergent rate

For the [continuum polarized model](GowdyVolumeUVSum.md), let $A$ be the initial log area, $h$ the signed step and $G$ the spatial average of the logarithm of the volume density. Prepare the radiation vacuum with a normalized scale packet $f$ of bounded momentum support. Write $M_A(c)$ for its initial probability of $G\le c$, and $M_{A+h}(c)$ for the final one. The [two-sided detector law](GowdyVolumeUVSpeed.lean) is
$$
 \lim_{h\to0}\frac{M_{A+h}(c)-M_A(c)}{h\log(1/|h|)}
    = \frac{e^{-A}}{32\pi}\,|\widehat f(c)|^2 .
$$
The Fourier convention is [`Weyl.integralF`](GowdyVolumeUVDensityBase.lean). The hat refers to the **initial** scale packet, including its phase. The formula holds at every finite threshold. At a node the coefficient vanishes and this theorem does not determine the next term.

The endpoint freedom of [the implementation theorem](GowdyVolumeUVInfer.md) enters one assumption here. [`FiniteRate`](GowdyVolumeUVSpeedBase.lean) bounds the chord distance of $L(A+h,k)\overline{L(A,k)}$ from 1 by $R|h|$ almost everywhere on the occupied support, for some finite $R$ and all sufficiently small nonzero $h$. This includes every affine drift $r(b)=s b$, in particular $s=3/4$. Without that assumption the [window theorem](GowdyVolumeUVHigh.md) still applies.

For **any** threshold and nondegenerate band, [`universal_packet`](GowdyVolumeUVSpeed.lean) chooses a single packet **before** the launch and phase convention. At every launch satisfying the assumption, the ordinary signed difference quotient tends to $+\infty$. For **any** normalized band packet [`Realizes.fixed_packet`](GowdyVolumeUVSpeed.lean) instead chooses a threshold that works for all such launches. These quantifiers avoid tuning the input to each short step.

## Where the logarithm comes from

With $m=\lfloor1/|h|\rfloor$, define
$$
 d=\frac{e^{-A}-e^{-(A+h)}}{32\pi}\sum_{j=1}^{m}\frac{1}{j}.
$$
For all small steps, the [full volume law](GowdyVolumeUVSpeedLaw.lean) differs from the initial law translated by $-d$ by at most $C|h|$ **uniformly over measurable events**. This uses [vacuum compression](GowdyVolumeUVSpeedProject.lean) for a lower bound and the complementary event for the upper bound. The site count $m$ splits an estimate on the infinite tower. The state evolves with all harmonics at every step.

The [harmonic sum](GowdyVolumeUVLog.lean) differs from $\log(1/|h|)$ by at most one. The [scaled displacement](GowdyVolumeUVSpeedDelta.lean) tends to $e^{-A}/(32\pi)$ and the [initial threshold derivative](GowdyVolumeUVDensityBase.lean) is $|\widehat f(c)|^2$. Combining these limits gives the coefficient above. The change in probability itself tends to zero. The rate refers to separately prepared ensembles as a function of log area. It is neither a local propagation speed nor a proof of a singular metric.
