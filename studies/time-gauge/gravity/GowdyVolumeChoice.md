# Can the subtraction be measured?

The [scalar subtraction](GowdyVolumeCost.md) changes the wave energy from $C(t)$ to $C(t)-d(t)I$ subject to positivity. Write $D(b)=\int_0^b d(t)\,dt$ and use $E(b)$ for a second choice $e$. At one fixed log area $b$, only $\Delta=D(b)-E(b)$ enters. The relative evolution of the packets is multiplication by $e^{-i\Delta/k}$.

## A finite test

Consider any sequence of unit preparations, allowing the Hilbert space and the regulator to vary. Suppose the **unscaled** momentum $k$ is tight and so is the reference volume reading with subtraction $d$ at $b$. No localization assumption is needed on the competitor. Write $F_d(c)=\Pr_d(G\le c\mid b)$.

[`finite_readings`](GowdyVolumeChoiceTest.lean) gives the following test. For each $\varepsilon>0$ there are a finite set $S$ of volume thresholds and a single $\delta>0$ such that eventually, **for every admissible competitor at that resolution**,

$$
 |\Delta|\ge\varepsilon \quad\Longrightarrow\quad
 \max_{c\in S}|F_e(c)-F_d(c)|\ge\delta .
$$

The test uses the same preparation for all competitors. It includes arbitrarily large action differences. The thresholds may depend on the reference family and the tolerance. This is an existence theorem for probabilities. It supplies no sample size or instrument calibration.

Consequently, vanishing of the difference at each fixed threshold is equivalent to $\Delta\to0$, to uniform agreement over thresholds, and to convergence of the packet difference in norm. Actions at a single endpoint cannot identify a time profile.

## Why phase wrapping does not defeat this test

For the projection $Q_c$ onto a left half-line in the volume representation and the reciprocal phase operator $V_\Delta$, ordering of the two evolved half-lines gives the [exact identity](GowdyVolumeDetectLawHalf.lean)
$\|[Q_c,V_\Delta]x\|^2=|F_e(c)-F_d(c)|$ on the reference packet. Tightness of the reference controls both tails. If all the chosen readings are close, the two exterior readings also control the competitor's tails. Step functions of the half-lines then approximate momentum translations on both packets. A small translation selected according to $|\Delta|$ detects the variation of the reciprocal phase on a fixed annulus away from zero. It suffices to approximate the whole bounded family of these translations on a single partition. The annulus carries a fixed fraction of the norm by joint localization. This proof works with internal wave multiplicities of arbitrary dimension.

## A residual physical choice

Lower $d$ by any constant $r\ge0$. The action difference is $rb$. For $r>0$ the canonical [two-component flux chart is onto](GowdyVolumeChoiceLower.lean) the unrestricted pair space since the residual energy has a positive lower bound. Bounded $r$ preserves volume tightness whenever the reference readings are tight. At $b\ne0$, agreement of all threshold readings occurs [exactly when $r\to0$](GowdyVolumeChoice.lean). Thus localization and surjectivity alone do not fix the subtraction. Existence of a localized family at fixed scale remains open. The [critical carrier example](GowdyVolumeLimit.md) has $k\simeq N$ and lies outside these hypotheses.
