# What refinement does to the clock readings

The [cyclic two-field regulator](GowdyVolumePhysical.md) fails a probability test **before any identification of Hilbert spaces at different resolutions**. The result uses the unsubtracted positive wave term $C$. It is conditional on the scale distribution and on keeping the original geometrical units for the readings.

## The test

For each grid, let $X_N$ be normalized initial data at log area zero. Let $F_N(t,c)$ be the probability that log volume $G$ is at most $c$ when log area is $t$. A family of readings is *tight* if, for every tolerance, a fixed bounded interval captures all but that tolerance of the probability on every sufficiently fine grid. Lower and upper tightness only control the indicated tail.

Let $N\to\infty$, $\delta\to0$ with $m\delta$ bounded below by a positive constant, and $|\hbar|$ bounded away from zero. The second field step is unrestricted. Each grid may have different wave data, a different Hilbert space and arbitrary wave–scale correlations.

* If $|k|/N$ goes to zero in probability, lower tightness at $a$ implies $F_N(b,r)\to0$ at **every** later fixed $b$ and finite $r$. Upper tightness at $a$ gives the reverse escape to $-\infty$ at earlier times. [The limit proof](GowdyVolumeEscapeLimit.lean) needs no momentum moment. A bounded first absolute moment suffices.
* Conversely, lower tightness at $a$ and upper tightness at $b>a$ force at least $1/256$ of the probability onto $|k|>dN$ eventually, for some $d>0$. If defined, the [mean absolute momentum](GowdyVolumeEscapeMoment.lean) must grow at least linearly.
* If the log volume is tight at $a$ and the momentum is tight in **unscaled** units, then for every bounded range of thresholds $c$ and every $\epsilon>0$ there is a single $M>0$ such that, eventually, for every threshold in that range,

$$
 \Pr_c\!\left(a-M/N^2 < b_{\rm cross} \le a+M/N^2\right)>1-\epsilon .
$$

[`clocks`](GowdyVolumeEscape.lean) specializes the [shrinking interval estimate](GowdyVolumeEscapeConcentration.lean) to the cyclic regulator. This is uniform control of separate probabilities. It makes no assertion about measuring all crossings simultaneously. Even under the weaker $|k|/N\to0$ condition, the mass in every fixed neighborhood of $a$ tends to one. At every finite resolution the [probability of the singleton](GowdyVolumeEscapeCollapse.lean) remains zero.

## Why phases cannot hide the effect

Suppose $C(t)\ge D I$ on $[a,b]$, $D>0$. Write $F=F_N$. For $l\le r$ and square-integrable $kX$,

$$
 (b-a)D\,[F(b,r)-F(a,l)]\ \le\ (r-l)\|kX\|^2.
$$

To see this, use the [current](GowdyVolumeCurrent.md) of **$kX$**. Its reciprocal component is the original $X$, so its radiation contribution dominates $D\|\widehat X_t(c)\|^2$. At fixed $c$ the integrated current is bounded by $\|kX\|^2$. At fixed $t$ the integral of $\|\widehat X_t\|^2$ from $l$ to $r$ is at least $F(b,r)-F(a,l)$ by the cone. [Integrate over the rectangle](GowdyVolumeEscapeBand.lean) and pass from finite bands by norm convergence. For general unit inputs [the tail version](GowdyVolumeEscapeTail.lean) gives

$$
 F(b,r)-F(a,l)\le 4\|\mathbf 1_{|k|>R}X\|+
 \frac{(r-l)R^2}{(b-a)D}.
$$

Here the estimate applies to the actual probabilities after propagation. It survives a common phase on the full state. A $k$-dependent subtraction can change these readings. The [mesh bound](GowdyVolumeGraphMesh.lean) supplies $D=d_0N^2$ on every fixed compact log-area interval. Taking $R$ fixed or a small fraction of $N$ gives the different conclusions above.

The result excludes a simultaneous tight limit of both clock readings at two distinct slices with sublinear scale momenta for this regulator. It does not establish a singularity of the underlying classical spacetime or exclude another ordering, energy subtraction, or scaling.
