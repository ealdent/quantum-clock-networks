# How the volume clock moves the area distribution

Let $J_c$ denote the [unitary chart](GowdyVolumeUnitary.md) from the solutions to the same physical space at each log volume $c$. Put $\alpha=3/4$ and let $\Pi$ project onto the first component of that chart. The state $\Psi$ may contain both momentum signs. Use $M_f$ for multiplication of both entries by a bounded continuous function of log area.

## What can be read even without moments

For every nonzero solution and every $a<b$ there is a log-area threshold $u$ for which
$$
 \Pr_{b}(B\le u)<\Pr_{a}(B\le u).
$$
Here $B$ denotes the log-area reading. If the factor of the positive energy is injective almost everywhere, there is also a threshold $v$ for which
$$
 \Pr_{a}(B\le v)<\Pr_{b}(B\le v+\tfrac43(b-a)).
$$
The thresholds may differ. [Both statements](GowdyVolumeVelocityThreshold.lean) require no moment, generator domain, spectral cutoff or orientation restriction. Probabilities are divided by the common squared norm when needed. The non-strict inequalities hold at **every** threshold by the [support and distribution bounds](GowdyVolumeLocal.md). These statements distinguish distributions on independent preparations. A claim that a measurement at the first volume leaves the state unchanged would be stronger.

## Where the velocity comes from

For bounded $C^1$ probes with bounded continuous derivative, the [local graph](GowdyVolumeLocal.lean) and the [product rule](GowdyVolumeProductBase.lean) give the [commutator](GowdyVolumeVelocityBase.lean)
$$
 K M_f X=M_f K X-i M_{f'} V X,\qquad V=\alpha^{-1}\Pi
$$
for **every** $X$ in the domain of $K$. Multiplication preserves that domain. The projection and multiplier [preserve the admissible pairs](GowdyVolumeMultBase.lean), including at changes of rank.

The [strong Heisenberg equation](GowdyVolumeVelocityCurrent.lean) follows first on the dense domain, then for **every solution** by integrating before taking a norm limit.
$$
 \frac{d}{dc}J_c^* M_f J_c\Psi=J_c^* M_{f'} V J_c\Psi .
$$

## Unbounded readings

Put $B_c=J_c^* M_u J_c$ for the identity function $u\mapsto u$. Its domain requires $u(J_c\Psi)(u)$ to be square integrable. The [transport theorem](GowdyVolumeVelocityArea.lean) gives the graph equivalence
$$
 B_a\Psi=\Phi\quad\Longleftrightarrow\quad
 B_b\Psi=\Phi+D_{ab}\Psi,\qquad
 D_{ab}\Psi=\int_a^b J_t^* V J_t\Psi\,dt .
$$
The domain is therefore independent of volume. The [displacement](GowdyVolumeVelocityMean.lean) is bounded by $4|b-a|/3$ in norm on the unit ball, even though each reading is unbounded. To see the cancellation, differentiate the **difference** of the [bounded phase probes](GowdyVolumeVelocityWave.lean) $e^{ipu}$ at $p=0$ before requiring a derivative of either separately.

For a normalized solution in this domain the [derivative of mean log area](GowdyVolumeVelocity.lean) is
$$
  \frac{d}{dc}\langle B_c\rangle=\frac43\|\Pi J_c\Psi\|^2 .
$$
The right side lies in $[0,4/3]$. The mean strictly increases on every interval. Under the injectivity condition its increase is also strictly less than $4(b-a)/3$. The second moment is sufficient for this argument.

## Why a threshold must work

The quadratic form of the [bounded displacement](GowdyVolumeVelocityDisplace.lean) still integrates the same velocity when neither mean exists. The [integral of the state](GowdyVolumeSaturationBase.lean) over any finite interval belongs to the generator domain. If the first component vanished throughout an interval, the local graph would force these integrals to vanish on every interior subinterval, hence the entire solution would vanish. [The second component](GowdyVolumeSaturation.lean) obeys the same implication under the injectivity hypothesis. This proves strict bounds on the integrated velocity. A single instant of zero or maximal velocity remains possible.

If the two distributions were translates by $r$, their [characteristic functions](GowdyVolumeWaveCDF.lean) would differ by a phase $e^{ipr}$. The derivative of their difference would force the displacement expectation to be exactly $r$ for a unit vector. The strict bounds exclude $r=0$ and, with injectivity, $r=4(b-a)/3$. This yields the two one-threshold results.
