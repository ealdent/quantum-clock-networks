# A unique spatial limit at each fixed field grid

The [overlap limit](GowdyVolumeKernel.md) used a subsequence. Here there is a regime in which one particular real displacement, including its derivative, is forced along **every** sequence of growing site counts. This addresses the spatial part of the cutoff problem. Field range and resolution are fixed throughout this theorem.

## Observable and result

Use either the original $q$ or the [moving $r$](GowdyVolumeMoving.md) regulator. Fix $m$, both field steps and $\hbar$. Prepare the cyclic product of [two-field tents](GowdyVolumeTrial.lean) at log area zero. At carrier $k=N$ let $u_N(t)$ denote its matter wave evolved in log area $t$ and put
$$
 E_N(t)=\langle u_N(t),C_N(t)u_N(t)\rangle/N,\qquad
 d_N(t)=\int_0^t E_N(r)/N\,dr .
$$
The factor $1/N$ in $E_N$ makes it extensive. It comes from $1/k$ in the evolution. The velocity of the volume clock uses $1/k^2$, giving the extra division by $N$.

[`energy_errors` and `errors`](GowdyVolumeSize.lean) give a continuous $\mu$ and a $C^1$ action $d$ with $d(0)=0$, $d'=\mu$ and, for $|t|\le h$,
$$
 |E_N(t)/N-\mu(t)|\le C(h)/N,\qquad
 |d_N(t)-d(t)|\le |t|C(h)/N .
$$
Both convergences are locally uniform. The limits can depend on the chart. No extrapolation of finite data is needed to define them.

## Why a bound survives the interaction

1. [Join the configuration sets](GowdyVolumeJoin.lean) of a ring of $N$ sites and one of $M$ sites. The tensor product embeds isometrically on simple tensors. The preparation on the large ring is exactly the product under this identification. The two separate evolutions solve the rewired equation at carrier $N+M$ because after rescaling the coefficients of the site operators are independent of ring length. This argument takes place in the full configuration space. The disconnected evolution need not be cyclically invariant under shifts of the large ring.
2. [Only two successor links](GowdyVolumeSizeBlocks.lean) change. Although the observable $C_N/N$ is extensive, transporting its expectation between the two dynamics costs a bounded amount. The [stability argument](GowdyVolumeSeamStability.lean) estimates the commutator with those changed terms along the evolution. For cell-change bound $D$, initial commutator bound $B$ and growth rate $L$, the error is $D(1+hB\exp(Lh))$. The [original](GowdyVolumeSeam.lean) and [moving](GowdyVolumeSeamMoving.lean) bounds use their respective local polynomials.
3. [The joined energy](GowdyVolumeJoinedComparison.lean) thus satisfies $|E_{N+M}-E_N-E_M|\le C(h)$ on the entire interval. Comparing each of $N,M$ to the common multiple $NM$ makes the intensive energies Cauchy. Sending one size to infinity gives the [explicit error bound](GowdyVolumeAdditiveLimit.lean). Integrate the estimate to obtain the action. The [constant-offset example](GowdyVolumeAdditive.lean) shows that near additivity alone cannot improve the order in $N$.

The estimates refer to a clock whose carrier grows with spatial resolution. They offer no control of a fixed classical scale. Uniformity in time concerns compact intervals, and $C(h)$ can grow rapidly as the field grid changes.
