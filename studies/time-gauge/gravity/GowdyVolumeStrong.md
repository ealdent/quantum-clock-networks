# What a general incoming clock packet becomes

The [spatial limit](GowdyVolumeSize.md) gave a real displacement $d$. It now determines the limiting position statistics **for each fixed scalar wavefunction in** $L^2(\mathbb R)$. This includes nonsmooth packets, superposed packets and packets with tails. The statement holds in both charts, with their respective displacements.

## Two ways to read the clock

At log area zero put a packet $f(k-N)$ on the normalized cyclic two-field tent state $v_N$. Let $Q$ have density $|\widehat f(q)|^2$ for a normalized $f$, using the repository's unitary Fourier convention. Define
$$
 y(t)=\tfrac34t+d(t).
$$
At log area $t$, measured log volume converges in law to $Q+y(t)$. More precisely, for each compact interval of $t$ the error in probability tends to zero [uniformly over all Borel sets](GowdyVolumeChannelUniform.lean) and all $t$ in that interval.

Conversely, at volume reading $c$ the distribution of crossing log area tends to that of $y^{-1}(c-Q)$. [`both_crossings`](GowdyVolumeStrong.lean) gives a uniform CDF estimate over all $c$ and all cut points $t$ in each compact interval. It uses the actual [spectral measure of area](GowdyVolumeCrossingLaw.lean) in the volume clock. The [inverse](GowdyVolumeStrongArrival.lean) is defined on all of $\mathbb R$ and is $4/3$-Lipschitz. At this stage these are statements about individual measurements.

## Wavefunctions before probabilities

In the carrier coordinate $p=k-N$, [the full output](GowdyVolumeChannelBase.lean) approaches
$$
 e^{3itN/4}\,e^{ip y(t)} f(p)\, U_N(t)v_N
$$
in Hilbert norm, uniformly on compact time intervals. Here $U_N(t)$ is the radiation propagator at the carrier. The target is itself a sequence in changing Hilbert spaces. No identification of all radiation vectors with a single limiting field state is assumed. In particular, the distance to the set of product states tends to zero. This leaves room for finite-grid entanglement and for momentum envelopes that broaden with $N$.

For fixed $p$ and $N\ge -2p$, take an upper bound $\epsilon_N$ on the standard deviation of $C_N/N^2$ along the carrier orbit on $[-h,h]$. If $D_N$ bounds $|d_N-d|$ there and $H$ bounds $|d|$, the [fibre error](GowdyVolumeStrongBound.lean) is at most
$$
 2 |p| h\,\epsilon_N + 2 |p| D_N + 2 p^2 H/N .
$$
[Variance transport](GowdyVolumeStrongMoving.lean) gives $\epsilon_N=O_h(N^{-1/2})$ at fixed field mesh and the two-ring comparison gives $D_N=O_h(N^{-1})$. The scalar density of the squared error is also bounded by $4|f(p)|^2$ even outside that offset range. [Dominated convergence](GowdyVolumeChannelLimit.lean) therefore needs no differentiability or moment bound on $f$. This is strong convergence for each fixed $f$, with no operator-norm claim over the whole unit sphere.

The [fixed-field theorem](GowdyVolumeStrongFixed.lean) uses the full sequence, with no subsequence choice. The [Gram criterion](GowdyVolumeChannel.lean) also applies on the earlier simultaneous refinements with a pure limiting phase. In that result the displacement can still depend on the extraction. Both regimes send the physical carrier scale to infinity.
