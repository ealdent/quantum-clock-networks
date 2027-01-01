# Two radiation preparations in one refining geometry

A fixed log-area window and a single product input give a lasting correlation between the volume clock and the gravitational waves. This conclusion in the moving, two-polarization model survives **all** admissible scalar subtractions. It does not require picking a subsequence. For the detailed trajectories and probability laws below we do extract a subsequence.

## One explicit limit

Take $\hbar\ne0$ fixed. The [construction](GowdyVolumeStories.lean) chooses
$$
 m_i=(i+2)^2,\qquad \delta_i=\eta_i=(i+2)^{-1},\qquad
 N_i=\left\lceil (i+1) B_i^2\right\rceil+i+2 .
$$
$B_i$ is the [moving interaction bound](GowdyVolumeStrongMoving.lean) at horizon $i$, evaluated on the indicated field grid. Both field spacings shrink, their ranges grow and the spatial lattice spacing vanishes. This choice can require extremely many sites. The important condition is control of the residual relative to $N_i$, expressed by `VolumeStrong.Budget`. The scale momentum is centered at $k=N_i$.

Fix any $H>0$ and desired speed difference $D>0$. There is **one** $R\ge1$ for the whole sequence. On the same physical lattice prepare $v_i$ with the usual tent weights and $w_i$ with [narrower tents](GowdyVolumeNarrowBase.lean) obtained by multiplying the arguments by $R$. The [form estimates](GowdyVolumeNarrow.lean) allow the second initial energy density to be made arbitrarily large with a finite upper bound independent of $i$. This increases the preparation cost. The operator and spatial identification remain fixed within each comparison.

## Uniform entanglement from a product input

For $\alpha\ne0$, $\beta\in\mathbb C$, normalize $\alpha v_i+\beta w_i$ and tensor it with a single scalar momentum packet centered at $N_i$. For each $0<a\le H$ choose the packet whose log-volume envelope is a normalized box of width $Da/2$. At every $a\le|t|\le H$, let $Y_i(t)$ denote the evolved wavefunction in volume coordinates. Then
$$
 \inf_{f,y}\|Y_i(t)-f\otimes y\|
 \longrightarrow
 \frac{\min(|\alpha|,|\beta|)}{\sqrt{|\alpha|^2+|\beta|^2}} .
$$

The infimum includes **unnormalized** product vectors. For equal nonzero amplitudes the limit is $1/\sqrt2$. The [convergence](GowdyVolumeStoriesStable.lean) is uniform in the stated times and in both the size and time profile of the chosen admissible subtraction. A scalar subtraction acts by a phase multiplier on the momentum factor alone, so this distance is [exactly invariant](GowdyVolumeStoriesGauge.lean) already on each finite grid. For any fixed accuracy, [Stable.band](GowdyVolumeStoriesBand.lean) gives a single finite-band envelope before translation, supported strictly at positive momentum after translation for all large $i$. This approximation allows the width to depend on the requested accuracy.

Here is why the full sequence works. [Every subsequence](GowdyVolumePairRef.lean) admits a further subsequence with limiting transported energy densities $l,u$ and ground density $g$. On $[-H,H]$, $u-l\ge D$. The two translations then differ by at least $D|t|$, so the two translated boxes have disjoint support throughout the window. The [tracking and inner-product argument](GowdyVolumeEntangledTrack.lean) forces asymptotic orthogonality of the two radiation vectors. The [distance calculation](GowdyVolumeEntangledDistance.lean) handles the infimum over arbitrary products. Any sequence of times and cuts violating the limit would still have such a further subsequence.

## What repeated readings show

On the common subsequence, subtract the instantaneous ground energy. The log-volume displacements at $b$ are
$$
  F_l(b)=\tfrac34 b+\int_0^b(l-g),\qquad
  F_u(b)=\tfrac34 b+\int_0^b(u-g).
$$
[Both maps](GowdyVolumeStoriesGap.lean) are continuous, strictly increasing and onto, and $|F_u-F_l|\ge D|b|$ throughout the window. The [history result](GowdyVolumeStoriesMixture.lean) covers any fixed finite ordered list of sharp log-volume tests. The interference inner product between the two branches goes to zero, even for two different lists. With $|\alpha|^2+|\beta|^2=1$ and unit scalar envelopes the limiting probability is the weighted sum of the two corresponding classical history probabilities. Each history uses a single random initial log volume and its own translated trajectory. Relative phase drops out for these tests.

The underlying state evolves unitarily. This calculation neither proves classicality of all observables nor selects a physical collapse rule. It gives a specific family of measurements that lose interference while the full pure state stays away from every product. The result concerns cyclic-invariant wavefunctions and growing carrier momentum. It does not supply a continuum Hilbert space at fixed momentum.
