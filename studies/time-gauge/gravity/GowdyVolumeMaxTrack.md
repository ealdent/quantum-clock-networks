# Taking the spatial limit after maximal energy subtraction

On each cyclic lattice subtract the lowest eigenvalue $\lambda_N(b)$ of $C_N(b)$ at log area $b$. This is the largest [scalar correction](GowdyVolumeCost.md) compatible with the volume cone on all inputs. Does this nonlocal, time-dependent choice introduce a subsequence ambiguity?

## Fixed field grid

For **each** of the [two quantizations](GowdyVolumeMoving.md) the limit
$$
  g(b)=\lim_{N\to\infty}\lambda_N(b)/N^2
$$
exists along the entire sequence, locally uniformly in $b$. On $|b|\le H$, the error is at most $J(H)/N$, where the [original](GowdyVolumeSeam.lean) and [moving](GowdyVolumeSeamMoving.lean) link bounds give the respective $J$. The integrated error from 0 to $b$ is at most $|b|J(H)/N$. There is no assertion of equality between the two functions $g$.

On disjoint rings, slice an arbitrary joint wavefunction along each factor and apply the lower bound to each slice. Product ground vectors attain the bound, so [entanglement cannot lower the minimum](GowdyVolumeSplitMin.lean) for that sum. [Rejoining the rings](GowdyVolumeRejoin.lean) changes two links. Thus $\lambda_N/N$ is additive up to a bounded error on compact intervals. The [cyclic projection](GowdyVolumeRejoinPhysical.lean) preserves the minimum, allowing the same argument on physical states. No assumption about a correlation length enters.

At carrier momentum $k=N$, let $d(b)$ denote the limiting bare action for the normalized tent preparation. The scalar cut gives
$$
 d_{\rm corrected}(b) = d(b)-\int_0^b g(s)\,ds .
$$
The kinematic term $3b/4$ is added in both cases. [Strong packet convergence and every fixed finite history](GowdyVolumeMaxTrack.lean) now follow along the entire sequence. Under the [history rule](GowdyVolumeSequence.md), limiting probabilities are those of a single random launch volume obeying this corrected displacement. The [transfer argument](GowdyVolumeCutTrack.lean) applies to other scalar cuts with locally uniformly convergent scaled actions. It does not assume uniform convergence of their instantaneous rates.

## When spatial and field grids change together

The link cost above may diverge. A different argument controls the moving model $C_N(b)=T_N+e^{2b}V_N$. Let $0<u\le|\hbar|$, $0<\delta\le a$, $8a\le m\delta$, $N\ge2$. At the auxiliary area $b_*=\log(\sqrt{3}u/(4a^2))$, the two branches of a previously proved mesh gap balance. This gives the [form inequality](GowdyVolumeForceUncertainty.lean)
$$
 u^2 a^2 N^2 \|x\|^2
 \le 16a^4\langle x,T_Nx\rangle+3u^2\langle x,V_Nx\rangle .
$$
A bound on the kinetic density of unit vectors therefore forces a positive lower bound on their gradient density, by choosing $a$ sufficiently small. This survives $N\to\infty$, $\delta\to0$ with $m\delta$ bounded below by a positive constant. In particular [bounded moving energy density at the right endpoint](GowdyVolumeForce.lean) gives a strictly positive uniform lower slope for transported **bare** energy density throughout the interval.

For fixed nonzero $\hbar$, positive steps and these refinements, [compactness](GowdyVolumeMovFloor.lean) yields subsequential locally uniform limits $g$ of the moving ground density. Each such limit is positive, strictly increasing and concave as a function of $e^{2b}$. Its integral is continuously differentiable and strictly convex. The proof [bounds the slope](GowdyVolumeMovFloorRotor.lean) by testing a later ground vector at an earlier area. It needs no differentiability of an eigenvector or gap above the ground space.

These statements concern the ground term and the bare transported term separately. A difference of increasing functions can have either slope. The simultaneous-refinement argument by itself does not prove uniqueness of the limiting ground density, or control fixed-$k$ quantum states.
