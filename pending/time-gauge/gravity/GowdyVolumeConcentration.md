# A clock that keeps its interference pattern

Does the [change in the limiting overlaps](GowdyVolumeKernel.md) require loss of quantum coherence? For the product of the two local tent profiles, a simultaneous refinement gives a precise negative answer. The limiting overlap is a **pure phase** at all fixed momentum offsets.

## What the equations predict

Use the [critical carrier](GowdyVolumeLimit.md) $k=N$ and propagate the cyclic physical state $v_N$ in that fibre. Denote the comoving evolved wave by $u_N(t)$. Put
$$
 \mu_N(t)=\langle u_N(t),C_N(t)u_N(t)\rangle / N^2,\qquad
 d_N(t)=\int_0^t\mu_N(r)\,dr .
$$

On the refinement below there is a subsequence on which $d_N\to d$ locally uniformly. For **any** common limit of the [two clock laws and spectral subtraction](GowdyVolumeCompared.md) on this refinement the corresponding kernel determines $d$ uniquely. The [displacement proof](GowdyVolumeConcentrationPath.lean) uses all offsets, avoiding a choice of phase modulo $2\pi$.

$$
 K_t(p,q)=e^{i(q-p)d(t)},\qquad
 F(t,c)=F_0(c-3t/4-d(t)),\qquad
 F_{\rm sub}(t,c)=F_0(c-3t/4-d(t)+f(t)).
$$

Here $F_0$ is the volume distribution of the Fourier transform of a unit-width box. Its spread remains. The gravitational contribution is a shift of this distribution. $d$ increases strictly and $d-f$ is nondecreasing, where $f$ is the limiting action of the spectral bottom. [Both displacements](GowdyVolumeConcentrationReadout.lean), including the $3t/4$ term, are bijections with inverse Lipschitz constant at most $4/3$. Thus the clock can be recalibrated globally for this limit. These are statements about the individual conditional laws. They make no assumption that consecutive quantum measurements leave the system unchanged.

## Why the energy concentrates

1. On the **full** configuration space, let $Q_i$ project just site $i$ onto its initial two-field factor. The product $v_N$ is their joint unit vector. [Commuting projections](GowdyVolumeVariance.lean) give
   $\|(A-\langle A\rangle)v_N\|^2\le\sum_i\|[Q_i,A]\|^2$.
2. At $k=N$, $P+C(t)/N$ is a sum of polynomials in six bounded site operators, involving at most two neighbors. The factors of the spatial spacing cancel in the normalized generator. [Each probe sees at most two cells](GowdyVolumeSites.lean), including the wraparound. Bounds depend on the local field grids and time interval.
3. Evolve $C(t)/N$ back to the preparation slice. [The commutator estimate](GowdyVolumeInfluence.lean) gives an upper bound $B e^{Lh}$ on each probe commutator for $|t|\le h$. The exponential comes from the local commutators, with no $N$ in the exponent. The full evolution preserves cyclic states. Returning to the physical space and dividing once more by $N$ gives

$$
 \operatorname{Var}_{u_N(t)}(C(t)/N^2)\le \frac{E(h)^2}{N},
 \qquad E(h)=B e^{Lh}.
$$

See [`variance_bound`](GowdyVolumeConcentrationRotor.lean) for the explicit constants. The proof uses the projection inequality at the **initial** time. It does not approximate an interacting state at later times by a product over sites.

The [fibre comparison](GowdyVolumePhase.lean) then bounds the difference between $U_{N+p}(0,t)v_N$ and $e^{ipd_N(t)}u_N(t)$ by
$$
 2|t|\,|p|\left(E(h)/\sqrt N + |p|H(h)/N\right)
$$
for $p\ge-N/2$ and $|t|\le h$, using the earlier uniform energy bound $H$. The estimate follows by comparing Schrödinger derivatives in the frame of the offset propagator. It does not assume commutation of energies at different times.

## Which refinements this proves

The [sufficient condition](GowdyVolumeConcentrationPure.lean) is $E_n(h_n)^2/N_n\to0$ for some $h_n\to\infty$. It allows increasing field ranges and decreasing field spacings. [`coherent_limit`](GowdyVolumeConcentration.lean) uses
$$
 m_n=(n+2)^2,\quad \delta_n=\eta_n=1/(n+2),\quad
 N_n=\lceil(n+1)E_n(n)^2\rceil+n+2 .
$$

This is a very large spatial grid. It proves existence, with no claim that the chosen growth rate is necessary. The proof gives no conclusion about purity for $N=n+2$ with the same field parameters, for arbitrary correlated initial wave states, or for finite unscaled momentum. It does not identify a unique continuum value of $d$ or $f$.

## Relation to existing concentration results

[Anshu](https://arxiv.org/abs/1508.07873) studies energy distributions of product and decaying-correlation states for local spin Hamiltonians. [De Palma and Pastorello](https://arxiv.org/abs/2403.18617) treat local observables, and [De Palma and Rouzé](https://arxiv.org/abs/2106.15819) develop quantum transportation-cost inequalities [via Consensus](https://consensus.app/papers/palma-rouzé-quantum-concentration-inequalities/w:d633f90b-a8cd-4c28-bdcc-96fe6a0b637a/?utm_source=chatgpt). The proof here needs only a variance bound. It derives the constants directly for the time-dependent two-field generator, its cyclic constraint and the reciprocal-momentum phase. These references are background, with no external mathematical assumptions imported into Lean.
