# A quantum wave regulator with both gravitational polarizations

The [area and volume clocks](GowdyVolumeCrossing.md) can be tested on a concrete interaction. There is no external matter clock. The geometric scale is continuous and has both signs of momentum. We regularize the two inhomogeneous gravitational fields in the [reduced Hamiltonian](GowdyCrossVolume.md).

## Choice and ordering

A configuration is an array of $N$ pairs of residues modulo $m$. [Centered representatives](GowdyVolumeRotorConfig.lean) multiplied by $\delta,\eta$ give the values of $q,\psi$. The spatial step is $h=2\pi/N$. Use a forward difference $\Delta F_i=(F_{i+1}-F_i)/h$ in space. The momentum density $p_i$ on wavefunctions is $-i\hbar$ times the centered difference in the first **field** coordinate, divided by $h$. The analogous operator $M_i$ uses the second coordinate. The shifts in field space are cyclic, including across the ends of each coordinate range. Multiplication by $e^{\pm q_i}$ uses the same centered representatives.

Writing $|B|^2=B^\dagger B$, the [chosen matrices](GowdyVolumeGraphGenerator.lean) are

$$
 P=h\sum_i p_i,\qquad C(b)=2\pi h\sum_i
 \left(|p_i|^2+|e^{q_i}\Delta\psi_i|^2+
 e^{2b}\left[|\Delta q_i|^2+|e^{-q_i}M_i|^2\right]\right).
$$

The [quadratic form](GowdyVolumeGraphModel.lean) proves positivity. The scale evolution is $i\partial_b=P+C(b)/k-3k/4$. One may set $\hbar=1$ throughout. The extra parameter in the field momenta lets the lower bounds track their normalization. This is a quantization choice. It neither implements an exact finite canonical commutator nor establishes a continuum limit of the reduced field theory.

A spatial shift acts by rotating the array. Its [cyclic average](GowdyVolumeGraphProjection.lean) is the orthogonal projector onto the invariant waves. [The embedding](GowdyVolumePhysicalEmbed.lean) intertwines full area evolution and every Borel crossing projection, so imposing this symmetry first gives the same laws as restricting the answers afterwards. Only the cyclic group has been imposed at finite $N$. The continuum translation constraint would require a separate limit argument.

## The interaction survives projection

Let $v$ be the normalized constant wave in the invariant space. For $N\ge2$, $m\ge3$ and positive spacings and field momentum normalization, [`ready_PC`](GowdyVolumeRotorPhysical.lean) gives $Pv=0$ yet $PC(b)v\ne0$. The wave Hamiltonians at distinct nonzero scales do not commute. Diagonalizing a single time-independent wave operator would miss this effect.

Set $\sigma=\|(1-|v\rangle\langle v|)C(a)v\|$. Fix a nonzero scale packet $f$ at log area $a$. For every sufficiently small nonzero time increment $t-a$, [the full propagated state](GowdyVolumePhysical.lean) from $f\otimes v$ is entangled. Its distance to the set of all products divided by $|t-a|$ tends to

$$
  \sigma\,\|(1-\Pi_f)(f/k)\|,\qquad \Pi_f=\text{projection onto the line through } f,
$$

if $f/k$ is square integrable, and to $+\infty$ otherwise. The result is invariant under arbitrary phase changes depending only on time and scale momentum. It holds at fixed regulator, with a neighborhood that can depend on the packet and grid. [`ready_transition`](GowdyVolumeRotor.lean) gives the corresponding initial transition probability coefficient $\sigma^2/k^2$ at fixed $k\ne0$. For $N\ge3$, [explicit bounds](GowdyVolumeRotorUpper.lean) put $\sigma$ on the $N\sqrt N$ scale at fixed log area when both coordinate extents are bounded and the second stays bounded away from zero. The constant wave is a test state. It has no stipulated vacuum interpretation.

## Refinement already constrains all states

Choose $w,u>0$ and $s\in\mathbb R$. Suppose $N\ge2$, $0<\delta\le w$, $m\delta\ge8w$, $|\hbar|\ge u$ and $b\ge s$. For **every** invariant wave,

$$
 C(b)\ \ge\ N^2\min\left\{\left(\frac{u}{4w}\right)^2,
               \frac{(e^s w)^2}3\right\} I.
$$

The [mesh estimate](GowdyVolumeGraphMesh.lean) balances the cost of varying the wavefunction under a field shift against the cost of a mismatch of adjacent field values. A shift over several mesh steps keeps the estimate nonzero as the field spacing shrinks. No lower bound on the second spacing enters the estimate.

[`Refines.signed_lower`](GowdyVolumeGraphDivergence.lean) controls $kH$ on bounded scales, including arbitrarily small nonzero $|k|$. In the [direct integral](GowdyVolumeGraphEscape.lean), a bounded output norm forces the probability of $|k|\le\rho N$ to vanish for some $\rho>0$. Conversely a uniformly bounded first absolute moment forces at least quadratic growth of the generator norm on normalized inputs in its domain. Generator norms alone do not decide what finite differences of clock readings will do. That requires an estimate on the propagated distributions.
