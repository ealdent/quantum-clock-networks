# Does the quantum volume move forward?

For a quantization of the [volume Hamiltonian](GowdyCrossVolume.md) with bounded wave operators, [`VolumeFlow.cone`](GowdyVolumeFlowCone.lean) gives a statement about the **entire distribution**. For $a\le b$, any threshold $c$, and any normalized state,

$$
 \Pr_b[G\le c+\tfrac34(b-a)] \ \le\ \Pr_a[G\le c].
$$

There is no restriction on the sign of the scale momentum, no minimum scale cutoff and no wave vacuum assumption. A state with zero probability on the earlier half-line has zero probability on the later one. This concerns comparisons of distributions. It does not assign paths to individual universes.

## Exactly which quantum theory

Use $b=\log R$ for log orbit area and $G=\langle\log\rho\rangle$ for geometric log volume. On $L^2(\mathbb R,dk;\mathcal E)$ take the [model](GowdyVolumePropBase.lean)

$$
 i\partial_b X_b(k)=[P(b)+C(b)/k-3k/4]X_b(k)
$$

in units $\hbar=1$. The wave Hilbert space $\mathcal E$ is arbitrary. The bounded operators $P,C$ vary continuously in operator norm and are self-adjoint, with $C\ge0$. No commutation assumptions are used. They can grow without bound as $b\to\infty$. The generator on the whole scale integral is generally unbounded in both directions. The value at $k=0$ has no effect on the Hilbert space.

[Unitary evolution](GowdyVolumeFlowHistory.lean) combines a direct integral of time-dependent wave propagators with the phase $e^{3ik(b-a)/4}$. The [strong equation](GowdyVolumeFlowGenerator.lean) holds for $kX,X/k\in L^2$. The area parameter still labels an explicitly reduced gravitational evolution. A separate construction would be required to infer this quantum model from unreduced constraints.

## Why the sign is controlled

Fourier transform with phase $e^{-ikG}$, since the momentum conjugate to $G$ is $-k$. Work first in the frame translated by the uniform $3/4$ drift. Put $f=\mathcal F X$, $z=\mathcal F(X/k)$ in that frame. For $L_c$ the half-line projection onto $G\le c$, [the flux identity](GowdyVolumeFlowFlux.lean) is

$$
 \frac{d}{db}\|L_c f_b\|^2 =
 \left.\frac{d}{dr}\langle L_{c-r} z_b,C(b)L_{c-r} z_b\rangle\right|_{r=0}
 \ \le 0.
$$

Here $b$ is held fixed on the right. The local $P$ term contributes zero by symmetry. The derivative of the translated $z$ is $if$. Positivity of $C$ makes the right-hand expression the derivative of a decreasing function. This proof avoids assuming point values or formal products of distributions.

[Approximation away from zero](GowdyVolumeShift.lean) removes the reciprocal-domain condition in [the comparison theorem](GowdyVolumeFlowComparison.lean). Restoring the drift moves the threshold. [The asymptotic limits](GowdyVolumeFlow.lean) are zero below any fixed threshold in the distant future and zero above it in the distant past. This is stronger than a lower bound on the derivative of a first moment, which might not exist.

The argument uses the reciprocal term specifically. Quantum backflow occurs in other dispersions even with a momentum restriction, as illustrated by [this study of repeated backflow](https://arxiv.org/abs/2505.13184) [[1]](https://consensus.app/papers/fewster-kirkkarakaya-repeated-quantum-backflow-and-overflow/w:07fc418a-fcae-4ad4-bc50-56077bebd6da/?utm_source=chatgpt). No general absence of backflow is inferred.
