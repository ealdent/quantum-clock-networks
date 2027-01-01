# What a normalizable packet loses

Start at log area $A$ in the nonzero state $f\otimes\Omega$, with $f$ in the signed scale space $L^2(\mathbb R,dk)$. Test the radiation vacuum at $A+h$, ignoring the scale. Let $Q$ project onto the orthogonal complement of the vacuum **at each momentum**. Write
$$
  L_f(h)=\|Q U(A,A+h)(f\otimes\Omega)\|^2 .
$$
For normalized input this is the probability of rejecting the vacuum. It is independent of endpoint phases. The [complete first-moment alternative](GowdyVolumeUVPacketLimit.lean) holds for every implementation of [the one-pair laws](GowdyVolumeUVInfer.md).
$$
 \lim_{h\to0}\frac{L_f(h)}{|h|}
     =\frac{e^{-A}}{32}\int_{\mathbb R} |k|\,|f(k)|^2\,dk
 \quad\text{in }(0,+\infty].
$$
There is no band restriction. The [fibre cusp](GowdyVolumeUVCusp.md) gives the integrand. The [summed yield bound](GowdyVolumeUVWeight.lean) gives a majorant proportional to $|k|$ for finite first moment. [Fatou's lemma](GowdyVolumeUVFullLaw.lean) handles divergence without exchanging a divergent integral and a limit.

For every nonzero $f$, the [squared distance](GowdyVolumeUVPacketRay.lean) of the evolved state from **any** vacuum packet is bounded below by $c|h|$ for some $c>0$ and all sufficiently small steps. This holds even if one changes the comparison packet and overall phase at every step. The [resulting orbit](GowdyVolumeUVPacket.lean) has no strong derivative at launch after any rephasing. This is compatible with strong continuity of the canonical propagator. The theorem concerns the vacuum line in the specified variables. It makes no claim that every initial vector lacks a derivative.

## Why the canonical momentum matters

[Corichi, Cortez and Mena Marugán, pp. 6–9](https://arxiv.org/pdf/gr-qc/0603006#page=6) [[1]](https://consensus.app/papers/corichi-cortez-quantum-gowdy-t3-model-a-unitary-description/w:970243b2-2109-4ac0-b010-ba5ffe3de730/?utm_source=chatgpt) discuss how the vacuum domain of the Hamiltonian changes with the field variables. [Cortez, Mena Marugán and Velhinho, Appendix B](https://arxiv.org/pdf/gr-qc/0702117#page=12) analyze a time-dependent momentum shift and a vacuum-domain criterion in the $T^3$ model. A related domain issue occurs for other topologies in [Barbero G., Gómez Vergel and Villaseñor, pp. 20–22](https://arxiv.org/pdf/0711.1790#page=20) [[2]](https://consensus.app/papers/g-vergel-quantum-unitary-evolution-of-linearly-polarized/w:4c95420a-35ee-44dc-803e-cb33332e0472/?utm_source=chatgpt). These are reasons to test a change of canonical variables before attributing the cusp to geometry itself. The coefficient and the first-moment alternative above are calculations in the specified tower. A general uniqueness result alone would leave both calculations open.
