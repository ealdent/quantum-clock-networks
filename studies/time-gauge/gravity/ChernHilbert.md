# A Hilbert quotient for the restricted Chern–Simons tests

The additional input is a nonzero finite atomless Borel measure μ on a
compact subset K of the real line. Lebesgue measure on any nondegenerate
closed interval is an example. No sign, normalization, or full-support
assumption on the general measure is needed.

In `ADM.Quantum.Chern.Hilbert`, the map `embed μ` sends a test p to the
L² class of t ↦ character t p. This is precisely evaluation of
`Chern.polynomial p`. The inner product integrates the product of the
conjugated first character with the second. A polynomial vanishing almost
everywhere is zero, by finiteness of its root set and atomlessness.
Consequently the kernel is exactly the common character kernel, even when
the support has gaps. The algebraic quotient by that kernel embeds
injectively and densely into L²(K, μ) by Stone–Weierstrass. Both the
constant test and the integrated Chern–Simons test have nonzero image.

Every allowed base multiplier, including every smeared volume, is zero
on the quotient. The restricted normals, shifts and structure shifts also
give zero for all model parameters. Multiplication by the integrated
Chern–Simons label descends to `cs μ`, the bounded self-adjoint real
coordinate operator. Its spectrum is exactly the complex image of the
support of μ. Reciprocal multiplication supplies the resolvent off the
support, and localized indicator functions give approximate eigenvectors
at every support point. Atomlessness excludes nonzero eigenvectors.
For Lebesgue measure on [a,b] with a < b, the spectrum is the full
interval and the operator norm is max(|a|, |b|).

The measure and its support are choices. Neither the constraints nor
this construction select a unique Hilbert norm. This representation is
specific to the restricted algebra and kills the volume. These results
provide neither a positive-volume sector nor a dynamical clock.
