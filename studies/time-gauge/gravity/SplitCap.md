# Finite ADM dynamics in one occupation Hilbert space

Import `SplitCap` and open `ADM.Split.Finite`. The concrete space `Space` is ℓ² of the occupation patterns for the Fourier modes and ADM slots. The map `embed` sends a polynomial to its coefficients multiplied by the square roots of the occupation factorial weights.

For every smooth lapse f, define Hⱼ(f) by compressing the original Wick operator `W.action (normal f) j` on both sides with the common occupation projection Pⱼ. Extend by zero on the orthogonal complement. The occupation sets `FiniteCut.cutoff j` increase independently of f. The theorem `finite_hamiltonian` proves self-adjointness and bounds the rank of Hⱼ(f) by the size of this set.

The concrete family `U f e j` is the strongly continuous unitary group

    Uⱼ(t) = exp(−it(Hⱼ(f) − eⱼ id)).

The subtractions eⱼ are arbitrary real numbers. The theorems `generated` and `unitary` supply the generator and group laws. No group or moment hypothesis remains for this construction.

## Moments and ordering

The polynomial operator `normalCut f j` is Gram symmetric. It converges on fixed polynomial matrix elements to the original form. For each fixed ordered word and polynomial input, all intermediate supports eventually fit inside the finite cutoff. This gives exact eventual equality of the compressed and original products, including after division of each factor by sⱼ = `Moment.speed j`.

The theorem `ordered_moments` gives the limiting inner product between two such words acting on embedded polynomials. It is the original Gram pairing times the centered Gaussian moment of the first word reversed followed by the second word. The lapse covariance is `Moment.V` times the spatial average of the product of the two lapses. The theorem `operators_commutator` gives norm convergence to zero on fixed embedded polynomials for the commutator of two rescaled generators with any fixed ordered products on both sides.

## Time scales

Write V(f) for `Moment.variance f`, positive for every nonzero lapse. For tⱼ → t, `fock_matrix` gives

    exp(−i eⱼ tⱼ/sⱼ) ⟨x,Uⱼ(tⱼ/sⱼ)y⟩ → exp(−V(f)t²/2) ⟨x,y⟩.

For unit v, `fock_survival` gives return probability exp(−V(f)t²) in the limit. The general versions `compact_matrix` and `compact_survival` give compact uniformity in any complete dense Gram realization.

For nonzero f, `fock_average` gives vanishing mean squared overlaps whenever the window lengths times sⱼ tend to infinity. The input vectors can vary arbitrarily within a norm bound. The detector is fixed, or can range over a compact set by `uniform_decay`. On every fixed interval of positive length, `integrated_probability` gives a vanishing unnormalized integral. The theorem `weighted_decay` controls the norm of weighted vector averages even with arbitrary measurable weights of modulus at most one. The theorem `no_projective_limit` rules out convergence almost everywhere to a continuous unit ray on any open interval.

These statements use the selected finite compressions. They leave open the existence of uncompressed self-adjoint extensions, pointwise recurrences at exceptional times, and the algebra of unscaled continuum constraints.
