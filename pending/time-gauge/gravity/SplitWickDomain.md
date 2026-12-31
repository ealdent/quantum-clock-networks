# Column obstruction for the densitized normal

Import `SplitWickDomainPolarize`. The ten modules in this series were checked incrementally with `lean -j2 --trust=0 -DwarningAsError=true`. The namespace is `ADM.SplitWick.Domain`.

## Verified results

For a smooth real lapse `f`, the data `normalData f` evaluate the explicit symmetrized ADM normal on each finite real Hartley span. The curvature term has degree eight and the kinetic term has degree ten. Dilation by two followed by subtraction of 256 times the original polynomial isolates 768 times the kinetic term. On diagonal trace fields the kinetic numerator is −3q⁸p²/2. Continuing to the pure creation direction p = iq gives the exact response 1152 avg(f q¹⁰) in `leading_trace`.

For any form encoding these data at `Cube.scale`, `tenth_decay` proves that a bounded column at **any nonzero finite polynomial state** forces avg(f uₙ¹⁰) → 0 for every escaping packet. Such packets have uniformly bounded coefficients and numbers of frequencies and eventually avoid every finite frequency set. Testing with ten fresh quanta leaves no degree available to change any old occupation. Bessel summability of the column therefore forces the pure creation coefficients to vanish uniformly in the tail.

`Vanishes.pair` proves that this decay implies avg(f g) = 0 whenever aₙ² + bₙ² = 1 and all four sequences aₙ, bₙ, g aₙ, g bₙ escape. Two finite polynomial coefficient extractions recover the multiplier and the expansion of (aₙ² + bₙ²)⁵.

## Remaining specialization

The following final argument is on paper. Choose aₙ = cos(nx₀), bₙ = sin(nx₀). Both are half-sums or half-differences of the two opposite Hartley waves. For a fixed tensor Hartley wave g with first frequency k, multiplying by aₙ replaces its first factor by the half-sum at k+n and k−n. Multiplying by bₙ gives the half-difference at n−k and −n−k. Thus all four sequences escape. Orthogonality to every tensor Hartley wave forces f = 0 by Fourier completeness. This rules out a bounded column at any nonzero finite polynomial input for nonzero lapse, vacuum included.

The explicit carrier identities and application of Fourier completeness remain to be connected in Lean. The argument does not classify infinite-support Hilbert vectors or alternative renormalizations.
