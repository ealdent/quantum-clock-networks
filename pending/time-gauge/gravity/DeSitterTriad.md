# Three tensor readings with zero total momentum

Import `DeSitterTriad` and open
`ADM.Quantum.HJ.Flow.DeSitter.Torus`. The package uses the translation-fixed
space and the exact paired preparation from `DeSitterPhysical`.

## Which excitations survive

A `Triad` has three fixed polarization sites a, b, d on distinct forward
rays and satisfies pₐ + pᵦ = p_d. The excited occupation has one circular
quantum of charge +1 at a and b, and one of charge −1 at d, with signs
defined by the physical translation action. Its opposite reverses all
three charges. Both are translation invariant, normalized and mutually
orthogonal. `Triad.orthonormal` and `Triad.bessel` apply to any family with
injective unordered supports. Interchanging a and b labels the same
excitation. A polarization is one of the two real basis polarizations
on its ray.

## Actual position operators

`Triad.position` is a complex linear partial operator on the full paired
Hilbert space. Its graph consists of pairs (ψ,χ) for which the strong
derivative at h=0 of the position modulation acting on ψ equals iχ. In
the corrected dimensionless coordinate the modulation parameter is
h √(2/k)/a(t). This gives the original tensor position, where a(t) is the
background scale. The operator is symmetric on this domain. The proof
does not require a self-adjointness assertion.

`Triad.remainder` bounds the one-site coherent-vector remainder in Hilbert
norm by h²(q²+p²)/2. `Triad.fresh` conjugates this derivative through the
exact preparation at any still-vacant site of a word. `Triad.realized`
establishes all three successive graph memberships for either real
quadrature at each site. Intermediate vectors are ambient. Only the
initial state and the invariant final superposition need be physical.

## The coefficient

Write C and S for the cosine and sine position operators, respectively,
and σᵢ² = (1 + (H a/kᵢ)²)/(kᵢ a²). `sd_variance` matches σᵢ² to the
one-mode Gaussian variance when the background is calibrated with c ≠ 0.
The triple cosine alone has projection coefficient of modulus
σₐ σᵦ σ_d / √8. The translation-invariant cubic combination is

    C C C − S S C + S C S + C S S.

`Triad.vertex_eq` proves that this vector is
4 i (1/√2)³ αₐ αᵦ α_d times the difference of the two opposite circular
triples, with αᵢ the complex position amplitude from the exact flow and
|αᵢ| = σᵢ. Thus the modulus against one balanced triple is
√2 σₐ σᵦ σ_d and the full norm is 2 σₐ σᵦ σ_d. `Triad.source` packages the
vector in the fixed space. The calculation concerns an individual
three-site term. A gravitational coupling, the sum of all vertices and
any time integration require separate proofs.
