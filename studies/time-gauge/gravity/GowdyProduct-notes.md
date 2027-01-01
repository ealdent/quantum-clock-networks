# The countable product of oscillator Hilbert spaces

The entry points are `GowdyProduct` and `GowdyProductSchur` in
`ADM.Gowdy.Product`. Choose a unit vector h in a complex Hilbert space H.
A word is a sequence of vectors with every sufficiently late entry h.
Its inner product with another word is the finite product of one-site
inner products up to any common cutoff. Resolving finite families in
orthonormal bases proves this kernel positive semidefinite. Completing
the resulting seminormed space of formal sums identifies the null space.
The completed `Space h` has a norm-one reference ket and a dense linear
span of word kets. It is the sector for this reference vector.

For unitaries Uᵢ let aᵢ = ⟨h,Uᵢ h⟩. In the convention aᵢ real and
nonnegative, assume ∑(1−aᵢ) is finite. For n ≥ m beyond all changes in a
word f, the squared distance between its two cutoff images is

    2 ‖ket f‖² (1 − ∏_{m ≤ i < n} aᵢ) ≤ 2 ‖ket f‖² ∑_{m ≤ i < n} (1−aᵢ).

The cutoffs and their inverses converge strongly on the entire space.
The two limits are inverse to each other. The resulting unitary
`implement` intertwines the one-site observables. Strong continuity
holds for strongly continuous one-site families with a locally uniform
summable majorant of the deficits. No choice of overall phase for a
group law follows from this continuity statement.

`implementable_iff` gives an exact criterion without the phase convention.
Some unitary implements every one-site conjugation precisely when
∑(1−|aᵢ|) is finite. Sufficiency uses phase-adjusted cutoffs. For
necessity, the transformed vacuum must be fixed under reflection about
each Uᵢ h at its site. It has nonzero overlap with some word. Successive
replacements of that word's vacuum tail give bounded coefficients
bₙ ≥ bₙ₀ > 0 satisfying bₙ = |aₙ| bₙ₊₁. Telescoping bounds the series.

`of_weyl` only requires intertwining the specified one-site family
if its bounded commutant is scalar. Each matrix block obtained by
leaving one entry of two words free is a bounded operator on H.
After undoing the one-site action, every such block commutes with the
test family and hence is scalar. This upgrades covariance to all
one-site unitaries, so the same necessity proof applies to the Weyl
operators by `ADM.Gowdy.Weyl.schur_bounded`. These results concern the
specified representation. They do not select a reference sector or
impose the residual gravitational constraint.
