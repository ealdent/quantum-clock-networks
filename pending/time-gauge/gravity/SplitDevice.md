# One spectral resolution for every state

Import `SplitDevice` and open `ADM.Split.Clock`.

For a self-adjoint bounded operator A on a complete complex Hilbert space with
finite-dimensional range, `device_nonempty` gives a single family of bounded
linear maps Pᵢ with distinct real labels Eᵢ. For every vector x these maps satisfy

    ∑ᵢ Pᵢ x = x,       A (Pᵢ x) = Eᵢ Pᵢ x.

The construction depends only on A. It uses no initial vector or occupation cutoff.
The stronger `device_bounded` includes the label zero and gives at most rank(A) + 1
labels. A label with zero component is allowed, so zero can appear even for an
invertible operator.

## Proof

Restrict A to its finite-dimensional range W and take an orthonormal eigenbasis.
Each component first projects onto W, takes its coordinate in one eigenvector
direction and returns that multiple of the eigenvector in the original space.
Their sum is the orthogonal projection onto W.

Add the complementary projection at energy zero. For a vector y in Wᗮ,
self-adjointness gives ⟨A y, A y⟩ = ⟨A² y, y⟩ = 0 since A² y belongs to W.
Thus A annihilates this entire complement, including when A is the zero operator.
Finally `device_of_components` groups the maps for every repeated energy by a
finite sum. This preserves both identities simultaneously for all x and keeps
one label for each input energy.

The construction uses Mathlib's finite-dimensional spectral theorem only on W.
It requires no finite-dimensionality of the surrounding Hilbert space.
