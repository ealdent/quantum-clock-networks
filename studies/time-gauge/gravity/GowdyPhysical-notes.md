# The paired Gowdy Hilbert space and its residual constraint

The scope is the nonzero Fourier modes of the polarized model in the
reference representation. Each positive frequency has a cosine and a
sine oscillator. Positive areal times are inputs. This construction
leaves the homogeneous sector, a quantum operator for area, and
unreduced gravity outside its scope.

## Spatial translations

In `ADM.Gowdy.Physical`, `Sector` is the completed countable tensor
product relative to the paired Gaussian. A translation by δ rotates
the pair at site i through (i+1)δ, with the sign fixed by
`Weyl.translation_sign`. This gives a jointly continuous, faithful
circle action. A displacement of the first cosine mode distinguishes
every nonidentity translation. The physical Hilbert space `fixed`
is the closed, proper complex subspace fixed by that single circle.
It contains the unit vacuum. Independent rotations at all sites give
a larger symmetry of the evolution.

## Propagation and phase

The direct product `transport s t` uses the same symplectic transfer
for both harmonics. Its one-site vacuum overlap is 1/‖αᵢ‖. The local
summable deficit bound gives strong continuity in the final time.
Setting F(t) = transport 1 t, the propagator is F(t) F(s)⁻¹.
It is jointly continuous in both positive times and the input vector,
composes exactly, implements the paired Weyl transformations, and
commutes with all the rotations. Its restriction `evolve` is unitary
on `fixed`.

Compression in each harmonic and then at every site proves a scalar
bounded commutant for the ambient Weyl family. Thus any two unitaries
implementing the same transformations differ by one overall phase.
In particular `evolution_phase` relates the exact propagator to direct
transport for every input. The irreducibility assertion concerns the
ambient space. Individual Weyl displacements can leave `fixed`.

## Observables and the ultraviolet test

`GowdyPhysical` restricts measurable events of the squared amplitudes
xᵢ²+yᵢ² to `fixed`. The event operators are self-adjoint projections,
respect intersections, are normalized, and are countably additive in
matrix coefficients. Their squared norms on unit vectors give the
pushforward Born probabilities.

`GowdyPhysicalCriterion` characterizes ambient implementation for any
sequence of real determinant-one transfers acting identically on
the two harmonics. Covariance of the local Weyl operators suffices.
An implementing unitary exists exactly when ∑ᵢ‖βᵢ‖² is finite, and
every such unitary restricts to a unitary on `fixed`. The scaled
Gowdy transfers pass for every pair of positive times. In the raw
variables with any fixed ρ > 0 the test passes only at equal times.
This obstruction concerns the stated representation and ambient Weyl
covariance. The [invariant detector test](GowdyRawObstruction.md) separately
rules out a physical unitary identifying even a specific sequence of
raw radius bits. Other representations remain open.
