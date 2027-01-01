# Spatial metric and index raising on the history space

The input is any gauge and moving atlas segment with positive window size T.
For each slice t and location x, `Family.spatial` restricts the given spacetime
metric operator to horizontal vectors. `spatialAt_eq` identifies the real
matrix for parameter d with the atlas three-metric at time cut(T,t+d).
The lapse and shift terms vanish on these tangents, including for nonzero shift.

`spatialValues` selects d = index(T,r) at history argument r. The selected
matrices are positive definite at every r. For |t| ≤ T/2 the time sampled is
exactly cut(T,r+t). The identities of matrix multiplication hold for the
extended clipped family at all t. Inversion is continuous since every
determinant is positive. The compact range of d supplies a common bound on
each inverse entry for fixed t and x.

`raisedSpatial` multiplies by this pointwise inverse. `spatialAt_up` verifies
that it raises indices with the same three-metric as the hypersurface
deformation law. Restricting the inverse four-metric to spatial indices
would in general produce an extra shift term. The bounded multiplication
representation preserves products and sums, giving two-sided matrix
inversion on the full history Hilbert space. Both matrices are Hermitian.

`spatial_representation` supplies a single matrix field, both multiplier
identities almost everywhere for every input, and strict positivity on
each nonzero real vector. These identities precede compression. They do
not assume that inversion survives projection onto positive frequencies.
