# Position observations of countably many real modes

The single-tower theorems are in `ADM.Gowdy.Position` and the paired
theorems in `ADM.Gowdy.Position₂`. Both are instances of
`Position.Chart`. A chart starts with a unit vector h in complex L²(μ)
which is nonzero μ-almost everywhere. This condition is proved for
the chosen Gaussian and the product of two Gaussians.

The reference law is the product over all frequencies of |h|² μ.
For a tensor word f equal to h outside a finite set S the measured
wave function is the product over i in S of fᵢ(xᵢ)/h(xᵢ). This
formula is independent of the representatives and of the finite
cutoff almost everywhere. Inner products factor into the one-mode
inner products. The resulting linear isometry `observe` extends to
the complete sector. To prove surjectivity, restrict h by indicators
at finitely many sites. Their ratios give all finite-rectangle
indicators. Orthogonality to these implies zero set integral on a
generating π-system, hence on all measurable events. The closed
image has zero orthogonal complement. The unitary is `realization`.

For a state ψ the Born measure is |observe ψ|² times the reference
law. Its total mass is ‖ψ‖². In `evolved_born`, the state is the
reference ket acted on by the strong product implementer. Each
finite rectangular event has the exact product probability at every
cutoff including the observed sites. Continuity of restriction in L²
passes this equality to the limit. Uniqueness of product measures
then gives the full countable product of the individual Born laws.
For the pair, `evolved_pair` identifies each two-coordinate factor
with the product of the two separate one-mode laws.

`observe_rotation` proves that any sequence of planar rotations acts
on the whole paired L² space by inverse coordinate pullback.
`born_rotation` gives forward pushforward of the Born measure. This
statement applies to arbitrarily correlated states. It does not
assume the product-state law. The measurement theorem uses the
chosen representation and unit reference vector. Selecting
gravitational states and identifying which events are physical
requires the residual symmetry and the model-specific mode dynamics.

`GowdyMeasureEvents` transports multiplication by the indicator of
an event to the tensor space. The resulting projections are
self-adjoint, multiply by intersection, give the identity on the
whole space, and are weakly countably additive. Their squared norms
give the Born weights. `project_rotation` is covariance of the
projections themselves. `amplitudes_event` shows that conditioning
on any measurable event in the sequence of squared mode amplitudes
preserves rotation invariance. The projected vector can vanish, so
normalization requires positive event probability.
