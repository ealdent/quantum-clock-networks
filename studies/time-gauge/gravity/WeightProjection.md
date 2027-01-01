# Projection onto the zero-weight labels

[WeightProjectionBase.lean](WeightProjectionBase.lean) calls an integrated dilation eigenlabel active if it admits a nonzero weight. At a configuration \(z\), the projection sends an active label to zero and evaluates every other label at \(z\). An eigenlabel of weight zero is always evaluated faithfully, because if it also admits a nonzero weight its integral vanishes identically.

**Why relations survive.** Suppose a polynomial of integrated eigenlabels is zero on every admissible metric and scalar. By locality, the single-slot insertion of any strictly positive power of metric dilation is again zero. This is the `powers_vanish` theorem of [WeightOrigin.lean](WeightOrigin.lean).

[WeightProjectionCount.lean](WeightProjectionCount.lean) inserts the counted value of each atom, equal to its integral when active and zero otherwise. For the finite elimination argument the auxiliary weight is its nonzero dilation eigenvalue when active, and one otherwise. Every positive power of this auxiliary weight times the counted value equals insertion of the corresponding power of dilation. Eliminating the finitely many auxiliary weights therefore proves that counting active factors preserves all polynomial relations.

[WeightProjection.lean](WeightProjection.lean) holds the inactive atoms fixed and multiplies each active atom by \(X\). Counting factors acts on this polynomial as \(X\,d/dX\). At any fixed configuration the polynomials arising from relations vanish at one. Their class is closed under \(X\,d/dX-i\) for every natural number \(i\). This removes the coefficient of degree \(i\), and induction on the finite support forces every coefficient to vanish. Evaluation at zero proves `projection_eq` for arbitrary pairs of presentations.

The restriction is on individual eigenlabels. A product of opposite nonzero weights has total weight zero and still projects to zero. No assumption that the projected assignment itself arises from a smooth metric is used.
