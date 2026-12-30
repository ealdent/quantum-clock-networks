# Half-integral dilation weights in the ADM label algebra

The configuration consists of a smooth positive metric and a real scalar on the spatial three-torus. Write \(I[a]\) for the normalized spatial integral of a local label and \(E\) for the derivative along \(\delta q=q,\ \delta\phi=0\).

[WeightLabelsBase.lean](WeightLabelsBase.lean) defines `Eigen a c` by \(E I[a]=c I[a]\) on every configuration. An odd label has a witness \(c\in\mathbb Z+\tfrac12\). This predicate is unchanged by adding an integrated divergence. The witness is nonzero by `Odd.nonzero`. The zero functional can have any weight.

[WeightLabelsOps.lean](WeightLabelsOps.lean) proves three closure rules.

* The kinetic contraction sends \(c,d\) to \(c+d-3/2\) for every smooth lapse. This follows from the integrated derivative of the inverse DeWitt and scalar kinetic terms in [HJRelations.lean](HJRelations.lean).
* Each prescribed spatial vector field preserves the weight.
* The field-dependent shift from the bracket of two normal constraints lowers it by one. Differentiation of the inverse metric in [ADMScale.lean](ADMScale.lean) accounts for this term.

For the two shifts, `Eigen.direction` uses symmetry of the Hessian. If \(DE\cdot X-DX\cdot E=wX\), the real directional derivatives obey \([E,X]=-wX\). Each closure rule preserves \(\mathbb Z+\tfrac12\).

[WeightLabels.lean](WeightLabels.lean) proves the two-term identity in the **local algebra itself**, before integration,

\[
 U_{u,\Lambda,N}=U_{0,0,N}+Nv\,(u(\phi)+2\Lambda).
\]

The first term includes scalar gradients and scalar curvature, with weight \(1/2\). The second has weight \(3/2\). Indeed the scalar variation along metric dilation vanishes, so at every configuration the factor \(u(\phi)+2\Lambda\) can be frozen in the smearing for the volume variation. Only the supplied interaction chain rule is needed. No sign restrictions on the lapse, potential, or cosmological constant enter the proof.

The intended polynomial algebra uses **products of the integrated labels**. A product can have zero total weight. These results concern the individual labels and the actions generating new labels. They leave descent of a constant-term functional through polynomial relations and the choice of a physical inner product to separate arguments.
