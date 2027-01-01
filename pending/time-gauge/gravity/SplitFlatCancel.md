# Constant and linear terms at the flat uniform normal

Import `SplitFlatCancel` and use `ADM.Split.FlatPair`. The block at site x is `expand n e x`. All statements hold for every grid index n and every direction `v : Repeat.Raw n`.

For the separate kinetic and potential densities, `kinetic_zero`, `potential_zero`, `kinetic_linear` and `potential_linear` are the unnormalized sums over all sites. The value vanishes at each site in both cases. The kinetic first variation also vanishes separately at each site because the momentum is zero and each term contains two momentum factors.

The curvature proof tracks the actual first variation of every finite expansion via `Repeat.at_line`. A centered difference has zero value on a uniform background, and each translated arm permutes the periodic lattice. Its summed linear term therefore cancels, even when the two arms coincide. Multiplication by a factor with constant background value preserves the cancellation by the product rule. Applying these facts to both stencil radii and the nested differences proves the result for the entire curvature expression. The potential first variation is asserted after summation.

`flat_linear` combines the two identities, including the normalization in `grid n (normal 1)`. The corresponding constant term is `flat_zero` from `SplitFlatPair`. The proof uses the uniform lapse. A spatially varying multiplier can change the summed linear term.
