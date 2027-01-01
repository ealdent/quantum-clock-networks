# First variation of the local curvature density

Import `TorusStaticRic` and use `ADM.Quantum.TorusStaticRic`.
For a spatially constant admissible metric with inverse $b$ and volume density $v$,
`variation_hessian` gives

$$
\delta(v R)[X]
= v\sum_{i,j,k,l} (b^{ik} b^{jl} - b^{ij} b^{kl})\,\partial_i\partial_j X_{kl}.
$$

`variation_jet hX hq hz` differentiates the actual field along a locally affine metric path.
The corresponding pointwise derivative is `(variation_jet hX hq hz).base.pointwise x`.
`variation_of_matJet` also allows non-affine metric paths with the specified jet.
The scalar coordinate can vary freely.

`variationLinear` is real linear on all periodic tensors. Symmetry of $X$ is used in the path theorem.
`variation_divergence` and torus Stokes give `avg_variation`.
For absolute inverse entries and volume at most 2, `variation_estimate` gives the mean-square
bound with $C = 81 \cdot 16^2 = 20736$. This constant is uniform and unoptimized.
No trace, divergence, Fourier support, or isotropy condition is required.

The [project verifier](../verify.py) includes these modules. The incremental Lean 4.24.0 checks used `--trust=0 -DwarningAsError=true` and reported only `propext`, `Classical.choice` and `Quot.sound`. See the [combined Hessian argument](TorusStatic.md).
