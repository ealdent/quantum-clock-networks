# Gaussian approximation on the energy domain

Import `SliceMollify` in `ADM.Slice.GroupLaw`. For a strongly continuous unitary group `hu : GroupLaw U` on a complete complex Hilbert space the construction uses
\[
M_\sigma x=\int_{\mathbb R}e^{-t^2}U(\sigma t)x\,dt .
\]

`hu.mollifyCLM σ` is a bounded linear map with norm at most \(\sqrt{\pi}\). The estimate follows directly from unitarity. The group law gives `hu.mollify_commute`. Composing the strong derivative at zero with this bounded map proves `hu.energy_smooth` for every vector in the strong generator domain and every real width. No operator-norm differentiability of the group is required.

`hu.mollify_tendsto x` gives \(M_\sigma x\to\sqrt{\pi}\,x\) as \(\sigma\downarrow0\) for every Hilbert vector, by dominated convergence. For domain vectors `hu.smooth x σ` has value \(M_\sigma x\) and energy \(M_\sigma Hx\). The normalized vector `hu.normalizedSmooth x σ` uses the same scalar \(1/\|M_\sigma x\|\) on both components, with zero at a vanishing denominator.

For `hx : ‖x.val‖ = 1`, `hu.normalizedSmooth_unit hx` excludes that case eventually. `hu.normalizedSmooth_graph hx` gives strong convergence of the pair to \((x,Hx)\). `hu.normalizedSmooth_mean hx` and `hu.normalizedSmooth_spread hx` give convergence of the mean energy and the standard deviation. The latter uses the norm of the centered energy vector and requires only the domain of \(H\).

These statements hold independently of the sign of the generator. Analytic continuation and positive-energy estimates are separate steps.
