# Gaussian analytic vectors for a unitary group

For a strongly continuous unitary group \(U\) on a complex Hilbert space and any \(x\), `ADM.Slice.GroupLaw.heat` is the unnormalized integral
\[
F_\sigma(z)=\int_{\mathbb R}e^{-((t+iz)/\sigma)^2}\,U(t)x\,dt,\qquad \sigma>0 .
\]

`SliceHeatIntegral` proves `heat_integrable` for every complex \(z\). The identity
\[
\operatorname{Re}(-(t+iz)^2)=|z|^2-\tfrac12(t-2\operatorname{Im} z)^2-\tfrac12 t^2
\]
bounds the kernel on any ball \(|z|\le M\) by \(e^{M^2/\sigma^2}e^{-t^2/(2\sigma^2)}\). The derivative adds a factor of norm at most \(2(|t|+M)/\sigma^2\). These integrable envelopes justify the complex Bochner derivative in `heat_hasDerivAt` and hence `heat_diff`. All theorem names are in `ADM.Slice.GroupLaw`.

`heat_shift` gives \(F_\sigma(z+is)=U(s)F_\sigma(z)\) by real translation of the integration variable. In particular the orbit through \(F_\sigma(0)\) extends to an entire function. `heat_zero` gives \(F_\sigma(0)=\sigma\int e^{-t^2}U(\sigma t)x\,dt\). These facts require no spectral lower bound or differentiability of the initial vector. Positivity-dependent contraction and the normalized small-width limit are separate steps.
