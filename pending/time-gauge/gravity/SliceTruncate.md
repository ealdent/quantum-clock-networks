# Spatial truncation for integrable local readings

`SliceTruncate` imports `SliceContactBound`. All declarations are in
`ADM.Slice`. Let F and G be Bochner integrable in a complete real normed
algebra. Assume `ContactSets ν μ G F m`, so for almost every y the
exceptional set of x has μ-measure at most m. Only μ must be finite.

If \(\|F\|\le B\) almost everywhere with \(B\ge0\), then
`ContactSets.bounded hc hf hg hB hb` gives
\[
  \left\|\left[\int F\,d\mu,\int G\,d\nu\right]\right\|
  \le 2 B m \int\|G\|\,d\nu.
\]
`contact_one_bounded` first pulls the commutator with G(y) inside the
integral over x. It is zero outside the exceptional set, and inside its
norm is at most \(2B\|G(y)\|\). A second Bochner integral inequality
finishes the proof. No joint measurability of the exceptional sets
or interchange of integrations is required.

For general F use `boundedPart F n`, which keeps F at points where
\(\|F\|\le n\) and gives zero elsewhere. The same exceptional sets still
work by `contact_part hc n`. The direct estimate
`hc.truncate hf hg n` has right side \(2nm\|G\|_1\).
`boundedPart_integrable` uses a null-measurable level set, which avoids
any requirement that the original representative be everywhere measurable.
`boundedPart_integral hf` proves convergence of the integrals in norm by
dominated convergence. `commute_of_boundedPart hf hc` then gives
commutation of the full mean with a fixed element if each truncated mean
commutes with it.

The order of operations matters. Use the contact estimate at fixed n,
establish the commutation identity, then pass that identity to the
limit. The numerical estimate itself grows linearly with n.
