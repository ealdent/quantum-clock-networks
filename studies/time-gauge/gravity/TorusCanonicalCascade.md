# Reusing one physical state for an ordered record

Import `TorusCanonicalCascade`. The namespace is
`ADM.Quantum.Osgood.Quadratic.Canonical.Cascade`.

For a finite alphabet and bounded Kraus operators on the translation-neutral
Hilbert space, assume only \(\sum_i A_i^*A_i=1\). For a record \(r\) of length \(n\),
\[
W_r=A_{r_{n-1}}\cdots A_{r_0},\qquad E_r=W_r^*W_r.
\]
The empty product is the identity. The joint probability on a unit vector
\(y\) is \(\|W_r y\|^2\). The proof of `total` sums over all later outcomes
before summing the first. No commutation, independence or fresh input copies
are assumed. `povm` reindexes by `index` to use `Pair.Sample.IsPOVM`.
`W_supported` preserves common wave support. For `effect_supported` and
`event_supported` the same support is required of the Kraus adjoints as well.

Let \(\sum_i|z_i|^2=1\) and
\(d^2=\sum_i\|A_i y-z_i y\|^2\). Then `variation_energy` gives
\[
\sum_r\left|\Pr_y(r)-\prod_{j<n}|z_{r_j}|^2\right|\le 2nd.
\]
The first-step vectors \((A_i y)_i\) and \((z_i y)_i\) have unit total
squared norm. Applying all later Kraus products preserves that norm and
the distance between the two families. Cauchy–Schwarz bounds the difference
of the squared-norm laws by \(2d\). The ideal first step leaves only the
shorter-record error weighted by \(|z_i|^2\), so induction gives the result.

For any predicate on the ordered outcomes, `event_energy` bounds the
difference between its physical probability and `Trials.risk` by \(nd\).
This uses cancellation against the complementary event. With a common
per-letter residual bound δ, `variation` and `event_bound` also give the
simpler bounds \(2n|\iota|\delta\) and \(n|\iota|\delta\). All formulas
hold for zero trials. The estimates control the unconditional record law.
They give no uniform guarantee on the normalized state after a rare record.
