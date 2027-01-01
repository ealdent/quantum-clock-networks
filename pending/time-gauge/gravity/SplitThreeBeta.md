# Independent beta shift versus the commutator of two normals

Import `SplitThreeBeta`. Results live in `ADM.Split.Three`, with support and symbol lemmas in `BetaTest`. They use the original uncompressed Wick operators on the polynomial core. Write H(f) for the cutoff normal, B for the independently discretized `betaShift 1 c`, and [X,Y]ᴰ for `Repeat.act X Y = −i(XY−YX)`. The lapse c is cos(x₀), h is the grid spacing, M is the site count, and λ = (sin h / h)².

For the test T(X) = vacuum of [shiftTrace, ·]ᴰ iterated 22 times on X, Lean proves at every regulator index j

* `vacuum_beta` gives T([H(c),B]ᴰ) = 0.
* `betaError` is [H(1),H(c)]ᴰ − B. Its matrix element between any fixed polynomial states tends to zero by `beta_error_entries`. The existing `W.metric_response` also compares the two prescriptions after any fixed sequence of linear commutators.
* `betaResponse` is [H(c),betaError]ᴰ. `vacuum_beta_gap` shows that subtracting B leaves the whole signal. `beta_response_value` and `beta_response_bottom` identify it as −22! · 3 M λ, with real part tending to −∞.
* `beta_amplified` and `beta_no_limit` exhibit a fixed pair of trace excitations with orders summing to 22 and unbounded response on a cofinal subsequence. Consequently this response has no limit as a form on the common polynomial core.

The divided Leibniz rule leaves only trace degrees (7,15) and (8,14). The degree-15 shift coefficient is −2 (sin h/h) times the cosine-smeared longitudinal momentum. The transverse metric commutes with it and the degree-7 kinetic commutator has zero vacuum value. For degree 14 the exact classical coefficient vanishes on every raw configuration supported at one site. Its momentum must occur there, and all metric samples that could contribute at that order are displaced by ±1, +8 or +8±1 grid steps. The proof uses the actual finite difference of the entire field-dependent expression. A local Wick vacuum commutator sees only the restriction to its own site, which removes the remaining degree-8 kinetic test.

The zero result concerns this particular test. It does not prove that [H(c),B]ᴰ vanishes as an operator or that it converges in other matrix elements. The obstruction concerns taking another nonlinear commutator after replacing the first commutator by its independently discretized form limit.
