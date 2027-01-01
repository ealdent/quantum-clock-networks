# Radical of the longitudinal shift bracket

Import `SplitAxialKernel` and open `ADM.Split.AxialLie`. Assume an identity metric and spatially constant nonzero projected longitudinal momentum \(P^{00}=c\). Both shifts are longitudinal and their sampled coefficients \(U,V\) depend only on coordinate zero.

Let \(D\) be the centered radius-one derivative, \(T\) the eight-cell longitudinal translation, and \(F=(T^{-1}-T)U\). Theorem `bracket_pairing` rewrites the actual grid Poisson bracket as

\[
\{D_{\mathrm{shift}}[u],D_{\mathrm{shift}}[v]\}
=2c\,\operatorname{mean}\big((DV)(DF)\big).
\]

The smooth extension of \(F\) is an admissible test. Vanishing against every test forces \(DF=0\), so \(F\) has period two. It then has period sixteen and lies in the kernel of \(T^{-1}-T\). Since that operator is skew-adjoint and \(F\) belongs to its range, the mean of \(F^2\) vanishes. Thus \(F=0\).

* `radical_period` characterizes the radical on every grid by invariance of \(U\) under sixteen-cell translation.
* `radical` reduces this condition to constant samples on odd grids. `radical_longitudinal` gives the same answer when tests are restricted to smooth functions of coordinate zero.
* `shell_radical` gives the result on every odd cutoff grid for the axial family with \(tp\ne0\), together with the simultaneous vanishing of the two normal prescriptions and all nodal spatial constraints.

This classifies the longitudinal block on the stated finite-grid data. Constancy is a condition on samples. The selecting test may depend on the grid. The proof makes no claim about the kernel of the complete constraint matrix or about the continuum rank.
