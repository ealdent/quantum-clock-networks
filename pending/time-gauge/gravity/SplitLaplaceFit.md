# Support of the edge Laplacian normal

Import `SplitLaplaceFit` against the edge-enabled compiler and
`SplitLaplaceBase`. In `ADM.Split.Laplace`, `fit_step` keeps both
terms of each one-sided difference, including the central sample.
`fit_second` checks the two one-sided steps for equal axes and reuses
the original centered stencil for unequal axes.

`fit_with` proves the normal support condition for any second
derivative replacement satisfying the same local support predicate.
`fit_edge` specializes this to the nearest-neighbor expression
when 20 ≤ n. The two safety results `cc` and `dc` apply to the
regulated normal-normal and shift-normal forks. Their continuum
identifications require separate classical identities.
