# Polynomial Poisson rules on the full lattice

Import `SplitSemiClass` and open `ADM.Split.Semi`. For fixed `n`, `Smooth p` means
that a finite real chart polynomial evaluates to `p` on every configuration.
This class includes arbitrary raw-coordinate letters and all compiled grid
expressions. `Smooth.tree n t` covers every finite nested Poisson tree.

The coordinate derivatives are the ordinary real derivatives in
`SplitLimit.coord`. The chart representation gives their existence by
differentiating each finite word. The resulting sum and product rules need
polynomial hypotheses only on the terms being expanded. Antisymmetry and
brackets with constants hold for arbitrary functions. All identities are
function equalities before imposing equations of motion or constraints.

In particular `poisson_letter a b` gives the constant function with value
`symp n a b`, including the factor `count n` in the coordinate–momentum
bracket. `Smooth.poisson` uses the exact chart identity `eval_bracket`.
These are classical, finite-grid identities. The quantum correspondence
and any limit in the grid spacing or Planck parameter require separate proofs.
