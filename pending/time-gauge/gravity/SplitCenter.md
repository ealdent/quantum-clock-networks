# Centered ADM translations

Import `SplitCenter`. The expression `ADM.SplitADM.centered X` uses
the symmetric momentum and the centered first difference of the
symmetric configuration field in each of the three spatial directions.
For a constant torus vector field \(X\), the continuum density is

\[
 \sum_{i,j} p_{ij}\sum_k X^k\,\partial_k q_{ij}.
\]

The hypothesis `ADM.SplitWick.Domain.Spatial.Translation X` says that
each component equals its mean. Its derivatives vanish, and displacement
of the stencil disappears in the continuum interpretation.
`SplitADM.val_centered` proves equality with the original shift density
at each smooth field. `SplitADM.centered_continuum` gives equality of the
two leaf functionals used in `SplitLimit.Tree.fork_congr`. The limiting
sesquilinear forms agree by `ADM.Split.W.centered_form`.

## Finite-grid identity

Write \(h\) for the mesh and \(e_k\) for the periodic unit displacement
in direction \(k\). The convolution coefficients are

\[
 a(y)=\sum_k \frac{\mathrm{avg}(X^k)}{2h}
 \left(\mathbf{1}_{y=e_k}-\mathbf{1}_{y=-e_k}\right).
\]

`ADM.Split.Repeat.center_eval` identifies this convolution with the
centered grid expression on every raw configuration. Opposite arms
carry opposite coefficients, including when they coincide on a very
small grid. The odd-stencil result therefore applies. The transfer lemma
`ADM.Split.Exact.of_eval_left` preserves the full operator and the single
contraction by using the polynomial identity again inside the Poisson
bracket.

Consequently `ADM.Split.Repeat.centered_exact h n Q` proves an exact
commutator with **any** lattice chart \(Q\) at every grid size.
`ADM.Split.W.Safe.with_centered` adds a centered translation on the left
of any safe subtree. The existing flip theorem handles the right side.

The constant-vector condition is essential to the continuum identification
here. This expression omits the derivative-of-shift terms needed for
general vector fields. The finite-grid identity compares the centered
expression to its odd convolution. The original displaced stencil can
have different finite-grid commutators.
