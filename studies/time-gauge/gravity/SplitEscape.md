# What a narrow energy window retains

Fix a nonzero smooth real lapse \(f\). Let \(A_j\) be the Wick normal on the \(j\)-th grid and \(J\) the dense isometric polynomial inclusion. Write \(s_j=N_j^{27/2}/32\) and \(V=V(f)>0\) as in [the moment theorem](SplitTotal.md).

## A statement about states

Suppose \(x_j\) stays norm bounded and \(y_j\) represents the action in the weak sense
\[
  \langle Ju,y_j\rangle = \langle J A_j u,x_j\rangle
  \qquad\text{for every test polynomial }u.
\]
Allow arbitrary complex centers \(z_j\). If \(\|y_j-z_j x_j\|/s_j\to0\), then **\(x_j\) tends weakly to zero**. This excludes a surviving overlap with even one fixed vector. It allows unit norm and arbitrary drift of the spectral center.

[`normal_escape`](SplitEscape.lean) proves this for the original polynomial action. Its general lemma `weak_zero` applies after rescaling to any symmetric sequence with the same moment limits. [`Finite.gaussian`](SplitCapBase.lean) verifies these assumptions also for the finite-dimensional compressions extended by zero.

## Why all moments matter

Apply the monic variance-\(V\) Hermite polynomials to \(B_j=A_j/s_j\) on a fixed test \(u\). Their recurrence uses only finitely many products at each degree. The [Gram limits](SplitEscapeOrtho.lean) are diagonal, with squared lengths \(k! V^k\|Ju\|^2\). If a subsequence of \(\langle Ju,x_j\rangle\) has a nonzero limit, the graph equation bounds \(z_j/s_j\) on a further subsequence. The [same recurrence](SplitEscapeRecursion.lean) gives limiting overlaps proportional to evaluations at the limiting center.

A [finite Bessel bound](SplitBessel.lean) forces the partial sums of the squared normalized evaluations to stay bounded. The [Hermite estimate](SplitHermite.md) contradicts that bound at every complex center. Density and the input bound extend the result from tests to the whole Hilbert space.

## Resolvents

For a fixed vector \(g\), let \(b_j=\operatorname{Im} z_j\ne0\) with \(b_j/s_j\to0\). Suppose \(y_j-z_jx_j=b_jg\) and \(\operatorname{Im}\langle x_j,y_j\rangle=0\). The [imaginary part identity](SplitEscapeResolvent.lean) gives
\[
\|x_j\|^2\le|\langle x_j,g\rangle|.
\]
First this bounds \(\|x_j\|\) by \(\|g\|\). Then weak escape makes the right-hand side vanish. Thus the width-scaled resolvent applied to \(g\) converges in norm to zero wherever these solutions exist. This neither constructs an uncompressed self-adjoint extension nor rules out distributional physical states or a different inner product.
