# Spatial symmetry for vector and higher tensor transitions

Let \(J\) map a complex wave space linearly into an inner product
space. For each smooth torus scalar \(f\), suppose the label \(T_i(f)\)
is real-linear in \(f\) and obeys
\[
 JD_X T_i(f)=iJ\left(T_i(X\cdot\partial f+w f\,\mathrm{div}X)
   +\sum_k T_k(f\,\partial_k X^i)\right).
\]
Here \(w\) is the external test weight. The spatial operators are
symmetric between label vectors in the inner product pulled back by
\(J\). No normal symmetry, normal constraint, invariant seed, independent
descent property, boundedness or completeness assumption enters.

## Conclusions

* In ADM.Quantum.VectorWard, the theorem vanish_mod gives
  \(JT_i(f)=0\) for **every real weight**, including \(3/2\).
* For any finite rank \(n\), replace the index by
  \(I:\mathrm{Fin}(n)\to\mathrm{Fin}(3)\) and the correction by
  \[
     \sum_{t,k} T_{I[t\leftarrow k]}(f\,\partial_k X^{I(t)}).
  \]
  The theorem rank_mod gives \(JT_I(f)=0\) for \(w>1\), including
  rank zero. For rank at least one, rank_positive needs only \(w>0\).
  No permutation symmetry between tensor slots is used.
* The corresponding theorems vanish and rank accept the transformation
  law before applying \(J\). The proofs only use symmetry for the same
  component at two different smearings.
* The more general by_axis test rules out any component for which
  \(w+\#\{t:I(t)=k\}\) lies outside \(\{0,1/2,1\}\) for some \(k\).

The application to a commutator requires proving the displayed response
for the particular labels it generates. A transformation mixing other
terms first requires control of those terms in the realization.

## Argument

For shifts \(h(x_k)\partial_k\), each matching index increases the
effective scalar weight by one. This follows by differentiating the
single nonzero component of the shift. Its derivative in any transverse
direction vanishes. The real part of the inner product then satisfies
the scalar one-axis identity of TensorWardAxis. The test coefficients
may depend on all three coordinates.

Positive vector weights use the parallel axis, and negative vector
weights use a transverse one. At zero weight each fixed component
has **two** transverse axes on which it behaves as an ordinary scalar
even for shifts of arbitrary amplitude. A sine and cosine pair on the
first axis expresses any test as a difference of two scalar responses.
The probes are constant along the other axis, so their pairings with
every test vanish by the second transverse identity. Consequently all
self-pairings vanish. Positivity in the target gives the vector result.

## Lean entry points

Import VectorWard, which imports VectorWardRank and VectorWardBase.
`vanish_mod w T D J ha hc hd hr i f` and
`rank_mod w hw T D J ha hc hd hr I f` use additivity, real scaling,
spatial symmetry and covariance in that order. The latter requires
`hw : 1 < w`. For nonempty tensors use
`rank_positive w T D J ha hc hd hr hw t I f` with `hw : 0 < w` and
`t : Fin n`.
