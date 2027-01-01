# The spatial obstruction on the actual three-normal defect

Write \(H'_N\) for the ADM generator smeared with the local half-lapse
\(N v^{-1/2}\). Take the constant wave \(1\) and define
\[
 \Delta(N,M;h)=[H'_N,H'_M]H'_h 1.
\]

**Every positive realization with symmetric spatial generators on the
defect span sends all these waves to zero.** This conclusion is uniform
in the interaction and cosmological constant. It does not assume that
normal generators are symmetric, that they preserve null vectors or
that they act on the chosen subspace. It does not use a Hilbert
completion or continuity of the realization.

## Precise statements

All names are in ADM.Quantum.Half.

* Theorem defect_null in HalfWard takes a submodule \(W\) containing
  every defect, a complex linear realization \(J\) on the wave space,
  and the symmetry of \(D_X\) in the resulting inner product between
  elements of \(W\). It concludes \(J\Delta(f,k;h)=0\). The domain
  \(W\) need not be stable under either kind of generator.
* Theorem defect_pairs in HalfWardSpan only tests spatial symmetry
  between individual three-normal defects. It places the entire
  defectSpan in the kernel of \(J\).
* Theorem D_defectSpan proves that this span is invariant under \(D_X\).
  Theorem only_zero_on_defects permits \(J\) to be defined solely on
  the span. Spatial symmetry of the restriction defectShift forces
  \(J=0\). The proof extends the linear map algebraically and uses only
  its values on the invariant span.

This rules out retaining a **nonzero image** of these particular
commutators under the stated spatial symmetry. It leaves open a
nonzero realization of other vectors and a possible action of the
commutator on other inputs. No assertion about the value of an
individual defect before quotienting is needed here.

## How the proof works

Set \(F(f,h)=\Delta(1,f;h)\). The exact drag-product identities in
HalfContact give
\[
 \Delta(f,k;h)=F(k,fh)-F(f,kh),\qquad
 S(f,k,h)=F(fk,h)-F(f,kh)-F(k,fh).
\]
Here \(S\) is an inverse-metric contraction of two gradients. With
\(C=v^{-1/2}\mathcal E\) the local coefficient from HalfDefect, write
\[
 B_{ij}(h)=\operatorname{avg}(h\,v^{-1}b^{ij}C).
\]
The average denotes a wave evaluated at each configuration.

1. **Recover every tensor component.** In HalfWardEntry, the coordinate
   sine and cosine in each gradient slot recover \(B_{ij}(h)\) from
   four terms of the form \(S\). The proof uses only membership in the
   linear subspace. It never assumes arbitrary field multiplication
   preserves the domain.
2. **Eliminate the second response.** Differentiating the inverse
   metric gives its two contravariant index terms. Combining the
   reciprocal and half-lapse transport weights gives exterior weight
   \(3/2\). Applying the actual local mixed bracket to the constant
   wave gives D_entry. The symmetric two-index Ward theorem then
   proves \(JB_{ij}(h)=0\), so \(JS(f,k,h)=0\). Thus \(JF\) obeys a
   product rule in the first argument.
3. **Recover the first response exactly.** Put
   \(A_i(h)=F(\sin x_i,h\cos x_i)-F(\cos x_i,h\sin x_i)\).
   In HalfWardCurrent, first_expansion is an equality of the original
   waves
   \[
    F(f,h)=\sum_i\left[A_i(h\,\partial_i f)
       +\frac12\sum_j B_{ji}(h\,\partial_j\partial_i f)\right].
   \]
   The second derivative comes from the divergence of the
   field-dependent shift. It only drops out after applying \(J\).
4. **Derive the vector transformation.** In HalfWardFirst the mixed
   bracket acts on all three normal insertions. Write
   \(R_X h=X\cdot\partial h+\tfrac32 h\,\mathrm{div}X\). The product
   rule after \(J\) yields
   \[
    JD_X F(f,h)=iJ\left[F(X\cdot\partial f,h)+F(f,R_Xh)\right].
   \]
   The coordinate sine and cosine now give
   \[
    JD_X A_i(h)=iJ\left[A_i(R_Xh)+
      \sum_k A_k(h\,\partial_k X^i)\right].
   \]
   This is precisely the hypothesis of VectorWard.vanish_mod. Each
   \(JA_i\) vanishes, followed by \(JF\) and \(J\Delta\).

## Lean interface

The import chain is HalfWardEntry, HalfWardCurrent, HalfWardFirst,
HalfWard and HalfWardSpan. The middle calculation uses TensorWard and
VectorWard. The direct call is
`defect_null u Λ hm J hd f k h`, with
`hm : ∀ f k h, defect u Λ f k h ∈ W` and
`hd : ∀ X, DensityCov.SymmetricOn W J (D X)`.

## This span really is nonzero

For any constant scalar at which \(B=2\Lambda+u\) is a nonzero
constant \(b_*\), evaluate the commutator at that scalar and the
identity metric. [HalfWitness](HalfWitness.lean) proves
\[
 \Delta(1,f;f)(q_{\rm flat},\phi_*)=
       -\frac{b_*}{2}\,I[|\nabla f|^2].
\]
The normalized torus average on the right is strictly positive when
the gradient is nonzero anywhere. The factor \(1/2\) comes from
integrating the divergence term of the half-density transport.
All curvature and scalar-gradient terms in the potential were kept
until evaluation. The shift already contains the local inverse
metric and inverse volume. See [HalfDefect](HalfDefect.lean) for
the order of operations.

[HalfLoss](HalfLoss.lean) combines this with the symmetry obstruction.
Even restricted to the [half-density test algebra](HALF.md), the two
orderings give distinct waves before projection and identical vectors
in **every** positive realization symmetric for the spatial generators.
No such realization is injective. This argument does not assume
Gaussianity, a scalar product arising from configuration sampling, or
a normal generator acting on the completion.
