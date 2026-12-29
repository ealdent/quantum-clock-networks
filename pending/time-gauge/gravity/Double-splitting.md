# Two independent point splittings on the torus

For a smooth ADM configuration \(z\) and a polynomial wave \(\psi\), put
\(p=(e,d)\) with the **inner** displacement first. Use the lapse \(M\) at
\(e\) and the lapse \(N\) at \(d\). For any smooth lapses, interaction in
the project's `Interaction` class and cosmological constant,
[ADMDoubleSplit.lean](ADMDoubleSplit.lean) proves
\[
  \lim_{p\to0} (H_N(d)H_M(e)\psi)(z)=(H_NH_M\psi)(z),
  \qquad
  \lim_{p\to0} ([H_N(d),H_M(e)]\psi)(z)=i(S(N,M)\psi)(z).
\]
Here both limits are taken jointly through \(e,d\ne0,\ d\ne\pm e\).
`splitProduct_limit` and `splitBracket_limit` impose no ordering or
relative rate. `splitBracket_path` gives the result along any path that
eventually satisfies these restrictions and tends to zero. The two-axis
path in `splitBracket_axes` is one example. Both orders of the product
eventually avoid coincidences modulo all periods by `graphs_free` and
`nonresonant_swap` in [SplitProduct.lean](SplitProduct.lean).

## Where the second action lives

The first split can produce a bilocal atom. With \(p_a\) the variational
gradient of the integral of a local density \(a\), an oriented pair has value
\[
  \sum_j\operatorname{avg}\!\left((p_a)_j\,T_e(A_Mp_b)_j\right),
  \qquad (T_e u)(x)=u(x+e).
\]
The label used in the polynomial calculus is the mean of this expression
and its partner with \(a,b\) exchanged. The fields are evaluated at the
same configuration. [SplitLift.lean](SplitLift.lean) gives the polynomial
rules, while [SplitWide.lean](SplitWide.lean) realizes them as actual
functions on configurations.

[WideAction.lean](WideAction.lean) defines two complex-linear maps.
`firstSplit` lands in the space of functions represented by polynomials
in these enlarged labels. `secondSplit` acts on that space at \(z\) and
agrees with the original split on the local polynomial subspace.
`doubleAction` is their composition. By `secondSplit_overlap` in
[WideOverlap.lean](WideOverlap.lean), the second action agrees across
different choices of \(M,e\) whenever they describe the same function.
The intermediate enlargement is necessary in general. For an explicit
unit-lapse obstruction see [SplitDomainTest.lean](SplitDomainTest.lean).

## Why the restriction excludes three graphs

Write \(W_a(r)\) for the formal adjoint of the linearization of the
density \(a\) applied to a frozen weight \(r\).
[SplitWeight.lean](SplitWeight.lean) and
[SplitBilinear.lean](SplitBilinear.lean) derive the gradient
\[
  D\operatorname{avg}(a\,T_e b)=W_a(T_e b)+W_b(T_{-e}a).
\]
Its derivative has two frozen-weight terms supported on \(y=x\) and
two crossed terms supported on \(y=x\pm e\). This support is proved by
finite iterated commutators with multiplication operators and vanishing
on separated smooth tests in [ShiftedContact.lean](ShiftedContact.lean).
For a polynomial, `wide_disjoint` shows that the actual second variation
on those tests equals the regular mixed part. `second_graph_test` proves
the same after precomposition by the pointwise ADM kinetic symbol.

[GraphZero.lean](GraphZero.lean) rules out a nonzero regular integral row
supported on these graphs, even for the union from two choices of \(e\).
[WideKernel.lean](WideKernel.lean) identifies the unique regular part
modulo these graph contacts. `outer_density` evaluates its contraction at
\((x,x+d)\) with the ADM matrix at \(x+d\). The resulting field is smooth
and periodic. Joint continuity follows from the translated jets and
[OuterField.lean](OuterField.lean), and compression of the labels at zero
recovers the ordinary contact-subtracted action. Antisymmetrizing the
two limits then uses the separately proved unsplit constraint relation.

These are pointwise limits on smooth configurations. They do not give
a Hilbert space operator topology or a self-adjoint extension. At
resonance the definitions choose the continuous regular continuation.
The proof does not give a restriction of the full singular Hessian
there. The scalar test in [SplitResonance.lean](SplitResonance.lean)
detects a genuine displaced contact. The finite coordinate translation
regulator carries no claim of diffeomorphism covariance at fixed
nonzero displacement.
