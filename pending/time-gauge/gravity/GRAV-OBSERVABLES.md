# Which operations act on stationary physical states?

Use the critical profile, half-density lapse, finite test algebra and fixed frame of [GravStationary](GravStationary.md). Write \(\Omega:\mathcal T\to\mathbb C[T][\theta]\) for the exact linear quotient. A physical operation on this algebraic quotient must give the same class for any two representatives of the input class.

## Finite operations

Allow the identity, every multiplication by a test, every normal and spatial constraint, and their finite sums, scalar multiples and compositions. The individual factors need not preserve the constraint span. Nested commutators are included. Among the resulting operators, those which preserve the span induce **precisely**
\[
  F(T,\theta)\longmapsto q(\theta)\,F(T,\theta),\qquad q\in\mathbb C[\theta].
\]
The result holds algebraically, with no inner product or prior on the physical labels.

At a fixed real gravitational value \(w\), the surface map replaces a test by a scalar cylinder polynomial \(p\). The physical map then takes its centered Gaussian expectation \(W(p)\), a polynomial in its variance \(T\). On the surface, normal outputs vanish and spatial derivatives act as derivations. Move every spatial derivative to the preceding coefficient using \(W(D_X(bp))=0\). Thus the final expectation has form \(W(cp)\), for one coefficient \(c\) depending on the operator and \(w\). Requiring only the original spatial images to be killed now gives \(W((D_X c)p)=0\) on every cylinder. At variance one, testing with the conjugate and using definiteness gives \(D_X c=0\). The half-density invariance theorem forces \(c\) to be a constant cylinder. Evaluating the output on the seed at \(T=0\) identifies its polynomial dependence on \(w\). Conversely, powers of the gravitational insertion give every such polynomial.

[GravFinite](GravFinite.lean) defines the operations and proves the rearrangement. [GravFiniteWard](GravFiniteWard.lean) proves the fixed-profile result. [GravFiniteAction](GravFiniteAction.lean) gives the global action, the descent criterion and the converse.

## Weak limits of physical operations

Use the product exponential completion of [GravJoint](GravJoint.md). Take an arbitrary net of individually descended operations. Assume that for every polynomial input \(p\), its images tend weakly to a Hilbert vector \(V p\), testing against **every** Hilbert vector. There is a single \(g\in L^2(\mu_\theta)\) such that
\[
 (V p)(t)(w)=g(w)p(t,w)
\]
almost everywhere for each \(p\). No uniform operator bound is assumed. In particular, a unitary so obtained would preserve every joint position probability.

For each fixed \(p\), pair the outputs on \(1,p\). The pair lies in the weak closure of a linear subspace, hence the norm closure by double orthogonal complement. This gives a single sequence of gravitational polynomials approximating both outputs in norm. In the two nested \(L^2\) spaces, almost-everywhere subsequences preserve products and the independence of the seed output from \(t\). The argument uses neither a topology on the original representatives nor an interchange of the limit with an unbounded observable.

[GravFiniteClosure](GravFiniteClosure.lean) and [GravFiniteLimit](GravFiniteLimit.lean) contain this proof. [GravFiniteRead](GravFiniteRead.lean) explicitly excludes the variance detector, the divergence-corrected metric generator, and each nonzero dilation from these limits.

## A larger algebra

[GravReading](GravReading.lean) lifts the variance operator through the exact polynomial section. Metric scaling already induces \((3/2)T\partial_T\) and fixes \(\theta\). The correction for the chosen prior leads to the self-adjoint operator and moving sharp readings in [GravJointRate](GravJointRate.md). These are additional operations. The preceding theorem constrains a specified algebra and limit procedure. It gives no classification of arbitrary maps preserving the constraint span, of limiting insertions which fail to descend at finite stages, or of a different quantization.
