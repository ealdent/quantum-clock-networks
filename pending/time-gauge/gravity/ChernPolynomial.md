# Polynomial image of the Chern–Simons characters

For a test wave \(p\), the value of the character \(\chi_t(p)\) is a polynomial in the real parameter \(t\), with complex coefficients. In [ChernPolynomialBase.lean](ChernPolynomialBase.lean), `polynomial : Test →ₗ[ℂ] ℂ[X]` is defined by

\[
(\operatorname{polynomial}p)(t)=\chi_t(p)\qquad(t\in\mathbb R).
\]

Substitution in any pair of real and imaginary polynomial presentations supplies a representative. Equality on the real axis implies equality of complex polynomials, so the map is independent of all presentation choices. The seed maps to one. Multiplication by the integrated Chern–Simons label maps to multiplication by \(X\). These facts imply surjectivity by induction on polynomials. Multiplication by any base label maps to zero.

[ChernPolynomial.lean](ChernPolynomial.lean) verifies the product and conjugation rules. Pointwise complex conjugation acts by conjugating the coefficients and fixing \(X\). All restricted normal, tangential, and metric-dependent shift operators map into the kernel. This follows from the [character constraint identities](ChernSolution.lean) for every real parameter. The kernel consists exactly of the test waves killed by every member of this character family.

[ChernPolynomialSection.lean](ChernPolynomialSection.lean) identifies the vector-space quotient with \(\mathbb C[X]\) and constructs a linear multiplicative, conjugation-preserving section. It represents a polynomial \(P\) by the actual test wave \(z\mapsto P(S(z))\), where \(S\) is the integrated Chern–Simons label.

The result is algebraic. It does not identify the common character kernel with the span of constraint images, classify all positive solutions, or choose a measure for Hilbert completion.
