# A single nonzero lapse excludes positive eigenfunctionals on the full test space

[WeightHalf.lean](WeightHalf.lean) proves `ADM.Quantum.positive_eigen_zero`. Fix any nonzero smooth real lapse \(N\), including a lapse of zero mean or changing sign. Fix any allowed scalar interaction \(u\), cosmological constant \(\Lambda\), and \(c\in\mathbb C\). Let \(\ell\) be complex linear on the full polynomial wave domain. If \(\ell\) takes real nonnegative values on squares of real tests and

\[
 \ell(H_{u,\Lambda}[N]p)=c\,\ell(p)
\]

for every test \(p\), then \(\ell=0\). No shift equation, normalization, continuity, or choice of measure is imposed. The restriction to \(c=0\) is `positive_normal_zero`.

## The test

Write \(v=\sqrt{\det q}\), \(B_f=I[f\sqrt v]\), and \(K_N\) for the negative mixed Hessian in the existing contact-subtracted ordering. The variation of \(B_f\) is the volume variation weighted by \(f/(2\sqrt v)\). The trace contraction of the two volume variations contributes \(-3v/8\). [WeightHalfSymbol.lean](WeightHalfSymbol.lean) therefore gives

\[
 \Gamma_N(B_f,B_g)=-\frac{3}{32}\operatorname{avg}(Nfg),\qquad
 K_N(B_f B_g)=\frac{3}{16}\operatorname{avg}(Nfg)\,\mathbf 1 .
\]

Choosing \(f=1,g=N\) leaves a strictly positive constant since \(N\) is smooth and nonzero somewhere. In particular this test still works when the pairing of two unsmeared half-densities vanishes.

## Why the domain matters

[WeightEigen.lean](WeightEigen.lean) shows that square positivity and the single eigen-equation force \(\ell(K_Np)=0\) separately. Thus any test subalgebra carrying that equation and containing the displayed product forces \(\ell(\mathbf 1)=0\). Square positivity then forces all values to vanish. [WeightHalfRestricted.lean](WeightHalfRestricted.lean) proves this for any allowed presentation of that product and any pair of smearings with nonzero overlap. Containing both generators suffices. On the full wave domain, positivity on real squares gives positivity on complex modulus squares by taking the sum of the squares of real and imaginary parts.

This obstruction depends on the kinetic rule and the admissible tests. It does not exclude positive eigenfunctionals on smaller test spaces that omit these products, or classify nonpositive algebraic solutions.
