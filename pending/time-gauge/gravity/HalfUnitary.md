# Smooth lapse evolution in the Gaussian half-density quotient

Import `HalfUnitary` and open `ADM.Quantum.HalfFock`. Write
\(B(f,g)=\mathrm{avg}(fg)\), \(q(f)=B(f,f)\), \(X_f(h)=B(f,h)\),
\(J=\mathtt{embed}\), and \(\Omega=J1\).
The lapse group is the additive group of smooth real torus fields. The
type `Lapse` carries the norm \(\sqrt{q(f)}\) and `profile` identifies it
linearly with the smooth fields. Strong continuity holds for that norm,
including along every smooth one-parameter line.

## Construction

For every polynomial \(p\) and complex \(z\), the Hilbert series
\[
 W(f,z,p)=\sum_{n\ge 0} \frac{z^n}{n!} J(X_f^n p)
\]
converges absolutely. Gaussian integration by parts gives the recurrence
\(\|JX_f^{n+1}\|^2=(2n+1)q(f)\|JX_f^n\|^2\). Cauchy–Schwarz bounds
\(\|J(X_f^n p)\|^2\) by \(\|JX_f^{2n}\|\,\|J(\bar p p)\|\). The resulting
series can be differentiated on compact real parameter intervals.
The same integration by parts determines its matrix elements by their
constant term and a linear drift. Solving the scalar differential equation
for the constant term gives the Gaussian exponential. These identities
prove the isometries and composition laws on a dense family.

The resulting unitaries on the entire Hilbert completion obey
\[
 U(f)Jp=W(f,-i,p),\qquad
 T(f)Jp=e^{-q(f)/4}W(f,1/2,p(\,\cdot-f)).
\]
Both are strongly continuous representations of addition. Theorems
`weyl`, `characteristic`, and `translated_vacuum` give
\[
 T(f)U(g)=e^{iB(f,g)}U(g)T(f),\qquad
 \langle\Omega,U(f)\Omega\rangle=e^{-q(f)/2},\qquad
 \langle\Omega,T(f)\Omega\rangle=e^{-q(f)/8}.
\]
The strong derivatives at zero on the polynomial core are
\(-iJ(X_f p)\) and \(J(X_f p)/2-J(d_f p)\), respectively.

## The operator and its domain

Every nonreal shift \(J((X_f-z)p)\) has dense range. Indeed, an orthogonal
vector would give an exponential matrix element along the real unitary
orbit. Boundedness in both time directions forces the matrix element to
vanish. The estimate \(\|Jp\|\leq\|J((X_f-i)p)\|\) provides a continuous
inverse on that dense range and an extension to the Hilbert space.

`fieldGraph f` is the closure of the polynomial multiplier graph.
`graph_iff` identifies it with the core adjoint graph. `graph_unique`
and `graph_selfadjoint` prove that it is single-valued and equal to its
own adjoint graph. Thus the polynomial multiplier is essentially
self-adjoint. With \(M_f\) its closure, `generator_iff` states precisely
\[
 (x,y)\in\operatorname{graph}(M_f)
 \iff \frac{d}{dt} U(tf)x=-i U(tf)y
\]
at any chosen real \(t\), with a norm derivative. One implication extends
the integral equation by graph closure. The converse differentiates a
constant inner product against evolved polynomial tests.

`graph_translate` gives \(M_gT(f)x=T(f)M_gx+B(f,g)T(f)x\) on the full
domain of \(M_g\). For \(g\ne 0\), a normalized eigenvector would be
orthogonal to arbitrarily small translates of itself, violating continuity.
The result `no_eigenstate` includes zero energy.

## Observable distinction and limits

`ray_injective` shows that for every nonzero vector \(x\), proportionality
of \(U(g)x\) and \(U(f)x\) forces \(g=f\). In the Weyl identity, the
overlap of \(x\) with its small translates stays nonzero by continuity.
A return up to phase would therefore make a nonconstant Weyl phase
constant near the origin, contradicting its derivative. For the vacuum
the probability of projecting onto the reference ray \(U(f)\Omega\)
after the shift \(g\) is
\[
 |\langle U(f)\Omega,U(g)\Omega\rangle|^2=e^{-q(g-f)}.
\]
This particular binary test has a strict maximum at \(f=g\). It gives
a distance and cannot by itself identify the direction of the shift.

These are statements about the Gaussian quotient in which the free
half-density can take either sign. They require no measure on smooth
configurations. The pointwise order obstruction in `HalfFockOrder`
continues to apply to nonnegative metric images. The lapse remains a
supplied parameter. The calculation neither selects a gravitational
clock nor establishes an unreduced ADM physical Hilbert space.
