# From classical samples to matrix elements on one Fourier domain

Import [`SplitWickLimit`](SplitWickLimit.lean) and open `ADM.SplitWick.Wave`.
[`Cube.continuum`](SplitWickLimitCube.lean) takes a classical convergence
theorem for a uniformly bounded-degree sequence of grid sums and produces a
unique sesquilinear form on finite occupation vectors. `Cube.commutator` also
takes the regulated operator identity and transfers its factor \(i\) to the
limit. Both hypotheses about the particular grid sums remain explicit.

## A real basis with the grid normalization

Use normalized Haar measure on the \(2\pi\)-torus, an orthonormal *real*
polarization basis \(\kappa\), and one Fourier alphabet \(\beta=\mathbb Z^3\).
The [real waves](SplitWickLimitFourier.lean) are
\[
 e_k(x)=\prod_{r=1}^3\big(\cos(k_rx_r)+\sin(k_rx_r)\big).
\]
On each axis the pair at \(m,-m\), \(m>0\), is the orthogonal transformation
of \(\sqrt2\cos(mx),\sqrt2\sin(mx)\) by the matrix
\(2^{-1/2}\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)\).
The zero mode is \(1\). This gives the usual real Fourier basis by tensor
product. On the grid \(x_r=2\pi j_r/n\), use \(-n<2k_r\le n\) in every
coordinate. `Cube.odd_cube` gives exactly \(|k_r|\le j+10\) at \(n=2j+21\).

`Cube.orth` and `Cube.dual` prove both row and column orthogonality, with
squared length \(n^3\). On each axis the product of two samples is a cosine
of the difference plus a sine of the sum. Summing the finite characters
kills the sine and gives \(n\delta_{xy}\) for the cosine. The proof includes
the smoothness and periodicity of every finite real synthesis.

On the common complex polynomial domain in variables \(X_{kA}\), each
mode acts by \(Q=(X+\partial)/\sqrt2,\ P=i(X-\partial)/\sqrt2\).
The [site fields](SplitWickLimitFrame.lean) sum those operators with weights
\(e_k(x)\). Their [vacuum covariance](SplitWickLimitVacuum.lean) is exactly
`Grid.C` at \(t=\sqrt{n^3/2}\). In particular
\([Q_x^A,P_y^B]=i n^3\delta_{xy}\delta_{AB}\,1\).
Each Wick word is symmetric on the polynomial domain. The grid mean factor
\(n^{-3}\) belongs in the classical coefficients.

## Fixed external states

Take a finite \(T\subset\beta\) covering occupations \(u,v\). Assume the
cutoff includes \(T\), which holds eventually along any diverging sequence.
For each slot of a classical sum replace the site field by
\(\sum_{k\in T}e_k(x)q_{kA}\) or the analogous expression in \(p\).
Call the resulting [polynomial](SplitWickLimitSymbol.lean) \(P_{n,T}\).
[`Frame.matrix`](SplitWickLimitMatrix.lean) gives the normalized matrix element
\[
 \sqrt{u!\,v!}\,[y^u z^v]\,
 P_{n,T}\left((y+z)/\sqrt2,\ i(y-z)/\sqrt2\right)
 \sum_{0\le r\le u}\frac{y^r z^r}{r!}.
\]
Here \(u!=\prod_{k,A}u_{kA}!\). The variables \(y,z\) are independent.
The [normal recursion](SplitWickLimitRead.lean) removes a creation slot
against the left occupation or an annihilation slot against the right one.
Every omitted wave has zero occupation on both sides at every later step.
This proves the finite reduction even when internal sums grow with the grid.

## Why real convergence suffices

For finite \(\kappa,T\) the complex polynomials of degree at most \(D\) form
a finite-dimensional space. Real evaluations separate them by polynomial
uniqueness on products of infinite sets. Thus these evaluations span the
complex dual. Pointwise convergence at all real assignments gives convergence
of every linear functional by taking finite linear combinations. The limits
form a linear functional on the dual, hence determine a unique polynomial.
This [interpolation argument](SplitWickLimitReal.lean) makes no polynomial
assumption on the limiting function.

The [coefficient formula](SplitWickLimitConvergence.lean) is a fixed linear
functional on this space. [`form_limit`](SplitWickLimitForm.lean) extends
convergence from occupations to all polynomial vectors by sesquilinearity.
`Encodes.unique` identifies the limits of any two regulators with the same
real classical data and mode scale. There is no product of limiting forms
or convergence of operator columns in this argument.

## Vacuum column of the densitized normal

The following ADM restriction is an analytic application outside Lean.
Use the unit trace polarization \(I/\sqrt3\), the constant wave and
\(w=e_{(j+1,0,0)}\). Set every annihilation variable and all other creation
variables to zero. Then \(q=uI,\ P=iuI\) with \(u=(y+zw)/\sqrt6\).
The kinetic polynomial becomes \(3u^{10}/2\), since the two traces give
\(-3u^4\) and \(-9u^4\) before multiplication by \((\det q)^2\).
The curvature polynomial has degree at most eight. With constant lapse one
the degree-ten part is \(\operatorname{mean}((y+zw)^{10})/5184\).
The Fourier normalization gives \(\operatorname{mean}(w^2)=1\).

[`Trace.matrix`](SplitWickLimitTrace.lean) verifies the coefficient
\(\binom{10}{2}/5184=5/576\) under this restriction and the matrix element
\(\sqrt{8!\,2!}\,5/576\) for eight constant quanta and two in \(w\).
`Cube.trace_test` proves the [column bound](SplitWickLimitColumn.lean) fails.
The sum of \(N\) distinct such unit occupations has squared norm \(N\)
and vacuum amplitude \(N\) times this fixed nonzero number. Cauchy–Schwarz
therefore excludes any Hilbert vector representing that column.
