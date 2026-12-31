# Wick commutators on a common polynomial domain

Import `SplitWick` and open `ADM.SplitWick`. The finite operator identity
holds in any associative unital complex algebra with fields satisfying
\([\phi_a,\phi_b]=(C_{ab}-C_{ba})1\). The two-point function can be nonsymmetric.

## Which contractions survive

[The recursion](SplitWickRecursion.lean) sets \(W(\varnothing)=1\) and
\[
W(aL)=\phi_a W(L)-\sum_{j\in L} C_{a j} W(L\setminus j).
\]
Here \(j\) denotes a slot and its field label. [Cuts](SplitWickSlots.lean)
count repeated occurrences separately. `Family.W_perm` proves permutation
invariance using the central commutation relation.

[`Family.product`](SplitWickProduct.lean) expands \(W(L)W(M)\) over partial
matchings between the two words. For each left slot, `expand` keeps it free
or pairs it with one remaining right slot. A match contributes \(C_{ij}\)
and removes both slots. All free slots enter one Wick word. `Family.commutator`
subtracts the same expansion with \(C^\mathsf{T}\). The empty matching cancels.

[`Family.Exact`](SplitWickSingle.lean) states the operator equality
\[
[W(L),W(M)]=
\sum_{i\in L,\,j\in M}(C_{ij}-C_{ji})\,
W((L\setminus i)\mathbin{+\!\!+}(M\setminus j)).
\]

* `exact_left` and `exact_right` allow all possible cross contractions to
  touch one designated slot on either chosen side. It can have many partners.
  Every other cross-pair must vanish in both orientations. The hypotheses
  `Apart` test \(C\) itself, since symmetric contractions can also contribute.
* `exact_symmetric` handles symmetric cross contractions of any multiplicity.
  Both sides vanish.
* [`quadratic`](SplitWickPair.lean) gives the full double-contraction remainder
  for a quadratic against an arbitrary word. For \([a,b]\) against \([c,d]\),
  `exact_pair` requires \(C_{ac}C_{bd}+C_{ad}C_{bc}=C_{ca}C_{db}+C_{cb}C_{da}\).

## A concrete realization

[`Grid.family`](SplitWickPolynomial.lean) acts on complex polynomials in the
modes \(r=(x,A)\) of site and real component. An arbitrary finite grid works.
For real \(s\) set \(b=2s^2\), choosing \(s=\sqrt{n^3/2}\) for a grid of \(n^3\)
sites. A [label](SplitWickGrid.lean) \((x,A,\mathrm{false})\) denotes
\(Q_r=s(\partial_r+X_r)\). The true flag denotes
\(P_r=is(X_r-\partial_r)\). Thus \([Q_r,P_r]=ib\,1\).
The [positive inner product](SplitWickGram.lean) has
\(\langle X^u,X^v\rangle=\delta_{uv}u!\) with \(u!=\prod_r u_r!\).
[`Grid.two_point`](SplitWickAdjoint.lean) recovers `Grid.C` in the vacuum \(1\).
It vanishes between distinct modes and equals
\(\frac b2\left(\begin{smallmatrix}1&i\\-i&1\end{smallmatrix}\right)\)
at a single mode in \(Q,P\) order. Each field and each Wick word is symmetric
on this invariant domain. With even one mode the domain is infinite dimensional.

## Coefficients and detection of errors

Write \(\phi_a=d_a\partial_{r_a}+c_a X_{r_a}\).
[Normal ordering](SplitWickNormal.lean) gives
\(W(aL)f=c_a X_{r_a}W(L)f+d_a W(L)\partial_{r_a} f\).
For \(|u\rangle=X^u/\sqrt{u!}\), [`Grid.matrix_element`](SplitWickMatrix.lean)
proves
\[
\langle u|W(L)|v\rangle=
\sqrt{u!\,v!}\,[y^u z^v]\,
\prod_{a\in L}(c_a y_{r_a}+d_a z_{r_a})
\sum_{0\le k\le u}\frac{y^k z^k}{k!}.
\]
The left and right variables are independent. The [kernel](SplitWickKernel.lean)
is finite, even for an infinite alphabet. [`Grid.sum_symbol`](SplitWick.lean)
extends the formula linearly. `Grid.HasSymbol.eq_iff` proves equality of
two represented operators exactly when their polynomials coincide.
A [minimal exponent](SplitWickFaithful.lean) of a nonzero difference survives
multiplication by the kernel and supplies a nonzero matrix element.

`Grid.exact_iff` applies this test to the entire commutator minus the single
contraction. At one unsplit mode, `Grid.unsplit_vacuum` evaluates that
difference on \(W(PQ),W(Q^2)\) between vacuum vectors as \(-ib^2\).
`Grid.unsplit_failure` proves failure for every nonzero \(s\).

These results concern the algebraic domain at a fixed regulator. Grid geometry,
Fourier changes of basis, continuum convergence and self-adjoint extensions
require separate arguments.
