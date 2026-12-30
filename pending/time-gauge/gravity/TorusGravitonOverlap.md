# Finite overlap stability for a squeezed pair

Import `TorusGravitonOverlap` and open `ADM.Quantum.Osgood.Pair`.
The result `overlap_stability` holds for any real \(k\) and any cutoff \(L\ge 1\).
For a squeeze \(v\), put
\[
P_{nm}(s)=(1-|v(s)|^2)\overline{v(s)}^{\,n}v(s)^m,\qquad
F_L(s)=\sum_{n,m<L}\overline{P_{nm}(s)}\,R_{nm}(s).
\]
Assume \(R_{00}(0)=1\). On \(|s|\le T\), suppose \(|v(s)|\le r<1\),
\(|B(k,s)|\le M\), and \(|R_{nm}(s)|\le1\) for all indices.
For \(n,m<L\) require an ordinary derivative with
\[
|R'_{nm}(s)-\operatorname{rhs}(k,s,R(s))_{nm}|\le\varepsilon .
\]
Then for every \(|t|\le T\),
\[
\boxed{|F_L(t)-1|\le T\bigl(L^2\varepsilon+4ML^2r^{L-1}\bigr).}
\]

## Cancellation

For sequences \(p,q\), define
\(E_j(p,q)=j(\overline{p_{j-1}}q_j-\overline{p_j}q_{j-1})\)
for \(j\ge1\), with \(E_0=0\).
In `overlap_flux_identity`, the diagonal \(A\) terms cancel at each entry.
The two off-diagonal contributions are differences of consecutive \(E_j\)
with opposite signs in the two coordinates. Their sum over the square is
\[
iB(k,s)\left(
  \sum_{m<L}E_L(P_{\cdot m},R_{\cdot m})-
  \sum_{n<L}E_L(P_{n\cdot},R_{n\cdot})\right).
\]
The two entries of \(P\) in each edge term have magnitude at most
\(r^{L-1}\). Thus each edge term costs at most \(2Lr^{L-1}\), and
the two sums together cost at most \(4ML^2r^{L-1}\) after multiplication by \(iB\).
Entries of \(R\) at index \(L\) enter here only as values.

`overlap_deriv_bound` adds \(L^2\varepsilon\) for the residuals,
using \(|P_{nm}|\le1\). Since \(v(0)=0\), only \(R_{00}(0)\) contributes to
\(F_L(0)\). The mean value bound on \([-T,T]\) gives the claim in either
time direction. The estimate introduces no exponential factor in \(k\).
If the parameters vary with the cutoff, the bound proves convergence
whenever its two error terms tend to zero.
