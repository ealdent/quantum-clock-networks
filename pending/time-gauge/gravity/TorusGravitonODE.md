# Uniform convergence of the opposite-momentum pair hierarchy

Import `TorusGravitonODE` and use `ADM.Quantum.Osgood.Pair`. Given
`H : Approx k T R` and `hv : Squeeze k v`, the theorem
`H.uniform hv n m ε hε` gives, for every fixed \(n,m\) and \(\varepsilon>0\),
\[
  \left|R_h(n,m,t)-(1-|v(t)|^2)\,\overline{v(t)}^{\,n}v(t)^m\right|
    < \varepsilon
\]
simultaneously for all \(|t|\le T\) once \(h>0\) is sufficiently small.
`H.uniform_deriv hv n m ε hε` gives an ordinary time derivative of the
approximate entry at every such point, including the endpoints, with error
strictly below \(\varepsilon\) from the derivative of the displayed limit.
`Approx.tendstoUniformlyOn` and `Approx.tendstoUniformlyOn_deriv` express
the same limits on \([-T,T]\) using the uniform convergence API.

## Hypotheses

The approximation starts at the vacuum, so only the \((0,0)\) entry is one
at time zero and the others vanish. For every positive \(h\), each entry has
modulus at most one throughout the window. Write
\[
 A=\tfrac{k}{2}(e^t+e^{-3t}),\qquad B=\tfrac{k}{2}(e^t-e^{-3t}).
\]
At each fixed pair of indices the time derivative must exist for all
sufficiently small positive \(h\). Its difference from the following expression
at \(X_{ij}=R_h(i,j,t)\) must tend to zero uniformly in time.
\[
 i\left[2A(n-m)X_{nm}+
 B\big((n+1)X_{n+1,m}+nX_{n-1,m}-(m+1)X_{n,m+1}-mX_{n,m-1}\big)\right].
\]
A lowering term at index zero vanishes. The threshold in \(h\) may depend
on the indices and tolerance. The estimates concern fixed indices and
give no rate in \(h\).

## Exact solution

`Squeeze` supplies \(v(0)=0\), \(|v(t)|<1\), and
\(v'=-i(2Av+B(1+v^2))\). Put \(Q=1-|v|^2\). Differentiating
\(Q=1-v\bar v\) gives \(Q'=iB(\bar v-v)Q\).
`solution_deriv` combines this identity with the power rule for \(v^m\)
and \(\bar v^n\), without division by \(v\). This includes every zero of
\(v\) and the cases \(n=0\) or \(m=0\).

`solution_rank_one` exhibits a normalized sequence
\(a_n=\sqrt Q\,v^n\) with \(S_{nm}=\bar a_n a_m\). The geometric series
gives \(\sum_n |a_n|^2=Q/(1-|v|^2)=1\). Theorems `solution_initial`,
`solution_bound` and `solution_approx` verify the vacuum data, entry bound
and zero residual. By `solution_unique`, every exact hierarchy with those
data and entry bound agrees with \(S\) on the window.

## Why fixed-entry control suffices

`Approx.compare` subtracts two approximations. Their difference \(E\) starts
at zero, is bounded by two and has vanishing residual by linearity. On the
window, \(|A|,|B|\le |k|e^{3T}\). If the five entries in a row have modulus
at most \(D\), `rhs_bound` bounds its right side by
\[
 |k|e^{3T}(4p+2)D\le K(p+1)D,\qquad p=n+m,\qquad K=1+4|k|e^{3T}.
\]
The proof reuses `Fluct.Comparison.step` in both time directions. From a
starting time \(x\) where fixed entries are uniformly small, \(d\) substitutions
bound \(|E_h(n,m,t)|\) for \(|t-x|\le 1\) by
\[
  \eta+2\binom{p+d}{d}(K|t-x|)^d
\]
for any \(\eta>0\) and sufficiently small \(h>0\). Each substitution uses
only five estimates at the preceding depth and one residual estimate.
On \(|t-x|\le 1/(4K)\), the second term is at most \(2^{p+1-d}\).
Choosing a finite depth first leaves only finitely many conditions on \(h\).
Clipping each endpoint to the already controlled interval supplies a
starting time for the next step. Finitely many steps cover the window.
One more application of the row bound gives derivative convergence.

The proof takes `Approx` and `Squeeze` as inputs. Constructing the Riccati
solution or deriving the residual from a particular physical evolution is
separate from this hierarchy argument.
