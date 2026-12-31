# Uniform remainder for a transverse tilt

Let \(q=2(m+1)!\), \(c_i=\texttt{weights}\;m\;q\;i\),
\(s_i=i/q\), \(D_i=q/i\), and \(u_L=\sqrt{L^2+p^2}-L\).
All sums below run from \(i=1\) to \(m\), so the \(D_i\) are positive
integers and \(s_iD_i=1\). Define
\[
 E_{j,k}=u_R^k-\sum_i 2c_i s_i^j u_{D_iR}^k .
\]
The required remainder is \(E_{0,1}\). The quadratic equation for the tilt gives
\[
 2R E_{j,k+1} = p^2 E_{j+1,k}-E_{j+1,k+2}.
\]
The terms \(E_{j,0}\) vanish exactly for \(1\le j\le m\) by the integer
moment identity. For positive \(k\), \(E_{j,k}\to0\) at fixed \(p\).
Induction on the power of \(R\) now gives \(R^m E_{0,1}\to0\)
in `Reserve.remnant_limit`. No expansion of the square root is assumed.

For a quantitative estimate, use \(0\le u_L\le |p|\) at the last step of
the same recursion. Setting \(C_m=1+\sum_i|2c_i|\), the bound
\[
 |R^n E_{j,k}| \le C_m |p|^{n+k}
\]
holds whenever \(j+n\le m+1\) and \(j+k>0\). In particular
`Reserve.remnant_bound` gives
\(|R^{m+1} E_{0,1}|\le C_m |p|^{m+2}\) at every natural \(R\).
For \(R>0\), `remnant_scaled` bounds the scaled error uniformly on
\(|p|\le P\) by \(C_m P^{m+2}/R\). Theorem `remnant_uniform` formalizes
the corresponding uniform convergence.

Each estimate fixes the cancellation order. The coefficient cost can
depend on that order. Passing to a single family with growing orders,
or translating the parameter \(R\) into a physical mean-energy budget,
requires a separate argument.
