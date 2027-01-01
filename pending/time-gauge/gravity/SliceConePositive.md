# Separating finite positive operator sums

Import `SliceConePositive` and open `ADM.Slice.Cone`. Put
\(W(S,u)=\sum_{i\in S}u_iP_i\), where the \(P_i\) are bounded
self-adjoint positive operators. No commutation is assumed.

For strictly positive weights on each selected set, `separate_iff` proves
\[
 W(S,u)W(T,v)=0
 \iff
 \forall i\in S,\ j\in T,\quad P_iP_j=0 .
\]
There is no normalization requirement in this theorem. The basic step is
`weighted_zero_iff`. A positive weighted sum has kernel the intersection
of the individual kernels, since each nonnegative form must vanish and
`kills_of_form` turns its vanishing into operator annihilation. Taking
adjoints lets us apply the kernel statement to both factors in order.

For a finite normalized POVM and arbitrary real readings, `variance_iff`
proves a second exact criterion. Set \(f_i=r_i\) on \(S\) and \(f_i=0\)
elsewhere. Then
\[
 W(S,r)^2 = W(S,r^2)
 \iff
 \forall i,j,\quad f_i\ne f_j\Longrightarrow P_iP_j=0 .
\]
Indeed \(A=\sum_i f_iP_i\) has variance
\[
 \sum_i f_i^2P_i-A^2=\sum_i(A-f_iI)P_i(A-f_iI).
\]
At equality each effect obeys \(P_i A=A P_i=f_iP_i\), which forces
separation. Conversely, vanishing cross products at unequal values give
the same eigenvalue identities by normalization, and hence equality.

`variance_inside` applies to two selected unequal readings without any
prior separation from omitted outcomes. `variance_outside` applies to a
selected nonzero reading against any omitted outcome. A selected zero
reading and an omitted outcome have equal extended readings, so this
argument alone imposes no orthogonality on that pair.
