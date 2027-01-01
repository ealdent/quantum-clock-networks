# A signed contraction of two lapse symbols

The tensor calculation in `ADM.Quantum.Forced` takes the outcome of the polarized second lapse difference as input. Its identification with the actual derivative of the ADM potential is a separate theorem. The kinetic map in the calculation is the existing `Symbol.A`, with trace coefficient \(1/2\) and the reciprocal volume density.

## The kinetic map

Let \(q\) be the spatial metric, \(b=q^{-1}\), \(v=\sqrt{\det q}\), and \(w=1/v\). For smooth \(a,c\), set \(T=da\otimes dc+dc\otimes da\). For any covariant tensor \(T\) the source takes the form
\[
 P_f(T)=\left(f v\left[(b:T)b-bTb\right],0\right).
\]
In three dimensions its metric trace is \(2fv(b:T)\). Both index lowerings and the trace term of the kinetic map therefore give
\[
 A_N P_h(U)=(-NhU,0),\quad
 P_f(T): A_N P_h(U)=Nfhv\left[(bTb):U-(b:T)(b:U)\right].
\]
The Lean statements `principal_action` and `principal_contract` use arbitrary smooth profiles. They do not assume the metric is diagonal.

## Two axes

Pair each of \(\sin x^i\) and \(\cos x^i\) with itself and sum the two sources. The resulting tensor is \(2\,dx^i\otimes dx^i\). By bilinearity this includes all four sine/cosine contractions for the two axes. The formula in `axis_contract` is
\[
 P_{i,f}:A_N P_{j,h}=4Nfhv\big((b^{ij})^2-b^{ii}b^{jj}\big).
\]
For \((i,j)=(0,1)\), the cofactor identity in `minor_volume` gives
\[
 v^2\big(b^{00}b^{11}-(b^{01})^2\big)=q_{22}.
\]
Positivity of \(q_{22}\) follows from the leading principal minors required in the configuration space. Thus `axis_density` gives \(-4Nfhwq_{22}\). At \(N=f=h=1\), `axis_pointwise_negative` and `axis_negative` prove strict negativity at every point and after normalized torus integration on each configuration.

## Scope

Strict negativity at each configuration does not provide a uniform negative upper bound on all configurations. For a constant metric \(q=\lambda I\), the density is \(-4/\sqrt{\lambda}\). Thus an argument using a probability measure on the configurations can exploit strict negativity, while a general algebraic functional positive on pointwise nonnegative tests needs additional reasoning.
