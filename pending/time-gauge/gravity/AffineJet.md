# Moving frames and the loss of derivatives

Is there a coordinate in which a smooth change of frame acts as the
identity plus a smoother correction? The answer at the level of finite
jets is yes. In order eight the correction needs derivatives of the
moving frame only through order four. This addresses the cancellation
needed in a proposed rough-field representation. Constructing a Hilbert
space representation still requires control in function-space norms.

## Ordered products

Import `AffineJetLinear` in `ADM.AffineJet`. Along any coordinate line
take \(C^{2k}\) functions \(F,G\) with values in a real normed algebra.
Only the values at zero need be units. Products have the displayed
order, so the computation applies to matrix frames. Put
\[
 A=J^{2k}F=\sum_{i=0}^{2k}\frac{F^{(i)}(0)}{i!}X^i,\quad
 B=J^{2k}G,\quad [P]_k=P\bmod X^{k+1}.
\]
Write \(U\) for the inverse of \(A\) modulo \(X^{k+1}\) and \(V\)
for the corresponding inverse of \(BA\).
The coordinate is
\[
 \mathcal F_k(F)=(2k)![X^{2k}]\,[U]_k A .
\]
`jet_mul` proves multiplicativity up to the truncation order.
`inverts_inverse` constructs the inverse polynomial by a finite series.
`frame_by_inverse` identifies the result with the truncated jet of a
differentiable pointwise inverse when one is supplied.

The difference under \(F\mapsto GF\) is
\[
 (2k)![X^{2k}]\,([V]_kB-[U]_k)\,A.
\]
The factor in parentheses vanishes through order \(k\) because both
terms are the inverse of \(A\) there. Neither term needs coefficients
of \(A\) above order \(k\). In the final product even the last \(A\)
may be replaced by \([A]_k\).


`formula` gives the explicit correction and `shift_gain` states its
invariance under changing the higher derivatives of \(F\) with \(G\)
held fixed. At the identity `principal_part` shows that the first
variation for \(k>0\) is exactly \((2k)!\) times the variation of the
coefficient of degree \(2k\) in \(A\). A first variation of the
truncated inverse has degree too low to contribute there.

## From multiplication to composition

The [diffeomorphism calculation](DiffJet.md) proves a related statement
for multivariate composition. A partition of eight into at least five
nonempty blocks uses no block larger than four. For the smaller numbers
of blocks the inverse jets cancel. Smooth periodic shears show the
dependence on fourth derivatives cannot in general be removed. The
results concern finite jets and a linear Fourier multiplier. They leave
nonlinear Sobolev estimates, quasi-invariance and constraint domains open.
