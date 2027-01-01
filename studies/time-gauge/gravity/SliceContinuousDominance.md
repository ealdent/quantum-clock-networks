# Linear control of positive coefficients

Import `SliceContinuousDominance` and open `ADM.Slice.Dominance`.
For \(0<a\le1\), take a bounded self-adjoint \(A\) with spectrum in
\([a,1]\) and three positive operators. Write \(S=H_0 A^2+H_1 A+H_2\).
The Lean theorem `bound` proves
\[
 \|H_0\|\le\|S\|/a^2,\qquad \|H_1\|\le2\|S\|/a,\qquad
 \|H_2\|\le\|S\|/a .
\]
No commutation or eigenbasis is needed. A physical application must
establish the sign conditions and the spectral gap separately.

## Proof

The inverse of \(Y\mapsto AY+YA\) preserves positivity. Put
\(R=(I+A)^{-1}\), \(T=2R-I\). Then \(\|T\|<1\), and \(AY+YA=B\)
is equivalent to \(Y-TYT=2RBR\). The unique solution is the norm
convergent sum \(\sum_{n\ge0}T^n(2RBR)T^n\), positive whenever \(B\)
is positive. See `stein`, `solve` and `reflect`.

Apply this order reflection to \(A^2\) and \(bI-Y\). For \(Y\ge0\),
\(\operatorname{Re}\langle A^2x,Yx\rangle\le b\|Ax\|^2\) for all
\(x\) gives \(\|Y\|\le b\) by `cancel`.

Solve \(AY+YA=H_1\). Write \(U=H_0+Y\), \(V=H_2+AYA\), so
\(S=UA^2+V\). Testing against \(x\) gives
\(\operatorname{Re}\langle A^2x,Ux\rangle\le\|S\|\|x\|^2\).
Apply `cancel` first with \(\|x\|\le\|Ax\|/a\), then with
\(x\) replaced by \(Ax\). Hence \(\|U\|\le\|S\|/a^2\) and
\(\|AUA\|\le\|S\|\). Testing \(Sx\) against \(A^2x\) leaves a
nonnegative contribution from \(U\), so `cancel` bounds \(\|V\|\)
by \(\|S\|/a\). See `endpoints`.

Positivity of \(Y\) at \(ax-Ax\) gives \(aH_1\le a^2Y+AYA\le
2\|S\|I\). The other estimates use \(H_0\le U\), \(H_2\le V\).
Scalar examples \(A=aI\) with only one nonzero coefficient show the
gap exponents for \(H_0,H_1\) cannot be reduced. No optimality claim
is made for the factor 2 or the final gap dependence.
