# Rational coefficients at a supported endpoint

Import `SliceSignedRational`, namespace `ADM.Slice.Signed`. Let m be a positive
normalized mean and let a, b be continuous with 0 < b < a ≤ 1 on a compact
space. The hypothesis `p : Peak m a` includes a = 1 at some point of the
support. No endpoint atom or Hausdorff assumption is needed.

For \(Q(t)=(1-at)(1-bt)\), the functions `linearCoeff`, `squareCoeff`
and `numeratorCoeff` are continuous coefficients of \(1/Q\), \(1/Q^2\)
and \((U+Vt+Wt^2)/Q\). The proofs give HasSum in the uniform norm, then
apply m. With \(M_n=m(a^n)\), write \(J_n=m(h[t^n]Q^{-2})\) and
\(H_n=m([t^n](U+Vt+Wt^2)/Q)\).

## Double pole

Write \(A=a/(a-b)\), \(B=b/(a-b)\). The single-pole coefficient
\(L_n=Aa^n-Bb^n\) lies between \(a^n\) and \(Aa^n\).
Convolving that series with itself and subtracting the leading term gives

\[
0 \le A^2(n+1)a^n-[t^n]Q^{-2}\le 2A^3 a^n .
\]

The two cross errors each sum to at most \(A^2L_n\). Thus, for strictly
positive continuous h, `J_error` bounds the absolute error from
\((n+1)m(hA^2a^n)\) by \(\|2hA^3\|_\infty M_n\). The theorems
`Peak.J_pos`, `Peak.J_bounds` and `Peak.J_ratio` give strict positivity,
two-sided comparison with \((n+1)M_n\) for every n and
\(J_{n-k}/J_n\to1\) for each fixed k.

## Signed single pole

`H_shifted` decomposes the coefficient of order n+2 into the means of

\[
 A (Ua^2 + Va + W) a^n - B (Ub^2 + Vb + W)b^n .
\]

Compactness bounds b strictly below one, and its term is negligible
relative to \(M_n\). `Peak.H_bound` gives \(|H_n|\le C M_n\) at all
orders. If \(U+V+W=0\) on the supported set where a = 1, concentration
kills the leading term too. `Peak.H_small` proves \(H_n/M_n\to0\).

`Peak.J_sum` and `Peak.H_sum` prove the two averaged series identities
and absolute summability for every real \(|t|<1\). Neither summation
requires a sign condition on the numerator. No assertion here concerns
the value of either rational function at the singular endpoint itself.
