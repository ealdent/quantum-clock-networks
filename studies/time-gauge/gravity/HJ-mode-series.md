# From the formal mode recurrence to its convergent sum

Write \(m_n\) for the positive coefficients in
[HJModeNumbers.lean](HJModeNumbers.lean).
[HJModeGenerating.lean](HJModeGenerating.lean) proves that
\(P(x)=\sum_{n\ge0}m_nx^n\) has radius at least one, using
\(m_n\le1\). Differentiation inside the disk and the absolutely
convergent Cauchy product give
\[
2xP'(x)-P(x)+1=xP(x)^2
\]
because \((2n+1)m_{n+1}=\sum_{i+j=n}m_i m_j\).

[HJModeAnalytic.lean](HJModeAnalytic.lean) substitutes
\(Y(z)=z^2P(-z^2)\). For \(|z|<1\) it satisfies
\(3Y-zY'=z^2+Y^2\). Its cubic limit is zero since
\(\frac{d}{dz}P(-z^2)\) vanishes at zero. The boundary uniqueness
theorem, followed by reflection, now gives the actual series identity
\[
\sum_{n\ge0}(-1)^n m_n z^{2(n+1)}
=\frac{z^2\cos z}{\cos z+z\sin z}.
\]
For \(k\) retained terms the absolute error is at most
\(z^{2(k+1)}/(1-z^2)\).

This identifies the even branch on an explicit real interval. The
unit bound is sufficient and does not determine the exact radius.
In the mode variables \(z^2=16\varepsilon k_{\rm mode}^2/c^2\), the
interval shrinks with increasing spatial frequency. No uniform
convergence across the field space is inferred.
