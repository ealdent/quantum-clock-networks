# Formal wave from a quadratic phase

Take a complex vector space with seed \(p_0\) and a commuting family
of complex-linear operators \(M_a\), real-linear in a real label
\(a\). For \(\sigma=\sum_{j\ge0}s_j\varepsilon^{j+1}\), define the
formal exponential \(p=\exp(iM_\sigma)p_0\) by
\[
(n+1)p_{n+1}=i\sum_{j+k=n}(j+1)M_{s_j}p_k.
\]
Every coefficient uses only finitely many operations on the original
space. [HJFormal.lean](HJFormal.lean) proves the coefficient product
rule and a transfer lemma for inhomogeneous linear recurrences.

Suppose \(Kp_0=0\) and, for real \(c\), a label \(v\) and a real
bilinear map \(\gamma\),
\[
[K,M_a]p_0=-2ic\,M_{\gamma(v,a)}p_0,\qquad
[[K,M_a],M_b]=-2M_{\gamma(a,b)}.
\]
[HJCommutator.lean](HJCommutator.lean) proves
\[
[K,M_a]p=-2i\left(cM_{\gamma(v,a)}+M_{\gamma(a,\sigma)}\right)p.
\]
It also gives \(Dp_n=0\) for all \(n\) if \(Dp_0=0\) and \(D\)
commutes with each \(M_{s_j}\).

[HJExponential.lean](HJExponential.lean) proves the exact identity
\[
 Kp = M_{2c\gamma(v,\sigma)+\gamma(\sigma,\sigma)}p.
\]
The symmetry needed here follows from the double commutator after
applying \(M\). No injectivity of \(M\) is required. Thus
\[
 \varepsilon U+2c\gamma(v,\sigma)+\gamma(\sigma,\sigma)=0
 \quad\Longrightarrow\quad Kp_{n+1}+M_U p_n=0
 \quad(n\ge0).
\]

The argument is formal in \(\varepsilon\). It gives no convergence
at \(\varepsilon=1\), norm, or physical inner product. The operator
hypotheses and phase equation must be verified in each application.
