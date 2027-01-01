# Normalized torus norms for the motion estimates

Import `TorusMotionNorm` and open `ADM.Quantum.Motion`. The average has
total mass one, so `L_one` and `L_mean` give \(L(1)=1\) and
\(|\operatorname{avg} f|\le L(f)\).

Starting from \(L(f)^2=\operatorname{avg}(f^2)\), `TorusMotionNormBase`
gives the following decompositions, where \(A_i\) denotes row \(i\).
\[
 W(v)^2=\sum_i L(v_i)^2,\qquad
 M(A)^2=\sum_i W(A_i)^2,
\]
\[
 G(A)^2=\sum_i M(\partial_i A)^2,\qquad
 J(A)^2=\sum_j G(\partial_j A)^2 .
\]
Thus each individual second derivative satisfies
\(M(\partial_i\partial_j A)\le J(A)\) by `M_dd`. Both orders of a mixed
derivative occur in the sum. Constant tensors have zero derivative energy.

The `_cs`, `_add` and `_smul` lemmas give Cauchy–Schwarz, the triangle
inequality and real scaling for \(L,W,M\). Finite Cauchy–Schwarz over
components preserves the constant one. If \(|f(x)|\le a\) everywhere,
`L_mul`, `W_mul` and `M_mul` bound multiplication by \(f\) by the same
factor \(a\), including when \(a=0\).
