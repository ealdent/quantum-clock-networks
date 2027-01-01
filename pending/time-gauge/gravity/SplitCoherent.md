# Homogeneous evaluation by localized Wick vectors

Import `SplitCoherent` and open `ADM.Split.FlatPair.Coherent`. For a real grid configuration \(z\), `power z k` forms the polynomial \((\sum_a z_a X_a)^k\) before Wick ordering. Its coefficient mass is exactly \((\sum_a|z_a|)^k\). All nonzero words have length \(k\) and use only letters supported by \(z\).

Let \(v_k(z)\) be its Wick action on the vacuum. If \(z\) has no momentum components and all nonzero words of \(P\) have length \(k\) and only metric letters, `reproduces` gives

\[
 \langle v_k(z),\operatorname{Wick}(P)1\rangle
   =k!\,(\operatorname{count}(n)/2)^k\,P(z).
\]

Summing the chosen left slot against \(z\) collapses the covariance with each right letter \(b\) to \((\operatorname{count}(n)/2)z_b\). Each possible right occurrence restores the same evaluated monomial, including when several letters coincide. Iterating these multiplicities gives the factorial. This holds for every grid and includes the constant word.

The exact norm follows from `power_norm_sq`. For a family of local probes centered at grid sites, `power_sum_norm` applies the sparse overlap estimate to the sum over anchors. It only needs a common radius, positive degree and a uniform bound on the sum of the absolute probe coefficients.
