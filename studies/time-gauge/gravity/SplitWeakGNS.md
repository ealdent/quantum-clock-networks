# Weak limits of Gaussian translations

In the [minimal Gaussian dilation](SplitGNS.md), let \(T(f)\) act on \(K\) and put \(q(f)=V\operatorname{avg}(f^2)\). For a family of real smooth lapses \(u_i\) and a finite real number \(v\), the following statements are equivalent.

1. \(q(u_i)\to v\) and \(\operatorname{avg}(u_i g)\to0\) for every fixed smooth lapse \(g\).
2. \(q(u_i+g)\to v+q(g)\) for every fixed smooth lapse \(g\).
3. For every fixed \(x,y\in K\),
   \[
     \langle x,T(u_i)y\rangle
       \longrightarrow e^{-v/2}\langle x,y\rangle.
   \]

[SplitWeakGNSBase](SplitWeakGNSBase.lean) defines the second condition as `WeakVariance l u v` for any filter \(l\), including `atTop` on the natural numbers. The equivalence with the first condition uses positivity of \(V\) and the polarization identity. The covariance with \(g\) is \(V\operatorname{avg}(u_i g)\), so testing the unscaled average gives the same condition.

[SplitWeakGNSLimit](SplitWeakGNSLimit.lean) gives the equivalence with the third condition. The formula follows on two copies of the original space from the Gaussian overlap, then on finite superpositions by summation. The translation isometries give a uniform bound for approximating each of the two vectors by such sums. Conversely, testing on the vacuum vectors in copies 0 and \(g\) recovers a positive Gaussian factor. Taking its logarithm recovers the translated variance.

## Obstruction to a fixed intertwiner

Suppose \(u_i,w_i\) satisfy these conditions with limits \(v,r\) along the same nontrivial filter. Fix a bounded complex-linear operator \(A:K\to K\) and one vector \(x\) with \(Ax\ne0\). If \(|z_i|\to1\) and
\[
  \|A T(u_i)x-z_i T(w_i)Ax\|\to0,
\]
then \(v=r\). Indeed, take the inner product against \(Ax\). The two magnitudes have limits \(e^{-v/2}\|Ax\|^2\) and \(e^{-r/2}\|Ax\|^2\). Equality forces the exponents to agree. The phases may vary without converging.

[SplitWeakGNS](SplitWeakGNS.lean) proves this as `WeakVariance.approximate_eq`, with exact forms `intertwiner_eq`, `unitary_eq`, and `no_unitary`. Thus a candidate shift taking \(u_i\) to \(w_i\) with distinct limiting variances cannot be implemented on this dilation by a fixed unitary, even projectively. Applying this criterion to a particular shift requires constructing both lapse families and verifying their limiting variances and fixed-lapse correlations. The result concerns translations on \(K\) and does not address a different dilation or operators that vary with the index.
