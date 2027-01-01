# Pointwise volume-phase limits

The inputs are polynomial waves on smooth ADM configurations. Write $V(z)$ for total volume, $B$ for multiplication by it and $t=ic$ for real $c$. The common cutoff is the polynomial

$$
P_k(t,p)=\sum_{n<k}\frac{t^n}{n!} B^n p .
$$

[HJVolumeSeries.lean](HJVolumeSeries.lean) proves at every fixed $z$ that $P_k(t,p)(z)$ converges to $e^{tV(z)}p(z)$. For any endomorphism $A$ of the polynomial domain with $[[[A,B],B],B]=0$, it also proves

$$
\sum_{n\ge0}\frac{t^n}{n!}(A B^n p)(z)
= e^{t V(z)}\left(\left[A+t[A,B]+\tfrac{t^2}2[[A,B],B]\right]p\right)(z).
$$

The proof expands powers of $B$ before summing three scalar exponential tails. It works for complex $t$. When $A$ commutes with $B$ the two corrections vanish.

[HJVolumeLimits.lean](HJVolumeLimits.lean) applies this result to the original zero-interaction normal for arbitrary $\Lambda$, the prescribed shift $D_X$, and the inverse-metric shift $S(N,M)$. At $c^2=16\Lambda/3$ the corrected normal is exactly `deformed c 1 N`. Both shifts are unchanged. The phase uses total volume without a reference subtraction. A reference subtraction would contribute a common constant phase.

[HJVolumeWords.lean](HJVolumeWords.lean) proves the finite-cutoff identity

$$
A P_{k+2}(t,p)=P_{k+2}(t,Ap)+tP_{k+1}(t,[A,B]p)
+\tfrac{t^2}{2}P_k(t,[[A,B],B]p).
$$

This lets `Graph.append_H`, `Graph.append_D` and `Graph.append_S` extend the limit to any finite product, starting from `Graph.unit`. In particular, both orders of two normal operators converge separately, and their difference has limit $e^{icV(z)}(iS(N,M)p)(z)$ on the stated branch.

All operators are applied to polynomials before taking limits. These canonical approximants give no assertion of closability for arbitrary pointwise-converging sequences, Hilbert convergence, or convergence of the separate gradient expansion.
