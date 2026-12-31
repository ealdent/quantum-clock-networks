# Simultaneous repair of a finite measurement

Import `SliceAccuracyRound` and open `ADM.Slice.Accuracy`.
For \(N\) outcomes on any complex Hilbert space let \(P_i=P_i^*\),
\(\sum_i P_i=I\), and \(\|P_iP_j\|\le\delta\) for \(i\ne j\).
If \(0\le\delta\) and \(4N^2\delta<1\), `repair_spec` constructs, on the
same space, an exact projection-valued measurement satisfying
\[
  Q_iQ_j=\delta_{ij}Q_i,\qquad \sum_i Q_i=I,\qquad
  \max_i\|Q_i-P_i\|\le 14N\delta .
\]
The proof works even without positivity of the original self-adjoint partition.
The statements use individual bounds and also handle the empty index and zero space.
Zero projections are allowed.

`rounding ι he` supplies a single tolerance for all normalized POVMs with
this index type. `Device.rounding` specializes the result. For target error
\(\epsilon>0\) the chosen `roundingRadius` is
\[
 \min\left\{\frac{1}{4N^2+1},\frac{\epsilon}{14N+1}\right\}.
\]

## Construction and estimates

1. `Round.snap` takes \(R_i=1_{[1/2,\infty)}(P_i)\) using the existing
   half-line projection. The reflection \(2R_i-I\) is isometric and its
   inner product with \(2P_i-I\) on a common vector has nonnegative real
   part. Factoring the difference of their squares gives
   \(\|(R_i-P_i)x\|\le 2\|(P_i-P_i^2)x\|\). Normalization then gives
   \(\|R_i-P_i\|\le 2N\delta\).
2. Put \(V=\sum_i R_i\). Then \(\|V-I\|\le 2N^2\delta<1/2\).
   The threshold also gives \(\|R_i x\|\le2\|P_i x\|\).
   Twice applying this bound, with one adjoint, gives
   \(\|R_iR_j\|\le4\delta\) for distinct outcomes.
3. `Round.normalize` computes \(W=V^{-1/2}\) by continuous functional
   calculus. Its scalar continuation below \(1/2\) is immaterial under
   the bound on \(V\). Define \(Q_i=W R_i W\), so \(\sum_i Q_i=I\).
4. Exact projectivity uses one more argument. If \(R_iZ_i=Z_i\) and
   \(\sum_i Z_i=0\), then \(\|Z_k\|\le4\delta\sum_i\|Z_i\|\).
   Summing proves every \(Z_i=0\). Fix \(j\) and apply this to
   \(Z_i=R_iW^2R_j-\delta_{ij}R_i\), whose sum vanishes because
   \(VW^2=I\). Multiplication by \(W\) on both sides gives the desired
   products. No individual \(R_i\) needs to commute with \(W\).
5. The scalar divided difference of \(s^{-1/2}\) at 1 has absolute
   value at most 1 on \(s\ge1/2\). Hence
   \(\|(W-I)R_i\|\le\|(V-I)R_i\|\le4N\delta\).
   With \(\|W\|\le2\), this bounds the second adjustment by \(12N\delta\).
   This sector estimate keeps the error linear in \(N\).

`repair_relabel` proves equivariance under arbitrary reindexing and
`repair_exact` proves that exact systems are fixed.

## Dependence on the number of outcomes

`Round.rate_barrier` and `Round.threshold_barrier` use only the complex
line. Assign probability \(t\) to each of \(N-1\) outcomes and
\(1-(N-1)t\) to the remaining one, where \(0\le Nt\le1\).
The pairwise overlaps are at most \(t\), yet every sharp partition has
some error at least \((N-1)t\). At \(t=1/N\) the overlaps are \(1/N^2\)
and this lower bound is \(1-1/N\). Thus the powers of \(N\) in both
the smallness regime and the linear error bound are necessary up to
constant factors. No optimal numerical constant is claimed.

The theorem repairs the given finite effects. Relating the pairwise
hypothesis to finite tests of a particular physical algebra needs its
own stability estimate. The construction gives no uniform claim about
an infinite family of outcomes or about experimental realization.
