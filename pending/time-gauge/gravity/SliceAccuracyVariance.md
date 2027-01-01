# Pairwise stability from the measured second moment

Import `SliceAccuracyVariance`. In `ADM.Slice.Accuracy` take a finite family
of bounded positive self-adjoint effects \(P_k\) on a complex Hilbert space
with \(\sum_k P_k=I\). For real readings write
\[
 A=\sum_k r_k P_k,\qquad D_k=A-r_kI,\qquad
 V=\sum_k r_k^2 P_k-A^2 .
\]
`variance_tight` gives
\[
 |r_i-r_j|\,\|P_iP_j\|\le\sqrt{\|V\|}.
\]
Thus a second-moment discrepancy at most \(\epsilon\) controls overlap by
\(\sqrt{\epsilon}/d\) across readings separated by at least \(d>0\).
This estimate is independent of the number of outcomes and Hilbert space
dimension. Equal readings carry no such conclusion.

Positivity of the forms at \(z_k-\sum_jP_jz_j\) gives
\[
 \|\sum_k P_k z_k\|^2\le\sum_k \langle z_k,P_k z_k\rangle .
\]
For \(z_k=D_k x\) the weighted sum vanishes. Reversing every sign except
the sign at \(i\) doubles that term while preserving the right side.
`deviation_sq` therefore yields
\[
 4\|P_iD_i x\|^2\le\langle x,Vx\rangle .
\]
Adjunction gives the same operator norm bound for \(D_jP_j\).
The triangle inequality applied to
\((r_i-r_j)P_iP_j=P_i(D_jP_j)-(P_iD_i)P_j\) gives `weighted_overlap`
with factor \((\|P_i\|+\|P_j\|)/2\), at most one by `effect_norm`.

`subset_tight` uses the second moment on a subset by extending readings
by zero. `masked_bound` also covers pairs with one outcome outside.
No prior isolation or pairwise commutation is required. `variance_bound`
and `subset_bound` expose the weaker factor of two. The proofs make no
claim of optimal constants or of approximate analytic continuation.
