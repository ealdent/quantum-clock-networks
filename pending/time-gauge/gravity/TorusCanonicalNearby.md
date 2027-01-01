# Changing the preparation once

Import `TorusCanonicalNearby` in
`ADM.Quantum.Osgood.Quadratic.Canonical.Cascade`.
Suppose \(y,v\) are unit vectors, \(\sum_i A_i^*A_i=1\),
\(\sum_i|z_i|^2=1\), and \(e^2=\sum_i\|A_i y-z_i y\|^2\).
For the ordered record \(r\) of length \(n\), choose any finite POVM
\(F_{r,j}\) depending on the whole record. Then `reuse_near_energy` gives
\[
\sum_{r,j} \big|\langle W_r v,F_{r,j}W_r v\rangle
- \prod_{k<n}|z_{r_k}|^2\langle v,F_{r,j}v\rangle\big|
\le 2ne + 4\|y-v\|.
\]
Only \(y\) must satisfy the one-step error hypothesis. If every such
error is at most δ, `reuse_near` replaces \(2ne\) by \(2n|\iota|\delta\).

The actual two-stage procedure is one finite POVM. Changing its input
from \(y\) to \(v\) changes its law by at most \(2\|y-v\|\) in ℓ¹, via
the signed contraction for its probability differences. The ideal law
has fixed record weights summing to one, so changing the input to all
follow-up measurements costs at most another \(2\|y-v\|\).
Thus a finite-support approximation of a unit launch need only tend to
the original vector. Its error is not multiplied by the trial count.
The result concerns the entire joint law and gives no uniform bound
on postselection of a vanishing-probability event.
