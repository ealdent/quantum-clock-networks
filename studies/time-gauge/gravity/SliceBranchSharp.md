# A sharp branch projection from the common meter

For a bounded self-adjoint operator \(K\), let \(A=\sqrt{\max(K,0)}\) and \(B=\sqrt{\max(-K,0)}\) by the real continuous functional calculus. `Sharp.cut K` is the orthogonal projection \(P\) onto \(\ker B\). Zero belongs to the first branch, as in the signed decoder. This construction uses no packet vectors and no sampling time.

`SliceBranchSharpBase` proves \(BA=0\), \(K=A^2-B^2\), \(PK=KP=A^2\), and \((1-P)K=-B^2\). The kernel projection is exact even without a gap in the spectrum of \(K\). Only the *target readings* need a gap about zero.

`SliceBranchSharpBounds` tests \(Kx-\lambda x\) against \((1-P)x\) for the positive branch and \(Px\) for the negative branch. The square identities give the signs of the two quadratic forms. Projection idempotence and Cauchy–Schwarz yield
\[
\begin{aligned}
\|Px-x\| &\le \tfrac83\|Kx-\lambda x\| &&(\lambda\ge 3/8),\\
\|Px\| &\le \tfrac83\|Kx-\lambda x\| &&(\lambda\le-3/8).
\end{aligned}
\]
Both inequalities hold for arbitrary vectors.

`SliceBranchSharp` applies them to the common physical meter on the full neutral Hilbert space. The shear pointer has magnitude at most \(1/4\), so the two shifted readings have magnitude at least \(3/8\) and opposite signs. `Sharp.strong` inherits the common interval and propagation assumptions of `Branch.strong`. For each localized family the projection error tends uniformly to zero on this interval as \(\hbar\downarrow0\). At any fixed \(\hbar\) the projection is exact but separation of the states can have nonzero error. No finite procedure for implementing the sharp projection is assumed or derived.
