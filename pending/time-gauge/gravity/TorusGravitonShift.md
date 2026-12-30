# A finite shift measures proximity to a geometric pair state

Import `TorusGravitonShift` in `ADM.Quantum.Osgood.Pair`. The only upstream import is `TorusGravitonOp`. For one selected gravitational-wave site \(i\), define on the neutral Hilbert space

\[
 D_{i,N}=\sum_{n=0}^{N-1} E^i_{n,n+1}\big|_{\mathrm{neutral}}.
\]

Each term removes one quantum from each of the two opposite traveling modes when both occupations equal \(n+1\). It leaves all other modes alone. The operator vanishes on unequal occupations and on matched occupations outside \(1,\ldots,N\).

## Operator identities

`down_input` and `down_output` identify \(D^*D\) and \(DD^*\) as the diagonal projections on occupations \(1,\ldots,N\) and \(0,\ldots,N-1\). `down_partial` proves \(DD^*D=D\), and `down_norm` gives \(\|D\|\le1\), including \(N=0\). `down_pairwise` and `down_commute` give commutation with the shifts and their adjoints at **distinct** sites. They allow different cutoffs at different sites. At a single site \(D\) need not commute with its adjoint.

## Finite table estimate

For a unit neutral vector \(x\) put \(r_{ab}=\langle x,E^i_{ab}x\rangle\). The complex inner product is linear in its second argument. `down_cost` proves

\[
 \|D_{i,N}x-zx\|^2=|z|^2+
 \sum_{n<N}\left[\operatorname{Re}r_{n+1,n+1}
             -2\operatorname{Re}(\bar z r_{n,n+1})\right].
\]

At \(r_{ab}=(1-|z|^2)\bar z^a z^b\), each summand is
\(|z|^{2n+4}-|z|^{2n+2}\). `geometric_tail` telescopes this sum without division, and `down_exact` yields squared residual \(|z|^{2N+2}\). In particular the calculation also holds at zero.

`down_estimate` assumes only that the \(N\) diagonal entries and the \(N\) adjacent entries in this sum are each within \(\epsilon\) in complex norm of the corresponding ideal values. It bounds the absolute error in the squared residual by \(N(1+2|z|)\epsilon\). `down_residual` specializes to the square table through \(N\) and \(|z|\le1\), giving

\[
 \|D_{i,N}x-zx\|^2 \le |z|^{2N+2}+3N\epsilon.
\]

The estimates use one-site marginal entries and allow correlations with all other sites. Choosing a large cutoff reduces the geometric tail when \(|z|<1\). Accuracy in the selected entries must also control \(N\epsilon\). The proof assumes no convergence rate or joint law and makes no claim about a simultaneous measurement of noncommuting components at one site.
