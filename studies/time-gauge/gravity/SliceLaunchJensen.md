# Equality for finite reciprocal readings

Import `SliceLaunchJensen` and open `ADM.Slice.LaunchJensen`. Let \(P_i\)
be a finite positive operator measure on a complex Hilbert space, with
\(\sum_iP_i=I\), and let \(r_i>0\) be its numerical outputs. Write
\[
 A=\sum_i r_i P_i,\qquad B=\sum_i r_i^{-1} P_i,\qquad D_i=A-r_i I .
\]
No commutation assumption on the \(P_i\) enters the argument.
`expansion` and `variance` give
\[
 ABA-A=\sum_i r_i^{-1}D_i P_i D_i.
\]
The existing estimate \(P_i^2\le P_i\) for POVM effects gives a quantitative
consequence, `term_bound`,
\[
 r_i^{-1}\|P_iD_i x\|^2\le\operatorname{Re}\langle x,(ABA-A)x\rangle .
\]
When \(AB=I\) this implies \(P_iA=A P_i=r_iP_i\).
The reversed equality \(BA=I\) suffices by `average_reciprocal`.

`equality_iff` gives an exact criterion. Equality holds precisely when
\(P_iP_j=0\) for every pair with \(r_i\ne r_j\).
`grouped_iff` says equivalently that each \(Q_s=\sum_{r_i=s}P_i\) is
idempotent. `block_mul` gives the full orthogonal projection law for
the \(Q_s\), including absent readings. For the converse, a single effect
dominated by a block vanishes on its kernel by the same quadratic estimate.
This forces products between distinct blocks' constituents to vanish.

Repeated readings may admit nonprojective refinements. If the readings are
injective, `sharp` gives the projection law for individual outcomes. The
independent algebraic step `sharp_of_orthogonal` needs only normalization and
the vanishing of cross products. No gravitational identification is used.
