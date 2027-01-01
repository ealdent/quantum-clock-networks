# The kinetic self-contraction of \(q_{ii}/v\)

Let \(v=\sqrt{\det q}\), \(w=1/v\), \(b=q^{-1}\), and \(I\) denote the normalized spatial average. All metrics are smooth and positive definite on the torus. The scalar field is arbitrary. Define \(Y_i=I[w q_{ii}]\) without summing over \(i\).

[ForcedLowerAlgebra.lean](ForcedLowerAlgebra.lean) uses the symmetric selector \(E_{ij}=(e_i e_j^T+e_j e_i^T)/2\). The metric momentum of \(w q_{ij}\) and its kinetic image are
\[
 P_{ij}=w(E_{ij}-\tfrac12 q_{ij} b),\qquad
 A_N(P_{ij},0)=\left(N w^2(q E_{ij} q-\tfrac14 q_{ij}q),0\right).
\]
In particular the trace of this momentum is \(-wq_{ij}/2\). Its sign reflects the variation of the reciprocal volume.

In [ForcedLower.lean](ForcedLower.lean), `lower_mom` verifies the derivative against arbitrary symmetric metric and scalar variations. For any three prescribed real smooth functions \(N,f,h\), `gamma_lower_mixed` gives
\[
 \Gamma_N(I[f w q_{ij}], I[h w q_{kl}]) =
 I\!\left[N f h w^3
 \left(\tfrac12(q_{ki}q_{lj}+q_{kj}q_{li})-\tfrac38 q_{ij}q_{kl}\right)\right].
\]
Setting all four indices equal and the three weights to one gives `gamma_lower` and `gamma_lower_pos`,
\[
 \Gamma_1(Y_i,Y_i)=\tfrac58 I[w^3 q_{ii}^2]>0.
\]
Strict positivity follows by testing the positive metric on the \(i\)-th coordinate vector and using \(vw=1\). Each integral is positive at every configuration. For instance, on a constant metric \(q=\lambda\,\mathrm{Id}\) with \(\lambda>0\), the last self-contraction is \(5\lambda^{-5/2}/8\), which can be arbitrarily small. The identities use the kinetic contraction `HJ.pairAt` before the factor \(-2\) in the kinetic product rule. They do not require a volume atom in any chosen test domain. Establishing that the domain contains \(Y_i\) requires a separate closure argument.
