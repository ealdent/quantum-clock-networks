# Which detector survives the change of momentum?

Let $\mathcal R$ be the balanced radiation Hilbert space and $\mathcal H=L^2(\mathbb R,dk;\mathcal R)$. The [signed direct integral](GowdyVolumeUVFrameBase.lean) of the [centered shears](GowdyVolumeUVChart.md) is the unitary
$$
 (F_b X)(k)=C(k,b)X(k).
$$
The functions $b\mapsto F_b$ and $b\mapsto F_b^*$ are strongly continuous. Write $U_r(a,b)$ for the previous evolution with scale phase $\exp(ik(r(b)-r(a)))$. Define
$$
 V_r(a,b)=F_b U_r(a,b) F_a^*,\qquad
 P_b(c;Y)=\|\mathbf 1_{(-\infty,c]}\mathcal F_k F_b^*Y\|^2.
$$
The subscript on $P_b$ matters. The [one-form calculation](GowdyVolumeUVChartForm.lean) changes the coordinate conjugate to $k$. This prescription compares the same geometric-mean log volume $G$ with the same threshold $c$. Its finite part is fixed by the centered prescription. It is a quantum definition by transport, with no assumed convergence of uncentered shifts.

For every $X,a,b,c$ and arbitrary common origin $r$ the following identities hold.
$$
 (V_r(a,b)Y)(k) = e^{ik(r(b)-r(a))}S_{\rm reg}(k;a,b)Y(k)\quad\text{a.e.},
 \qquad
 P_b(c;V_r(a,b)F_a X)=\|\mathbf 1_{(-\infty,c]}\mathcal F_k U_r(a,b)X\|^2.
$$
For continuous $r$, $V_r$ is a strongly continuous two-parameter unitary evolution. The state at one clock reading determines the entire history.

## Normalizable inputs

For affine $r(b)=sb$ the [launch domain](GowdyVolumeUVFrame.lean) is a dense complex linear subspace of $\mathcal H$. The proof uses [density of finite ray words](GowdyVolumeUVWordDense.lean), [measurability in momentum](GowdyVolumeUVFrameFibre.lean), and [cutting down the packet](GowdyVolumeUVLocalize.lean) to sets where all local difference quotients are bounded. [Dominated convergence](GowdyVolumeUVSectionDeriv.lean) then identifies the derivative in $L^2$ with the pointwise derivative times the packet. No sharp, nonnormalizable momentum eigenstate is used. An [approximation argument](GowdyVolumeUVFrameDense.lean) uses simple tensors.

This first density proof concerns differentiation at preparation. A single trajectory differentiable at **all** readings needs further bounds on the evolved high-frequency tail.
