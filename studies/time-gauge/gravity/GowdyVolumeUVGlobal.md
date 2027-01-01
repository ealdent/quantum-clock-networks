# A dense set of strong solutions at every clock reading

Let $a,b$ denote log area. Use the [regular momentum variable and transported detector](GowdyVolumeUVFrame.md) for the **same balanced nonzero modes** of polarized Gowdy. At fixed affine drift $s$ write $V(a,b)=V_{r}(a,b)$ with $r(b)=sb$ and put
$$
 \mathcal D_a=\{X\in\mathcal H:\ t\mapsto V(a,t)X
       \text{ is norm differentiable at every }t\in\mathbb R\}.
$$
The [all-time domain theorem](GowdyVolumeUVGlobal.lean) gives
$$
 \overline{\mathcal D_a}=\mathcal H,\qquad
 V(a,b)\mathcal D_a=\mathcal D_b.
$$
One choice of initial state works at every time. This is stronger than having a separate dense domain at each launch. The domains are transported. Their equality as subsets in a fixed frame is a different question.

## The high-frequency step

Write $w=8\pi\nu/k$, $g=e^{-b}/w$, with $\nu=n+1$. In the [regular spinor equations](GowdyVolumeUVShearEvolve.lean) the second component evolves with diagonal frequency of order $\nu$. An estimate $v=O(1/\nu)$ would leave a derivative of order one. Instead differentiate
$$
 e^{i w e^b}\big(v+g^2u/4\big).
$$
The order-$g$ terms cancel. [Uniformly on a compact interval containing preparation](GowdyVolumeUVSpinUV.lean), the vacuum evolves with $|v|\le C |k|^2/\nu^2$ at high frequency for bounded $|k|$. The [difference estimates](GowdyVolumeUVSpinDiff.lean) then control the variation of $v$ by $C_k |b-c|/\nu$.

At each frequency let $z_n$ be the overlap between the states at $c$ and $b$. The [inverse overlap identity](GowdyVolumeUVSpinMetric.lean), [bounds on the finitely many low modes](GowdyVolumeUVSiteBound.lean) and the preceding estimate yield [summable weights](GowdyVolumeUVSpinOver.lean) with
$$
 |1-z_n|\le w_n|b-c|,\qquad
 1-\operatorname{Re}z_n\le w_n |b-c|^2.
$$
The distinction is essential. A first-order phase along an evolved state is allowed. [Multiplication](GowdyVolumeUVPhaseProd.lean) gives a real deficit bounded by $(S+S^2)|b-c|^2$ with $S$ the sum of the weights in the product. This gives both [local Lipschitz control](GowdyVolumeUVTowerLip.lean) and a [vanishing error in the slopes](GowdyVolumeUVPhasePass.lean). The [relative evolution](GowdyVolumeUVGlobalProduct.lean) transfers a derivative at a moving vector to a derivative at the original product vacuum in the tail.

For a finite word of squeezed rays the [strong series](GowdyVolumeUVGlobalTower.lean) differentiates the evolving state at a **general** endpoint. Insert the [Jacobi row velocity](GowdyVolumeUVSmoothJac.lean) into each evolved oscillator, leave the others in their evolved states, sum in order of frequency and [add the derivative of the common phase](GowdyVolumeUVGlobalWave.lean). On [simultaneously localized scalar packets](GowdyVolumeUVDiagonal.lean) the strong derivative exists in the direct integral. This uses one sequence of cuts for all intervals $[-j,j]$, with [summable approximation errors](GowdyVolumeUVDiagonalBase.lean). For each reading the fibre formula holds almost everywhere. No common exceptional set over all readings is asserted.

## Strong generator and weak uniqueness

In [GowdyVolumeUVGenerator](GowdyVolumeUVGenerator.lean) put
$$
 H_b z=i\,\left.\frac{d}{dt}V(b,t)z\right|_{t=b},\qquad z\in\mathcal D_b .
$$
This [densely defined generator is symmetric and closable](GowdyHistoryGenerator.lean). It gives $iX'(b)=H_bX(b)$ for the regular trajectories. On the dense packet family the mode-sum formula above computes its action.

For arbitrary initial data the following weaker statement still determines the history uniquely. A norm-continuous curve $Y$ is an orbit if and only if at every $b$, for every **fixed** $z\in\mathcal D_b$,
$$
 \left.\frac{d}{dt}\langle z,Y(t)\rangle\right|_{t=b}
  =-i\langle H_bz,Y(b)\rangle .
$$
Only the scalar pairing needs to be differentiable. The [difference quotient argument](GowdyHistoryWeak.lean) lets the test vector follow a strong trajectory, making the overlap constant. [Density gives uniqueness](GowdyHistoryWeakUnique.lean).

This identifies a Hamiltonian defined using the evolution. To specify it from the instantaneous rows alone, one must still compare operator graphs. Symmetry and closability by themselves do not establish self-adjointness.
