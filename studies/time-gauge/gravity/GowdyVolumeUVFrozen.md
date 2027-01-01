# Self-adjoint Hamiltonians at each log area

[`fibre_selfAdjoint` and `row_selfAdjoint`](GowdyVolumeUVFrozenSelf.lean) establish self-adjointness of the [instantaneous Jacobi operator](GowdyVolumeUVRow.md) at every fixed real $b$ and affine slope $s$. The first statement holds for either sign of $k\ne0$. The second holds on the entire signed momentum integral. The domain in the latter is precisely the square-integrable sections with square-integrable image in the closed row graphs almost everywhere. No boundary condition between positive and negative momenta is inserted. In the fibre, this proves essential self-adjointness on the specified linear span of finite squeezed words.

## Why the two time parameters matter

In physical evolution $b$ changes, so the operator changes. Hold $b$ fixed instead and ask if one can solve the resulting autonomous equation for all auxiliary times $t\in\mathbb R$. We can. Here is a construction that does not assume self-adjointness of the operator it tests.

1. For each mode put $g=k e^{-b}/(8\pi(n+1))$, $\rho=\sqrt{1+g^2}$, $\tau=1+g^2/2$. The [two spinor frequencies](GowdyVolumeUVFrozenBase.lean) are $\lambda=(\tau-\rho)/(2g)$ and $\lambda+\rho/g$. Keeping the sign of $g$ matters. [Their explicit matrix action](GowdyVolumeUVFrozenIdent.lean) preserves the indefinite form. Preservation of squeezed-state inner products gives a [unitary group](GowdyVolumeUVFrozenUnitGroup.lean). The [strong derivative](GowdyVolumeUVFrozenRow.lean) is the prescribed row, including its scalar part.
2. For $|g|\le1$ the [vacuum overlap](GowdyVolumeUVFrozenEstMetric.lean) $z$ between two auxiliary times satisfies
$$
 |1-z|\le128g^2|t-u|,\qquad 1-\Re z\le128g^2|t-u|^2 .
$$
   Since $\sum_n g_n^2<\infty$ and only finitely many factors of a test word differ from the vacuum, [the infinite product and its strong derivative exist](GowdyVolumeUVFrozenTower.lean). [Restoring the phase](GowdyVolumeUVFrozenPath.lean) $e^{ikst}$ gives solutions in the **same closed graph** for every auxiliary time. [Measurability](GowdyVolumeUVFrozenMeas.lean) and momentum localization give a dense set of such solutions in the direct integral.
3. For a closed symmetric $H$ suppose $v$ is orthogonal to the range of $H+i\sigma$ for $\sigma=\pm1$. Then $e^{\sigma t}v$ solves the weak equation. Its overlap with any complete strong orbit is constant. The strong orbit has constant norm, so taking $\sigma t\to-\infty$ makes this overlap zero. [Density forces $v=0$](GowdyHistoryAutonomousBase.lean). Both ranges are closed by $\|(H\pm i)x\|^2=\|Hx\|^2+\|x\|^2$, hence [both are onto](GowdyHistoryAutonomous.lean).

The unitary physical propagator, its weak uniqueness and its strong solutions were proved separately. The fixed-$b$ result alone does not give a theorem about evolution with varying coefficients. It also leaves open whether the instantaneous domain coincides with the entire set of data differentiable in physical time.

## Relation to earlier work

[Torre, Section 6](https://arxiv.org/pdf/gr-qc/0206083#page=17) uses the fixed-Hamiltonian question in a Gowdy representation where physical evolution presents a separate problem [[1]](https://consensus.app/papers/torre-quantum-dynamics-of-the-polarized-gowdy-t3-model/w:3199a05d-d404-42c2-9c4b-0787d1e370c5/?utm_source=chatgpt). [Corichi, Cortez and Mena Marugán](https://arxiv.org/abs/gr-qc/0603006) construct unitary dynamics for a rescaled field [[2]](https://consensus.app/papers/corichi-cortez-quantum-gowdy-t3-model-a-unitary-description/w:970243b2-2109-4ac0-b010-ba5ffe3de730/?utm_source=chatgpt). The proof here concerns the particular shear, scalar subtractions and signed direct integral above, in the restricted polarized sector with balance at each frequency. It asserts no priority for the fixed-time method and makes no extension to unrestricted ADM.
