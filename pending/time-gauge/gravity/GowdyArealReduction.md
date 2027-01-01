# From the metric to canonical data in polarized Gowdy

The [earlier construction](SplitAreal.md) starts with a family of constrained three-geometries. Here we derive which variables the wave labels describe and retain the scale and its momentum. The [global chart theorem](GowdyArealReductionChart.lean) applies to general periodic polarized data. Only the specialization at the end uses the constant-field launch.

The calculation assumes the areal ansatz with a marked torus and orientation $\epsilon=\pm1$. We divide out the coordinate volume of the two Killing directions and use the project's ADM sign and coupling convention.

## Action and scale

Write $L>0$, $R=LT>0$, $u=T\partial_T\phi$ and $w=\partial_x\phi$. The spatial metric is the restriction of
\[
  L\,\mathrm{diag}(-e^{\gamma-\phi},e^{\gamma-\phi},T^2 e^{-\phi},e^\phi).
\]
[The canonical momentum](GowdyArealFormBase.lean) uses the determinant, inverse diagonal components, oriented normal derivative and trace subtraction. [The moving-slice calculation](GowdyArealActionClock.lean) contracts this momentum with the actual derivative of the metric along the path. With $\Theta$ denoting this contraction per unit $x$,
\[
 \Theta+\epsilon\,\delta(L\gamma)=
 \epsilon L u\,\delta\phi+\epsilon(\gamma+u-2)\,\delta L
 -\epsilon\frac{u^2/T+Tw^2}{2}\,\delta R .
\]
At fixed $L$, the corresponding [Hamilton equations](GowdyArealActionRates.lean) are equivalent to the scalar wave equation. Here $\phi$ is part of the vacuum metric.

Set $Q=\sqrt R\,\phi$, $P=\epsilon L(u+\phi/2)/\sqrt R$, $\ell=\log L$. These fields include their spatial means. Define
\[
 \Pi_\ell=\epsilon L\!\int_0^{2\pi}(\gamma+u-2+\phi^2/4)\,dx,\qquad
 H_R=\epsilon\!\int_0^{2\pi}\frac{P^2+Q_x^2+L^2Q^2/(4R^2)}{2L}\,dx.
\]
Then
\[
 \int\Theta\,dx+\epsilon\,\delta\!\int L(\gamma+\phi^2/4)\,dx
   =\int P\,\delta Q\,dx+\Pi_\ell\,\delta\ell-H_R\,\delta R .
\]
[ReductionPath](GowdyArealReductionPath.lean) proves the local law. [ReductionIntegral](GowdyArealReductionIntegral.lean) integrates it for differentiable paths with continuous variation fields. [ReductionExact](GowdyArealReductionExact.lean) proves the boundary term is a total derivative for a jointly smooth enough density on the positive parameter half-plane. [ReductionMotion](GowdyArealReductionMotion.lean) checks these hypotheses on the physical trajectory and moving paths with fixed solution fields. [ReductionScale](GowdyArealReductionScale.lean) makes the change from $L$ to its logarithm. The alternative convention $\widehat Q=\sqrt L Q$ requires a [different scale momentum](GowdyArealCanonicalHat.lean).

## What is free, and what is constrained

For arbitrary canonical $Q\in C^2$, $P\in C^1$, any $\ell,\Pi_\ell\in\mathbb R$ and positive $R$, a periodic solution exists precisely when both data are periodic and
\[
                  \mu=\int_0^{2\pi}P\,\partial_x Q\,dx=0 .
\]
The [inverse](GowdyArealReductionData.lean) recovers the original Cauchy data. The derivative term added to the translation charge integrates to zero. Varying $\gamma(T,0)$ by $c$ shifts $\Pi_\ell$ by $2\pi\epsilon L c$. Thus the prescribed momentum determines exactly the missing constant of the metric. [Existence and uniqueness](GowdyArealReductionChart.lean) concern fields on the positive half-plane in the chosen coordinates. [Flow](GowdyArealReductionFlow.lean) transports the complete constrained data between any two positive areas, with exact identity, composition and inverse laws. It precedes quotient by the common translation.

The [canonical two-form](GowdyArealReductionPair.lean) comes from differentiating the one-form on affine variations. The scale pair contributes $d\ell\wedge d\Pi_\ell$. The first variation of $\mu$ pairs a variation with $(Q_x,P_x)$. Which directions actually integrate to smooth curves on the constraint surface?

* For smooth nonconstant data, every direction with $D\mu=0$ is the derivative of a globally defined quadratic curve on the constraint surface. [The construction](GowdyArealCurveQuadratic.lean) chooses a correction of order two that cancels the momentum of the first-order perturbation exactly.
* When both fields are constant the linearized test accepts every direction. A velocity $v$ is [actually possible](GowdyArealCurveSmooth.lean) precisely when $\mu(v)=0$ as well. At these points even the set of velocities need not be a vector space.

Testing against all realizable velocities, the [null directions](GowdyArealReductionCone.lean) have zero scale components and are exactly multiples of $(Q_x,P_x)$. At constant data only the zero vector remains. This does not assert the orbit space is everywhere a smooth manifold.

## Evolution and oscillator normalization

The [variation theorem](GowdyArealReduction.lean) checks the first variation of $H_R$ against any periodic test direction, including simultaneous changes of the field and scale. The [scale momentum equation](GowdyArealReductionBack.lean) follows from the metric constraints themselves. The only spatial boundary contribution is an integral of a second spatial derivative, which vanishes by periodicity. In these coordinates
\[
 Q_R=\epsilon P/L,\quad
 P_R=\epsilon(Q_{xx}/L-LQ/(4R^2)),\quad
 \ell_R=0,\quad
 (\Pi_\ell)_R=-\partial_\ell H_R\big|_{Q,P}.
\]
This last equation describes classical response. Its operator version requires a domain, an ordering and control of the vacuum terms.

For frequency $k>0$ each real oscillator has coordinates $(\sqrt{k}\,Q_k,P_k/\sqrt{k})$. The [flow on these labels](GowdyArealReductionEvolution.lean) equals the previous mode transfer with its off-diagonal entries multiplied by $\epsilon$. The [unit-area launch](SplitArealReduction.lean) is the previous pure momentum label multiplied by $\epsilon\sqrt L$. At general $L$ this factor matters for any interpretation of preparation amplitude. The earlier large-amplitude risk bound alone does not keep a classical geometry fixed.

## Relation to prior work

[Torre's phase-space treatment](https://arxiv.org/pdf/gr-qc/0206083#page=7) [[1]](https://consensus.app/papers/torre-quantum-dynamics-of-the-polarized-gowdy-t3-model/w:3199a05d-d404-42c2-9c4b-0787d1e370c5/?utm_source=chatgpt) separates a global conjugate pair from the field. His [analysis of observables](https://arxiv.org/abs/gr-qc/0508008) [[2]](https://consensus.app/papers/torre-observables-for-the-polarized-gowdy-model/w:7ac00943-e51d-47d2-891c-e8e810daa76e/?utm_source=chatgpt) identifies the singular constraint surface. [Corichi, Cortez and Mena Marugán](https://arxiv.org/pdf/gr-qc/0603006#page=6) [[3]](https://consensus.app/papers/corichi-cortez-quantum-gowdy-t3-model-a-unitary-description/w:970243b2-2109-4ac0-b010-ba5ffe3de730/?utm_source=chatgpt) analyze a field rescaling leading to unitary dynamics. The purpose of these Lean calculations is to check the reduction in this repository's conventions. They establish neither priority nor a reduction of unrestricted four-dimensional gravity.
