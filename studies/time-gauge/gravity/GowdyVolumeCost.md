# What a scalar energy subtraction can repair

Work with the [two signed clocks](GowdyVolumeCrossing.md) at each regulator, using the same initial wavefunction for comparisons. Replace $C(t)$ by $C(t)-d(t)I$ for continuous real $d$. This changes the Hamiltonian by $-d(t)/k$. The choice can depend on the regulator. Define

$$
 \lambda(t)=\inf_{\|v\|=1}\langle v,C(t)v\rangle,\qquad
 D_d(a,b)=\int_a^b d(t)\,dt .
$$

## Admissibility and experimental distinction

* The probability cone with speed $3/4$ holds for all intervals and all input vectors [exactly when](GowdyVolumeSubtractFloor.lean) $d(t)\le\lambda(t)$ everywhere. If this fails at $a$, one input and threshold witness violations arbitrarily soon to its future. This tests the stated cone, leaving open any weaker notion of a clock.
* The [relative phase](GowdyVolumeSubtractPhase.lean) in momentum space is $\exp(iD_d(a,b)/k)$. Larger action means larger probability below **every** volume threshold, in the weak order. For **each** nonzero packet some threshold has strict inequality if the actions differ. Thus one packet and its [entire cumulative law](GowdyVolumeSubtract.lean) identify the finite-regulator action. A common scalar phase would leave every probability unchanged.
* With the canonical square root in the [two-component volume representation](GowdyVolumeUnitary.md) and finite nontrivial wave space, unrestricted pairs are allowed [if and only if](GowdyVolumeCostRange.lean) $d(t)<\lambda(t)$ almost everywhere. The maximal subtraction $d=\lambda$ always imposes a restriction. No continuous choice of a ground vector is needed.

## How close to the ground energy

Write $F_d(t,c)=\Pr_d(G\le c\mid b=t)$, with initial data $X$ at log area zero. For $a\le b$, $l\le r$, $R\ge0$ and $\|X\|\le1$, [the unused-action bound](GowdyVolumeCostTail.lean) gives

$$
 (D_\lambda-D_d)(a,b)
 \left[F_d(b,r)-F_d(a,l)-4\|\mathbf 1_{|k|>R}X\|\right]
 \le (r-l)R^2 .
$$

This uses the current of the momentum-weighted packet and integrates the time-dependent spectral gap over the whole interval. It also holds with any admissible $e$ above $d$ on that interval in place of $\lambda$. Substantial unused action on short intervals counts just as much as the same total spread over the evolution.

Consider normalized data on varying wave spaces. Suppose the initial scale $k$ and the volume reading at log area zero are both tight. Then for any fixed $b$ of either sign [the criterion](GowdyVolumeCostCriterion.lean) is

$$
 \text{tight volume at }b\text{ under }d
 \iff
 \begin{cases}
 \text{tight volume at }b\text{ under }\lambda,\\
 |D_\lambda(0,b)-D_d(0,b)|=O(1).
 \end{cases}
$$

Necessity of the action bound follows by choosing fixed thresholds and $R$ to keep the bracket above $1/2$. For sufficiency, a [bounded reciprocal phase](GowdyVolumeTightFamily.lean) preserves tightness in position. Tight position itself [controls the weight near $k=0$](GowdyVolumeTightNarrow.lean). Away from zero use the upper travel bound for the scalar $1/k$ evolution. This part needs no upper momentum cutoff.

On the [refining two-field rotor](GowdyVolumeEscape.md), $\lambda\ge cN^2$ on a fixed compact interval for all sufficiently fine grids. [The leading term](GowdyVolumeCost.lean) is therefore compulsory for tight readings at both ends with tight unscaled momentum. The subtraction must track the integrated ground energy to bounded **absolute** error. The same error bound holds on every subinterval. No claim of a pointwise bounded residual follows.

Whether the maximal subtraction actually gives tight evolution for a specified refining radiation state is still a dynamical problem. In particular [the generator residual](GowdyVolumeSubtractDiverges.lean) can diverge for normalized perturbations tending in norm to any prescribed normalized sequence in the cyclic wave spaces, at bounded nonzero signed scales and even allowing prescribed spectral shifts. That instability concerns the unbounded generator. Norm convergence of states still controls bounded event probabilities.
