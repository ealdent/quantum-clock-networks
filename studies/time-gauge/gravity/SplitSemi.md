# A common classical limit for the constraint algebra

Theorem [`universal`](SplitSemi.lean) holds for the **same choice of grid-dependent fluctuation threshold** for every smooth classical configuration, every fixed finite list of bracket trees and every fixed polynomial state. A tree may contain repeated normal and spatial deformations in any order. The empty list gives the identity.

## What tends to what

Use the torus, normalized spatial integral and nine pairs of fields in [SplitSources](SplitSources.md). At step \(j\) the side has \(N=2j+21\) sites and \(M=N^3\). Take the sampling \(x_j\) of smooth real data \(x\). For every site and field label \(a\), use

\[
 Z_{j,a}=x_{j,a} I + d_j \phi_{j,a},\qquad
 C^{\rm Wick}_{j,ab}=d_j^2 C_{j,ab},\qquad
 [A,B]_j=-i(AB-BA)/d_j^2 .
\]

Here \(\hbar_j=d_j^2\). Each leaf uses the displaced Wick rule. Each fork uses the displayed commutator on the polynomial domain. The resulting operator product is `raw`. The input state \(v\) and the Hilbert space of Fourier occupations are fixed. The smooth background is a parameter of the operators.

There exists a positive sequence \(\delta_j\to0\) such that whenever \(0<d_j\le\delta_j\) eventually,

\[
 \left\|\,\iota\!\left(\prod_{t\in w} \widehat t_j\;v\right)
      -\left(\prod_{t\in w} t_{\rm continuum}(x)\right)\iota(v)\right\| \longrightarrow 0 .
\]

Order on the left is the given list order. The function on the right is calculated by the classical continuum Poisson bracket recursion. No uniformity in the number of brackets or in the input state is claimed. Grid refinement here is simultaneous with the loss of quantum fluctuations.

## What the theorem checks in gravity

[`Small.pairs`](SplitSemiADM.lean) gives the normal–normal, shift–normal and shift–shift relations with the original weight −5 lapse convention. [`Small.triple`](SplitSemiADM.lean) gives, for three normals,

\[
  C(\mathrm{lapseRate}(\beta(x;f,m),u))(x)
    +D((\partial_q\beta)\dot q_u)(x).
\]

The second term differentiates the metric-dependent shift. At the positive unit metric with the sine momentum of [the probe](SplitADMProbe.lean), follow the pair by a trace momentum commutator. Keeping the metric dependence gives −15 and freezing it gives −1. `Small.dynamic` proves a limiting difference of −14 times the input vector. `Small.after_pair` permits the independently discretized shift in the middle of a fixed product.

[`Small.response_limit`](SplitSemiObservable.lean) identifies the limit for an arbitrary stencil observable with its directional derivative along the Hamiltonian vector field of another stencil. Smooth measurements of the metric give the normal velocity `qdot`. Under a shift the two measured fields give the Lie derivative of the metric and the momentum density rate. These are infinitesimal tests. Exponentiation and a physical state space for all constraints would require further arguments.

## Why a common threshold exists

1. [Polynomial commutator calculus](SplitSemiLie.lean) uses the exact Leibniz rule to cancel the commutator divisor before taking limits. [Displaced Wick words](SplitSemiWick.md) and [lattice derivatives](SplitSemiClass.md) give the correct classical symbol. [Vector evaluation](SplitSemiEval.md) handles finite products.
2. On each finite grid [compactness](SplitSemiUniform.lean) gives a bound on the whole box \(|x_{j,a}|\le j+1\). [Finitely many tests](SplitSemiLevel.lean) at level \(j\) cover bounded syntax and a finite, exhausting list of input occupations. Smooth coefficients enter as weights outside those tests.
3. Choose a [positive radius](SplitSemiRadius.lean) so that the tested norm errors and the radius itself are bounded by \((j+1)^{-(j+1)}\). [The expansion](SplitSemiTail.md) costs at most [polynomial growth](SplitSemiMass.md) for each fixed expression. Thus `Small.rapid` proves decay faster than every inverse power for the error against the *lattice* prediction, even on varying data in the box.
4. Only then use [the continuum stencil theorem](SplitLimit.md). Its discretization error has its own rate.

The choice of radius is nonconstructive. There is no claim that all superpolynomially small sequences suffice or that this rate is necessary. At **zero** background, the [homogeneity calculation](SplitSemiScale.md) and [physical trace test](SplitSemiCritical.md) prove that one order-22 divided trace vanishes precisely when \(\hbar M\to0\). This is a necessary test for that measurement. It supplies no upper bound on the whole algebra.

At fixed nonzero \(\hbar\) none of the limiting claims above follow. In particular the earlier [three-normal obstruction](SplitThree.lean) remains. The limiting state dependence in this theorem is entirely classical.
