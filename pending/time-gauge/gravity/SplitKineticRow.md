# Independence of kinetic moments at distinct sites

Import `SplitKineticRow`. The theorem [ADM.Split.Moment.kinetic_row](SplitKineticRow.lean) verifies all the [finite row conditions](SplitIIDBase.lean) in the unit-amplitude site vacuum. The result holds on every grid and for every choice of complex weights.

Write L for the vacuum matrix element and [K(x)](SplitKineticRowBase.lean) for the Wick quantization of the degree-ten kinetic block at x. The vacuum has L(1) = 1. Each K(x) has zero mean and second moment [V > 0](SplitMomentVariance.lean). The K(x) commute with each other. For any finite set T excluding x and any natural powers p and q,

\[
L\!\left(K(x)^p\left(\sum_{y\in T} b(y)K(y)\right)^q\right)
=
L(K(x)^p)\,
L\!\left(\left(\sum_{y\in T} b(y)K(y)\right)^q\right).
\]

## Why the factorization survives powers

[wickSpan](SplitKineticRowSpan.lean) is the complex linear span of all Wick words using a specified set of labels. Products stay in this span because Wick contractions only delete letters. The empty word supplies the identity. Distinct sites have zero cross-contractions in both orders. Multiplying a word at x by a word on its complement therefore concatenates the two words. Permutation symmetry gives commutation, and the vacuum kills every nonempty word. Linearity gives the same identities for the two spans. [site_factor](SplitKineticRow.lean) applies this to arbitrary polynomial operators from the two spans, including the powers above.

## Uniform bounds

For C bounding the [kinetic coefficient mass](SplitCost.lean), [K_power_bound](SplitKineticRow.lean) and the [ordered word estimate](SplitCloud.lean) give
\[
|L(K(x)^p)| \le \operatorname{cost}(10p,p)\, C^p.
\]
This bound is uniform over grids and sites. Its dependence on p is unrestricted. The result supplies the algebraic moment hypotheses for weighted sums. It does not require a joint spectral measure or a choice of self-adjoint extension.
