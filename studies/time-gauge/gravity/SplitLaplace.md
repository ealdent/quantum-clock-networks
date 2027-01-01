# A curvature stencil that passes both the bracket and axial-wave tests

The bracket theorem alone cannot select a lattice curvature operator. Two different choices pass exactly the same test against fixed polynomial states, yet give different energies to the same rapidly oscillating tensor perturbation. That distinction matters when one lets the states vary with the resolution.

## Which derivative changes?

Keep the torus, point splitting, volume weight, lapse, shift and symmetric metric projection of [the original model](SplitSources.md). Keep the centered first differences and mixed derivatives. Replace the twice-centered pure second derivative in the normal by
\[
 D_{+i}D_{-i}q(x)=\frac{q(x+he_i)-2q(x)+q(x-he_i)}{h^2}.
\]
[The implementation](SplitLaplaceBase.lean) uses two neighbor-minus-center differences. Its signed reversal gives the displayed sign. [All spatial derivatives converge](SplitLimitEdgeJets.md) for smooth lifts, including along moving points. [The support proof](SplitLaplaceFit.md) includes the center sample, so the point-splitting proof still applies.

In [SplitLaplaceGravity.lean](SplitLaplaceGravity.lean), `ADM.Split.Laplace.brackets` proves all three limiting pair identities for the modified normal and `metric_response` proves agreement with the separately constructed metric-dependent shift after any finite sequence of linear probes. The [continuum identification](SplitLaplaceContinuum.lean) handles the change of stencil inside the bracket. These are limits of matrix elements on fixed polynomial states. They do not produce a common physical state space or a theorem on three successive nonlinear commutators.

## A mode that distinguishes the regulators

Take the transverse traceless axial perturbation of [SplitDispWave](SplitDispWave.md) about the flat metric and zero momentum. With cosine amplitudes \(a,b\), independent phases and \(N\nmid 2k\), the degree-two coefficient of the spatially averaged unit-lapse constraint is
\[
 Q_2=\tfrac14(b^2+\omega^2a^2),\qquad
 \omega_0^2=(4-3\cos(kh))\frac{\sin^2(kh)}{h^2},\qquad
 \omega_1^2=\omega_0^2+16\frac{\sin^4(kh/2)}{h^2}.
\]
Here \(h=2\pi/N\). The [symbol bounds](SplitNyquist.md) give \(\omega_i^2\to k^2\) for each fixed \(k\) and \(\omega_1^2\ge 4k^2/\pi^2\) throughout the principal band. On the actual odd grids \(N=2j+21\), the integer mode \(k=j+10-m\) for fixed natural \(m\) is decisive. At \(a=1,b=0\), [`nyquist`](SplitLaplaceWave.lean) gives \(Q_{2,0}\to 7(m+1/2)^2/4\) while \(Q_{2,1}\to\infty\) and \(h^2Q_{2,1}\to4\). Thus even a grid with no exact alternating mode has spurious bounded energies near its upper edge under the original rule.

The same distinction between a centered derivative blind to the alternating mode and a nearest-neighbor second derivative appears in Calabrese, Hinder and Husa [[1]](https://consensus.app/papers/calabrese-hinder-numerical-stability-for-finite-difference/w:945ce6e2-e7d1-4f9a-8ff4-52c777de6fcc/?utm_source=chatgpt) [§4.2.2](https://arxiv.org/pdf/gr-qc/0503056#page=23). The two tensor coefficients here were computed from our own polynomial, including the other terms that contribute to curvature.

## What this comparison leaves open

These are coefficients of a constraint. Treating the pure wave as a family of solutions would require a further compatibility check. On the flat compact torus, the continuum translation charges of a perturbation must vanish for it to extend to a solution, as discussed by Higuchi and Schmieding [[2]](https://consensus.app/papers/higuchi-schmieding-supergravity-on-a-threetorus-quantum-linearization/w:d2851ae0-a3e6-4ad4-947e-a05a7ad74548/?utm_source=chatgpt) [§4](https://arxiv.org/pdf/1912.12246#page=18). The resulting question for the grid is whether any tangent with the indicated tensor component satisfies the **second** variation of the total constraint. The pair theorem and the band estimate by themselves give no answer about that tangent, stability in other sectors or unitary evolution.
