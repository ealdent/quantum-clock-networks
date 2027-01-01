# A moving area and the failure of finite spatial closure

**Test.** Changing coordinates should preserve admissible data. At a common zero of the constraints, a nonzero Poisson bracket means one constraint flow changes another constraint to first order.

Use the [exact family](SplitAxialShell.md) on the three-torus with \(N=n+1\) sites per side and \(h=2\pi/N\). The [nodal generator](SplitNodeShift.lean) evaluates shift derivatives by centered differences and translates the metric by eight sites along coordinate zero.

## What a spatial bracket measures

At identity metric with any momentum, let \(\bar A\) be the mean of \(\sqrt{q_{11}q_{22}-q_{12}^2}\). Its [instantaneous rate](SplitAxialRate.md) under unit lapse and any nodal shift is \(\dot{\bar A}=-\operatorname{mean} P^{00}\) for either curvature prescription. The calculation does not assume preservation.

Take \(X=\cos(kx_0+\delta)e_0\), \(Y=\sin(kx_0+\delta)e_0\). [`identity`](SplitLongClock.lean) proves
\[
   \{D[X],D[Y]\}=-\dot{\bar A}\,F_n(k),\qquad
   F_n(k)=2\left(\frac{\sin(kh)}h\right)^2\sin(8kh).
\]
The [site calculation](SplitLongPhase.lean) retains the translation in the *variation* even at a constant metric. For odd \(N\) with \(N\nmid 2k\) the factor is nonzero. On the family the area rate is \(-tp\), independent of both transverse profiles. Thus a running area gives an explicit failure of first-class closure at a common zero of every constraint.

The [longitudinal null space](SplitAxialKernel.md) consists of constant samples for odd \(N\) and nonzero constant \(P^{00}\). For the [quadratic translation charge of a wave](SplitTranslationCharge.md) to vanish in the stated nondegenerate case, its momentum phase must equal its metric phase plus \(8kh\) modulo \(\pi\).

## Quantum test and refinement

For the displaced polynomial operators with \(d\ne0\), [all single constraints](SplitLongQuantum.lean) have zero vacuum mean on this family. The [commutator expectation](SplitNodalWick.md) divided by \(i d^2\) is precisely the bracket above. Thus this vector cannot lie in both kernels if the bracket is nonzero. With \(\sigma_X=\|\widehat D[X]\Omega\|\) and \(\hbar=d^2\), [symmetry and Cauchy–Schwarz](SplitLongNoise.lean) give
\[
    2\sigma_X\sigma_Y\ \ge\ d^2\,|\dot{\bar A}|\,|F_n(k)|.
\]

[`fixed_rate` and `fast_rate`](SplitLongLimit.lean) prove \(F_n(k)/h\to16k^3\) for fixed \(k\), while for \(N=32(j+1)+1,\ k=j+1\) one has \(h^2F_n(k)\to2\sin^2(\pi/16)>0\). The shifts remain bounded in magnitude while their derivatives grow. [Both limits](SplitLongEscape.lean) apply to the divided signal on the same homogeneous solution \(p=t=1,a=b=0\), for any nonzero \(d_j\). The residual product diverges on the moving test whenever \(d_j^2|\dot{\bar A}_j|\) stays bounded below by a positive constant, even for general momenta at identity metric. This leaves other states, other regulators and fixed-test continuum limits open.

## Context

[Lang and Schander](https://arxiv.org/abs/2305.10097) study a lattice canonical algebra with a different discretization [[1]](https://consensus.app/papers/lang-schander-quantum-geometrodynamics-revived-i-classical/w:9e678ce2-3d50-45ee-980f-9ec10cf31eb0/?utm_source=chatgpt). [Bonzom and Dittrich](https://arxiv.org/abs/1304.5983) construct discrete deformation algebras in three dimensions and in restricted four-dimensional sectors [[2]](https://consensus.app/papers/bonzom-dittrich-dirac’s-discrete-hypersurface-deformation-algebras/w:aad252c4-2bbf-43ea-9596-5847e6bfe6c0/?utm_source=chatgpt). The tests here concern the explicit point displacement and Wick ordering in this repository. The numbered links record the Consensus literature search. No priority claim is made.
