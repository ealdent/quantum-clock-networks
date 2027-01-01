# A positive-energy clock and the spatial inverse test

Start from the [common constraint representation](SliceDirect.md). At a
fixed event the metric is a matrix of commuting multiplication operators
on \(H=L^2(\mathbb R,d\eta)\). The Fourier generator \(P\) of history
translations on \(H\) has energies of either sign. We want positive
energy, the same geometric measurements and the same deformation algebra.
Here are two ways to change the generator and the exact price of each.

## Restrict the states

Let \(J:H_+\hookrightarrow H\) include the nonnegative Fourier subspace.
The unitary group on \(H_+\) intertwines translations, with generator
multiplication by \(k\ge0\) in the Fourier representation. The [domain
and spectrum](SliceHardyEnergy.md) are checked for the strong generator.
Every strictly positive expectation occurs, zero is approached and
there are no normalizable eigenstates. The Fourier frequency is conjugate
to the history label. We use \(\hbar=1\) in these energy estimates.

Transfer a bounded observable by \(C(A)=J^* A J\). `Hardy.pairing`
preserves individual matrix elements on embedded states. `tick_orbit`,
`tick_mean` and `tick_bounds` give exact covariance, probabilities and
effect bounds for the shear meter. A single packet retains an arbitrarily
large fraction of its classical reference speed on the whole inner window.
[Rate](SliceHardyRate.md), [necessary costs](SliceHardyCost.md) and
[finite bandwidth](SliceHardyBudget.md) treat each duration on the same
scale. For rate fraction \(c>0\), \(T\langle P\rangle\ge c^2/256\) and
\(T\Delta P\ge c/8\). For fixed \(0<c<1\), a single template rescaled in
time realizes this inverse-duration dependence. The statement concerns a
probability slope. Estimating an unknown time from a single outcome is a
separate requirement.


## Why the exact geometry fails

Write \(L_A=AJ-JC(A)\). For a self-adjoint \(A\),
\[
  C(A^2)-C(A)^2=L_A^*L_A.
\]
If this vanishes for a continuous bounded real multiplier, its compression
commutes with every compressed translate. The semibounded group theorem
in [SliceExclusion](SliceExclusion.md) freezes that orbit. The
[boost approximation](SliceHardyBoost.md) is faithful on multipliers,
so the original function is constant. This proves `meter_leaks`.
`tick_leaks` applies it to the physical meter and `tick_noncentral`
bounds the commutator from below by a positive constant times the
delay along arbitrarily small positive delays.

There is a direct test using the same inverse three-metric that raises
the spatial index in the lapse bracket. At time \(t\) and position \(x\),
let \(A\) be the induced spatial metric and \(B\) its pointwise inverse.
[SliceSpatial](SliceSpatial.md) checks both products and identifies the
raising action. For every launch, gauge and point, `Hardy.wrong_raise`
proves
\[
  |t|\le T/2 \quad\Longrightarrow\quad C(B)C(A)\ne I_3
\]
with entrywise compression. No approximate commutator assumption enters.

For the key step suppose instead that \(C(B)C(A)=I_3\). On columns of
three states set \(v=C(A)u\), \(z=BJv-Ju\), with \(J\) applied entrywise.
Then \(J^*z=0\) and \(Az=Jv-AJu\) gives \(J^*Az=0\). Hence
\(\langle z,Az\rangle=0\) by symmetry. [Strict positivity](SliceDefinite.md)
forces \(z=0\). Thus \(AJu=JC(A)u\) for every column. This would make
the mean of the three diagonal entries preserve the sector. It is a
moving scale multiplier, contradicting `trace_leaks`.


A second obstruction persists even if the inverse is replaced. For
\(|t|<T/2\), at any \(x\), `upper_loss` and `lower_loss` each select one
component \(F\) of the compressed spacetime tensor. There is \(c>0\)
such that any candidate \(W\) agreeing with that component at time
\(t\) across space and satisfying
\[
 \{y:[W(t,y),W(s,x)]=0\ \text{for all }s\text{ sufficiently near }t\}
 \quad\text{dense}
\]
has \(\|F(s,x)-W(s,x)\|>c|s-t|\) throughout a punctured neighborhood.
The neighborhood may depend on \(W\). The constant is independent of it.
The derivative calculation is in [SliceFamilyDerivative](SliceFamilyDerivative.md).
`no_upper` and `no_conormal` exclude the specified local representations
at a single horizontal launch. `no_lower` and `no_lower_conormal` also
exclude the compressed lower tensor as their local inverse. The hypotheses
include the tested coordinate action and access to tilted surfaces.
They leave open changes to that action, nonlocal fields and other clocks.

## Keep the whole space

[SliceFold](SliceFold.md) uses \(|P|\) on all of \(H\). Multiplication,
the index-raising law and the common embedding domain are unchanged.
Positive-frequency states translate forward and negative frequencies
translate backward. A measurement can change this split. A single matrix
element in the positive sector agrees exactly with compression.
[SliceFoldBranch](SliceFoldBranch.md) compares finite sequences including
the effects of leaving the sector.

In both constructions, boosting a fixed packet gives a useful limit.
`recovered_inverse` takes every entry of the nonzero inverse defect on
\(J^* e^{in\eta}\psi\) to zero in norm as \(n\to\infty\).
It gives no convergence in operator norm. The full-space dispersion
relation and the choice of an oriented sector are physical inputs.


## Context

[Egusquiza and Muga](https://arxiv.org/abs/quant-ph/9905023) use dilation
to construct a time-of-arrival POVM. [Brunetti and Fredenhagen](https://arxiv.org/abs/quant-ph/0207048)
study uncertainty for time-of-occurrence observables.
[Fewster and Loveridge](https://arxiv.org/abs/2611.21768) investigate
the conflict between positive relativistic spectrum and localization of
translation reference frames on Minkowski space. These provide motivation
and comparisons. The spatial inverse identity and the local tests above
use the specific embedding and Einstein data developed here. This study
makes no priority claim.
