# Quantum gravity from clocks · paused 31 December 2026

[Research plan](PLAN.md) · Local worktree on `research/quantum-gravity`, based on `4268c9a`. AI-assisted derivations and Lean proofs, pending independent review.

## What passed

[SplitGravity.lean](SplitGravity.lean) proves `ADM.Split.W.brackets`. For a polynomial, volume-weighted version of Lorentzian vacuum ADM on a periodic three-dimensional space, all three divided commutators approach the expected right sides between any fixed pair of polynomial quantum states. The same growing sequence of grids works for all three. The bracket of two normal deformations yields a spatial shift depending on the metric. `W.metric_response` compares it with an independently discretized shift, including any fixed finite list of further linear commutators.

The distinction between changing and freezing the metric is measurable in the [classical symbol test](SplitADMProbe.lean). The respective derivatives at the unit metric are −15 and −1. These numbers refer to classical symbols. They are not values of a quantum probability.

* [Equations, regulator and literature](SplitSources.md) specify the weight −5 smearings, symmetric projection and point splitting.
* [Classical limit](SplitLimit.md) and [ADM identities](SplitADM.md) cover smooth data and keep all derivatives of the field-dependent shift.
* [Wick contraction rules](SplitWick.md) and the [curvature check](SplitADMStencil.lean) give a single contraction for each pair after cancellation. Exactness on the grid refers to the actual lattice Poisson bracket. Continuum closure is a limit.
* [Fourier reconstruction](SplitWickLimit.md), [Hermiticity](SplitForm.lean) and [operator compositions](SplitTree.lean) locate the limit on a common test space. Products are taken **before** removing the cutoff.

## Where to resume

The result gives matrix elements. A vector representing every column, a common invariant operator domain, pointwise positive metrics, a physical inner product and a relational clock in this theory remain open. The [negative control](LieCompress.md) shows how fixed matrix tests alone can coexist with unrelated limiting dynamics. The next discriminating test is whether a nonzero normal can act on even one nonzero polynomial state.

1. Connect `W.encodes` for `normal f` to `Domain.normalData f`. Complete the [escaping Fourier packet test](SplitWickDomain.md) with explicit sine and cosine carriers and the completeness argument. Check the hypotheses before inferring any claim about Hilbert vectors.
2. Check a third nonlinear constraint against an independently discretized varying shift. The linear-probe proof cannot exclude new double contractions. The classical formulas in [SplitADM](SplitADM.md) supply the comparison.

## Other results saved at `c963265a`

For the marked positive metric law, the [ordered](GraphCurvature.md) and [skew](GraphSkew.md) rows have different obstructions. [Smearing](GraphSmearing.md) tests whether averaging removes them. [First-order currents](LapseFirst.md), [volume rescaling](LapseDress.md) and a [matching counterexample](LapseMatchNext.md) refine the hypotheses of the [two-lapse proof](LapsePair.md). These results concern a different representation from the Fourier forms.

In the reduced model the [uniform shear test](TorusShearUniform.md) uses one apparatus for a separated compact band and still requires reference durations. See also [autonomous records](TorusCanonicalAutonomous.md), [switching clocks](TorusCanonicalSwitch.md) and [coherent probes](TorusCanonicalShearGate.md).

## Verification boundary

Lean 4.24.0 incremental checks used `--trust=0 -DwarningAsError=true`. This checkpoint adds 135 registered Lean modules and 965 requested axiom reports. Its import roots were checked together. The last complete clean replay at `6ff19b67` covered 5,968 Lean files, 22,926 axiom reports, 23 exact scripts and 22 floating-point checks. A full clean replay of the current branch and independent physics review are pending.
