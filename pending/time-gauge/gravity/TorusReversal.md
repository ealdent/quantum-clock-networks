# What remains of a clock without a direction reference?

[The survey](TorusGravitonSurvey.md) recovers the sign of \(H=-c/4\). This relies on the detector distinguishing opposite momenta. Three results separate that capability from reading an interval.

1. With only reversal-invariant effects, the two branches have **identical probabilities** for every \(h\) for a reversed pair of inputs. This includes the same vacuum on both branches.
2. A single invariant finite measurement still estimates the signed change in log scale \(t-x\) and the **magnitude** of the central proper duration \(|(t-x)/H|\). With \(|t-x|\ge\eta>0\), it also recovers \(x,t\) in order and \(|k|\), where \(k=e^{-s}/H\).
3. Supply one two-channel reference of orientation strength \(p\in[0,1]\). For the model below, the best worst-case probability of mistaking the sign tends to \((1-p)/2\). The same sequence of tests suffices throughout each separated window. At zero separation the propagated vacuum is the same on both branches.

## Exact quantum symmetry

Import `TorusReversal` and open `ADM.Quantum.Reversal`. Interchange the traveling signs of each mode and conjugate the amplitudes. Keep the five homogeneous labels in place and conjugate them too. This involution fixes the position variables and reverses their momenta. [The solved constraints and clips](TorusReversalChart.md) respect it. [The Gaussian measure](TorusReversalLaw.md) is preserved. In the neutral Hilbert space it induces the antiunitary involution \(J\), with \(J\Omega=\Omega\).

Let \(z=U_{c,h}(t)U_{c,h}(x)^* y\). `travel_reverse` gives
\[
 U_{-c,h}(t)U_{-c,h}(x)^* Jy=Jz.
\]
The sign of the multiplier in the generator changes at the same time that \(J\) conjugates \(i\). The times have **not** been exchanged. The proof uses a common window and frame and holds without frequency matching. For an effect \(F\), write \(B_z(F)=\operatorname{Re}\langle z,Fz\rangle\). Then \(B_{Jz}(F)=B_z(JFJ)\), and `vacuum_contrast` bounds the vacuum probability difference by \(\|F-JFJ\|\). `mirror_position` includes observables obtained from invariant position symbols. Every claim of indistinguishability here concerns the same effect on both branches.


## A measurement without a sign convention

Use the same bins and table as the survey. Replace each effect by
\[
 F^{\mathrm{even}}=(F+JFJ)/2 .
\]
`finite_povm` and `fair_event` verify positivity, self-adjointness, normalization and additivity over outcomes. `fair_born` makes its statistics the half-sum of two ordinary survey laws. Apply the survey consistency theorem on the two branches to the compact preparation set and its image under \(J\). The same report, with \(|k|\) and the absolute proper duration, works for both. `fair_consistent`, `intervals` and `epochs` prove the probability limits. They are uniform over compact sets of normalized inputs and the matched frames in the original theorem. The two signed proper durations would be opposite, so an even detector cannot report either one reliably for this pair without further information.

## Sharp cost of the sign measurement

Adopt the [two-channel reference model](TorusReference.md). The **same** auxiliary state with amplitudes \(\sqrt{(1+p)/2},\sqrt{(1-p)/2}\) accompanies each hypothesis. Reversal swaps the channels and applies \(J\) to both entries. A joint effect must commute with this joint reversal. For known \(z,Jz\), `pair_minimum` proves that the least possible maximum of the two error probabilities is
\[
 \frac{1-p\sqrt{1-|\langle z,Jz\rangle|^2}}{2}.
\]
At a shared launch with \(Jy=y\), this is \(1/2\) for every \(p\).

For unknown inputs and epochs, use the event \(F\) that the original survey infers positive \(k\), and the joint effect \(\operatorname{diag}(F,JFJ)\). Take the first branch to have \(k>0\). `direction_errors` proves that both errors of the unassisted, orientation-sensitive test vanish for \(|t-x|\ge\eta>0\). `separate` then proves the overlap goes to zero uniformly. `compass_ok` and `uniform_minimax` give the stronger operational statement. For every \(\delta>0\), throughout this set at sufficiently small \(h\), every invariant joint test has worst error at least \((1-p)/2\) and the specified test has worst error at most \((1-p)/2+\delta\), simultaneously for every \(p\). It does not require a different projector for each unknown state.


## Interpretation and verification

This is a resource model for an antiunitary symmetry. [Gour, Sanders and Turner](https://arxiv.org/abs/0811.3980) study reference frames for time reversal. [Wu et al.](https://arxiv.org/abs/2007.14847) give operational discrimination tasks for quantum imaginarity. These works motivate the restriction. The proof here uses the specific gravitational involution and survey. The result does not imply that all physical detectors are reversal-invariant or that a two-channel device has been realized in gravity. It concerns branch identification in the chosen chart. It supplies no thermodynamic arrow.

Import `TorusReversalClock` for the even clock, `TorusReversalSeparation` for the overlap limit and `TorusReversalReference` for the invariant joint tests. All named results are in `ADM.Quantum.Reversal` apart from the measurement results in `ADM.Quantum.Reference` described in [the reference note](TorusReference.md). The compact-input theorem concerns fixed normalized states and norm-compact families. The window, matching convention and increasing resolution are essential parts of the survey limit.
