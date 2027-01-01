# A curvature clock on one quantum system

**What the clock does.** Choose a positive chart width guaranteed
by the vacuum Einstein construction. A fixed measurement on a
single translation-neutral system reports the log scale. The
probability of a fixed positive error tends to zero throughout the
chart. The measurement is a sequence of weak interventions at the
*same* reading, with no reset, no fresh copies and no input of the
unknown scale. All five marked positions can lie in any prescribed
neighborhood of the origin. Any one electric or magnetic component
of the smoothed linearized Weyl field suffices.

**What is assumed.** This is the reduced vacuum torus quantization,
with a chosen expanding or contracting branch, known initial scale,
canonical calibration, smearing, marking and preparation. The exact
evolution used for the probabilities is `clockU`, including the
Hamiltonian clip and quantization choices. The free Weyl field enters
through a proved approximation to that experiment. Spatial localization
of the field in the limit does not prove spatial confinement of the
apparatus. There is no matter reference field.

The main result is [`one_system`](TorusCanonicalOneSystem.lean) in
`ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum`. Its inputs are the
launch log scale \(s\), \(c\ne0\) with \(H=-c/4\) and \(\Lambda=3H^2\),
any positive shear width, one certified profile and tensor component,
a positive patch radius, and two real cost functions. Concrete choices
include `Smear.profile` for \(0<\delta\le1\), `Pair.frame s` for the
matched frame, and zero for either cost. The proof supplies the
atlas, a positive window \(|t|\le a\), a six-quantum reserve layout,
the array, its schedule and the physical launch. For every \(h>0\)
the launch has finite support in the **full neutral occupation basis**.
At fixed \(h=\hbar\), neither the state nor the instrument depends
on \(t\) or the matched frame.

## How weak measurements read one state

[The earlier experiment](TorusCanonicalClock.md) estimated four
expectations on independently prepared copies. Here the two modes
of frequencies \(1,\sqrt2\) instead specify a displacement direction
\(b_0\), equal to \(-i/3\) on each of the two modes and zero on the rest.
Write \(U_f(l)=\exp(i l\Phi(f))\), \(\Omega\) for the radiative
vacuum and \(x_R=U_{b_0}(R)\Omega\). The pulse for a field packet
\(f=f(\eta,y)\) uses \(\eta=-e^{-(s+t)}/H\). The
[commutator sign](TorusCanonicalDrive.lean) gives the exact identity
\[
 U_f(l)x_R=e^{i l R M(y,\eta)} U_{b_0}(R)U_f(l)\Omega,\qquad
 M=\tfrac23[g_1\cos(\eta-u)+g_2\cos(\sqrt2\eta-v)],
\]
where \(u,v\) are the two spatial phases at \(y\).
[`Scan.displacement_gap`](TorusCanonicalBeam.lean) shows that the
norm error in replacing the pulse by that scalar is the vacuum
disturbance at the origin. It is at most \(W|l|\), with
\(W=\|\Phi(f(0,0))\Omega\|\).

Use an amplitude \(R=(n+1)^2\) for a record of length \(n\) and set
\(l=\kappa/R\). [Five positions](TorusCanonicalPatch.md) recover both
phases from the five sines \(\sin(\kappa M_i)\). The choice of
\(\kappa>0\) keeps the angles within \([-\pi/4,\pi/4]\).
The inversion constant \(G\) can deteriorate as the patch shrinks.
Choose the compact profile width separately to control the spatial
extent about each center.

## Exact physical experiment and probability bound

At a selected cutoff \(k\), let \(T_i\) be the fixed installed pulse
[`Apparatus.fixedKick`](TorusCanonicalKick.md) at position \(i\).
The ten Kraus operators are
\[
 A_{i,\pm}=(I\mp iT_i)/\sqrt{20}.
\]
[`sampler_full`](TorusCanonicalSampler.lean) proves
\(\sum A_{i,\pm}^*A_{i,\pm}=I\). One step records both a position and
a sign. For the complete record \(r\), use
\(W_r=A_{r_n}\cdots A_{r_1}\) and the effect \(W_r^*W_r\).
[`Run.normalized` and `Run.finite`](TorusCanonicalRecord.lean)
verify the resulting POVM and common finite wave support. The
description as a single POVM is exact for noncommuting steps. It
requires \(10^n\) record labels before classical compression.

The reference distribution for one step is
\[
 p_{i,\pm}=(1\pm\sin(\kappa M_i))/10 .
\]
Take five times the difference of the two empirical frequencies at
each position and apply the fixed decoder. This works because
the [one-operation bound](TorusCanonicalDisplaced.lean) holds
simultaneously for the ten operators on the same evolved launch
before truncating its occupation expansion. Beyond the selected
resolution it is at most \(C/R\), with \(C=1+\kappa W\). The
[record comparison](TorusCanonicalCascade.md) propagates this
amplitude error through the sequence. Independence is used for the
*comparison law* \(\prod_j p_{r_j}\) alone.

For \(n\ge1\), [`ArrayClock.exponential`](TorusCanonicalOneRisk.lean)
bounds the physical failure probability on this untruncated launch by
\[
 20\exp[-2n(\epsilon/(20G))^2]+10C/n .
\]
Finite occupation support costs less than \(1/(n+1)\) in launch
vector norm [by density and normalization](TorusCanonicalFinitePrep.lean).
Unitarity preserves this distance at every reading.
[`Run.stable`](TorusCanonicalStablePrep.lean) transfers vanishing
error to that finite state. A stronger result applies to any later
finite POVM \(F_r\), allowed to depend on the entire record and to
have a different number of outcomes for each \(r\). With \(v\) the
actual evolved finite preparation,
[`FinitePrep.gentle`](TorusCanonicalReuse.lean) bounds
\[
 \sum_{r,j}\left|
   \langle W_r v,F_{r,j}W_r v\rangle -
   \left(\prod_i p_{r_i}\right)\langle v,F_{r,j}v\rangle
 \right| \le (20C+4)/n .
\]
This controls the law including the subsequent experiment. A normalized
postselection on a rare record can amplify the discrepancy. See
[Gentle](TorusCanonicalGentle.md) and
[Nearby](TorusCanonicalNearby.md).

## Constraint and conditioning

The [quotient result](TorusCanonicalQuotient.md) puts these effects
on a normalized physical history invariant under joint translations.
One group-averaging test gives all joint probabilities of sampled scale
and report. With a uniform prior on the window the joint law converges
weakly to the diagonal law. Conditional on the report falling in a
fixed subinterval of positive length, the scale distribution tends in
total variation to the uniform distribution there. The prior describes
sampling. Group averaging itself does not prefer uniform log scale.

## What resources diverge?

The [occupation calculation](TorusCanonicalBeamEnergy.md) gives
mean number \(2R^2/9\), mean free energy \((1+\sqrt2)R^2/9\)
and energy variance \(R^2/3\) in the radiative comparison state.
The [common schedule](TorusCanonicalControlled.lean) has
\(n\to\infty\) and \(h(n+1)^4\to0\). The energy vector multiplied by
\(h\) tends to zero in norm. There is additional control on the
physical experiment.

* Give a finite real weight \(w(\mu)\) to each neutral occupation
  pattern, including possible compensating quanta and homogeneous modes.
  On the finite launch, \(\sup_{\mu:v_\mu\ne0}h|w(\mu)|\to0\).
  This allows any one specified positive diagonal energy, including
  arbitrary fixed frequency weights. It applies at launch.
* Supply a [price function](TorusCanonicalPrices.lean) of reserve
  level, calibration degree, band index, field cutoff and record length.
  Its product with \(h\) tends to zero. The price can include
  exponential label cost. The schedule is chosen **after** the two
  functions. For each fixed finite stage they have finite values.
  No computable rate in \(h\) or bound at today's physical scales
  follows. A Hamiltonian with explicit singular \(h\)-dependence
  needs its own estimate.

Neither estimate bounds the total gravitational energy at later
readings or establishes the removal of backreaction in the full
Einstein equations.

## Where the locality claim stops

[Hall](https://arxiv.org/abs/0803.3721) gives the background for clocks
with almost-periodic spectra. The present task is to obtain the
probabilities of a specified physical experiment in the reduced
theory. It involves separate issues of state change and relativistic
implementability. The literature search used Consensus and the
original papers. [Fewster and Verch](https://arxiv.org/abs/1810.06512)
construct observables from a coupled probe and its scattering map.
[Mandrysch and Simmons](https://consensus.app/papers/mandrysch-simmons-causality-and-realizability-of-local-operations-in/w:4af33418-7dda-4efd-a3e3-db5ac8c7a6f6/)
examine what extra conditions are needed to treat algebraic
operations as causally realizable. For comparison see also work on
[weak local sensing of fields](https://arxiv.org/abs/2607.17920).

The calculation here supplies bounded effects, including their
sequential state updates. It takes no position on the existence
of a local probe action producing exactly those Kraus operators.
The pulse centers are marked in a fixed spatial chart. An intrinsic
choice of rods, a causal microscopic detector model, and invariance
under arbitrary local refoliations remain separate questions.
