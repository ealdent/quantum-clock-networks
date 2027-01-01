# Reading an unknown gravitational qubit with a gravitational clock

What can be reconstructed from actual outcomes? Choose any nonzero expansion
parameter \(c\) and launch log scale \(s\) in the [vacuum model](TorusCanonicalOneSystem.md).
[`gravitational_qubit`](TorusCanonicalQubit.lean) constructs one family of experiments,
indexed by the quantum parameter \(h\), on a nonempty interval. Four settings suffice
to recover the entire density matrix of an unknown pure superposition of the
radiative vacuum and a designated one-particle state. The limit obeys a unitary
evolution law in **displayed** time. The construction uses the nonlinear clipped
evolution before the limit. It recovers the free linearized equation in the limit.

The clock is carried by gravity as well. No free scalar field, dust, or independently
ticking material system is in the Hamiltonian. There is still a chosen classical
expanding or contracting branch, a torus marking, a reduction, an apparatus and a
sampling rule. They matter to the interpretation.

## The data

Fix a pair of admissible smearing profiles and any positive patch radius.
[Five centers](TorusCanonicalArray.lean) of a curvature component supply the
[clock record](TorusCanonicalProtocol.md). On each run choose one of the four
additional yes/no tests below. All use the same clock procedure on the same
incoming preparation. Estimate the yes fraction among records displaying
a time in
\[
  [t-r_h,t+r_h],\qquad r_h=n(h)^{-1/4},
\]
where \(n(h)\) is the number of clock interrogations on **one** system. The
four fractions refer to different tests on identically prepared systems.
They are conditional Born probabilities in the theorem. Estimating them
empirically requires repetitions.

In [`probability`](TorusCanonicalModeConditional.lean), integrate both events
over the same uniform distribution of log-scale offset in the chart and
divide the joint probability by the selected mass. The integration is on
the physical history quotient. The uniform distribution is an explicit
sampling assumption, separate from group averaging. Neither the preparation
nor the four measurement settings take the offset as an input. The experimenter
chooses which displayed bin to analyze. Each denominator is eventually positive
at every fixed interior \(t\). No convention for conditioning on a null event
contributes to the result.

## Why four settings work

Take a unit-frequency mode \(k\) distinct from the clock pair and the
polarization supplied by [`geometry_exists`](TorusCanonicalModeGeometry.lean).
Write \(\Omega\) for the vacuum, \(e_k\) for the selected excitation and
\(u=(\alpha,\gamma)\) for the unknown amplitudes of
\(\alpha\Omega+\gamma e_k\), with \(|\alpha|^2+|\gamma|^2=1\).
For a single fixed positive strength \(\ell\) use the two displacement products
\[
  V_y=U(0,\ell)U(y,-\ell),\qquad V_{2y}=U(0,\ell)U(2y,-\ell).
\]
Here \(U(x,\ell)\) is the smeared tidal unitary at center \(x\) and
reference conformal time zero. The selected \(y\) has zero pairing with
both clock wavevectors, so these products commute with the clock
displacement at every amplitude and elapsed time. Their real and imaginary
parts are the four self-adjoint contractions \(B\). The apparatus implements
the corresponding bounded tests with yes effect \((1+P_h(B))/2\) after
the clock interrogation. The ideal centers \(0,y,2y\) all lie in the chosen
patch. The physical encoding and the auxiliary modes are global.

Let \(F(x)\) be the packet coefficient at the selected mode and define
\[
 z=i\ell(F(0)-F(y)),\qquad d=e^{-i k\cdot y},\qquad
 \Gamma_y=\langle\Omega,V_y\Omega\rangle.
\]
The second displacement has mark \((1+d)z\). The [geometry](TorusCanonicalModeOffsets.lean)
ensures \(z\ne0\) and \(\operatorname{Im}d\ne0\). Continuity at zero strength
gives a single choice with both vacuum responses nonzero. These are
calibration constants. They can be poorly conditioned in a very small patch.

The exact [two by two block](TorusCanonicalModeBlock.lean) of \(V_y\) is
\[
 \Gamma_y\begin{pmatrix} 1&-\bar z\\ z&1-|z|^2\end{pmatrix}.
\]
This is a compression. A displacement can take a vector out of the
two-dimensional sector. The derivation differentiates a bounded Weyl
exchange identity [between finite-particle test vectors](TorusCanonicalModeWeak.lean).
It avoids assuming domain invariance of the algebraic core.

Form
\[
 A=\frac{(2p_{y,\mathrm{Re}}-1)+i(2p_{y,\mathrm{Im}}-1)}{\Gamma_y}
\]
and similarly \(B'\) at \(2y\). For the limiting probabilities, with
\(m=|\gamma|^2\) and \(b(t)=\bar\gamma\alpha e^{i\eta_t}\), the
[response](TorusCanonicalModeValue.lean) is
\[
 A=1-m|z|^2+2i\,\operatorname{Im}(b(t)z),
 \qquad B'=1-m|(1+d)z|^2+2i\,\operatorname{Im}(b(t)(1+d)z).
\]

[Invert](TorusCanonicalModeDecode.lean) these equations by putting
\[
 m=\frac{1-\operatorname{Re} A}{|z|^2},\quad
 v=\tfrac12\operatorname{Im} A,\quad
 w=\frac{\operatorname{Im} B'/2-(1+\operatorname{Re}d)v}{\operatorname{Im} d},
 \qquad b=\frac{w+iv}{z}.
\]
This calculation needs neither the unknown amplitudes nor \(t\) after binning.
Applying the continuous inverse to the finite-regulator probabilities gives
[`data`](TorusCanonicalModeFinite.lean). The resulting matrix need not be
positive at every resolution. Its limit is a pure density matrix.

## Why finite preparations suffice

The ideal clock drive and a canonical calibration may create tails at high
occupation. For each reserve level and drive index \(M\), approximate the
two images of the basis **together** by one [orthonormal pair](TorusCanonicalModeGram.lean)
in the translation-neutral finite occupation subspace. The [encoding](TorusCanonicalModeInjection.lean)
is complex linear and preserves all pairwise inner products exactly. There is
a common finite set of occupied basis vectors. The norm error is at most
\(2/(M+1)\) on the unit sphere. This proves existence of states and an
isometry. It supplies no gate synthesis.

The same installed effects are used. Every event of the complete finite
record changes in probability by at most \(4/n\) when \(n\le M\)
([`event_difference`](TorusCanonicalModeStability.lean)). In particular
the clock tail at tolerance \(\varepsilon\) is bounded by
\[
 (20G)^2/(n\varepsilon^2)+24/n,
\]
with decoder gain \(G\), and the unconditional flag error at a fixed scale
is at most \(45/n\) using `Protocol.flag_finite`. The
[shrinking-bin argument](TorusCanonicalShrinking.md) then proves convergence
of the actual conditional probabilities. A small absolute perturbation alone
would be insufficient for arbitrary rare events.

For **each** prescribed finite cost depending on reserve level, detector
degree, auxiliary band, cutoff, drive index, tape length and occupation
label, [the schedule](TorusCanonicalModeBudget.lean) can be chosen so
\(h\) times the cost tends uniformly to zero over the occupied support.
The choice precedes the input, matched frame and query, and can grow
arbitrarily slowly. There is no efficiency bound uniform in the price.
This controls a diagonal envelope at launch. It does not bound the
interacting energy at every later time.

## What moves

With \(H=-c/4\), \(\eta_t=-e^{-(s+t)}/H\), the inferred matrix and its
generator in log-scale offset are
\[
 \rho(t)=
 \begin{pmatrix}1-m&b(t)\\\overline{b(t)}&m\end{pmatrix},
 \qquad K(t)=\operatorname{diag}\left(0,\frac{e^{-(s+t)}}{H}\right),
 \qquad \partial_t\rho=-i[K(t),\rho(t)].
\]
The propagator from \(r\) to \(t\) has diagonal entries
\(1,e^{i(\eta_r-\eta_t)}\). It is unitary and composes exactly.
[Multiplying](TorusCanonicalModeEquation.lean) the gap by the background
log-scale velocity \(H\) gives the proper-time frequency \(e^{-(s+t)}\)
on either orientation. [`inferred_law`](TorusCanonicalTomographyLaw.lean)
differentiates the reconstructed limit on the interior. We take no derivative
through a bin indicator or through \(h\to0\).

[`fixed_iff`](TorusCanonicalModeMotion.lean) gives the exact exception to
change. A pure input is locally stationary at any interior point iff
one of its amplitudes vanishes. Otherwise, for every fixed interior \(t\)
and every sufficiently close \(r\ne t\), the two bins are eventually
disjoint, all four selections at both times have positive probability,
and the reconstructed off-diagonal entries differ by a strictly positive
margin independent of sufficiently small \(h\)
([`local_contrast`](TorusCanonicalModeContrast.lean)). The margin can vanish
as the two readings coalesce. A single mode can rephase over longer
intervals. This local statement places no global injectivity demand on it.

## Relation to existing work

Using both quadratures of a displacement for tomography has direct
precedents. [Flühmann and Home](https://arxiv.org/abs/1907.06478) measured
characteristic functions of an ion oscillator. [Tian, Jing and Du](https://arxiv.org/abs/2310.13530)
propose a local auxiliary-qubit scheme for quantum fields. Our use of
displacements depends on an additional constraint. A product must cancel
the growing gravitational clock drive while retaining two independent
quadratures of the selected spatial mode. The four tests cover the stated
sector. These results supply no reconstruction of a general radiation field,
no uniqueness of the choice of clock and no theorem of unrestricted
refoliation covariance.
