# How many times must we repeat one curvature experiment?

**Result.** A fixed eight-outcome measurement reads the log scale in
the reduced quantization of a vacuum torus with positive cosmological
constant. At accuracy \(\epsilon\) and failure probability \(q\le 1/4\),
the necessary and sufficient numbers of independent preparations
agree up to constants, at order
\(\epsilon^{-2}\log(1/q)\). This holds for \(0<\epsilon\le a\) on
the window \([-a,a]\), once \(h=\hbar\) is sufficiently small for that
accuracy. All repetitions sample the same unknown reading.

Import [TorusCanonicalRepetitions](TorusCanonicalRepetitions.lean) and
open `ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum`. The construction
is [`clock_exists`](TorusCanonicalClock.lean). The two quantitative
statements are `Scan.sufficient` and `Scan.necessary`. The latter
applies to **every** deterministic real-valued decision on the ordered
records of this specific experiment. It allows a different rule at
each \(h,n\). It leaves open what a different quantum measurement or
a different state can do.

## One distribution

Fix launch log scale \(s\), signed rate \(H=-c/4\ne0\), any positive
homogeneous shear width and any one component \(b\) of the electric or
magnetic linearized Weyl tensor. Use a certified compact smearing \(p\).
For example [`Smear.profile`](SliceWeylSmear.lean) works for
\(0<\delta\le1\). The [two-line argument](TorusCanonicalRecovery.md)
supplies two distinct traveling modes with frequencies \(1,\sqrt2\)
and nonzero real coefficients \(g_1,g_2\). Use the same normalized
radiative input each time,
\[
       v=(\Omega+|1_m\rangle+|1_\ell\rangle)/\sqrt 3 .
\]

`Scan.outcome` uses the exact [translation-neutral state](TorusCanonicalEffects.md)
propagated by `clockU` after the common launch alignment. At any fixed
\(h\) the detector and its preparation are independent of the true
reading and of the choice among matched frames. One can use
`Pair.frame s`. The window is nonempty with positive length by the
vacuum constraint and window existence theorems. The proof installs
the six-quantum [reserve](SliceWeylCarrier.md) with the
[stationary apparatus](TorusCanonicalBank.md). For any prescribed
finite cost sequence \(C_j\) the apparatus can also ensure
\(h C_{\mathrm{level}(h)}\to0\). This is a statement about that index
and does not estimate the full physical implementation cost.

Let \(\Phi_h\) be the fixed physical map, \(B_i\) the normalized
curvature meter at the four marked positions with auxiliary
particle cutoff two, and \(R=1+\mathrm{meterBound}(2,p,b)\). Choose
one position uniformly and record one of two results. The eight
effects are
\[
       E_{i,\pm}=\tfrac18(I\pm\Phi_h(B_i)/R).
\]
They are positive and sum exactly to the physical identity. The
strict range margin gives probability at least \(m=1/(8R)\) for
every outcome. This construction uses a single binary measurement
in each preparation. There is no compatibility assumption among the
four meters. Each effect has finite wave support at fixed \(h\).
The local curvature interpretation concerns the radiative limit.
The auxiliary apparatus and the finite-mode projections may be
spatially extended.

## Recovering the reading

Let \(\eta=-e^{-(s+t)}/H\). The probability differences
\(4R(p_{i,+}-p_{i,-})\) give the physical expectations exactly.
Uniformly in \(t\) they tend to
\[
 m_i=\tfrac23\big[g_1\cos(\eta-u_i)+g_2\cos(\sqrt2\eta-v_i)\big],
 \quad
 (u_i,v_i)=(0,0),(0,\pi),(\pi/2,\pi/2),(\pi/2,-\pi/2).
\]
[`Scan.recover`](TorusCanonicalDemodulate.lean) reconstructs
\(e^{i\eta}\) and \(e^{i\sqrt2\eta}\) using
\[
 \frac{3}{4g_j}\big[(m_0\pm m_1)+i(m_2\pm m_3)\big]
\]
with the upper sign for \(j=1\). Apply the nearest fit on the closed
window to the pair computed from empirical frequencies. This fit
exists for every frequency vector, including ties. Write \(A\) for
[`amplification`](TorusCanonicalClockBound.lean) of the inverse phase map,
\(G=\max_j 3/|g_j|\) and \(C=16AGR\).
[`Scan.stability`](TorusCanonicalEstimator.lean) bounds the absolute
reading error by \(C d+o(1)\) whenever every frequency is within
\(d\) of its true probability. The remainder is uniform in the
frequency vector, the reading and the matched frame.

## The price of accuracy

Use [independent trials](TorusCanonicalTrials.md). At every fixed
accuracy \(\epsilon>0\), the [exponential bound](TorusCanonicalTesting.md)
gives failure probability at most \(16\exp[-n\epsilon^2/(2C^2)]\)
for all positive \(n\) once \(h\) is small enough. Thus
\[
       n\epsilon^2\ge 2 C^2\log(16/q)
\]
suffices. Accuracy means strictly less than \(\epsilon\) error.

For the converse, let \(L=\) [`Scan.outcomeRate`](TorusCanonicalLikelihood.md).
Compare \(-\epsilon\) with \(+\epsilon\) inside the window. No report
can be accurate at both. Each outcome probability changes by at most
\(3L\epsilon\), taking the uniform approximation error below
\(L\epsilon\). A two-point test using the probability floor and the
product law forces
\[
      n\epsilon^2 \ \ge\ \frac{m}{144L^2}\log(1/q)
\]
for \(0<q\le 1/4\). The proof uses the second moment of the likelihood
ratio under the other alternative.

These are simultaneous bounds at a sufficiently small \(h\) for each
fixed accuracy. There is no explicit threshold or joint rate in
\((h,\epsilon)\). The apparatus presupposes the chart, phase convention
and preparation. It can infer the time coordinate from gravity in
this model. The result does not select this coordinate or the preparation
from the full Einstein constraints.
