# Reading areal time from scaled Gowdy positions

The theorems in `ADM.Gowdy.UV.Stat` distinguish what is learned from one
draw, from finitely many independent preparations and in the limit of
repeated preparations. The preparation time \(s>0\) is known. All copies
are observed at the **same** unknown areal time \(t>0\).

## One rational comparison per harmonic

For the scaled paired law [bothY](GowdyUVRadii.lean), set \(k=n+1\),
\(P_n(t)=(\mathrm{scaled}(k,s,t)).\mathrm{position}\) and
\(R_n^2=Y_{c,n}^2+Y_{s,n}^2\). Each real component has variance
\(P_n(t)/(2k)\). The [Rayleigh integral](GowdyStatRayleigh.lean) and
[scaled_tail](GowdyStatLaw.lean) give
\[
 \Pr_{s,t}(kR_n^2>a)=\exp(-a/P_n(t)),\qquad a\ge 0.
\]
Keep the bit \(R_n^2>1/(n+1)\). Its probability \(p_n(t)=\exp(-1/P_n(t))\)
distinguishes exactly the values of \(P_n(t)\). `radius_law_iff` proves
that two full radius laws agree exactly when all their variance parameters
agree. [Signal.injective](GowdyIdentification.lean) supplies `Separates s`
for this model.

## A finite protocol fixed before observation

[Calibration](GowdyStatCalibration.lean) covers log-separated pairs in a
compact positive range \(K\) by open sets detected by single harmonics.
A finite subcover fixes \(M\) modes and a rational \(\eta>0\) so that
\(|\log t-\log u|\ge\delta/2\) forces some probability gap above \(2\eta\).
With \(N\) copies the table has \((N+1)^M\) entries. At each count vector,
pick a time fitting every frequency to within \(\eta\) if one exists,
then store a rational within \(\delta/2\) of its log. Empty cells get zero.

[Samples](GowdyStatSamples.lean) uses the finite product of the paired
laws. Each answer depends only on those \(M\) radii per copy and is
invariant under independent rotations at every mode and copy. The bounds
use independence across copies only. [interval_reading](GowdyStat.lean)
gives failure probability at most any prescribed \(\rho>0\), uniformly
on \(K=[a,b]\), \(a>0\). [exponential_reading](GowdyStatExponential.lean)
sharpens the second-moment guarantee by the Bernoulli exponential moment.
For the rational table answer \(D\),
\[
 \Pr_{s,t}\bigl(|\log t-D|\ge\delta\bigr)
 \le \min\{M/(4N\eta^2),\,2M\exp(-2N\eta^2)\}.
\]
For \(M>0\), \(N\ge\log(2M/\rho)/(2\eta^2)\) and \(N\ge1\) suffice.
Mode selection and table calibration are existence proofs. They give
no numerical values of \(M,\eta\) for a specified interval.

[Detector](GowdyStatDetector.lean) and [robust_reading](GowdyStatRobust.lean)
allow every bit near the cut to be corrupted adversarially. With rational
band \(\varepsilon=\min(1/2,\eta/4)\), a true power \(kR_n^2>1+\varepsilon\)
must produce one and a power \(\le1-\varepsilon\) must produce zero.
This covers measurement error at most \(\varepsilon\) in normalized power.
The two endpoint tail probabilities differ from the nominal one by at
most \(2\varepsilon\). Outside a single measurable exceptional set of
probability at most \(4M\exp(-N\eta^2/2)\), the same decoder succeeds for
every allowed change. This is a fixed-resolution result for each chosen
\(K,\delta\).

## Limits of the inference

[finite_lower](GowdyStatLower.lean) applies even to an estimator using all
modes. For two times with log separation at least \(2\delta\), at least one
failure probability is \(\ge b^N/2\), where \(b>0\) is the mass of the
greatest measure dominated by both one-draw laws. Absolute continuity
makes this positive. A distinguishing bit gives \(b<1\). Thus the number
of copies needed grows at least logarithmically in \(1/\rho\) for fixed
separated times.

[Protocol](GowdyStatStream.lean) uses increasing finite prefixes of an iid
stream, expanding time windows and summable failure budgets. By
[Borel–Cantelli](GowdyStatConsistent.lean) one invariant measurable limit
recovers each positive time almost surely. The null set can depend on the
true time. [finite_iff and stream_iff](GowdyStatCriterion.lean) show that
both forms of recovery are equivalent to variance separation. If the
launch time is unknown and observation at launch is allowed, all diagonal
laws \((s,s)\) coincide. Even an infinite stream cannot distinguish them.

This is statistical identification in the specified polarized ensemble.
The iid preparation assumption and the scaled position measurement are
inputs. A single field history does not furnish the independent copies.
