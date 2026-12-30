# Finite probes of accumulated Gowdy geometry

[Entry module](GowdyProbe.lean) · [Underlying observable](GowdySpectrum.md) · [Physical domain](GowdyOperator.md)

The new result is a finite experimental design in the mathematical model.
It infers **both ordered positive areas** \(a,t\) of an unknown interval from
measurements of the accumulated spatial mean change \(G_{[a,t]}\) of
\(\gamma\). The same design handles either orientation. It requires three
preparations, the vacuum and one physical radial pair at each of two
frequencies. It uses neither a spectral edge nor an eigenstate adapted to
the unknown interval.

The strongest finite guarantee is `TwoMode.certified` in
[Design](GowdyProbeDesign.lean). A known positive lower bound, upper bound
and minimum area separation suffice to choose a frequency before collecting
any samples. The proof includes the finite product of the actual projective
laws. The estimator uses no endpoint, prior bound, reference area or
offset. With no prior bounds there is also pointwise consistency.

All names below are in `ADM.Gowdy.Operator.Probe`. Frequency \(k=i+1\)
has Lean index \(i\). One shot means one fresh projective measurement on
one prepared copy.

## What a paired measurement returns

Use the scaled vacuum at a fixed reference area \(s>0\). Let \(T=2\pi\)
and write \(\mu_k\) and \(z_k\) for the mean and pair coefficient of the
actual integrated quadratic form `Renorm.integrated k s a t`. Put
\(P=\sum_k|z_k|^2\) and \(m=2\,\mathrm{meanChange}(s,a,t)/T\).
These quantities belong to the model and are unknown during estimation.

The two preparations at frequency \(k\) are the physical vacuum
\(\Omega\) and `physicalPair i`. The latter inserts the unit vector
\((x^2+y^2-1)\Omega_2(x,y)\) in the cosine/sine oscillator pair at that
site, leaving every other site in the vacuum. Both states obey the
residual translation constraint. The following table concerns the
spectral law of the same \(G_{[a,t]}\) on each state.

| Preparation | Mean | Variance |
|---|---:|---:|
| Vacuum | \(m\) | \(4P/T^2\) |
| Radial pair at \(k\) | \(m+4\mu_k/T\) | \((4P+16|z_k|^2)/T^2\) |

[Local](GowdyProbeLocal.lean) derives the action from the position-space
ladder. Its component orthogonal to the radial pair has squared norm
\(20|z_k|^2\), including the four-quantum component. On the vacuum the
corresponding value is \(4|z_k|^2\).
[Graph](GowdyProbeGraph.lean) tests the complete infinite action against
all coherent generators using `Spectrum.full_graph_iff` and a norm
limit with one site omitted. This proves graph membership for every
admissible prescription, including every positive interval. There is
no assumption that the radial pair belongs to the original coherent
span. [Variance](GowdyProbeVariance.lean) proves orthogonality to the
remaining sites and restores the circumference. [Born](GowdyProbeBorn.lean)
applies the existing projection-valued measure to obtain the table.

For \(m_k\) repetitions per arm define
\[
 X_k=\frac{T}{4m_k}\sum_{j=1}^{m_k}(Y_{k,j,\mathrm{pair}}
                            -Y_{k,j,\mathrm{vac}}).
\]
Any additive shift common to the two arms of one contrast cancels
exactly. It can vary with frequency and repetition. The cancellation
is pointwise, even before forming probabilities. With the displayed
marginals and pairwise independence within the frequency,
\[
 \mathbb E X_k=\mu_k,\qquad
 \operatorname{Var}X_k=\frac{P/2+|z_k|^2}{m_k}.
\]
[Shots](GowdyProbeShots.lean) proves these identities, Chebyshev's bound,
and existence of the independent product experiment. The independence
assumption applies to the ideal readings before common offsets.
`Trials` does not require independence between different frequencies.

## Three preparations and an explicit uniform design

Write \(d=t-a\), \(q=1/a-1/t\). For \(s,a,t\ge r>0\), the existing
integrated mean estimate gives
\[
 \mu_k=\frac{dk}{2}+\frac{q}{16k}+e_k,\qquad
 |e_k|\le \mathrm{meanBound}(r)\frac{|t-a|}{k^2}.
\]
This is a bound on the measured diagonal itself. A separate comparison
with the symplectic eigenfrequency is unnecessary.

At each of \(k,2k\), take \(k^4\) fresh shots in each arm. The number
of measured copies is **\(4k^4\)**. Use
\[
 \widehat d=\frac{2(2X_{2k}-X_k)}{3k},\qquad
 \widehat q=\frac{32k}{3}(2X_k-X_{2k}),\qquad
 S=\sqrt{\widehat d^2+4\widehat d/\widehat q},
 \qquad
 (\widehat a,\widehat t)=((S-\widehat d)/2,(S+\widehat d)/2).
\]
[Two](GowdyProbeTwo.lean) proves the exact cancellations and error
propagation for these two linear combinations. The nonlinear step uses
\(d/q=at\). Lean uses total real division and square root, so an
individual bad batch can yield nonphysical estimates.

Declare \(s\ge r\), \(r\le a,t\le M\), \(|t-a|\ge g>0\).
For \(u>0\) set
\[
 C=|\mathrm{meanBound}(r)|M+u,\quad D=2C/k^3,\quad Q=32C/k,\quad
 b=g/M^2,\quad L=\mathrm{pairBound}(r,M).
\]
Here `meanBound` and `pairBound` are the explicit prior estimates in
[RenormMean](GowdyRenormMean.lean) and
[RenormIntegralPair](GowdyRenormIntegralPair.lean).
[TwoRisk](GowdyProbeTwoRisk.lean) proves \(P\le 2L^2\) by a telescoping
sum. With failure probability at most \(6L^2/u^2\), both sample errors
are at most \(u/k^2\), hence \(|\widehat d-d|\le D\) and
\(|\widehat q-q|\le Q\). When \(Q\le b/2\),
[Window](GowdyProbeWindow.lean) proves the simultaneous endpoint radius
\[
 R=\frac12\left[D+\frac{D(D+2M)+4\,\big(DM/r^2+MQ\big)/((b/2)b)}{2r}\right].
\]
It bounds the larger of the two absolute errors. For prescribed
tolerance \(\varepsilon>0\) and risk \(\delta>0\), use
\(u=1+\sqrt{6L^2/\delta}\) and any integer \(k\ge1\) satisfying
\(Q\le b/2,\ R\le\varepsilon\). These are precisely the two tests in
`TwoMode.Adequate`. `TwoMode.enough` proves all sufficiently large
frequencies pass. `TwoMode.certified` proves risk at most \(\delta\)
for every passing choice on the actual finite product law.
`TwoMode.uniform_accuracy` places the frequency choice outside the
quantifiers over all permitted references, endpoints and offsets.
The estimates are conservative. No claim of optimal sample complexity
is intended.

`TwoMode.distinguish` gives an offset-invariant finite decision event
with both error probabilities as small as prescribed for any pair of
different admissible endpoint hypotheses. Conversely, `coincident`
proves that every unit vector gives exactly \(\delta_0\) when \(a=t\).
No measurement of this change can distinguish two such common areas.

## Alternative using the original spectral estimator

[Born](GowdyProbeBorn.lean) shows that the diagonal sequence already
satisfies `Calibration.Fits`. [Series](GowdyProbeSeries.lean) treats
measurement error. If \(\sum_k 1/\sqrt{m_k}<\infty\), the
random contrast errors are almost surely absolutely summable. Thus the
original harmonic calibration applied to the measured contrasts
converges almost surely for each \(a\ne t\). `recovering` instantiates
the product experiment with \(m_k=k^3\). At cutoff \(n>0\) this uses
only \(k=1,\dots,3n\). Every readout is a measurable function of a
finite prefix. The conclusion holds simultaneously for all shared
offsets on one probability-one set.

[Bounds](GowdyProbeBounds.lean), [Inverse](GowdyProbeInverse.lean) and
[Risk](GowdyProbeRisk.lean) give finite bounds for a general schedule
assuming only within-frequency pairwise independence. For example,
\(n^2\) shots per arm at each frequency give pointwise consistency in
probability at cost \(6n^3\). With fully independent fresh copies,
[Tally](GowdyProbeTally.lean) and [Efficient](GowdyProbeEfficient.lean)
reduce the cost by bounding the three signed prefix errors and the one
individual error that enter the estimator.
[Batch](GowdyProbeBatch.lean) formalizes a separate finite product
law on **\(18n^2\)** shots, with \(3n\) per arm at each of \(3n\)
frequencies. `batch_risk` and `batch_accuracy` give finite error
control and arbitrary pointwise accuracy. This estimator does not
need declared prior bounds for consistency. Its error bound involves
a slowly growing harmonic denominator and the unknown true parameters.

## Scope and verification

These are statistical predictions conditional on the projective
measurement postulate, repeated preparation of the specified unit
vectors at one fixed reference, the stated independence, calibrated
multiplicative units, and access to the **same unknown-interval
observable** on each copy. The proof does not construct an apparatus
implementing that observable without knowing the interval, clone a
state, or infer an interval from one universe's unrepeatable history.
It does not cover arm-dependent biases. Finite shots give risk bounds
rather than certain recovery. The geometry is the spatial mean of
the reduced polarized Gowdy nonzero modes, with the homogeneous
contribution excluded as in the previous operator construction. This
does not identify proper time or solve the unrestricted gravitational
constraints.

All 17 proof modules import the existing `GowdySpectrum` chain with no
new Mathlib dependencies. Lean 4.24.0 checked each incrementally with
`-j2 --trust=0 -DwarningAsError=true`. All 78 axiom audits reported only
`propext`, `Classical.choice` and `Quot.sound`.
