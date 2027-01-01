# Joint inference of both Gowdy endpoint areas

The launch area \(s>0\) and observation area \(t>0\) are both unknown.
The namespace is `ADM.Gowdy.Endpoints.Tomography`.
[uniform_iff](GowdyTomography.lean) proves an exact criterion whenever
the closure of the allowed pairs \(K\) is compact in the positive quadrant.
Uniform finite readings at every resolution and confidence exist exactly
when \(\overline K\) contains **at most one** point \((s,s)\).
In particular every compact range disjoint from the diagonal works.

## Measurement and guarantee

[Law](GowdyTomographyLaw.lean) uses the translation-invariant preparations
and compressed effects of [GowdyDetector](GowdyDetector.lean). A setting
\((i,\ell)\) gives a fresh binary outcome with probability
\[
 p_{i,\ell}(s,t)
 =\tfrac12\left(1+\exp\!\left[-\frac{b^2+(a+\ell b)^2}{4}\right]\right),
\]
where \((a,b)\) is the first row of the scaled transfer at \(k=i+1\).
The experiment is the finite product of the actual Bernoulli measures.
It assumes independent preparations at the same endpoints, including
when switching settings.

[Design](GowdyTomographyDesign.lean) applies `Endpoints.recover` and
compactness. For any resolution \(\delta>0\), finitely many settings
with \(\ell\in\{-1,0,1\}\) and a rational \(\eta>0\) suffice.
Pairs at least \(\delta/2\) apart in the maximum log-distance differ by
more than \(2\eta\) in some probability. A precomputed rational table
returns a log-area pair, using a representative fit to each frequency
vector and arbitrary output on empty cells.

[Samples](GowdyTomographySamples.lean) proves the actual marginals and
pair independence. For \(M\) settings and \(N>0\) repetitions each,
the table has \((N+1)^M\) entries and
\[
 \Pr\!\left[\max\{|\log s-\widehat L_s|,|\log t-\widehat L_t|\}
       \ge \delta\right]\le \frac{M}{4N\eta^2}.
\]
Thus \(N\ge M/(4\eta^2\rho)\) suffices for risk \(\rho>0\).
The finite cover and calibration are existence proofs. They supply no
numerical settings or tolerance for a given prior range.

## Why distinct diagonal limits matter

[collision_bound](GowdyTomographyLimit.lean) passes a uniform risk
bound to limiting experiments using continuity of event probabilities.
At zero elapsed time every launch gives the same law. If two diagonal
limits have \(|\log s-\log r|>2\delta\), a uniform failure bound must
be at least \(1/2\). `short_obstruction` gives a strictly forward
example with arbitrarily short delays \(1/(n+1)\).
The result covers arbitrary fixed finite setting lists, including any
real shear. [Tree.no_uniform](GowdyTomographyAdaptive.lean) covers finite
adaptive binary trees with coin flips and randomized outputs.
`physical_bound` also applies to a fixed physical input with any fixed
measurement represented event by event by bounded operators.
These are limits of inference, even if neither diagonal point is admitted.
