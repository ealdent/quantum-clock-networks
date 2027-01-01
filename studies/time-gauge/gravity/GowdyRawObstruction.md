# Which clock is in the wave state?

The exact reading from a single infinite raw configuration in the
[mode analysis](GowdyUV.md) can be misleading. The conversion to that
configuration uses the unknown area. Here are two ways to detect the
dependence without relying on a choice of wave packet.

## A common position measurement

In the [paired physical space](GowdyPhysical-notes.md), the projection
valued measure of the sequence \(Z_k=X_{c,k}^2+X_{s,k}^2\) is invariant
under the residual translations. From this measurement one obtains
the scaled radii \(R_k=\sqrt{Z_k/k}\) by a fixed conversion.
[Splitting the full product law](GowdySplitLaw.lean) and
[applying the physical evolution](GowdyPhysicalLaw.lean) prove the
joint law of the two real towers. Each \(X\) has variance \(P_k/2\)
in the evolved reference vacuum, \(P_k=a_k^2+b_k^2\).
[RadialEvent](GowdyRadialEvent.lean) connects the projections on the
physical space to their probabilities. In particular,
\[
 \Pr(Z_k>A)=e^{-A/P_k},\qquad A\ge0 .
\]
Thus one can use \(Z_k>1\) for every tested mode. With \(s\) fixed,
[RadialRead](GowdyRadialRead.lean) supplies the missing separation
hypothesis and realizes the [finite protocol](GowdyStat.md) in this
spectral measure. For each compact positive area range and target
log-area precision there is a finite panel of \(M\) harmonics and
a positive rational tolerance \(\eta\). For \(N\) iid copies at the
same area a finite table of rational outputs gives failure probability
at most \(2M e^{-2N\eta^2}\). Calibration is an existence proof.

## Why simply changing state cannot implement the raw detector

For the unscaled field \(q\), at label \(t\) one converts to
\(R^{q}_k=\sqrt{Z_k/(kt)}\). The invariant event
\(k(R^q_k)^2>1\) therefore means \(Z_k>t\).
For **every** unit vector \(x\) in this representation,
\[
 \lim_{k\to\infty}\Pr_x(Z_k>t)=e^{-t}.
\]
The assertion does not require an independent or Gaussian state.
Beyond the support of any [finite word](GowdyTailSlot.lean) a local
position event inserts the masked reference vacuum. For finite sums
the norm formula is exact once the site lies beyond every support.
[Approximation in Hilbert norm](GowdyTailLaw.lean) then gives the
limit uniformly over Borel event choices at that site. This is a
statement about one remote site at a time.

Consequently the probabilities for two different raw area labels,
on **any** two unit vectors, have limiting signed gap \(e^{-s}-e^{-t}\).
In [RawObstruction](GowdyRawObstruction.lean), the theorem
`subsequence` permits even errors tending to zero along any sequence
of modes going to infinity. The theorem `invariant_iff` pulls the
two families back to a common reference slice by scaled evolution.
A physical unitary intertwining their probabilities exists exactly
when the labels agree. No assumption about transformations of gauge
variant observables, momenta or the full Weyl algebra is used.

This is a restriction on a single representation with the stated
identification of raw position measurements at different areas.
The [unitary scaled dynamics](GowdyPhysical.lean) remain consistent.
Allowing explicitly time-dependent observables or changing the
representation changes the question.

## The raw reading is a scalar operator

The [reference position measure](GowdyAllStates.lean) dominates every
vector's position measure. At each \(t\), after the stated conversion,
the raw estimator returns \(t\) almost surely for every unit vector.
More precisely, for any Borel set \(B\subseteq\mathbb R\) its spectral
projection on the physical space is exactly
\[
 P^{\rm read}_{t}(B)={\bf1}_B(t)I .
\]
[RawScalar](GowdyRawScalar.lean) proves the operator equality.
This perfect reading reports which conversion was chosen. In contrast,
the common scaled detector gives a state-dependent distribution, with
the positive [one-copy error](GowdyDetector.md) and the separate
[repetition bounds](GowdyStat.md).

Absolute continuity also extends [the instability of direct classical
reconstruction](GowdyCauchy.md) from the Gaussian to **all** vectors.
Almost surely, every admissible classical sequence with the specified
limiting position coefficients has divergent integrated metric drift on
every nontrivial positive slab. The conclusion survives all pair
rotations and finite-power errors. The theorem `all_truncations`
gives actual approximants. Renormalized composite operators are a
different construction.
