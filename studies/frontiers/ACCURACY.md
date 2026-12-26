# How much can more clocks improve the evidence?

**Four times as many clock pairs buy about a factor of two in the scale of the false-positive rate.** Give Lina and Max a budget of $N$ independent Bell clock pairs. Ask for a test that accepts the proposed source at least 75% of the time. Among all such tests in this setup, the smallest achievable worst-case chance of accepting a stationary source has order $1/\sqrt N$.

The square-root law concerns a false positive. It says how often a stationary source could pass. It does not say how likely it is that the source was stationary after a particular result. The theorem gives the exponent, with a wide gap between the constants.

## What counts as the same experiment?

The two clock levels have energies 0 and 1. Each clock pair is in $(|00\rangle+|11\rangle)/\sqrt2$. A separately prepared meter bank is allowed. The observers make their choices [inside the apparatus](RENEW.md), use one private number each throughout the bank, and keep every trial. The turns cover every connection carrying prior information to the meters. The detector does not receive either setting through another path. Their original registers may have been correlated with anything.

* **Hard limit.** Even if the competitor keeps exactly the same hardware and measurements, a stationary preparation can pass with probability at least $p/(4\sqrt N)$ if the proposed input passes with probability $p$. See [why every finite record remains possible](EVIDENCE.md).
* **Achievable performance.** The observers need only local, energy-conserving comparisons and as many meter pairs as clock pairs. The upper guarantee against false positives holds even if the competitor can replace the handoff with any finite stationary state and the comparisons with an arbitrary joint detector. It may coordinate the whole bank.

This puts the two physical interpretations between the same bounds. $N$ counts clock pairs. It does not charge for the control registers, measurement apparatus, calibration or elapsed time. Allowing prearranged correlations beyond the turns [changes the question](INSIDE.md).

## Exact guarantees

Let $f$ be a guaranteed upper bound on the stationary pass probability. For any integer $N\ge128$ we have

| Requirement | What Lean proves |
|---|---|
| Any permitted test with $p\ge3/4$ | $\sqrt N\,f\ge3/16$ |
| A specific test using at most $N$ pairs with $p\ge3/4$ | $\sqrt N\,f<13$ |

[Both inequalities in one theorem](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Evidence.three_quarters) · [Definition of an attainable guarantee](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Evidence.attainable)

More generally choose any integer $r\ge 2$ and require $p\ge 1-1/r$. For $N\ge32r$ choose $s=\lfloor\sqrt{N/(8r)}\rfloor$ labels per person. Repeat each of four comparisons $n=2rs^2$ times. This uses $4n\le N$ clock pairs. The [finite budget theorem](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Evidence.fixed_power) gives $f=(2s-1)/s^2$ with $2Nf^2\le81r$. The constants are conservative. This is an optimal order at fixed detection probability. The theorem makes no optimality claim if that probability also tends to one.

## How the test works

The two observers each select a number from 0 through $s-1$. After the answers are fixed, the scorer knows the numbers. Only rivals with the **same difference** between their numbers compete. Each rival predicts a point on a circle. For Bell pairs this circle has radius $1/4$. The angle is $\pi(a+b)/s$ for settings $a,b$.

Each round produces four bits indicating whether the two local answers agree. Use the first two to estimate the horizontal coordinate. Add the bits, subtract one, then divide by two. Use the other two the same way for the vertical coordinate. Average the points from all rounds. The actual settings win only if their prediction is **strictly closest**. A tie counts as a failure.

For example, take four settings and eight rounds. That costs 32 clock pairs. Summing the binomial count probabilities gives about **87.67%** for the proposed input and the rigorous stationary ceiling is **43.75%**. At 128 pairs and four settings the calculated pass rate is **99.73%**. These numbers use the real-valued statistic above. The [other repeated test](DECISION.md) uses likelihood instead and can make different decisions on the same answers.

## Why four comparisons suffice

For a [visible transition](VISIBILITY.md) let $\gamma$ denote the magnitude of its joint matrix entry. The four comparisons can be chosen so their two-coordinate estimator has exactly the right mean. The squared length of each sampled point is at most $1/2$, so after $n$ independent rounds the mean squared error is at most $1/(2n)$.

Rivals differ by at least one step around a regular $s$-gon. Their minimum separation is at least $4\gamma/s$. To lose, the estimate must miss by at least half that distance. Bounding the probability of this event by its second moment gives

$$
 \Pr(\text{proposed input fails}) \le \frac{s^2}{8n\gamma^2}.
$$

The [general proof](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Evidence.local_rate) works for any nonzero visible transition. Only the Bell case is used for the matching lower bound. A stationary source has the same distribution along each setting diagonal, and can win at most once per diagonal for a given answer. Hence its ceiling is still $(2s-1)/s^2$.

The familiar square-root precision of estimating two phase components is established. Compare [Kimmel, Low and Yoder, Eq. V.3](https://arxiv.org/pdf/1502.02677). [Robustness of asymmetry](https://arxiv.org/abs/1601.03782) gives a useful perspective on the converse. The candidate contribution is the two-sided decision rate with these internal controls and resource restrictions, including a matching-order local experiment against collective stationary alternatives. Independent review and a wider priority search are still needed.

[Reproduce the counts and integer checks](../../explainer/index.html#check/time/check_clock_accuracy) · [Finite alternatives](EVIDENCE.md) · [What is new?](REVIEW.md)

## Lean proofs
* [Build an unbiased two-coordinate estimate](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceSample.lean)
* [Control the estimation error](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceNoise.lean)
* [Bound the spacing of phase rotations](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceChord.lean)
* [Compute the separation in the experiment](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceCenters.lean)
* [Turn the estimate into one decision](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceNearest.lean)
* [Implement the finite accuracy guarantee](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceRate.lean)
* [Choose settings and repeats with integer arithmetic](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceBudget.lean)
* [Define both physical comparisons and the converse](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceBenchmark.lean)
* [Prove the optimal exponent](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceOptimum.lean)
