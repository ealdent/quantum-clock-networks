# Can one clock per observer expose a hidden system?

**Yes, if we can bound what the source keeps outside their reach.** With $m$ energy levels and $m$ settings each, two observers can force any exact stationary account to use at least $m$ hidden dimensions. Exactly $m$ suffice. They need just one clock and one meter each per trial. Each observer gives one yes-or-no answer.

## What to look for

Consider three levels. Lina and Max each choose a number from 0 through 2, independently and in private. Count every outcome for each pair of choices. Among the cases when they choose the same number, ask how often they **both** say yes.

| Lina | Max | Predicted chance of two yes answers |
|---|---|---|
| 0 | 0 | 1/9 |
| 1 | 1 | 0 |
| 2 | 2 | 0 |

A stationary explanation cannot reproduce those three probabilities if it keeps only a two-dimensional system beyond the switches. The claim is about the probabilities. Zero events in a finite sample cannot establish a zero probability.

## What is measured

The first source hands out two clocks with an equal superposition of matching labels, $\sum_j|j,j\rangle/\sqrt m$. They have energies $0,\ldots,m-1$. The second source will issue an independent meter pair in the same state with energies of opposite sign. Energy zeros can be shifted by constants.

Each number $a$ turns the corresponding clock level $j$ by the phase $\exp(\mathrm{i}\pi a j/m)$. As in the [two-switch experiment](PULSES.md), the same control acts on every link to the meter source at that site, before delivery. Neither detector learns the number by another route. Each person tests their own clock and meter for the state $\sum_j |j,j\rangle/\sqrt m$. Every term has local energy zero, so the [binary comparison conserves energy](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Pattern.fixed).

For choices $a,b$, the chance of two yes answers is
$$
 p(a,b)=\frac{1}{m^4}\left|\sum_{j=0}^{m-1}\exp\!\left(\frac{\mathrm{i}\pi(a+b)j}{m}\right)\right|^2 .
$$
When $a=b$, the terms either add in phase or cancel exactly. [Lean verifies](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Pattern.on_diagonal) that the probability is $1/m^2$ at multiples of $m$ and zero at every other common setting. We can test a longer sequence of settings by allowing larger integer multiples of the same turn. They are options the observers select. There is no time series or externally supplied tick rate.

## Why a stationary source must pay for the pattern

The joint input is stationary with respect to controlled energy plus outside energy. Applying a common turn to the controlled part is therefore equivalent to the opposite turn on the outside. For a hidden system of dimension $d$, even an unrestricted joint detector must give a probability of the form
$$
 p(n,n)=\sum_u\left|\sum_{s=1}^d c_{us}z_s^n\right|^2,\qquad
 z_s=\exp(-\mathrm{i}\pi E_s/m).
$$
Here $E_s$ are the outside energies. [The expansion](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Harmonics.expansion) includes mixed states, arbitrary multiplicities and every environment of a fixed meter channel.

If the probability vanishes at $1,\ldots,d$, each amplitude vanishes there. Subtract a shifted copy multiplied by the appropriate phase to eliminate one frequency. Repeating this argument shows that the value at zero also vanishes. That contradicts the peak whenever $d<m$. A register with $m$ levels fits **all four outcomes at every pair of settings** by the [stationary construction](PHASE_COST.md). Hence the [minimum is exact](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Pattern.minimum). The construction can choose the controlled memory spectrum and the meter channel. The two local detectors stay fixed.

## How much error can we tolerate?

Double the number of options, keeping the same turn per increment. Now the common setting $m$ gives another peak with $m-1$ zero predictions on **each side**. Let $\delta$ be the largest absolute discrepancy in the probability of two yes answers at the equal settings $0,\ldots,2m-1$.

[The smallest possible discrepancy](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Pattern.Approximation.sharp) for a stationary source with **fewer than $m$ hidden dimensions**, even with freely chosen link energies and a redesigned meter delivery, is
$$
 \delta_* = \frac{1}{m^2(1+(m-1)^2)} .
$$

| Levels | Chance at the peak | Smallest error with a smaller hidden system |
|---|---|---|
| 2 | 25% | 12.5 percentage points |
| 3 | 11.11% | 2.22 points |
| 4 | 6.25% | 0.625 points |
| 8 | 1.5625% | 0.03125 points |

For a strict exclusion, the entire uncertainty interval at every equal setting must stay within the stated tolerance of the prediction. This is a sufficient comparison against the ideal table. Include calibration errors and account for testing multiple settings. The table gives a distance between probability models, without a claim about experimental sample sizes.

**Why this works.** With fewer than $m$ outside levels, the first $m$ powers of their phases satisfy a common linear relation. In that relation, put the largest coefficient on the peak by shifting the starting index. The other $m-1$ coefficients have no larger magnitude. By the triangle inequality for the vector of amplitudes, the peak probability cannot exceed $(m-1)^2$ times the largest nearby probability. Therefore $1/m^2-\delta\le (m-1)^2\delta$. [Lean checks the inequality](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Pattern.robust) for any joint detector. Keeping the peak only at the beginning gives a [weaker sufficient bound](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Pattern.error_floor).

**Why the limit is sharp.** Put $d=m-1$. A stationary source uses only the upper $d$ clock labels, each paired coherently with the compensating outside energy. Its fixed meter channel delivers matching labels with weight $d/(1+d^2)$ and the lowest meter labels otherwise, depositing the remaining energy in the environment. The original local tests then miss the peak and the zero values by exactly $\delta_*$, in opposite directions. Every trial counts. This optimizes the equal-setting **two-yes statistic**. The rest of the outcomes and unequal settings could help reject an imperfect fit.

**Could several imperfect explanations hide each other's errors?** [A weighted test](BUDGET.md) proves the same limit even if the source randomly switches among smaller systems before each pair of private choices.

## Can the wrong levels be ruled out too?

Yes. If the outside has a specified spectrum of dimension $d$, allow each observer the integers $0,\ldots,2d-1$. A stationary fit exists **exactly** when the points $z_s$ on the complex unit circle include all corners of a regular $m$-gon in some orientation. For instance, for $m=3$, energies 0, 2 and 4 qualify. Energies 0, 1 and 2 do not. A whole number of extra turns changes nothing.

To see why, take any amplitude above. Multiply it by $\omega^n$ for an $m$-th root of unity $\omega$. Its values over those $2d$ settings are unchanged, since only multiples of $m$ can give a signal. The difference has at most $2d$ distinct frequencies. [Finite moment uniqueness](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Harmonics.isolate) makes the coefficient at each frequency agree after grouping duplicates. A nonzero coefficient must therefore have a whole orbit of rotated partners. Conversely the source can use such an orbit to represent every required phase. [The equivalence in Lean](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Pattern.classification) tests one specified outside spectrum, with arbitrary additional controlled memory. The number of options is sufficient. We have no minimality claim for that longer test.

## Context

[Chefles and Barnett](https://arxiv.org/abs/quant-ph/9807023) studied unambiguous discrimination of symmetric quantum states. [Strikis, Datta and Knee](https://arxiv.org/abs/1811.05220) used delayed vectors to witness dimension in a dynamical process. [Marvian and Spekkens](https://arxiv.org/abs/1312.0680) analyzed symmetry through frequency components. The Fourier sum and linear independence argument are familiar. What merits independent review is the exact characterization of the *uncontrolled part* of a globally stationary source, including the converse with the same clock comparisons. This analysis assumes ordered access to the devices. A high-dimensional clock can witness resources in a stationary model without showing that an observer creates time.

[Reproduce the four outcomes and phase test](../../explainer/index.html#check/time/check_clock_pattern) · [Compare the many-copy alternative](DECISION.md) · [Return to the key findings](REVIEW.md)

## Lean proofs
* [Stable finite recurrence](../../explainer/index.html#source/studies/formal/ClockInterveneLine.lean)
* [Identify equal frequencies](../../explainer/index.html#source/studies/formal/ClockInterveneMoments.lean)
* [Move a common turn to the hidden system](../../explainer/index.html#source/studies/formal/ClockInterveneResponseModes.lean)
* [Count hidden levels and their phase partners](../../explainer/index.html#source/studies/formal/ClockInterveneSilent.lean)
* [Binary comparisons on clocks and meters](../../explainer/index.html#source/studies/formal/ClockInterveneClicks.lean)
* [The unconditional coincidence probability](../../explainer/index.html#source/studies/formal/ClockInterveneFlash.lean)
* [Reduction of a real delivery device](../../explainer/index.html#source/studies/formal/ClockInterveneObserved.lean)
* [Exact cost for one clock at each site](../../explainer/index.html#source/studies/formal/ClockInterveneOnePair.lean)
* [Exactly matching a fixed spectrum](../../explainer/index.html#source/studies/formal/ClockInterveneCoset.lean)
* [Classification and finite-error lower bound](../../explainer/index.html#source/studies/formal/ClockInterveneShape.lean)
* [Center the largest coefficient on the peak](../../explainer/index.html#source/studies/formal/ClockInterveneDependence.lean)
* [An error threshold using both sides](../../explainer/index.html#source/studies/formal/ClockInterveneCenter.lean)
* [One fewer level and the original test](../../explainer/index.html#source/studies/formal/ClockInterveneAlmost.lean)
* [Keep every trial in the error calculation](../../explainer/index.html#source/studies/formal/ClockInterveneProjection.lean)
* [The sharp error threshold](../../explainer/index.html#source/studies/formal/ClockInterveneBestTolerance.lean)
