# How much shared randomness can imitate a clock signal?

**Three-level clocks need just five shared values.** The two observers can choose independently, keep every result and use energy-conserving detectors. If the two suppliers can agree on a hidden number before preparing their clocks and meters, a stationary state can reproduce the entire experiment. Each supplier can work separately once it has the number. Allow four possible values instead of five and at least one measurable rate has to change.

This directly limits the interpretation of the [independent choice experiment](RENEW.md). The choices remain private and independent throughout. Here a common cause connects the clocks to meters **outside the turns**. If the observers really turn every connection or the sources are genuinely independent, that explanation is unavailable.

## What do we count?

Let a clock supplier and a meter supplier draw the same value $u$ with probability $w_u$. They make states $\rho_u$ and $\tau_u$ on their respective devices. Both may use local private randomness and may supply entangled pairs to the two observers. The experiment receives

$$
 S=\sum_{u=1}^k w_u\,\rho_u\otimes\tau_u.
$$

We count the number $k$ of possible shared values. The same $S$ is used for all choices. It must be stationary for the additive energy of the two devices. **Only the mixture is required to be stationary.** Each component can need coherence. The draw is forgotten and is unavailable to the detector. This is a claim about which input states suffice. It gives no recipe for producing the components with only stationary resources.

If a record of $u$ remains accessible, include it in the state whose stationarity is tested. For an ordinary energy-neutral record, stationarity of the enlarged state [forces stationarity in each branch](QUESTIONS.md). A shared label of that kind cannot supply these coherences.

## The experiment

Each observer gets one $m$-level clock and one matching meter. Both pairs start in $\sum_{j=0}^{m-1}|j,j\rangle/\sqrt m$, prepared independently. The clocks have energies $j$ and the meters have reversed energies $-j$, up to an additive constant. An observer asks the [same local yes-or-no question](PATTERN.md) in every trial, projecting their own clock and meter onto the equal superposition of matched levels. These levels have equal local total energy.

Set $r=2m-1$. Each observer privately chooses an integer from $0$ to $2r-1$. Setting $a$ multiplies clock level $j$ by $\exp(i\pi a j/r)$. This is a finer scan than the earlier test. Count both settings and both answers. In particular, if both choose $n$, the probability of two yes answers is

$$
 p_n=\frac1{m^4}\left|\sum_{j=0}^{m-1}e^{2\pi i n j/r}\right|^2 .
$$

[Lean computes the unconditional joint probability](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Seed.table) of the labels and both yes answers as $p_n/(2r)^2$. Both single yes rates are $1/m^2$ at each setting. No sample is thrown away.

| Levels | Options per observer | Peak two-yes rate | Exact minimum shared values | Guaranteed error with fewer |
|---|---|---|---|---|
| 2 | 6 | 1/4 | 3 | at least 1/24 |
| 3 | 10 | 1/9 | 5 | at least 1/135 |
| 6 | 22 | 1/36 | 11 | at least 1/2376 |

The error column concerns at least one **equal-setting rate**. Multiply by $1/(2r)^2$ for the error in the probability of that full record. The minimum count is sharp. The error guarantee need not be.

## Why too few values fail

1. **Stationarity limits the number of frequencies.** A nonzero matrix entry connecting two different clock energies has to be balanced by the opposite change on the unturned side. Select one entry for each distinct signed clock energy difference, including zero. Pairing a selected clock entry with a meter entry from a different difference gives zero. The [resulting diagonal matrix](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Seed.bound) has rank equal to the number of differences. Each product in the mixture contributes at most rank one. Thus there are at most $k$ differences. The proof allows mixed factors, hidden local systems and degeneracies.
2. **Changing both settings together counts those frequencies.** Each difference contributes just one exponential in $n$ to any fixed detector probability. This works even if the supplier changes the energy spectrum, phase scale and detector. Fewer than $r$ frequencies give a [linear relation](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Seed.recurrence) among every $r$ consecutive probabilities. Use a window that puts the largest coefficient in magnitude on the peak. The peak can be no higher than the sum of the other probabilities in that window.
3. **The measured curve contradicts the relation.** The peak at $n=r$ is $1/m^2$. [Every $r$ consecutive samples sum to $r/m^3$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Seed.energy). The peak exceeds the sum of the other samples by $1/m^3$. Moving all $r$ numbers by at most $\epsilon$ can change this margin by at most $r\epsilon$. Hence [at least one error is $1/(rm^3)$ or larger](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Seed.tolerance).

Only these equal-setting hits are needed to prove the lower bound. The supplier can use an arbitrary fixed joint detector. It must receive the choices solely through the specified phase turns on the accessible side. The alternative cannot replace the linear dependence of the phase on the setting with a lookup table.

## How the stationary imitation works

Draw $u$ uniformly from $0,\ldots,r-1$. On the clock pair multiply $|j,j\rangle$ by $e^{2\pi i u j/r}$ and on the meter pair multiply $|k,k\rangle$ by $e^{-2\pi i u k/r}$. Averaging keeps exactly the entries with the same $j-k$, because $j-k$ has precisely $r$ possible values. This removes just the coherences between different total energies. It leaves every allowed comparison unchanged.

The [same hardware](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Seed.same_hardware) works for all conserving detectors and diagonal turns, even keeping the [first readings](MEMORIES.md) for the stated switch initialization. Together the bounds give the [exact minimum](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Seed.minimum). The count differs from the [dimension of an uncontrolled quantum system](PATTERN.md). That other cost counts physical basis states, whether or not the input was prepared as a classical mixture.

## What if the energy levels are irregular?

The shared-randomness explanation still exists for **every finite pair of independent source states** when the meter may be preloaded outside the turns. For each distinct positive total-energy gap $g$, independently add a shift of zero or $\pi/g$ with equal odds, in units with $\hbar=1$. Both sources use the sum of the shifts. The factor for gap $g$ then averages to zero, and equal-energy entries are unchanged. [One finite list works for every input](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Seed.common), even for irrational ratios. The resulting [replacement preserves the complete record](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Seed.any_pair). Its size bound is generally wasteful. A [lower bound by distinct locally visible differences](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Seed.detected) also applies to arbitrary finite spectra.

## What might be new?

[Verstraete and Cirac, Example 1](https://arxiv.org/pdf/quant-ph/0302039) give a shared-phase decomposition on two logical qubits. [Carnio, Buchleitner and Gessner](https://arxiv.org/pdf/1602.08973) use correlation rank to analyze collective dephasing. [Wolf and Pérez-García](https://arxiv.org/pdf/0901.2542) infer dimension from ranks of observed time series. Here the index is a **chosen phase**, so the inference never needs a measured waiting time. The candidate contribution is the exact shared preparation cost and finite error guarantee from one local clock experiment with those controls. No priority claim or independent human review is implied.

[Reproduce the matrices and rates](../../explainer/index.html#check/time/check_clock_seed) · [See the two-level example](PAIRING.md) · [Return to the central question](REVIEW.md)

## Lean proofs
* [Erase all nonzero energy gaps with a finite list](../../explainer/index.html#source/studies/formal/ClockInterveneSeedAverage.lean)
* [Prepare a product conditional on each draw](../../explainer/index.html#source/studies/formal/ClockInterveneSeedProduct.lean)
* [Count product terms](../../explainer/index.html#source/studies/formal/ClockInterveneSeedRank.lean)
* [Preserve complete records](../../explainer/index.html#source/studies/formal/ClockInterveneSeedTests.lean)
* [Count observed frequencies](../../explainer/index.html#source/studies/formal/ClockInterveneSeedSweep.lean)
* [Bound a peak by its neighbors](../../explainer/index.html#source/studies/formal/ClockInterveneSeedRelation.lean)
* [Compute the finite peak margin](../../explainer/index.html#source/studies/formal/ClockInterveneSeedFejer.lean)
* [Realize the curve with two local measurements](../../explainer/index.html#source/studies/formal/ClockInterveneSeedLocal.lean)
* [Construct the minimal grid](../../explainer/index.html#source/studies/formal/ClockInterveneSeedRotations.lean)
* [Prove the sharp classical count](../../explainer/index.html#source/studies/formal/ClockInterveneSeedMinimum.lean)
