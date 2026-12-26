# Can the observers make independent choices on every trial?

**Yes, with one trusted local measurement each.** The source can supply both switches, entangle them with each other and entangle them with the rest of the apparatus. Lina and Max measure their own switches in a complementary basis before using them. They keep **every** result. The settings are now independent and uniformly distributed. Their input need never have had that property.

The [memory test](MEMORIES.md) checks when an actual recording device achieves this. Even an unknown classical starting position works. An untrusted quantum memory can defeat the experiment.

This is a way a measurement can **create independence** in the experiment. The calculation already distinguishes the first operation from the next. It does not explain why one follows the other.

## How a single switch works

For a two-position switch, the settings are 0 and 1. First measure it in the basis with states $(|0\rangle+|1\rangle)/\sqrt2$ and $(|0\rangle-|1\rangle)/\sqrt2$. Keep either outcome. Both give an equal chance of 0 and 1 on the next reading, even when the supplier knew the initial state perfectly. With more settings, the [Fourier basis](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.basis) does the same job.

Each switch then controls a turn of its clock and **every connection capable of carrying information from the source to the later meters**. Keep the settings private until the answers are fixed. The two local comparisons conserve energy. The meter supplier can use new independent resources. It cannot go back and touch the clocks or get another copy of the settings.

## What should change?

Consider [three levels and six settings each](SIX_INPUTS.md). Count a hit when both people use the specified setting and both say yes. These are expected counts per 972 trials, including all first outcomes. The number 972 makes the expectations integers. It is not a recommended sample size.

| Input | Both use 0 | Both use 1 |
|---|---|---|
| Independent clock and meter pairs | 3 | 0 |
| Prearranged stationary imitation, skip the switch measurement | 3 | 0 |
| Same imitation, measure both switches | 1 | 1 |
| Any stationary source with the specified controlled connections, measure both | Equal | Equal |

[Lean checks the first and third rows](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.counts). The [six-input construction](SIX_INPUTS.md) gives the second. For the last row, turning both controlled arms equally acts by a common phase within each total energy. It leaves a stationary state unchanged. The value of the common count can vary.

This is a comparison of probability laws. [No single finite record rules out every stationary source](EVIDENCE.md). We can make [both kinds of decision error](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.decisive) as small as we specify, by increasing the number of settings and the number of clock and meter pairs, whenever a visible transition exists. The proof includes a bound fixed in advance on any uncontrolled phases. A stationary source can coordinate the entire batch.

## What does this exclude?

* **Every path carrying earlier correlations is controlled.** With the calibrated turns, [exactly the same transitions](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.exactly_when) work as in the externally chosen game. With several copies in a comparison, [the rational matching condition](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.any_size) is still necessary and sufficient. See the [single-copy rule](VISIBILITY.md) and [collective rule](COPIES.md).
* **Limited uncontrolled memory.** For the [one-pair experiment](PATTERN.md) with $m$ levels and at least $m$ settings, [exactly $m$ uncontrolled dimensions](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.size_law) are necessary and sufficient for a stationary supplier to fit the full ideal label and answer distribution. The supplier can choose its controlled memory spectrum and conserving meter delivery.
* **Prearranged correlations allowed outside the turns.** On the same registers one [stationary replacement](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.unrestricted) fits all final settings and answers for every allowed diagonal turn and energy-conserving comparison. The meter may now be correlated with the clock before the choice, beyond its reach. Independent interventions alone cannot exclude this possibility.

## Why every outcome works

Write $R$ for the initial state on both registers and everything else, $\sigma$ for what remains after tracing out the registers, and $s$ for their individual size. Measure each register in a basis whose overlap squared with each setting is $1/s$. Sum over all first outcomes and call the state $R'$. For each setting pair $q$ the [diagonal block](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.fresh_commands) is
$$
 \langle q|R'|q\rangle = \sigma/s^2 .
$$
The off-diagonal blocks need not vanish. The settings can control the turns coherently. For a later detector effect $T_y$ and a controlled turn $U_q$, [the complete joint law](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.formula) is
$$
 \Pr(q,y)=s^{-2}\operatorname{tr}(T_y U_q\sigma U_q^\dagger).
$$
The initial state of the switches has disappeared. Tracing them out leaves a stationary $\sigma$ if $R$ was stationary, because both switch Hamiltonians are zero.

## Is the choice of basis essential?

For a rank-one projective measurement with the usual projected state update, [yes](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.basis_iff). To work for every input, each basis vector must give every setting the same probability. Otherwise the supplier could send that vector and the later settings would be biased.

More generally, consider any local channel with amplitudes $V_{q d,i}$ from starting label $i$ to setting $q$ and an unobserved system $d$. The [exact criterion](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.witness) for independent uniform labels against any other system is
$$
 \sum_d V_{q d,i}\overline{V_{q d,j}} = \delta_{ij}/s .
$$
A maximally entangled pair of neutral systems suffices to test it. At each fixed $q$, these are $s$ orthogonal nonzero vectors. Hence the discarded system in a pure isometric implementation needs [at least $s$ dimensions](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.cost) per switch. The two local measurements [achieve the joint minimum $s^2$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Renew.paid). That count concerns the measurement apparatus. The hidden dimensions above refer instead to what the opposing source can keep outside the turns.

Complementary measurements are established theory. See [Petz on complementary observables](https://arxiv.org/abs/quant-ph/0610189). The application here ties the internal implementation to both the impossibility result and the sharp cost of a stationary explanation. These deductions await independent review.

[42 correlated inputs and the three-level counts](../../explainer/index.html#check/time/check_clock_renew) · [Check only one outcome](FILTERS.md) · [Leave the game untouched](AUDIT.md) · [Back to time](REVIEW.md)

## Lean proofs
* [Apply a local channel to correlated switches](../../explainer/index.html#source/studies/formal/ClockInterveneFreshProcess.lean)
* [Test one entangled input and count the environment](../../explainer/index.html#source/studies/formal/ClockInterveneFreshCriterion.lean)
* [Characterize admissible projective measurements](../../explainer/index.html#source/studies/formal/ClockInterveneFreshBasis.lean)
* [Construct two local Fourier measurements](../../explainer/index.html#source/studies/formal/ClockInterveneFreshLocal.lean)
* [Compare the full record to external choices](../../explainer/index.html#source/studies/formal/ClockInterveneFreshPlay.lean)
* [Keep every outcome and recover exact hidden cost](../../explainer/index.html#source/studies/formal/ClockInterveneFreshCosts.lean)
* [Reject any fixed bound on uncontrolled phases](../../explainer/index.html#source/studies/formal/ClockInterveneFreshBatch.lean)
* [Classify single and collective experiments](../../explainer/index.html#source/studies/formal/ClockInterveneFreshDichotomy.lean)
