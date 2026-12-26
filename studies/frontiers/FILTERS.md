# Can two people inside rule out a stationary source?

**Yes, under a physical restriction on the connections.** Let Lina and Max control every path that could carry a correlation from their clocks to the later meters. Give them trusted local gates and comparisons. They can rule out every finite stationary source with that arrangement, **even if it supplied their choice registers**. A single unchecked path can change the answer.

There is a second result about time. Both observers can keep the checks and choices coherent until they have the final answers. The same test still works. The evidence cannot establish that taking an early reading created the passage of time.

## What the people do

1. Each person has a quantum register whose labels set different turns of the clock. Check it for the **uniform superposition** of its labels. A register in that state gives all labels equally often. A random mixture of labels also looks uniform, but usually fails this check.
2. Use the register to control both the clock and the entire local connection to the meter supplier. The supplier cannot revisit the clocks or get the labels by any other path. Each person compares their clock with their own meter and answers yes or no.
3. Report the labels and answers if both checks pass. Otherwise record a failure. **Every trial counts.** A failed check scores zero in the guessing game.

In a three-level example each person has six choices. With a stationary input and full control of the connections, common turns cannot change the probability of the joint record. The proposed independently prepared clocks and meters predict the two-yes event at shared choice 0, but never at shared choice 1.

## What the check changes

Two choices that look independent can be correlated with the whole device. A [stationary imitation](SIX_INPUTS.md) passes every joint inspection of any five out of the six inputs. It gives the same probabilities as the proposed experiment when we simply read the choice labels. Its register check passes at both sites together only **1 time in 36** on average.

To see why, write $s$ for the number of labels and $|+\rangle=s^{-1/2}\sum_i|i\rangle$. The registers have zero Hamiltonian. Both local checks passing projects them onto the single vector $|u\rangle=|+\rangle|+\rangle$. If $R$ is the entire input state and $P=|u\rangle\langle u|$, the resulting branch is

$$
 (P\otimes I)R(P\otimes I)=P\otimes\langle u|R|u\rangle
 = f\, P\otimes\sigma .
$$

Here $f$ is the probability both checks pass. The [factorization](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.clean) holds for arbitrary input correlations. On this branch the two registers are fresh and independent of everything in $\sigma$. Because their Hamiltonian is zero, if the original state is stationary for the additive energy law, so is $\sigma$. When $f=0$ only the failure outcome remains. No claim is made that the previous state of the registers was independent.

## What is proved for every stationary competitor?

* With $s$ choices, the [unconditional chance of winning](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.protected_score) the [repeated test](DECISION.md) is at most $f(2s-1)/s^2$. The intended pure registers pass with certainty. Eight choices give a stationary ceiling of $15/64$ even for a source that coordinates every answer in the batch.
* With up to $k$ hidden phases, the [ceiling becomes](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.protected_outside) $f[1-(\max(s-k,0)/s)^2]$. The supplier can be assisted by an uncontrolled system in the input. These phases count how many different rotations its energies would acquire under one step.
* To reproduce a complete ideal record, a stationary source must pass both checks with probability one. The [exact resource cost](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.cost) is then unchanged from the experiment with externally supplied, independent choices. For one clock and one meter with $m$ levels each and $s\ge m$, [exactly $m$ hidden dimensions suffice and are necessary](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.exact_size) if the supplier is free to choose its controlled memory spectrum and conserving meter delivery. The prescribed local comparisons remain fixed.

The clocks and meters in the proposed experiment are separate preparations that already have quantum coherence. This contrast tests a physical hypothesis about the source. It cannot establish that the initial resource appeared because somebody measured a clock.

## Could an early measurement be responsible?

Delay **all** readings. Each person starts with one trusted blank flag. A reversible gate flips it on the uniform component of their register. Leave both flags alone while the registers control the turns and the meters are compared. At the end read everything together. Report a failure unless both flags are set. The [complete scored distribution](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.deferred) is identical to that of the early checks for every input, including ones entangled with the registers. There is still a prescribed order of physical interactions. A person learning the choice in advance is unnecessary for these predictions.

The trusted elements matter. The check projectors, control operations and final comparisons must act as specified. The blank flags in the coherent implementation are extra local degrees of freedom. They must have no prior correlation with the source. Surviving choices cannot leak to an answer device. If the meters already share an uncontrolled correlation with the clocks, a [stationary replacement on the same hardware](INSIDE.md) can reproduce all the predictions, including the checks.

## Can we avoid adding the two flags?

Yes. The simplest option is to [use every outcome of a complementary measurement](RENEW.md). Another option is to [check the switches on separate runs](AUDIT.md) and leave them completely untouched on the clock trials. The observer who chooses which test to run must be independent of the source. The weighted inequality quantifies the price of dropping the flags.

## Context and reproducibility

Rank-one measurement as preparation and the possibility of delaying measurements are established ideas. See [Pellonpää](https://arxiv.org/abs/1206.6310) and [Gurevich and Blass](https://arxiv.org/abs/2107.08324). [Cao and colleagues](https://arxiv.org/abs/1508.04880) also study using trusted measurements to obtain randomness from an untrusted source under different assumptions. The candidate contribution is how the internal implementation, the stationary counterexample and the exact resource thresholds fit together with the same final tests. These are theoretical results awaiting independent review.

[Exact three-level predictions](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Filter.numbers) · [Numerical test on 330 inputs](../../explainer/index.html#check/time/check_clock_filters) · [See the limits on a hidden system](BUDGET.md) · [Return to the question of time](REVIEW.md)

## Lean proofs
* [Project each neutral register locally](../../explainer/index.html#source/studies/formal/ClockIntervenePlusProjection.lean)
* [Identify the unnormalized pass branch](../../explainer/index.html#source/studies/formal/ClockIntervenePlusMeasure.lean)
* [Track probability and stationarity](../../explainer/index.html#source/studies/formal/ClockIntervenePlusRate.lean)
* [Charge failures against the score](../../explainer/index.html#source/studies/formal/ClockIntervenePlusLaw.lean)
* [Recover the exact dimension requirement](../../explainer/index.html#source/studies/formal/ClockIntervenePlusFit.lean)
* [Write both check flags reversibly](../../explainer/index.html#source/studies/formal/ClockIntervenePlusFlag.lean)
* [Leave the flags unmeasured](../../explainer/index.html#source/studies/formal/ClockIntervenePlusCircuit.lean)
* [Defer all readings until the final comparison](../../explainer/index.html#source/studies/formal/ClockIntervenePlusDeferred.lean)
* [Counts for one three-level example](../../explainer/index.html#source/studies/formal/ClockIntervenePlusClick.lean)
