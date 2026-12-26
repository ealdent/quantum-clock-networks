# Which clocks can rule out a stationary explanation?

**There is an exact test for two observers with control over every link between two deliveries.** Look for two alternatives in the clock state with different combined energies. The meters must be able to offset that difference **at each observer’s own site**. Both preparations need quantum coherence between their respective alternatives. When these conditions hold, one fixed comparison per observer suffices. When they fail, the same experiment works with two independently prepared stationary sources.

## Why swapping two meters can change the verdict

Lina's clock has levels 0 and 1. Max's has levels 0 and 2. Each has a meter with the same levels as their own clock. Consider the alternatives where the two clocks are both low or both high. The clock source prepares a coherent superposition of these alternatives. An independent source does the same for the meters.

| Alternative | Lina's clock + meter | Max's clock + meter | Energy of both clocks |
|---|---|---|---|
| Clocks low, meters high | 0 + 1 | 0 + 2 | 0 |
| Clocks high, meters low | 1 + 0 | 2 + 0 | 3 |

Each observer can compare those two possibilities while keeping their local energy fixed. The clock energy changes by three units. Calibrate their switches to make a half turn across that three-unit change. For equal amplitudes with aligned phases, agreement falls from **75% to 25%**.

Now give Lina the two-unit meter and Max the one-unit meter. Each alternative still has three units of energy overall. But Lina would have to compare local energies 2 and 1, and Max 1 and 2. With only local energy-conserving comparisons, neither can do this. All their results can now be reproduced by separate stationary sources. Giving the observers a joint detector would change the question.

## What can the observers do?

* The clock pair and the meter pair in the target are prepared independently. Each pair can be in any finite mixed state, including entangled states. Energy levels can repeat and need not be equally spaced.
* The [two delivery switches](PULSES.md) let each person apply an energy-dependent phase on their clock and their whole connecting link. A switch can be left off. Its bit is chosen independently of the other bit and of the preparation. The devices share a calibration. The experimenter can choose the scale of the phase. No delay is read from the clock to set it.
* Each person may use any binary measurement on their own clock and meter that preserves local energy. We assume full control within each space of equal energy. The two reported signs can be compared later. All trials count.
* A competing source may use **any stationary joint state of clocks and connecting systems at the handoff**. It can entangle the links, change the size and energy law of its discarded environment, and use independent fresh systems. Its meter machine has no later access to the clocks. There is no extra correlation with an unturned system or separate channel for learning a switch choice.

[Lean proves the equivalence](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Laws.classification) for every specified pair of nonempty finite links with additive energy. A stationary fit means **one source and one delivery procedure for all choices**, including every tested phase scale and pair of local effects.

## The test in symbols

Write $i,j$ for two clock configurations, and $r,s$ for two meter configurations. A configuration lists the local energy eigenvectors, including any degeneracy indices. Let $a,b$ be the clock energy changes from $i$ to $j$ at Lina's and Max's sites. Let $c,d$ be the meter changes from $r$ to $s$. The matrices $\rho$ and $\tau$ describe the clocks and the meters. An entry off the diagonal measures coherence between two configurations. It can be complex.

Look for [one set of four indices](../../explainer/index.html#source/studies/formal/ClockInterveneVisibleModes.lean) satisfying all of

$$
 \rho_{ij}\,\tau_{rs}\ne 0,\qquad
 a+c=0,\qquad b+d=0,\qquad a+b\ne 0 .
$$

The equalities in the middle are separate energy balances. The last condition rules out a mere exchange between the clocks at constant combined energy.

### If the test succeeds

Set the phase per energy unit to $\pi/(a+b)$, up to sign. With both switches on, the chosen entry of the joint density matrix changes sign. A stationary handoff instead gives exactly the same state as with both switches off. To see this, [move the clock operations through the delivery](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Laws.timing). The combined operation then adds one common phase to each space of fixed total energy.

There is a [fixed pair of local measurements](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Laws.witnessed) for which the target agreement changes by at least

$$
 2\,|\rho_{ij}|\,|\tau_{rs}|.
$$

The observers need only compare two equal-energy vectors each. They can test their sum and difference with a chosen relative phase, using a fair random sign elsewhere. If one site has the same vector in both alternatives it can instead report plus on that vector and toss a coin elsewhere. With two distinct vectors at each site, a second pair of entries can interfere with the chosen one. [Opposite quarter turns of the two measurement phases](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.cancel) reverse that extra contribution. At least one of the two phase choices reaches the bound. Choose it from the target description before testing.

Thus the [minimum miss on at least one setting](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Laws.uniform_margin) is at least $|\rho_{ij}|\,|\tau_{rs}|$, even granting the stationary alternative any common downstream response. The original equal-amplitude example has product $1/4$ and [attains that error](PULSES.md) in the qubit experiment. For other states the bound guarantees a signal and need not be the largest possible one.

### If the test fails

Remove the coherence between different **total clock energies**. Separately do the same to the meter state. This operation leaves populations and all within-energy coherence intact. A product of local conserving effects can only see entries satisfying both local balances. With no qualifying transition, every such nonzero entry already has zero clock energy change, hence also zero meter energy change. [Those entries are untouched](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Laws.invisible). Switch phases multiply them equally in either preparation, for every scale.

[The same delivery hardware](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Laws.baseline) can now use independently stationary clocks and meters. Leave the links in the same idle state for both explanations and pass the fresh meters through. This proves an exact alternative for the entire family of local tests. A single failed comparison without knowing the other entries would be insufficient.

## Does combining several copies help?

Sometimes. A clock with gap 2 and a meter with gap 3 fail this test one copy at a time. [Compare three copies](COPIES.md) and the local changes can cancel exactly. The finite-batch result tells us when any number of copies could help.

## What is the research claim?

[Marvian and Spekkens](https://arxiv.org/abs/1312.0680) develop the decomposition of asymmetry into modes. [Bartlett, Rudolph and Spekkens](https://arxiv.org/abs/quant-ph/0610030) explain the restrictions imposed by missing reference frames. The energy selection rules used here follow that background. Our candidate contribution is the operational equivalence for these two deliveries, including a local binary witness with an explicit margin and a stationary implementation when the test fails. Priority has not been established.

This separates two physical models at a specified handoff. It does not establish that taking a reading creates the time order of the handoff and the delivery. [What happens if a shared system escapes the switches?](PULSES.md)

## Check the result

[Matrix examples and expected output](../../explainer/index.html#check/time/check_clock_visibility) · [Compare the record-only test](LINK_RECORDS.md) · [Return to the main question](REVIEW.md)

* [Two physical signs and their agreement](../../explainer/index.html#source/studies/formal/ClockInterveneLocalTests.lean)
* [The two interfering contributions](../../explainer/index.html#source/studies/formal/ClockInterveneQuadrature.lean)
* [A fixed comparison for any visible entry](../../explainer/index.html#source/studies/formal/ClockInterveneEntryGap.lean)
* [Calibrate a switch to the gap](../../explainer/index.html#source/studies/formal/ClockInterveneDial.lean)
* [When do the two equal settings differ?](../../explainer/index.html#source/studies/formal/ClockInterveneModesTest.lean)
* [Uniform error with any connecting links](../../explainer/index.html#source/studies/formal/ClockInterveneBoundary.lean)
* [Timing and physical implementation](../../explainer/index.html#source/studies/formal/ClockInterveneSupply.lean)
* [Full stationary explanation if and only if no matching transition exists](../../explainer/index.html#source/studies/formal/ClockInterveneClassification.lean)
