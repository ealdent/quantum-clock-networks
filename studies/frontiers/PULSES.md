# Do we even have to record the source’s memory?

**No.** Give each observer one private switch. Turning it changes the phase of their own clock and their part of the connection to a later device. Each switch is reversible. Neither writes a reading of that connection. This gives the same sharp separation from stationary sources as the [two-bit records](LINK_RECORDS.md).

## One switch in each hand

Lina and Max each get a clock. Two links carry all the information the source keeps for preparing the meters. Lina can reach one link, Max the other. Once the clocks and links are in place, the observers make independent, private yes-or-no choices. A switch controls two operations.

1. Before the source can use your link to prepare the meters, apply a phase to the link if your switch is on.
2. After the meters arrive, use **the same local bit** to decide whether to turn your clock by a quarter cycle. Compare your clock with your meter by the usual [local measurement](PAIRING.md). Keep every trial.

The score is the fraction of trials on which the two signs agree. At neither site does the final detector get a separate copy of a setting. A change in either setting can affect either answer through the links. No assumption of no communication through the allowed apparatus is needed.

| Switches on | Independent clock and meter pairs | Any stationary input at the handoff |
|---|---|---|
| Neither | 75% | Some rate $q$ |
| Max alone | 50% | May vary |
| Lina alone | 50% | May vary |
| Both | 25% | The same $q$ |

A **stationary input** here means a state of the two clocks and the two links that stays fixed when left alone under their specified additive energies. It may be mixed, entangled and as large as desired in finite dimension. The second machine can use any extra systems prepared independently of that entire state and of the choices. It cannot reach the clocks again. The two hypotheses use the same controls and have the same physical options. The rates are mathematical predictions.

## Why a stationary state cannot pass

All energies are in units of one clock gap. For a level of energy $e$ the on switch applies the complex phase $\exp(i\pi e/2)$. On the two clock levels the factors are $1$ and $i$. These are energy-preserving gates. No time delay needs to be selected, but the gates must be calibrated to the actual energies, including those of both links.

The meter machine never touches the clocks. We can [move each clock turn](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Pulse.move_clock) to the handoff in the calculation. Both switches on then multiply a basis vector by

$$
 \exp\!\left(\frac{i\pi}{2}(h_L+e_X+h_M+e_Y)\right).
$$

Here $h_L,h_M$ are the two clock energies and $e_X,e_Y$ the two link energies. This is [one phase per total energy](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Pulse.together). In a stationary density matrix every nonzero entry joins two vectors of equal total energy. The phase and its conjugate cancel, including in degenerate spaces. The two equal settings therefore give [identical quantum states](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Pulse.equal_outputs) at the detector. This conclusion survives **any** fixed subsequent measurement.

The independent target is a coherent pair of clocks and a separately prepared coherent pair of meters with the specified phases. It can ignore the links. The local detector compares the two possibilities for where a single energy unit sits. It returns a fair bit in the other sectors. The [calculated rates](../../explainer/index.html#proof/ClockNetwork.Intervene.PairTest.target_table) then differ by half. The two separate answers are individually fair.

Even granting the stationary machine the best possible $q$, one of the two equal settings has an error of at least a quarter. For four equally likely settings the mean error is at least an eighth. These are [bounds for the full answer distributions](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Pulse.switch_test) in total variation. [Uniform independent answers attain both](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Pulse.attained) with the same energy-conserving delivery channel as the target. These are probability bounds. A finite experiment needs uncertainty estimates.

For arbitrary finite clock and meter states, [the energy matching test](VISIBILITY.md) says exactly when any comparison of this kind can work. Changing which site receives each meter can change the answer.

## How much can one hidden connection explain?

Let $T$ contain the two clocks and the two controlled links. Let $Z$ be everything else the final experiment can use. Suppose we relax just one restriction and allow the two groups to start correlated. A hidden memory need not be a wire in the laboratory. The source could have prepared the later meters in advance.

We measure the size $c$ of the allowed correlation by asking how much the probability of a yes could change, in the most sensitive binary test, if we replaced the joint state by independent systems with the **same two marginals**. Mathematically this is trace distance. It need not be measurable by the individual observers. The case $c=0$ is strict independence. A budget of 0.2 allows a change of at most 20 percentage points in any such test.

For error tolerances $d$ in the worst setting and $u$ on average, [a stationary explanation exists exactly when](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Pulse.sharp)

$$
 c+d\ \geq\ \tfrac14,\qquad c+2u\ \geq\ \tfrac14 .
$$

All three tolerances are nonnegative. For example, with errors of up to 5 points in each setting, the outside connection must carry at least 20 points of correlation. With perfect agreement data, it needs 25 points.

* **Why that much?** A stationary joint state has a stationary marginal on $T$ under additive energy. Replace the joint state by its separate marginals. The two equal settings now agree exactly. Putting the correlation back can move each of these two rates by at most $c$, so their difference is [at most $2c$](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Pulse.residual). This needs only a stationary controlled marginal and a common downstream question, even if asked by one unrestricted detector. [Summing the errors](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Pulse.necessary) gives the second inequality.
* **Why does that suffice?** Put the controlled links at fixed energy levels. Keep the meters on the unturned side. Average the target over a common phase to obtain a stationary state. Mix it with the product of its own marginals, giving the common-phase state weight $\min(1,4c)$. The [same two local comparisons](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Pulse.local_witness) now attain both limits at once for every nonempty finite pair of link spectra. The target and the imitation can have individually random signs throughout.

### Can a more elaborate calibration prove independence?

In the closed experiment, one and the same [stationary replacement](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Pulse.closed) agrees with the target on every finite adaptive transcript whose retained operations commute with removing coherence between different total energies and whose final effect conserves energy. This includes [operations with fixed energy shifts on each fine outcome](../../explainer/index.html#proof/ClockNetwork.Intervene.Sector.shift_branch). It is enough to remove those coherences once, before anyone chooses a setting. The extra correlation is in the initial state. The imitation does not receive a copy of anyone’s future choice.

Thus a laboratory using only those operations cannot establish the independence promise from the very same data. A protected preparation boundary or some other independently justified physical restriction matters. An unturned extra system that really is independent of the controlled side causes no problem.

## Where does measurement enter?

There is still a final reading. The earlier operation on the link can be undone and stores **no information about its energy**. A four-valued record is optimal for the fixed local classical labelling problem. This protocol changes the operation and uses the setting in two places. It requires control of the phase of the connection. Counting that as a smaller record would mix two different questions.

**This distinguishes preparations.** The proposed source already carries a phase relation. The test uses an ordered handoff, access to every relevant link and isolation of the controls. It supplies no mechanism for generating an order of events. In particular, letting the meters share a hidden phase with the clocks can make a stationary explanation work again.

## Context and checks

[Martinelli and Soares-Pinto](https://arxiv.org/abs/1808.04209) study local and global asymmetry for quantum clocks. [Napoli and colleagues](https://arxiv.org/abs/1601.03781) and [Piani and colleagues](https://arxiv.org/abs/1601.03782) relate coherence and asymmetry to phase and channel discrimination. The cancellation under a symmetry operation is elementary. The contribution to assess here is the explicit two-delivery test with local choices, arbitrary finite connecting systems, and matching error thresholds. These comparisons do not establish priority.

[Reproduce the matrix examples](../../explainer/index.html#check/time/check_clock_pulses) · [Compare the record experiment](LINK_RECORDS.md) · [Return to the main question](REVIEW.md)

* [Reversible local phases](../../explainer/index.html#source/studies/formal/ClockIntervenePulse.lean)
* [The two operations separated by a delivery](../../explainer/index.html#source/studies/formal/ClockInterveneSwitched.lean)
* [Sharp test and explicit delivery](../../explainer/index.html#source/studies/formal/ClockIntervenePulseLimit.lean)
* [Observed contrast and outside correlations](../../explainer/index.html#source/studies/formal/ClockInterveneExposure.lean)
* [Extend a stationary example to any monitored memory](../../explainer/index.html#source/studies/formal/ClockInterveneDormant.lean)
* [One stationary state for every allowed history](../../explainer/index.html#source/studies/formal/ClockInterveneBypass.lean)
* [Measure the error of the full two-sign distribution](../../explainer/index.html#source/studies/formal/ClockInterveneOutside.lean)
* [The exact price of an unturned correlation](../../explainer/index.html#source/studies/formal/ClockInterveneOutsidePrice.lean)
