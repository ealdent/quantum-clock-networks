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

## Where does measurement enter?

There is still a final reading. The earlier operation on the link can be undone and stores **no information about its energy**. A four-valued record is optimal for the fixed local classical labelling problem. This protocol changes the operation and uses the setting in two places. It requires control of the phase of the connection. Counting that as a smaller record would mix two different questions.

**This distinguishes preparations.** The proposed source already carries a phase relation. The test uses an ordered handoff, access to every relevant link and isolation of the controls. It supplies no mechanism for generating an order of events. In particular, letting the meters share a hidden phase with the clocks can make a stationary explanation work again.

## Context and checks

[Martinelli and Soares-Pinto](https://arxiv.org/abs/1808.04209) study local and global asymmetry for quantum clocks. [Napoli and colleagues](https://arxiv.org/abs/1601.03781) and [Piani and colleagues](https://arxiv.org/abs/1601.03782) relate coherence and asymmetry to phase and channel discrimination. The cancellation under a symmetry operation is elementary. The contribution to assess here is the explicit two-delivery test with local choices, arbitrary finite connecting systems, and matching error thresholds. These comparisons do not establish priority.

[Reproduce the matrix examples](../../explainer/index.html#check/time/check_clock_pulses) · [Compare the record experiment](LINK_RECORDS.md) · [Return to the main question](REVIEW.md)

* [Reversible local phases](../../explainer/index.html#source/studies/formal/ClockIntervenePulse.lean)
* [The two operations separated by a delivery](../../explainer/index.html#source/studies/formal/ClockInterveneSwitched.lean)
* [Sharp test and explicit delivery](../../explainer/index.html#source/studies/formal/ClockIntervenePulseLimit.lean)
