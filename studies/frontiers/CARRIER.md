# How much memory can hide a stationary source?

**Two observers can rule out every stationary source with too little memory between two deliveries.** Give each clock three energies, 0, 1 and 3. A stationary source with a three-level memory at 0, 2 and 6 fails. Move its middle level to 4 and it can pass every energy-conserving test, even a joint one. Both memories have the same energy gaps. The arrangement of the levels matters.

## What connects the two deliveries?

Lina and Max each receive a clock. A source later delivers one meter to each of them. After the first delivery it has no further access to the clocks. The only way to correlate the meters with the clocks is through a specified physical memory $M$. This includes any lingering reference system, shared ancilla or environment accessible to the second preparation. New resources independent of the clock and memory are allowed. The two observers can each choose their own comparison without communicating.

This is a way to weaken the [independent preparation assumption](PAIRING.md). With no effective memory the two sources prepare their devices independently. We can now allow the clock source to retain **quantum information** for use in the second delivery. We ask whether stationarity is still compatible with all the answers. Stationarity here means a density matrix fixed under free evolution for the specified additive energies. It applies to the clocks and the retained system together at the handoff.

The model specifies the order of the two deliveries and the physical separation between them. The observers cannot learn that separation from answer frequencies alone. If the source can reach back into the clocks or a shared phase can bypass the memory, the limit below need not hold.

Can we do anything if the memory is enormous? Yes. If two observers can intervene on all the connections, [two bits of private recording each](LINK_RECORDS.md) suffice to defeat the stationary alternative in this model.

## The result in one line

Let $h_i$ be the $d$ distinct one-clock energies. In the first delivery the clocks share the state $\sum_i |i,i\rangle/\sqrt d$. An independent meter pair has the same amplitudes. Label the meter levels with energies $-h_i$, up to a common offset. For a qubit this is just reversing the meter labels. The target already contains coherence between different energies.

An exact stationary explanation of the separate measurements exists [if and only if](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.capacity_iff) the memory spectrum contains, for **one common number** $t$, every value

$$
 t-2h_i,\qquad i=1,\ldots,d.
$$

This requires [at least $d$ memory states](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.dimension_floor), and [the right $d$ suffice](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.dimension_attained). The memory can have extra levels, arbitrary spacings and degeneracies. Multiple copies of one energy cannot replace a missing energy. The number of states counts the system retained across the two preparations. Fresh independent work space, the two labels used for each answer and a final discarded environment are separate.

For the three-level example the clock **pair** uses energies 0, 2 and 6. A total of 6 requires memory energies 6, 4 and 0 respectively. The memory with levels 0, 2 and 6 can accommodate each gap on some trial, but it cannot supply a common total for all three alternatives. [Lean checks both directions](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.gap_counterexample).

## What Lina and Max can measure

Call the alternative in which both clocks and both meters carry label $i$ the configuration $u_i$. At each site the clock and meter energies in this configuration cancel. Two summaries of the answer table suffice.

* $Q$ is the probability that all four labels agree in the energy basis. It includes every trial in that setting.
* $R$ is a sum of interference terms including those populations. It is reconstructed from several settings. It need not be a probability.

$$
 Q=\sum_i \rho_{u_i,u_i},\qquad R=\sum_{i,j}\operatorname{Re}\rho_{u_i,u_j}.
$$

The independent target gives [$Q=1/d$ and $R=1$](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.exact_readings). To measure the second number, each person picks two labels $i,j$. Locally let $a=|i,i\rangle$ and $b=|j,j\rangle$ on clock and meter. Either compare the two with $X=|a\rangle\langle b|+|b\rangle\langle a|$ or turn the phase by a quarter cycle and use $Y=i|a\rangle\langle b|-i|b\rangle\langle a|$. Each gives an answer $+1$ or $-1$ with effects $(I\pm X)/2$ or $(I\pm Y)/2$. On the rest of the state the bit is fair. Both comparisons [conserve energy locally](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.private_tests).

For any chosen pair of labels, multiply the answers and average **all outcomes** under each joint setting. The mean for $XX$ minus the mean for $YY$, divided by four, is [exactly the real entry](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.coefficient) for $u_i,u_j$. Add it twice for each unordered pair, then add $Q$. The settings may be chosen independently with positive probability. All settings remain in the table. Some have zero weight in this calculation. The same device and input preparation must apply across settings. No result is conditioned on the labels agreeing.

## Why a small memory fails

Fix a possible total energy $t$ of the clocks and memory at the handoff. Count how many of the numbers $t-2h_i$ the memory can hold. Let $k$ be the largest count over $t$. Every stationary preparation obeys

$$
 R\le kQ.
$$

1. A stationary density is a sum of positive blocks, one per total energy. In one such block only the compatible clock labels can contribute to the selected configurations.
2. The second machine can act only on its side. Even an [arbitrary later channel](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.against_any_channel) cannot add a missing first label. This direction makes no assumption that it respects the energy.
3. In a positive block, twice the real part of any entry is bounded by the sum of its two diagonal entries. Add over at most $k$ labels, then over blocks. This proves the [inequality](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.carrier_bound).

The target forces $k=d$. Even infinitely many classical mixtures of choices of total energy cannot arrange the alternatives one pair at a time. For the failing three-level register, $R\le2Q$. At the correct $Q=1/3$, at least one third of the required signal is missing.

If the maximum discrepancies allowed in the two reconstructed numbers are $u$ for $Q$ and $v$ for $R$, any stationary fit requires [the following error budget](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.margin).

$$
 v+ku\ \ge\ 1-k/d.
$$

Here $v$ is uncertainty in the whole sum, which uses many comparisons. This inequality alone is a necessary condition under noise. It is not a sufficiency test for a noisy answer table.

## How a large enough memory passes

Choose a distinct memory state $m_i$ with energy $t-2h_i$ for every label. At the handoff use the single-energy state

$$
 \frac1{\sqrt d}\sum_i |i,i\rangle_{\rm clocks}|m_i\rangle.
$$

The second stage acts only on memory. It sends each $m_i$ to

$$
 \frac1{\sqrt d}\sum_j |j,j\rangle_{\rm meters}
      |t-2h_i+2h_j\rangle_{\rm environment}.
$$

Equal energy labels in the environment mean the **same vector**. Different energy labels are orthogonal. The meter and environment energies add to the energy of $m_i$. Distinct $i$ give orthogonal columns. Lean [extends this isometry](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Layout.isometry) even over unused degenerate memory levels.

Ignoring the environment removes exactly the entries of the independent target connecting different total energies. All remaining entries agree. This is [an identity for the entire output density](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Layout.produces). The same preparation now reproduces [every invariant joint measurement](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Layout.every_test) available on the delivered clocks and meters, including the separate tests used to derive the lower bound.

## What this means for time

The observers can refute stationarity under a **specified physical restriction on the source**. Relaxing it by a single energy level can let an exactly stationary explanation back in. A failure reveals a constraint on the preparation or a failure of the assumed wiring or calibration. The comparison itself was energy conserving. The target was already nonstationary when supplied. For a test of the effect of the reading itself, [try undoing it](RETURN.md).

## Related work and reproducibility

The inequality on a positive block is a familiar multilevel coherence witness. [Ringbauer et al., Eq. (9)](https://arxiv.org/pdf/1707.05282) give the uniform-vector witness that yields it after restriction to the selected subspace. [Marvian and Spekkens](https://arxiv.org/abs/1312.0680) study symmetry modes. [Bisio et al.](https://arxiv.org/abs/1112.3853) analyze the cost of strategy memory with classical help. [Li and Lipka-Bartosik](https://arxiv.org/abs/2611.14652) compare sequential and collective state preparation in resource theories.

The candidate contribution here is the exact reflected-spectrum requirement from separate measurements on the delivered systems, together with a matching energy-conserving realization for all invariant tests. These comparisons establish context. They do not establish priority.

The [matrix calculation](../../explainer/index.html#check/time/check_clock_handoff) reconstructs the two statistics, builds the complete stationary alternative in dimensions two through four, checks unused and degenerate levels, and tries 36 random unrestricted second channels. These are synthetic calculations.

## Proof files
* [A general second emission](../../explainer/index.html#source/studies/formal/ClockInterveneEmit.lean)
* [The coherence witness](../../explainer/index.html#source/studies/formal/ClockInterveneSupport.lean)
* [Memory at the handoff](../../explainer/index.html#source/studies/formal/ClockInterveneCarrier.lean)
* [Two maximally entangled pairs](../../explainer/index.html#source/studies/formal/ClockInterveneScreen.lean)
* [The conserving second delivery](../../explainer/index.html#source/studies/formal/ClockInterveneDispenser.lean)
* [The full stationary alternative](../../explainer/index.html#source/studies/formal/ClockInterveneHandOff.lean)
* [An energy-conserving phase comparison](../../explainer/index.html#source/studies/formal/ClockInterveneSwitch.lean)
* [Independent local answers](../../explainer/index.html#source/studies/formal/ClockInterveneSides.lean)
* [Interference from the answers](../../explainer/index.html#source/studies/formal/ClockInterveneCarriedSignal.lean)
* [The exact spectrum criterion](../../explainer/index.html#source/studies/formal/ClockInterveneCapacity.lean)
* [Equal gaps and different capacities](../../explainer/index.html#source/studies/formal/ClockInterveneTriple.lean)
