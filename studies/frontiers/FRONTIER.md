# Can one fixed measurement do as well as every joint test?

**Yes. In this experiment the observers never have to change how they measure.** A fixed reading at each site reaches the best possible detection rate, even compared with a joint detector or an adaptive sequence of interventions. The result covers all false-positive limits with the same two measuring devices. Only the scoring rule changes.

A supplier prepares a clock for Lina and a clock for Max. A second supplier independently prepares their two meters. Both labs have the same hardware. How often could the observers recognize a specified preparation if they insist that *every* separate stationary preparation has at most a chosen chance of passing?

This is a single trial, including failures. The observers can compare records. There is no assumed clock reading supplied from outside. An energy basis and control over comparisons inside degenerate energy spaces are trusted. The suppliers must obey the same independence rule in both hypotheses.

## Does anyone have to read the clock early?

**No.** The observers can each store a label reversibly and wait to read it until the end. Or they can undo both interactions before anyone reads a label. Then even an outside system entangled with the input is left exactly as it was. These are different experiments. Undoing the storage also removes the evidence.

Give each person a private memory with the same energy for every position. Initialize it at a known position $b$. For the local projectors $P_r$ described below use

$$
 W=\sum_r P_r\otimes S_{br},
$$

where $S_{br}$ exchanges positions $b$ and $r$. Orthogonal projectors remove all cross terms in $W^2$. The surviving swaps square to the identity and the projectors sum to the identity. Thus $W$ is [unitary](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.Pointer.unitary) and [undoes itself](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.Pointer.self_inverse). [Both local interactions conserve energy](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.Pointer.both_local), and the combined operation [factors across the two labs](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.Pointer.factors). Neither lab needs the other label.

Reading the memory at the end gives the [same probabilities](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.Pointer.records) as measuring the projectors directly. Lean checks even the [unnormalized state of a spectator](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.Pointer.branch) for each outcome. This preserves the [entire optimal detection curve](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.Pointer.stored). No early irreversible reading is needed. The argument assumes a blank memory, controlled interactions and a specified order of operations. It gives no way to undo a copy that has escaped the observers' control.

## Calculate the limit

The clock pair is in the uniform superposition of $|i,i\rangle$ over its $a$ energy levels. The meter pair is independently prepared in the corresponding state over $b$ levels. [Regrouping by laboratory](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.independent) gives a uniform superposition of $|x\rangle_L |x\rangle_R$ over all $N=ab$ local configurations $x=(i,j)$. Write $g(x)=h_i+k_j$ for the local energy. For each distinct sum $s$ let $m_s$ be the number of configurations with that energy. The individual spectra may differ. Assume neither individual spectrum has repeated levels. The sums may repeat in any pattern.

If the probability of a false positive is bounded by $\alpha$ for every permitted stationary input, the probability of recognizing the proposed input cannot exceed

$$
 B(\alpha)=\frac{1}{N}\sum_s m_s\min(1,\alpha m_s).
$$

For two equally spaced levels in each device the sizes are $1,2,1$. At $\alpha=1/2$ the ceiling is $3/4$. For six levels with matching spacing the sizes are $1,2,3,4,5,6,5,4,3,2,1$. At $\alpha=1/4$ the ceiling is $31/36$.

[The optimal spacing and decision threshold](DESIGN.md) explain why a common spacing wins at all false-positive limits, and how to pick a limit for equal priors.

## How to attain the limit

1. In each lab, group local clock and meter configurations by total energy. Record that energy and one more label, a Fourier measurement within the group. For a group of size $m$, number the alternatives $j=0,\ldots,m-1$. Lina uses vectors with components $e^{2\pi i r j/m}/\sqrt m$ for $r=0,\ldots,m-1$. Max uses their complex conjugates with the same numbering.
2. Compare the recorded labels. If either the energies or the Fourier labels disagree, give the trial zero. If both agree, give it credit $\min(1,\alpha m)$. Equivalently announce a positive result with that probability using an independent random draw. All trials count.
3. Set the false-positive budget **before** testing the data. Different budgets can use the same record format. Choosing a significance threshold after inspecting outcomes is a different statistical problem.

Each lab makes [a local conserving measurement](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.fixed_lina), with [the conjugate basis in Max’s lab](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.fixed_max). The readout [factors across the sites](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.product_read) and is [projective](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.projective). In the proposed state, within each energy group conjugate measurements give matching labels with certainty. Weighting each group by $m_s/N$ gives [exactly $B(\alpha)$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.readout).

For a definite configuration on each side in the same group, the labels are independent and uniform. The chance of matching is $1/m_s$. Thus the [diagonal of the acceptance effect](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.basis_budget) is at most $\alpha$. The argument below shows why the bound survives quantum coherence within each supplier. Lean checks [the same readout for the whole curve](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.same_apparatus).

For two levels, both observers can distinguish low-low and high-high, and compare the sum and difference of the two middle configurations. At the 50% false-positive limit, give half credit on a matched extreme, full credit on a matched middle label, and zero otherwise. With equal prior probabilities of the two alternatives, counting correct decisions on both gives $(1+3/4-1/2)/2=5/8$. With six levels at the 25% limit the corresponding success is $29/36$. These are one-trial probabilities. They give no certainty about a particular observation.

## Why even joint access has this limit

Every definite configuration of all four systems is an allowed stationary product. Hence [every diagonal of the acceptance effect is at most $\alpha$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.pointwise). Positivity bounds each matrix entry in absolute value by $\alpha$ too.

Total energy conservation removes interference between different sums $s$. The surviving part at energy $2s$ is the uniform coherent vector on $m_s$ matched configurations and has probability $m_s/N$. Its conditional pass probability involves $m_s^2$ entries divided by $m_s$. It is at most $\alpha m_s$, and at most one. [Summing proves the ceiling](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.ceiling). This argument allows even a detector shared between the labs.

An [adaptive procedure](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.adaptive) may condition every operation and the final verdict on its history. Require branch maps to commute with deletion between different total energies, pull each set of conditional binary decisions back to a binary effect, and conserve total energy in the final test. More generally [the overall event](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.process_bound) only needs a binary input effect with the same expectation after total-energy deletion. [Any fixed independent stationary apparatus](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.with_apparatus) can be included. This does not allow a new coherent clock, access to private preparation records, or extra copies for free.

## Why stationary mixtures inside a supplier cannot cheat

Consider a positive acceptance effect with diagonals bounded by $\alpha$ which connects configurations only when the two labs have the same energy $s$, unchanged across the entry. The [false-positive guarantee](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.safe) holds for arbitrary products of stationary clock and meter states. Each factor can be mixed or entangled across the labs. There can be many states of the same **pair** energy.

Here is the key counting argument. Write $u=(c,m)$ and $v=(c',m')$ in supplier order, so $c$ contains both clock indices. For $R=\rho\otimes\tau$, positivity of $\rho\otimes\tau^{\mathsf T}$ gives

$$
 2|R_{uv}|\le R_{(c,m'),(c,m')}+R_{(c',m),(c',m)}.
$$

Only terms with equal total clock energy in $c,c'$ can contribute, since stationarity and independence force each factor to be stationary. Given $(c,m')$, half its combined energy recovers $s$. Subtract the clock energy at each site from $s$ to recover the local meter level in $m$. Likewise $m'$ determines $c'$. Nondegeneracy of the individual spectra makes this recovery [unique](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.recover). The reversed assignment works as well.

Each sum of diagonal probabilities on the right therefore counts each configuration at most once. The [sum of the absolute values](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.total_mass) on the left, after dividing by two, is at most one. The effect contributes at most $\alpha$ per entry. This proves the stated guarantee, including for mixtures of such stationary products by linearity. The [precise bound](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.null_bound) only needs invariance of the input under clock translations and the displayed inequality.

## Which assumption is doing the work?

The test is conclusive about a *class of probability laws*. If the two suppliers can share a common random time shift with no accessible record, one stationary input gives exactly the proposed probabilities for [every conserving test](QUESTIONS.md). The two suppliers then have a common cause. In particular, the above inequality on crossed entries and clock invariance cannot both be assumed for such a joint preparation.

The fixed readout matters for the question of passage. The optimal evidence in this model is already present in the joint preparation. No choice between interventions or early access to a measurement result is needed. The protocol assumes a preparation, a readout and a later comparison. It supplies no independent derivation of their order.

**Prior work.** The comparison of conjugate bases is the test of [Zhu and Hayashi, Eq. (43)](https://arxiv.org/pdf/1901.09772#page=5). [Heaney, Lee and Jaksch, Sec. II](https://arxiv.org/pdf/1006.2759#page=2) use two copies to allow local measurements under a particle-number restriction. [Daley and colleagues](https://arxiv.org/abs/1205.1521) use local interference and swap measurements on copies to measure entanglement. [Regula and colleagues, Proposition 2](https://arxiv.org/pdf/1711.10512#page=4) relate diagonal constraints and hypothesis testing to coherence distillation. These are strong precedents for the ingredients. The candidate contribution here is the exact curve with the same measurement for every budget against separately stationary suppliers, including arbitrary repeated energy sums, and its equality with the global adaptive limit. Priority remains unverified.

[Reproduce the finite matrices](../../explainer/index.html#check/time/check_clock_frontier) · [Which two questions?](NEAREST.md) · [What counts as independent?](QUESTIONS.md)

## Lean proofs
* [Prepare two independent sources](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierSource.lean)
* [Split the input by its total energy](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierShell.lean)
* [Evaluate each surviving component](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierDecompose.lean)
* [Prove the upper limit](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierUpper.lean)
* [Recover the two indices](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierExchange.lean)
* [Bound false positives on all stationary products](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierNull.lean)
* [Build the local Fourier basis](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierBasis.lean)
* [Factor the detector](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierReadout.lean)
* [Count every trial](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierScore.lean)
* [Determine which entries matter](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierMatch.lean)
* [Bound the diagonal and attain the coherent limit](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierHeight.lean)
* [Optimize over joint tests](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierOptimal.lean)
* [Compare with adaptive experiments](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierAdaptive.lean)
* [Include the memory and other equipment](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierAncilla.lean)
* [Build a reversible memory](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierPointer.lean)
* [Read the memory at the end](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierTerminal.lean)
* [Reach the optimum with two reversible interactions](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierTandem.lean)
