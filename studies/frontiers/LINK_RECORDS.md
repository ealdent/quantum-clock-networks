# Can two internal observers exclude every stationary source?

**Yes, if they can intercept every connection between two preparations.** Each observer writes just two bits, privately and without reading them back. A source that was stationary at the handoff then predicts the same chance of agreement in two tests. An independently prepared pair of clocks and pair of meters predict **75% and 25%**. One unchecked connection can undo this conclusion.

## The experiment, from the beginning

A clock is a quantum system with two possible energies. Its phase can change while the probabilities of those energies stay the same. A meter is a second such system used for comparison. A **stationary** state stays exactly the same when left to evolve under its assigned energy law. It can still contain correlations between clocks and meters.

Imagine the source makes two deliveries to Lina and Max. First it gives each a clock. Later it gives each a meter. Whatever it remembers from the first delivery has to travel through two physical links, one by Lina and one by Max. This is the extra assumption we can use to test stationarity.

1. **Mark the links.** Each observer independently chooses whether to copy a four-valued label of their link into a private blank register. The value depends only on energy. The link keeps its energy. Neither the source nor the later comparison can use these copies. Nobody selects trials by looking at their contents.
2. **Turn the clocks.** Once the meters arrive, each observer privately chooses whether to turn their clock phase by a quarter cycle. There is no other route from these choices to the detector.
3. **Compare locally.** Each observer compares their own clock and meter and records a plus or a minus. The observers pool their answers afterward. In each combination of choices count every trial. The [two-clock guide](PAIRING.md) gives the exact local detector, including what it does when there is nothing to compare.

With the labels enabled on both links, compare two rows of the answer table.

| Original clocks and meters | Neither turns | Both turn |
|---|---|---|
| Independent target pairs | 75% | 25% |
| Stationary input at the handoff | Same number | Same number |
| Closest constant prediction | 50% | 50% |

Agreement means the two signs match. The device has no instruction about how much time to wait. A **single observer's result is random** in the target. Either turn alone gives 50% agreement. Nothing requires the two observers to choose the same setting. Their private choices make both rows and the two mixed settings available.

## What is ruled out?

The source can retain entanglement, use arbitrarily many finite memory levels and give the second machine new independent systems. Its two links can be correlated. The new resources must be independent of **both** the handed-out clocks and the links. The second machine cannot reach back into those clocks. There is no unaccounted carrier such as a shared phase standard, accessible environment, correlated random seed or control wire. All energy laws mentioned here add across the specified boundary.

Under those assumptions, [every stationary input](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.monitored) has zero difference and a fair score of 50% in the comparison game, against 62.5% for the target. This holds even allowing arbitrary subsequent quantum processing by the source on its side. For the full two-bit answer distributions, the smallest possible worst-setting error is **25 percentage points**. The smallest average error is **12.5 points** for fair independent turns, with both records enabled. Error here is total variation, the largest discrepancy in probability of any event. [Completely random answers attain both limits](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.floor_attained).

If the two agreement rates have error bounds $u$ and $v$, a common prediction requires their observed difference to be at most $u+v$. This is a deterministic comparison. Sampling uncertainty, calibration error, residual interference and imperfect isolation need bounds in a real experiment.

## How can an unread mark matter?

Consider two alternatives for making the clock pair. Both clocks have energy zero in one alternative and each has energy one in the other. Their total energies are two units apart. For the two alternatives to interfere in a stationary source, a two-unit difference in the **opposite direction** must be stored in the links. Otherwise the two alternatives have different total energy and their interference term must vanish.

Writing different labels into an inaccessible memory removes interference between alternatives with those labels. A complete energy record would separate every pair of different energies. We need only separate the two-unit difference used by this detector. We do not need to measure the exact energy.

### The four-value rule

For clock levels zero and one, divide each link's energy line into unit intervals. Write 0, 1, 2, 3, then repeat. An energy of 5.6 gets label 1. Each observer labels their own link, without knowing the energy division on the other side.

For any selected clock-pair energy gap $\Delta>0$ the rule on a local link of energy $e$ is

$$
 f(e)=\left\lfloor 2e/\Delta\right\rfloor \bmod 4 .
$$

If two total link energies differ by $\Delta$, the two sums in scaled units differ by 2. Replacing each component by its floor leaves an integer difference strictly between 0 and 4. If both recorded values matched, that difference would be divisible by 4. This is [impossible](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.different). The unwanted clock interference [therefore vanishes](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.missing_entry). The [two writes are local](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.separately) and [conserve energy](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.two_bits). Perfectly identifying these intervals is a calibration assumption. The theorem puts no upper bound on the engineering needed to do it.

### What if we record energy exactly?

For a stationary clock and memory state $\rho$, removing coherence between different memory energies [has the same effect](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.transfer) as removing coherence between different clock energies. The two energies add to a fixed total in each block. The identity [survives any later channel](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.recorded_full) acting on the memory with independent fresh inputs. With complete records on both links the clocks become invariant under the joint turn. Even an [arbitrary downstream detector](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.inspected_floor) then cannot distinguish the two equal-turn settings. The four-value rule needs only the calibrated comparison in the first experiment.

## Which incomplete records still work?

The [source memory test](CARRIER.md) gives the criterion with no marking. There is an exact extension. Let the clock energies be distinct numbers $h_i$, with the meter labels in reverse energy order. The source has memory energies $E_m$. Let $f(m)$ be the pair of values written by the two observers for the memory basis state $m$. The two sides can have different rules. One stationary alternative passes all local tests, with these labels or with any information erased from them **before writing**, exactly when

$$
 \text{there exist } t,r\ \text{such that for every }i
 \ \text{there is a memory state }m
 \ \text{with } 2h_i+E_m=t\ \text{and } f(m)=r .
$$

In words, all the required energies have to fit behind **one common record value**. For the necessity proof, split the input into positive blocks by total energy and by record value. A block covering $k$ labels contributes at most $k$ times its diagonal mass to the sum of interference terms. The target requires the full count. Conversely, the [stationary construction](CARRIER.md) inside one such block always writes the same value, so its interference survives. [Lean proves both implications](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.record_iff).

This also describes the failure when only one link is marked. Leave that link in a fixed state. If the unmarked link can supply the required energies, the same stationary source works. If a copy is later returned coherently to the source it may undo the write. An unobserved bypass and an undoable record are real experimental loopholes.

### Can either side use a smaller register?

For one fixed deterministic label of the local energy per site, **three values apiece cannot guarantee exclusion**. The counterexample gives each link ten equally spaced energies $0,1/3,\ldots,3$. Multiply by three and use the integer addresses 0 through 9. To hide a two-unit difference the two sums of addresses must differ by six, with the same local labels.

Here is the short [coloring proof](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Rungs.trits). Give the ten addresses at each site any of three colors. A gap occurs at a site if two addresses that far apart have the same color.

1. To avoid a hidden pair, neither site can have gap 6. At least one site must avoid gap 3, since $3+3=6$. On that site the colors at 0, 3, 6 are all different and 9 has the color of 0. The other site must also avoid gap 3, since $9-3=6$.
2. Both sites have a gap of 2 or 4, by looking at 0, 2, 4, 6. A 2 at one and a 4 at the other would finish the proof. Otherwise both avoid 2 or both avoid 4.
3. Avoiding 2, 3, 6 forces gaps 1 and 5. Avoiding 3, 4, 6 forces gaps 1 and 7. For example, in the latter case also avoiding 7 forces addresses 3 and 4 to share the remaining color after 0 and 7. Translate twice and addresses 3 and 6 coincide in color, a contradiction. The [two-gap](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Rungs.two_away) and [four-gap](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Rungs.four_away) lemmas give the other steps. Now use $1+5=6$ or $7-1=6$.

The two hidden configurations allow a [stationary imitation for any chosen pair of three-value rules](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Rungs.three_any_gap). The imitation may depend on the rules, which are fixed in advance. Four is optimal for the **common alphabet size** in this class. This leaves open unequal sizes, changing the rule between trials, coherent records, repeated interventions and more general operations.

## Does this show that measuring creates time?

The intervention makes a real difference to the competing explanations. With no marks, **the same energy-conserving machine** can reproduce all conserving tests on the delivered systems under either hypothesis. Even its retained memory can have the same marginal state. With marks, the independent target keeps its signal while the stationary source loses it. [The machine construction](../../explainer/index.html#proof/ClockNetwork.Intervene.Carrier.Layout.one_machine) specifies the fresh input port. The target supplies an independent meter pair. The stationary alternative uses an empty port and makes the pair from memory. The fresh port is outside the observers' readout.

**A control experiment.** The [two-switch version](PULSES.md) gives the same gap without writing a memory value. It uses a reversible phase operation on each link and reuses the local setting at the clock. This separates the ability to test stationarity from the act of making a record.

The target already has coherence between different energies. An unread measurement removes a way of imitating that coherence. Nothing here requires the measurement to create time. The test assumes two ordered deliveries, blank registers and the ability to intervene between them. For an alternative that asks what a reading leaves behind, [undo the first measurement](RETURN.md). For the general obstruction when the whole apparatus can be prepared jointly, see [the stationary replacement](CONTACT.md).

## Precedents and checks

[Carmo and Soares-Pinto](https://arxiv.org/abs/2007.15592) distinguish local and global averaging in relational clock states. [Ringbauer et al.](https://arxiv.org/pdf/1707.05282) give the multilevel coherence witness used in the block argument. A different [distributed sum problem studied by Galvão](https://arxiv.org/abs/quant-ph/0106121) asks parties to communicate to decide a promised sum modulo four. Here labels have to prevent two possible sums from hiding behind the same records, and the observers never exchange labels during the operation.

The candidate contribution is the complete criterion for these preparations and records, including the sharp four-value limit for two separate deterministic writes. This comparison is not an exhaustive priority search. The [independent calculation](../../explainer/index.html#check/time/check_clock_link_records) groups every three-value rule by its equal-label distances and checks all four monitoring choices on 415 explicit layouts. These predictions have not been tested on laboratory hardware.

## Proof files
* [Independent fresh systems](../../explainer/index.html#source/studies/formal/ClockInterveneReservoir.lean)
* [An energy-conserving copy](../../explainer/index.html#source/studies/formal/ClockInterveneSeal.lean)
* [Recording the memory energy](../../explainer/index.html#source/studies/formal/ClockInterveneInspect.lean)
* [Two ways of supplying meters](../../explainer/index.html#source/studies/formal/ClockIntervenePorts.lean)
* [Same machine and memory marginal](../../explainer/index.html#source/studies/formal/ClockInterveneOneDevice.lean)
* [Interference inside each label](../../explainer/index.html#source/studies/formal/ClockInterveneBins.lean)
* [The criterion for incomplete records](../../explainer/index.html#source/studies/formal/ClockInterveneMarked.lean)
* [Four labels for any finite link spectrum](../../explainer/index.html#source/studies/formal/ClockInterveneBandsFour.lean)
* [The combinatorial obstruction](../../explainer/index.html#source/studies/formal/ClockInterveneTenRungs.lean)
* [Sharp local alphabet and separate switches](../../explainer/index.html#source/studies/formal/ClockInterveneFourValues.lean)
* [The comparison gap after both writes](../../explainer/index.html#source/studies/formal/ClockInterveneReadLinks.lean)
