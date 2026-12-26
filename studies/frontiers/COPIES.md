# Can several copies reveal what one clock pair hides?

**Yes.** Take clocks with energy gap 2 and meters with gap 3 at each site. One copy admits a stationary explanation. So do two. With three copies, the observers can rule out every stationary handoff in the [controlled two-delivery experiment](VISIBILITY.md). The clock and meter sources prepare their batches independently.

## Why three?

Each pair is in an equal superposition of both low and both high. Compare two alternatives. At **each** site, three clocks going up by 2 can be balanced by two meters going down by 3. Leave the third meter unchanged. The local energies match at six units, so each person can compare the alternatives without a separate phase reference. The clock energy over both sites changes by twelve. Their private switches can reverse that interference.

For this family, reduce the ratio of a clock gap to a meter gap to $p/q$. We [prove the first useful batch size](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Collective.BellLine.exact_count) is $\max(p,q)$ copies **of each pair**. The clock side needs $q$ changes and the meter side $p$. A larger batch works by leaving some copies unchanged. With an [irrational ratio](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Collective.BellLine.no_match) no finite batch works.

This is an exact energy-selection rule. A meter at an almost matching energy and a controller that can exchange a small amount of energy are a different experiment. The threshold says a signal exists. It gives no guarantee the signal is easy to estimate.

## What counts as a copy?

Each target batch consists of independent, identically prepared copies of the same known state. One batch contains all clock pairs and another contains all meter pairs. Within a pair, the two sites can be entangled. Each observer can perform a **joint measurement on their own share of the entire batch** that conserves that site's total energy. The two sites do not bring their quantum systems together. They can compare their classical answers. Merely pooling the numbers from separate measurements would not implement this test.

The competing handoff can use any finite retained systems, including arbitrary correlations between copies. Both observers must still reach all the connections, and the later input has to be independent of everything already handed out or retained. We keep the same two private switches and calibration as for one copy. Both switches on apply one common phase per total energy of the entire handoff.

## A criterion for every finite spectrum

Write down a pair of signed energy changes $(a,b)$, one per observer, for every nonzero entry of the two-clock density matrix. Call this list $S$. Do the same for the meter state to get $T$. Include degeneracy indices. The sign of a change can be reversed because the conjugate entry exists. Zero is available from a population.

* **For $n$ copies** list all sums of $n$ entries of $S$. Repeat for $T$. A [successful comparison exists](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Collective.meet) exactly when the lists share a vector $(a,b)$ with $a+b\ne 0$. Use the opposite direction for the meter. A change like $(1,-1)$ only transfers energy between the clocks and leaves the total unchanged.
* **For some finite number of copies** take all rational linear combinations of each list, keeping the two coordinates together. There is a [finite test excluding every stationary handoff](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Collective.finite_test) exactly when
$$
  \operatorname{span}_{\mathbb Q} S\ \cap\ \operatorname{span}_{\mathbb Q} T
  \ \text{contains a vector }(a,b)\ \text{with }a+b\ne 0.
$$

The proof works for arbitrary finite mixed states. [A nonzero product entry](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Collective.reachable) is a choice of one nonzero entry per copy. Their energy changes add. This proves necessity. Conversely, [clear the rational denominators](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Collective.clear_denominators) on both sides. Repeat an entry as many times as its integer coefficient requests, reversing it for a negative sign. Use populations to pad to the same length. This produces an actual matched entry. The [single-batch witness](VISIBILITY.md) now applies. Once a finite test works, [every larger batch size works](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Collective.threshold).

The rational combinations matter even though energies are real. For instance $(1,1)$ and $(\sqrt{2},\sqrt{2})$ span the same *real* line but have no nonzero finite integer match. For the swapped meters in the [two-site example](VISIBILITY.md), $(1,2)$ and $(2,1)$ do not even point along the same line.

## Can the alternative work consistently across sample sizes?

When there is no match, the stationary alternative removes coherence between different **batch totals** in each independently prepared source. It preserves coherence inside each total. [Discarding one copy](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Collective.discard_one) gives exactly the stationary model for the smaller batch. All these finite descriptions are consistent.

This operation can correlate copies within a batch. [Already at two copies](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Collective.different) removing the coherence of the whole batch differs from removing it independently in each copy whenever the original pair has coherence between different energies. A proof of independent *choices* alone cannot exclude such correlations between preparations.

## What is established and what is familiar?

[Shiraishi and Takagi, Definition S.6](https://arxiv.org/pdf/2308.12338) already use integer combinations of coherent energy changes in studying asymmetry transformations. [Kondra, Ganardi and Streltsov](https://arxiv.org/abs/2308.12814) also analyze energy changes available in coherence manipulation. Here the changes have two local coordinates and we intersect the two sources' accessible changes, requiring a nonzero combined clock change. The research claim to assess is the precise operational classification, including the stationary alternatives and local witnesses. We make no claim to have discovered the arithmetic of resonances. The test still uses an order of operations.

[From a small signal to a reliable decision](DECISION.md) · [Return to the question of time](REVIEW.md) · [Check a hidden correlation](PULSES.md)

## Lean proofs
* [Tensor powers of the two-site density matrix](../../explainer/index.html#source/studies/formal/ClockInterveneCollective.lean)
* [Build up larger batches](../../explainer/index.html#source/studies/formal/ClockInterveneStack.lean)
* [Meet the other source at each site](../../explainer/index.html#source/studies/formal/ClockInterveneCommon.lean)
* [The all-finite-sizes theorem](../../explainer/index.html#source/studies/formal/ClockInterveneActivation.lean)
* [The family with one shared change per pair](../../explainer/index.html#source/studies/formal/ClockInterveneBellLine.lean)
* [Coprime and irrational gap ratios](../../explainer/index.html#source/studies/formal/ClockInterveneFirstBatch.lean)
* [Discarding a copy from the stationary alternative](../../explainer/index.html#source/studies/formal/ClockInterveneConsistent.lean)
