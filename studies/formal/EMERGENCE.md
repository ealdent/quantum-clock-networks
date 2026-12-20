# Which parts of time can a stationary clock network supply?

A new mathematical extension to [Relational Time](../relational-time/Relational_Time.pdf). The [offline reader](../../explainer/index.html#time) includes experiments, the detailed derivation and links from each result to its Lean hypotheses. The proposals here warrant independent review. “New” refers to additions to this collection. There is no claim of priority or empirical evidence.

In brief, a supplied local rule can select coherent histories with a readable partial order. Some such laws fail over long distances. A frustrated ring sustains a positive density of decodable records, given a ground-state assumption and a memory convention. Even when the ground state is degenerate, all its alternatives agree on the accessible records. A different extension adds two quantum hands with a relative phase.

A [Bell experiment](../../explainer/index.html#time?lab=bell) distinguishes coherent opposite orders from a classical lottery with identical snapshot probabilities. [Two internal observers](../../explainer/index.html#time?lab=memory) can store settings and answers with the same conditional predictions as a particular local intervention. Forcing the settings has a calculable energy cost. The [two-ring construction](../../explainer/index.html#emergence/65) gives exact samples of quantum evolution with no coupling between the rings. The [same stationary preparation](../../explainer/index.html#time?lab=twins) can fail or pass depending on the detector. With [more rings](../../explainer/index.html#time?lab=register) each clock can tell the other’s time exactly. A separate joint measurement reads the relative offset while respecting total energy. A [static interaction](../../explainer/index.html#emergence/91) selects the synchronized state uniquely above a sharp coupling threshold.

A [third observer](../../explainer/index.html#time?lab=memory-copy) needs a quantifiable interaction to predict the shared tick from a separate stationary memory. Allowing some mismatches leads to a [sharp limit on three-way agreement](../../explainer/index.html#time?lab=triple) without interaction. Two [internal switches](../../explainer/index.html#time?lab=offset) can write the relative displacement while preserving free energy. [Coherent access](../../explainer/index.html#time?lab=flag) improves detection, unless the observer must commute with the entire interacting law or the other setting masks the first. Reproducing the best coherent local readout with a conserving apparatus requires [unbounded reference spread](../../explainer/index.html#emergence/141) in the limit. A [single detector](../../explainer/index.html#emergence/143) conserving energy across the sharp baseline and a joint full-support test is blind to the entire legal subspace at fixed reference state. The [price of perfect guesses](../../explainer/index.html#emergence/153) under one extra uniform test decreases with the number of labels if conservation error is assessed separately for each pair. Protecting [every grouping](../../explainer/index.html#emergence/161) keeps that cost near the coupling magnitude. A different experiment restricts access to the [pointer and a completion light](../../explainer/index.html#time?lab=monitor) and permits the same error at all settings. None of these results establishes a preferred flow of time.

## 1. What would count as the emergence of time?

Suppose a single state describes the whole network and never changes under its Hamiltonian. Can its parts still tell which events preceded others? Can a clock reading predict the state of another system? And would that explain a physical future?

The [earlier experiment](../../explainer/index.html#page/time/13) prescribed two writes, a flip and an order. Here a local rule decides **which configurations are coupled**, without a list of events or a designated first site. A history means a pattern of mutually consistent records. The amplitudes refer to configurations, not to a random movie of configurations.

### Thirty-eight tests

1. **Selection.** Include inconsistent records and cycles in the basis. Does the lowest energy force a consistent order? [Yes for one local flip rule](../../explainer/index.html#emergence/4). Yet the [range of its responses](../../explainer/index.html#emergence/6) is severely limited.
2. **Accessible order.** Can distant inputs matter and can we deduce direction after hiding the clocks? On a frustrated ring the answer depends on which records are accessible. [Keeping settings](../../explainer/index.html#proof/ClockNetwork.Records.certified_limit) gives a limiting mean of two certified arrows per three sites. [Hiding them](../../explainer/index.html#proof/ClockNetwork.Records.output_law) can erase every clue to the origin.
3. **Duration.** A [two-hand extension](../../explainer/index.html#proof/ClockNetwork.Hands.matching_iff) gives a criterion for a joint spin reading to depend only on the difference between two local readings. Recalibrating the spin axes can remove this dependence.
4. **Preparation.** A [visible error bound](../../explainer/index.html#emergence/30) survives arbitrary superpositions of hidden ground modes. A [state orthogonal to every ground state](../../explainer/index.html#emergence/32) can pass all the same visible measurements.
5. **Coherence of order.** Can two stationary states agree on every classical snapshot and disagree on whether the same edge occurs coherently in both directions? [Two neighboring clocks](../../explainer/index.html#emergence/51) suffice even with no data bit to transmit. Joint control of [alternating clocks](../../explainer/index.html#emergence/41) keeps a strong signal as the ring grows. [A trial at small excess energy](../../explainer/index.html#emergence/50) tests how accurately the state must be prepared.
6. **Intervention.** Can observers inside the state implement a change of setting? [Local switches](../../explainer/index.html#emergence/60) attain the [minimum energy cost](../../explainer/index.html#emergence/64) for the two choices. The conditional tables agree but by themselves cannot establish free settings.
7. **Dynamics.** Can the full state conditioned on a reading follow the original Hamiltonian? [Yes for one winding](../../explainer/index.html#emergence/69). Mixing the directions gives a [counterexample](../../explainer/index.html#emergence/75) with the same wall statistics. A phase measurement on a [whole ring](../../explainer/index.html#emergence/77) or a [single neighborhood](../../explainer/index.html#emergence/80) recovers a clock. The two signals have very different strengths.
8. **Synchronization.** Can a uniform reading predict the other clock perfectly? On two rings the evolution test [limits the best possible guess](../../explainer/index.html#emergence/84). With identical two-level rings, [five on each side](../../explainer/index.html#emergence/89) are necessary and sufficient for six perfectly readable samples. A [separable copy](../../explainer/index.html#emergence/90) can reproduce the timing table but fails a joint coherence test.
9. **Static selection.** Can a Hamiltonian favor the shared clock over the unexcited rings? [Above one spacing](../../explainer/index.html#emergence/93) three local rules suffice. The [gap](../../explainer/index.html#emergence/94) bounds the failure probability in the joint test.
10. **A witness.** Can a memory tell what time it is without looking at either clock? With perfect agreement and additive dynamics [even an ideal memory gets only chance](../../explainer/index.html#emergence/96). The [optimal prediction curve](../../explainer/index.html#emergence/100) tells exactly what changes with a budget for interaction.
11. **Sharing time.** Can three uncoupled clocks all agree? With these detectors the [optimal three-way score](../../explainer/index.html#emergence/105) is 75% for any even number of ticks. Requiring a more reliable first pair [changes the optimum](../../explainer/index.html#emergence/107).
12. **Changing a record.** Can a physically specified intervention leave a readable trace? Changing one [private source](../../explainer/index.html#emergence/111) changes the alignment of two banks. Whether that change is visible [depends on what the observer reads](../../explainer/index.html#emergence/116).

13. **Energy budget.** Can the prepared comparison remain the lowest state when the rings pay for their excitations? [Six ticks fit at unit coupling](../../explainer/index.html#time?lab=coupling) for six-site, four-color rings. A seventh makes the resting alternative cheaper. [The tick interval has a sharp limiting bound](../../explainer/index.html#emergence/123).

14. **Reading a record.** Does asking about completion first lose a usable quantum signal? [Yes](../../explainer/index.html#time?lab=flag), when the second setting is biased and the phase survives. A [fully invariant detector confined to the flag and pointer](../../explainer/index.html#emergence/130) sees no signal.

15. **The observer’s reference.** Can an ancillary clock restore the ideal signal under exact conservation? A [finite reference](../../explainer/index.html#time?lab=apparatus) falls short for a biased second dial and surviving phase. Achieving the coherent limit forces [energy variance to diverge](../../explainer/index.html#emergence/141) under calibration on every input.

16. **One detector across interventions.** A common detector can read the input dials directly when only sharp settings are required. [A joint superposition](../../explainer/index.html#time?lab=universal) removes even that possibility. With partial support, [connected groups determine the exact score](../../explainer/index.html#emergence/150).

17. **An error allowance for each answer.** A [uniform joint setting](../../explainer/index.html#time?lab=tolerance) gives an exact tradeoff between conservation and success. The [optimal measurement](../../explainer/index.html#emergence/157) needs no reference. Combining several answers into one event can increase its error.

18. **Grouping answers.** [The best offset score](../../explainer/index.html#time?lab=event) depends on which sets of answers must obey the same energy bound. With every group tested, [perfect recovery](../../explainer/index.html#emergence/161) costs the coupling magnitude at any even number of ticks.

19. **Reading a sealed device.** With a common allowance at all settings, the [pointer and a completion light](../../explainer/index.html#time?lab=monitor) permit [a precise set of response probabilities](../../explainer/index.html#emergence/172). Even an independent quantum reference cannot enlarge that set.

20. **Constructing the reference.** Can exact conservation and a finite clock ever approach the ideal? For a fixed law a [bank of ladders](../../explainer/index.html#time?lab=reservoir) gives a matching [inverse dependence of energy variance on shortfall](../../explainer/index.html#emergence/182).

21. **The whole spectrum.** Does a bigger bank require more energy values to prepare the comparison? The preparation rule [keeps the same 28](../../explainer/index.html#time?lab=spectrum) once there are two or more ticks. This includes the forbidden words.

22. **Using fewer ladders.** Can one auxiliary state work across different interventions? Yes. [One ladder per distinct preparation energy](../../explainer/index.html#time?lab=reservoir) preserves the scores and fixes the energy spread. The measuring operators still depend on which source is present.

23. **Counting storage.** Can the auxiliary state use less space without changing the answers? [Grouping its equal energies](../../explainer/index.html#emergence/196) preserves calibration and gives an explicit bound on the dimension.

24. **Calibrating one bit.** Can a finite auxiliary state reproduce the ideal light on every input? [One visible gap](../../explainer/index.html#time?lab=storage) rules out zero error. [Independent gaps](../../explainer/index.html#emergence/204) force the dimension to grow as accuracy increases.

25. **The price of a calibrated reading.** How many independent gaps really count? [Six exact tests](../../explainer/index.html#time?lab=arithmetic) certify 18. The smallest reference dimension [scales as the inverse ninth power of the error](../../explainer/index.html#emergence/208).

26. **One fixed exam.** Can we witness the cost without trying every possible input? [At most 72 tickets](../../explainer/index.html#time?lab=challenge) already force the ninth power, even for [randomized readers](../../explainer/index.html#emergence/226).

27. **Stationary readings.** Which timing information is present if the entire state has a definite energy? [A correlated marker](../../explainer/index.html#time?lab=stationary) gives the conditional Schrödinger curve. [28 levels suffice and are necessary](../../explainer/index.html#emergence/231) for a faithful encoding.

28. **Hidden bit.** Can a stationary pair hold a perfect binary answer if even the full state of either side gives no clue? [Turn the phases](../../explainer/index.html#time?lab=conceal). A perfect reader must allow [local energy exchange](../../explainer/index.html#emergence/239).

29. **Time and light.** Can a single measurement produce a time label and an answer with useful correlations? [Sample the outcomes](../../explainer/index.html#time?lab=sampling). A rule with [at most 745 times](../../explainer/index.html#emergence/242) works across all 28 marker levels.

30. **Shortest span.** How wide a time interval must the full clock cover? [An attained minimum](../../explainer/index.html#emergence/250) and [two numerical certificates](../../explainer/index.html#emergence/256) locate the scaled span between 1,078.66688 and 1,078.66689. [Inspect the 745 readings](../../explainer/index.html#time?lab=window).

31. **Opposite trends.** Can one stationary input display any list of probabilities strictly between zero and one? [Yes at selected times](../../explainer/index.html#emergence/257). Even [three conflicting trends](../../explainer/index.html#time?lab=recurrence) can share a single measurement.

32. **What does a sharp measurement cost?** Its [visible energy gaps](../../explainer/index.html#time?lab=rank) determine the [optimal exponent](../../explainer/index.html#emergence/265) for every finite system. This includes degenerate levels and odd rank.

33. **Are two states enough?** A [fixed orthogonal pair](../../explainer/index.html#emergence/273) costs the same exponent even with equal priors and independent lotteries. See the [two-state clock experiment](../../explainer/index.html#time?lab=states).

34. **Copying a phase.** Does the [three-clock limit](../../explainer/index.html#emergence/105) also describe copying a continuously variable phase? The [same tradeoff](../../explainer/index.html#emergence/299) applies to probabilistic cloning, with an additional bound on success.

35. **Earliest signal.** An exact [quiet interval](../../explainer/index.html#emergence/305) would forbid a later signal. An earlier group can carry almost [one part in 28](../../explainer/index.html#emergence/319) of a perfect difference.

36. **Reading a hidden bit.** A [single cutoff](../../explainer/index.html#time?lab=order) and a light can approach 90.02226% success. Requiring a common schedule for both conventions [changes the limit](../../explainer/index.html#emergence/359).

37. **Calendar.** There is a [unique perfect reading](../../explainer/index.html#emergence/361). Yet a bounded number of fresh tests [cannot identify arbitrary dates reliably](../../explainer/index.html#emergence/364).

38. **Orientation.** With two calibrated inputs, [14 differences](../../explainer/index.html#time?lab=direction) recover direction with a uniform error allowance. With the phase convention and labels hidden, [exactly one bit](../../explainer/index.html#emergence/371) remains uniformly recoverable. [Which part of this sign was supplied?](../../explainer/index.html#literature/10)

### What is given at the start?

Fix a finite simple undirected graph, a tensor factor per site and a finite alphabet. A site is blank or holds a row of the form

$$
(\text{snapshot of neighbors},\ \text{emitted symbol}).
$$

Each neighboring slot contains a symbol or the distinct flag “missing”. The site has a deterministic table $f_i$ taking its snapshot to a symbol. Every combination of rows is initially a basis state, including lies about what a neighbor said. A **receipt** $i\to j$ means that $j$ has a filled slot for $i$. In Lean this is `sees x j i`. Nonadjacent sites have no usable slots.

To activate $i$, require it to be blank and unmentioned in every adjacent row. It reads the present symbols, records which are missing and computes $f_i$. This changes only the row at $i$. Include the reverse matrix element with the same amplitude. A reverse step is possible only for that exact row with no readers. These are [local matrix rules](../../explainer/index.html#proof/ClockNetwork.sees_write). The adjectives “earlier” and “later” below refer to an orientation inferred from receipts.

The choice of blank state, memory basis, reading rule, energy criterion and available observables are physical assumptions. They carry an asymmetry. No clock rate, real-time preparation process, collapse, thermal arrow or absolute ordering of independent sites follows from them. These clock models are separate from the [Bell-pair readout problem](../../explainer/index.html#cost).

**Files** [ClockNetwork.lean](ClockNetwork.lean)

## 2. Erasing a record reveals the component it belongs to

First take the Hamiltonian $H=-\sum_i A_i$. The symmetric zero-one matrix $A_i$ couples each allowed activation of $i$ to its inverse. Each $A_i$ is a partial matching. The diagonal is zero. There is no acyclicity term. Reading a row needs only the site and its neighbors.

For the proof let $D$ be the set of sites whose terms are retained. Repeatedly undo legal writes in $D$. This terminates because occupancy drops. Two different possible erasures must be at nonneighbors. Otherwise each row, being an exact current snapshot, would name the other, preventing erasure. The two erasures [commute](../../explainer/index.html#proof/ClockNetwork.Move.square). Consequently every connected component has a [unique irreducible remainder](../../explainer/index.html#proof/ClockNetwork.origin_eq) $q$. It can be nonempty even for a locally consistent cycle.

### Forgetting symbols

Start at $q$ and follow forward writes. Every row already present in $q$ persists. Retain only the new rows at $D\setminus\operatorname{active}(q)$ and, within them, only flags of other new rows read. The result is a legal configuration grown from the blank state with a one-symbol alphabet and the smaller set of sites.

This map [is injective inside the component](../../explainer/index.html#proof/ClockNetwork.Grow.tags_injective). Peel a new row with no later readers. Its value and snapshot are fixed by the smaller configuration, $q$ and its local table. Induct back to $q$. Every legal flip projects to the same flip of flags. Extra restrictions from $q$ can delete edges.

When $q$ is blank, **every** legal flag pattern can be reconstructed for any choice of the tables. Follow the original activations, installing the actual symbols. Peeling ensures uniqueness even if a different order was used. Thus all choices have isomorphic blank components, including the flip labels. This is the reason comparisons of different local rules can hold the entire order distribution fixed.

**Files** [ClockMoves.lean](ClockMoves.lean) · [ClockRoots.lean](ClockRoots.lean) · [ClockTags.lean](ClockTags.lean) · [ClockEncoding.lean](ClockEncoding.lean)

## 3. Why a stuck clock costs energy

Write $\rho(D)$ for the greatest Rayleigh quotient of the blank component of $\sum_{i\in D} A_i$. Take a nonnegative maximizing unit vector $u$. Compactness gives a maximizer. Absolute values cannot lower its quotient. Varying one coordinate gives the eigenvalue equation. On a connected component a zero would propagate to all sites, and two positive maximizers can be compared by subtracting a maximal multiple of one from the other. This proves [rigidity](../../explainer/index.html#proof/ClockNetwork.Kernel.rigid).

The injection in the previous section bounds the quotient of any component with remainder $q$ by $\rho(D\setminus\operatorname{active}(q))$. Extend the absolute values by zero. The projected matrix has at least the required edges.

### The two copies

Add a site $i$ of degree $d$ outside $D$. Keep the original copy of every word and a second copy in which $i$ is written last. Each word has a vertical edge between copies. Inside the new copy only flips at neighbors of $i$ can be lost. Each such partial matching costs at most one unit of quadratic form. Using amplitudes $u$ and $a u$ with $a>0$ gives

$$
 \rho(D\cup\{i\})\ \ge\ \rho(D)+\frac{2a-da^2}{1+a^2}.
$$

Choose $a=g(d)$, the positive solution of $a^2+da=1$. Then

$$
 g(d)=\frac{\sqrt{d^2+4}-d}{2}\ \ge\ \frac1{d+1}.
$$

[Adding the sites back](../../explainer/index.html#proof/ClockNetwork.score_diff) gives a loss of at least $G(S)=\sum_{i\in S}g(d_i)$ for $S=D\cap\operatorname{active}(q)$. In the full model every nonblank remainder therefore costs strictly positive energy. This separates different components. The first excited vector inside the winning component may have a smaller cost.

**Files** [ClockRayleigh.lean](ClockRayleigh.lean) · [ClockPositive.lean](ClockPositive.lean) · [ClockComparison.lean](ClockComparison.lean) · [ClockHamiltonian.lean](ClockHamiltonian.lean) · [ClockGain.lean](ClockGain.lean)

## 4. A stationary state with a partial order

For the flip Hamiltonian on **all** product words there is a [unique ground vector up to phase](../../explainer/index.html#proof/ClockNetwork.unique_ground). On the blank component it is strictly positive in a common phase convention. It vanishes elsewhere. Splitting a complex vector into real and imaginary parts extends the variational argument to arbitrary phases. Both parts must achieve equality in the winning component to minimize the energy.

A word is **honest** when each emitted value agrees with its table, every filled slot names the current value of an occupied neighbor, and exactly one receipt is present on each edge between occupied sites. These checks alone admit a directed ring of perfectly consistent lies about who went first.

The [exact support theorem](../../explainer/index.html#proof/ClockNetwork.order_iff) adds a global conclusion. A configuration has positive ground probability if and only if it is honest and its arrows have no directed cycle. Forward writes give a strict integer rank on every arrow. Conversely a finite acyclic set of rows has a sink. Honesty makes the sink's row exactly the snapshot it would acquire if written last. Erase it and continue. The reverse list constructs the word from blank.

Thus each ground observation has **some** consistent sequence, possibly many. There need be no preferred site, order between unrelated records or equal time between events. The Hamiltonian was symmetric under reversing any individual matrix element throughout the proof.

[Changing the tables](../../explainer/index.html#proof/ClockNetwork.policy_independent) changes payloads while preserving the probability of every unlabeled-by-payload diagram. This gives a common sample space for paired comparisons. It does not give a physical operation on the prepared state.

**Files** [ClockSelection.lean](ClockSelection.lean) · [ClockQuantum.lean](ClockQuantum.lean) · [ClockReceipts.lean](ClockReceipts.lean) · [ClockOrder.lean](ClockOrder.lean)

## 5. A table of records can hide the loss of coherence

A classical sampler can draw a diagram and evaluate the tables along any valid ranking. This reproduces every diagonal observation of the ground state. How can the coherent mechanism be tested?

Imagine recording the exact local basis rows on a set $S$ in a separate register and then losing that register. This dephases between different such rows. All joint record probabilities stay fixed. Each flip at a site in $S$ connects two distinguishable rows, so its expectation disappears. The other terms contribute at most the smaller optimum with $S$ removed. Thus the resulting mean energy satisfies

$$
 E_{\mathrm{split}}-E_0\ \ge\ G(S).
$$

The [dephasing theorem](../../explainer/index.html#proof/ClockNetwork.split_cost) applies to finite ensembles of complex amplitudes, with unit total weight. A different [selection bound](../../explainer/index.html#proof/ClockNetwork.average_selection) charges at least the expected price of irreducible occupied rows to the excess energy of *any* ensemble.

### A small independent check

Take six sites on a ring with one possible emitted symbol. Each site is blank or has one of four receipt masks. Assemble the full $5^6=15{,}625$ word matrix using the flip rule. A separate enumeration of ordered lists of distinct sites finds 320 different reachable words. The two locally consistent directed cycles both have ground weight zero.

The [matrix check](../../explainer/index.html#check/time/check_clock_graph) finds $E_0\approx-4.674826$. The nearest competing component is about $1.374926$ above it. The full gap is only $0.453257$. All 63 nonempty dephasing masks leave a cost of at least $0.558275$ per tested site. The distinction matters when using a measured energy to infer a mechanism. This is a calculation for a specified laboratory Hamiltonian. A complete classical table by itself cannot certify the energy or the origin of its records.

**Files** [ClockDecoherence.lean](ClockDecoherence.lean) · [check_clock_graph.py](check_clock_graph.py)

## 6. Why most long histories disappear

Let $P$ be an event determined by rows in $S$. Let $v$ be the positive unit ground vector, $v_P$ its restriction to $P$ and $p$ its probability. Project the adjacency eigenvalue equation onto $v_P$. Flips outside $S$ preserve $P$, so their contribution is bounded by the reduced optimum times $p$. Subtraction gives the [local inequality](../../explainer/index.html#proof/ClockNetwork.price_event)

$$
 G(S)p\le\sum_{i\in S}\langle v_P,A_i v\rangle .
$$

For the event that all sites of $S$ are active, an erasure at $i$ goes to a word in which all the other sites are active. A matching and Cauchy–Schwarz bound that term by $\sqrt{p(p_{S-i}-p)}$. If maximum degree is $D$, put $\gamma=1/(D+1)$. At least one term must reach $\gamma p$ when $S$ is nonempty. Iteration gives [exponential rarity](../../explainer/index.html#proof/ClockNetwork.simultaneous),

$$
 p_S\le (1+\gamma^2)^{-|S|}.
$$

On a specified directed chain of $m$ distinct active sites only its last vertex can be erased. Every other vertex is cited. Let $p_m$ be the probability of that chain and $p_{m-1}$ its prefix probability. Now the same one term must pay for all $m$ sites, giving

$$
 (1+m^2\gamma^2)p_m\le p_{m-1}.
$$

Iterating over the prefixes gives

$$
 p_m\le\left(\frac{(D+1)^m}{m!}\right)^2.
$$

### A limit independent of the system size

Compare arbitrary local tables that agree at distances strictly less than $r$ from site $j$. If the row at $j$ differs for the same diagram, a discrepancy must propagate along at least $r$ arrows. At most $D^r$ walks can end there. For any event $P$ on that row,

$$
 |\Pr_f(P)-\Pr_g(P)|\le D^r
 \left(\frac{(D+1)^{r+1}}{(r+1)!}\right)^2 .
$$

The [comparison](../../explainer/index.html#proof/ClockNetwork.outcome_bound) is unconditioned and [goes to zero](../../explainer/index.html#proof/ClockNetwork.tail_zero) at fixed degree bound. The formula is loose for small $r$. In the six-site example, a source fixed to one with OR relays changes the opposite output probability by only $0.000485990$. The probability that all clocks are occupied is about $0.001994$. Selecting only completed histories would change the question.

**Files** [ClockEvents.lean](ClockEvents.lean) · [ClockFlux.lean](ClockFlux.lean) · [ClockRarity.lean](ClockRarity.lean) · [ClockChain.lean](ClockChain.lean) · [ClockHorizon.lean](ClockHorizon.lean) · [ClockResponse.lean](ClockResponse.lean)

## 7. A second law with a mobile starting point

Keep the local snapshots. Add one particle, at a site $t$, and change the Hamiltonian. This version works in a **one-particle sector**. A later construction [removes that sector restriction](../../explainer/index.html#proof/ClockNetwork.Wall.unique_joint). The sector alone would not explain why a network starts with one origin.

* The particle can hop between adjacent blank sites.
* A new row at $t$ must have no receipts. A new row anywhere else must have exactly one.
* All activation and hop terms include their inverses. Add one diagonal penalty for each site failing any local test of honesty or receipt count.

Replace the pure negative adjacency by a graph Laplacian. With $z=(t,x)$, undirected links counted once and $F(z)$ the number of failed sites, the new form is

$$
 \mathcal E(u)=\sum_{\{z,w\}}|u_z-u_w|^2+
 \sum_z F(z)|u_z|^2.
$$

The diagonal now includes the number of available moves. The move restrictions and diagonal **both** differ from the first experiment.

### Can a loop still avoid the penalties?

On a finite connected track of maximum degree two, a locally valid directed cycle would give each vertex in it a parent and a different child. No neighbor could leave the cycle. Connectedness would put the particle on it, contradicting the zero-parent test at the particle. Lean [proves this for the entire word](../../explainer/index.html#proof/ClockNetwork.Token.Valid.noLoop).

Peel sinks until blank. Each deletion is allowed and validity persists. The particle then reaches any blank location. Thus the valid states form a single connected component. No link leads from a valid word to an invalid one. Positivity implies that a zero mode vanishes at faults and has equal amplitude on linked states. This [determines the ground ray](../../explainer/index.html#proof/ClockNetwork.Token.unique), with a uniform probability per valid basis state. The proof starts with all words in the position sector.

**Files** [ClockToken.lean](ClockToken.lean) · [ClockTokenOrder.lean](ClockTokenOrder.lean) · [ClockLaplacian.lean](ClockLaplacian.lean) · [ClockTokenEnergy.lean](ClockTokenEnergy.lean)

## 8. Counting the possible histories

Use a ring of $n\ge3$ sites. Choose clockwise coordinates only to count things. For each position $t$ there is the all-blank case. In every other valid state the particle site is occupied and is the only source. A vacant site must remain. For instance, the last activation of a full ring would have to read two neighbors.

Walking from the source in either direction, local consistency forces the arrows away from it up to the first vacant site. Any disconnected occupied island would require a second source. Hence every nonblank diagram is an interval with two arms of lengths $a,b\ge0$ and $a+b\le n-2$. Either arm can be empty. Conversely every such diagram is valid.

There is [one configuration per diagram](../../explainer/index.html#proof/ClockNetwork.Circle.state_count) for any local tables. Write

$$
 B_n=1+\binom n2,\qquad M_n=nB_n .
$$

There are $B_n$ diagrams at each position and $M_n$ in total. The extra one is the blank case, distinguishable for different particle positions. There is no factor $\binom{a+b}{a}$ for the possible interleavings of the writes.

For example, at six sites there are 96 configurations. Six are blank. At each possible nonzero length $k=1,\dots,5$ there are $6k$ configurations. A single occupied row and two arms of length zero describe the same nonblank state.

**Files** [ClockTokenLaw.lean](ClockTokenLaw.lean) · [ClockCircle.lean](ClockCircle.lean) · [ClockWindow.lean](ClockWindow.lean) · [ClockArms.lean](ClockArms.lean) · [ClockCount.lean](ClockCount.lean)

## 9. A response that persists at arbitrary distance

Fix different sites $i$ and $j=i+d$, where $1\le d<n$. At $i$ emit a specified bit whenever occupied. Elsewhere emit one if any receipt says one and zero otherwise. The event of interest is an **actual one** at $j$. Blank counts as a failure.

With source bit zero the probability is zero. With bit one it is exactly the probability of a directed path from $i$ to $j$. In an arm of length $a$ there are $\max(0,a-d+1)$ positions for the start of the clockwise route. Summing over $a+b\le n-2$ gives $\binom{n+1-d}{3}$. The opposite route contributes $\binom{d+1}{3}$. They are disjoint. The [unconditional difference](../../explainer/index.html#proof/ClockNetwork.Circle.signal_formula) is

$$
 P_n(d)=\frac{\binom{n+1-d}{3}+\binom{d+1}{3}}{nB_n}.
$$

Expanding both binomial coefficients gives

$$
 P_n(d)=\frac{n^2-3d(n-d)-1}{3(n^2-n+2)}.
$$

The [finite lower bound](../../explainer/index.html#proof/ClockNetwork.Circle.persistent_signal) $P_n(d)\ge1/14$ is sharp at $(n,d)=(4,2)$. For $n=6,d=3$, eight of 96 configurations transmit, four along each route. As $n\to\infty$ with $d/n\to u$ the [limit](../../explainer/index.html#proof/ClockNetwork.Circle.macroscopic) is

$$
 \frac{(1-u)^3+u^3}{3}
 =\frac1{12}+\left(u-\frac12\right)^2.
$$

There is also a useful control. Weight the 320 blank-connected diagrams of the unrestricted six-site model uniformly. The opposite response then equals $23/320$, between the first model’s tiny probability and the particle model's $1/12$. The [check](../../explainer/index.html#check/time/check_clock_token) counts these diagrams separately. A Laplacian with no extra local tests can leave other components degenerate. Imposing a blank component by hand would be an additional assumption.

**Files** [ClockRelay.lean](ClockRelay.lean) · [ClockTally.lean](ClockTally.lean) · [ClockSignal.lean](ClockSignal.lean) · [ClockScaling.lean](ClockScaling.lean) · [check_clock_token.py](check_clock_token.py)

## 10. An input and a later record in one state

The preceding comparison used two sets of tables. A stronger test puts the alternatives in a single Hamiltonian. Give each lab a qubit $p_i$ controlling its local response. Let the table at $i$ depend on $p_i$ and its snapshot only. In a blank site add the positive projector orthogonal to a chosen unit qubit $h_i$. At active sites this projector is off.

For fixed string $p$ the zero-mode equations already force a constant amplitude on its valid component. On the all-blank states every field acts. Together they force the constants to be proportional to $\alpha(p)=\prod_i h_i(p_i)$, even for fields with zero entries. Changing a **blank** site's setting cannot invalidate any written row. Thus the construction satisfies the field equations everywhere. [The joint ray is unique](../../explainer/index.html#proof/ClockNetwork.Program.unique).

The measured law is

$$
 \Pr(p,z)=|\alpha(p)|^2/M_n
$$

for every program and admissible diagram $z$, with symbols uniquely determined on that pair. Programs and diagrams are independent before inspecting the symbols. With fair inputs and the relay experiment, [the all-trial event](../../explainer/index.html#proof/ClockNetwork.Circle.internal) of source bit one and target report one has probability $P_n(d)/2\ge 1/28$. It is zero for source bit zero. At six opposite sites the positive event has probability $1/24$.

### Three distinct operations

* Compare two Hamiltonians or boundary settings with the same diagram law.
* Inspect input and output together in the one stationary state.
* Apply a trace-preserving local operation to one part of an already prepared stationary state and discard the local outcome.

Only the first two produce the differences above. For the third, let $Q$ be the remote event projector. If the Kraus operators preserve its two blocks, then $\sum_a K_a^\dagger QK_a=Q$. [The local-write obstruction](../../explainer/index.html#proof/ClockNetwork.Intervention.not_a_local_write) quantifies the separation for the relay experiment. The network has no instantaneous remote control by an observer.

**Files** [ClockProgram.lean](ClockProgram.lean) · [ClockField.lean](ClockField.lean) · [ClockChoices.lean](ClockChoices.lean) · [ClockInternal.lean](ClockInternal.lean) · [ClockNoSignal.lean](ClockNoSignal.lean)

## 11. Can a quantum state be carried by the same records?

Add one data particle with a finite spin. Supply a lane with nonbranching arrows, a start $i$ and a stop $j$. On a ring one choice allows $k\to k+1$ except when it enters $i$ or leaves $j$. This spatial resource is fixed separately from the random pattern.

On activation, if the incoming receipt follows the lane, SWAP the two neighboring data positions. The inverse uses the same swap. A particle on a blank site other than $i$ incurs a penalty. With all clocks blank it must be at $i$. Following a valid list of writes leaves the particle at the [unique end](../../explainer/index.html#proof/ClockNetwork.Carrier.EndAt.unique) of the lane segment reached from $i$. This endpoint depends only on the final receipts. Deleting writes takes every other position to a penalized blank configuration. Thus the position [zero mode](../../explainer/index.html#proof/ClockNetwork.Carrier.unique) is fixed up to normalization. The spin is transported intact. It is never copied at a fork.

### The output includes failures

For an arbitrary normalized joint amplitude $\psi$ of a reference and the spin, trace out all clocks and everything outside the reference and destination. At the destination retain a distinct vacuum outcome. The [matrix entries](../../explainer/index.html#proof/ClockNetwork.Carrier.erasure) give

$$
 \eta|\psi\rangle\langle\psi|
 \ \oplus\ (1-\eta)\rho_R\otimes|\emptyset\rangle\langle\emptyset|.
$$

The clockwise arrival probability is

$$
 \eta=\frac{\binom{n+1-d}{3}}{M_n}.
$$

Here $\rho_R$ is the reference marginal. At $d\le n/2$ we have [at least $1/28$](../../explainer/index.html#proof/ClockNetwork.Circle.shorter_route), sharp at four sites. At six opposite sites $\eta=1/24$. The large-ring limit is $(1-u)^3/3$ at $d/n\to u$.

Initialize the spin and a reference at the source in the equal superposition of $00$ and $11$. The statistic

$$
 2\operatorname{Re}\rho_{00,11}-\rho_{01,01}-\rho_{10,10}
$$

is nonpositive on each product amplitude by the arithmetic–geometric mean inequality, hence on finite separable mixtures. Here it equals $\eta>0$ even with the vacuum in the normalization. [Lean proves the violation](../../explainer/index.html#proof/ClockNetwork.Carrier.distant_pair). This gives a quantum signature in a specified encoding. It assumes the entangled input, the extra particle and the lane. It says nothing about a positive asymptotic communication capacity or the speed of physical transmission.

**Files** [ClockCarrier.lean](ClockCarrier.lean) · [ClockTransport.lean](ClockTransport.lean) · [ClockDelivery.lean](ClockDelivery.lean) · [ClockRoute.lean](ClockRoute.lean) · [ClockChannel.lean](ClockChannel.lean) · [ClockEntanglement.lean](ClockEntanglement.lean) · [check_clock_carrier.py](check_clock_carrier.py)

## 12. How well does energy isolate the one-particle history?

Take the second Hamiltonian with unit link strengths and unit penalties, one particle and fixed tables. Define $\Delta_n$ as the infimum of the energy divided by squared norm over nonzero vectors orthogonal to the ground state. Put $\lambda_n=4\sin^2(\pi/n)$. Then

$$
 \frac{\lambda_n}{B_n(1+n\lambda_n)}
 \le\Delta_n\le\frac{\lambda_n}{B_n}.
$$

### A trial state

Multiply every legal amplitude at particle position $t$ by $e^{2\pi i t/n}$. This vector is orthogonal to the uniform one and keeps the entire basis distribution. Writes cost nothing extra. A hop between two blank neighbors in a valid configuration requires all sites blank. Hence only the $n$ blank locations feel the phase gradient. The squared norm counts $B_n$ copies per position. The resulting quotient is $\lambda_n/B_n$.

### No cheaper leading mode

For each legal history compare its amplitude to that of the blank at its own position. Deletion gives a path of at most $n$ steps. Cauchy–Schwarz bounds the squared mismatch by $n$ times the available write energy at that position. Compare the blank to the mean of the $n$ blank amplitudes. Fourier modes of the cycle bound the sum of these second mismatches by the hop energy divided by $\lambda_n$.

For differences $a,b$ on the two parts of this comparison use

$$
 |a+b|^2\le(n+\lambda_n^{-1})
 (|a|^2/n+\lambda_n|b|^2).
$$

Sum over positions and $B_n$ legal diagrams per position. For centered vectors subtracting a constant on the valid support can only increase squared norm. Invalid coordinates already pay at least their squared norm. This gives the [reverse inequality](../../explainer/index.html#proof/ClockNetwork.Circle.two_sided) with resistance $R_n=B_n(n+\lambda_n^{-1})$.

Finally $n\sin(\pi/n)\to\pi$, $B_n/n^2\to1/2$ and $n\lambda_n\to0$. [Squeezing both sides](../../explainer/index.html#proof/ClockNetwork.Circle.gap_limit) gives

$$
 \lim_{n\to\infty} n^4\Delta_n=8\pi^2.
$$

The exponent depends on the allowed moves. The origin must go through the small set of blank diagrams to move around the ring. The unit convention also matters. Multiplying the whole Hamiltonian by a size-dependent number would change the scale.

**Files** [ClockPathEnergy.lean](ClockPathEnergy.lean) · [ClockFourier.lean](ClockFourier.lean) · [ClockOscillation.lean](ClockOscillation.lean) · [ClockEnergySplit.lean](ClockEnergySplit.lean) · [ClockTrial.lean](ClockTrial.lean) · [ClockPoincare.lean](ClockPoincare.lean) · [ClockGap.lean](ClockGap.lean) · [ClockGapLimit.lean](ClockGapLimit.lean)

## 13. Internal input qubits do not change the leading gap

Now allow coherent input fields in the same particle model. The gap is taken against the full joint ray. It includes fluctuations in the settings. Why should they not give a lower-energy competitor?

Let $u_p(t,x)$ be the amplitude at program $p$. For each $t$ collect its blank amplitudes into a vector over $p$. Project this vector onto the prepared product $\alpha$. The squared perpendicular part is bounded by the sum of local field energies there. One way to prove the [product estimate](../../explainer/index.html#proof/ClockNetwork.Program.product_gap) is to compare two copies and exchange the input coordinates one at a time. The differences account for the one-site projector costs. This avoids dividing by small or zero input amplitudes.

Control the deviations of the blank amplitudes from their spatial mean by the same cycle inequality, and the perpendicular part of the mean by the averaged field costs. At $n\ge6$, $\lambda_n\le1$ so the factor $\lambda_n^{-1}$ covers both contributions. Apply the same write-path estimate separately in each program. Conversely the first spatial harmonic times $\alpha$ achieves the old upper quotient with zero field cost.

Thus the [same two bounds](../../explainer/index.html#proof/ClockNetwork.Circle.joint_bounds) hold for $n\ge6$ and [the leading coefficient](../../explainer/index.html#proof/ClockNetwork.Circle.joint_limit) is again $8\pi^2$. The local fields and tables may vary with size. No size-independent isolation follows from ground-state uniqueness.

**Files** [ClockExchange.lean](ClockExchange.lean) · [ClockProductGap.lean](ClockProductGap.lean) · [ClockBlankField.lean](ClockBlankField.lean) · [ClockMismatch.lean](ClockMismatch.lean) · [ClockProfiles.lean](ClockProfiles.lean) · [ClockJointGap.lean](ClockJointGap.lean)

## 14. How close to the ground must the experiment be?

A small gap need not spoil a given measurement. The harmonic trial state has precisely the ideal output table. We need both a guarantee for a stated accuracy and a counterexample to a stronger guarantee.

For a unit vector $v$ in the fixed-table particle model and any event $P$ on the basis configurations,

$$
 |\Pr_v(P)-\Pr_0(P)|^2\le R_n\,\mathcal E(v).
$$

Subtract the projection onto the ground state. The residual has unchanged energy and squared norm bounded by $R_n\mathcal E(v)$. For the two outcomes $P,P^c$, Cauchy–Schwarz bounds the absolute overlap by the sum of the two products of square roots of probabilities. Squaring gives the [event estimate](../../explainer/index.html#proof/ClockNetwork.Token.stability). It also holds with mean energy for finite mixtures. Thus [excess $o(n^{-4})$ suffices](../../explainer/index.html#proof/ClockNetwork.Circle.uniform_accuracy) even for events changing with size.

### A counterexample at the same scale

For $n=2m$, multiply each legal amplitude by the shorter ring distance from source $i$ to origin $t$, then normalize. There are no false records. Adjacent origins differ by one in absolute amplitude before normalization. The raw squared norm of this profile is $B_n m(2m^2+1)/3$ and the unnormalized energy is $n$. Hence

$$
 E_{\mathrm{ramp}}=\frac{6}{B_n(2m^2+1)},\qquad n^4 E_{\mathrm{ramp}}\to 24.
$$

For the opposite target, weighting successful configurations by distance squared gives twice the sum of $s^2\binom{m-s}{2}$ over $0\le s\le m$. Expand $s^2=2\binom s2+\binom s1$ and sum. Relative to the uniform response the [factor](../../explainer/index.html#proof/ClockNetwork.Circle.distortion) is

$$
 \frac{3(m-2)(2m-1)}{10(2m^2+1)}\ \longrightarrow\ \frac3{10}.
$$

At six sites the response falls from $1/12$ to $1/152$. At growing even sizes it approaches [$1/40$](../../explainer/index.html#proof/ClockNetwork.Circle.biased_limit) instead of $1/12$. Thus $O(n^{-4})$ alone cannot ensure vanishing error for every state. The ramp is a variational counterexample. It is not claimed to be stationary or typical of a heat bath.

**Files** [ClockFidelity.lean](ClockFidelity.lean) · [ClockStability.lean](ClockStability.lean) · [ClockTilt.lean](ClockTilt.lean) · [ClockMoments.lean](ClockMoments.lean) · [ClockReadoutError.lean](ClockReadoutError.lean) · [ClockThreshold.lean](ClockThreshold.lean)

## 15. Can different trials use each other’s records?

The [feedback study](../../explainer/index.html#feedback) asks a harder question than checking each trial separately. At each lab, allow one deterministic table to read all its incoming symbols across trials, including missing-edge flags, and issue one output for each trial. Suppose each diagram is selected independently of the choice of tables. A reply is a full assignment satisfying the resulting simultaneous equations. Write an unused output even for an inactive site. It remains invisible and cannot affect any other lab.

Take the union of the arrows, forgetting the trial labels. There is [exactly one reply for every choice of local tables](../../explainer/index.html#proof/ClockNetwork.Reuse.criterion) precisely when this union is well founded, equivalently acyclic on the finite labs. A common ranking lets us evaluate all the tables. For the converse use a single Boolean controller at every lab. Output the OR of every received one on every trial. The all-zero reply always works. On a loop, setting the loop and everything downstream to one gives a second solution.

For a probability law on diagrams define its score as the mean number of replies. Normalization would require score one for every controller. The OR test never gives less than one, so excess cannot cancel. [The exact criterion](../../explainer/index.html#proof/ClockNetwork.Reuse.reusable) therefore holds on every positive-weight sample.

### Shared diagrams have an implementation

Let each site write a tuple of symbols in one activation. The common arrows are automatically ranked. Its local table can mix the tuple components arbitrarily. [The physical records satisfy the unique equations](../../explainer/index.html#proof/ClockNetwork.Reuse.on_ring) and the score is one. This constructs a deterministic classical control interface in the model. The argument does not presume that arbitrary quantum channels across different preparations can be wired this way.

**Files** [ClockReuse.lean](ClockReuse.lean) · [ClockReuseLaw.lean](ClockReuseLaw.lean) · [ClockShared.lean](ClockShared.lean)

## 16. A measurable cost of assuming independent orders

Consider two labs with forward route probability $p$ and backward probability $r$. Independent diagrams for two trials give a forward route in the first and a backward route in the second with probability $pr$. Their union has a cycle. Consequently the all-trial OR score is at least $1+pr$. On the particle ring [the excess is at least $1/196$](../../explainer/index.html#proof/ClockNetwork.Reuse.excess_bound).

With $k$ independent trials the probability of missing a given direction is $(1-p)^k$ or $(1-r)^k$. A union bound gives [the lower bound](../../explainer/index.html#proof/ClockNetwork.Reuse.many_lower)

$$
 2-(1-p)^k-(1-r)^k
$$

on the score. It tends to two for positive $p,r$. More solutions are possible. This is a normalization score, not a probability of an event.

By contrast every coupling that normalizes this controller [excludes opposing routes](../../explainer/index.html#proof/ClockNetwork.Reuse.exclusion) across trials. Their indicator covariance is then $-pr$ for the corresponding marginals. On the six-site ring, two independently drawn diagrams give 9,216 ordered pairs. The [finite enumeration](../../explainer/index.html#check/time/check_clock_reuse) finds 3,654 cyclic unions. For this Boolean ring test the OR score is $2155/1536$. For shared diagrams it is one.

This is a concrete distinction between independent and shared order under the proposed interface. Two independently prepared networks remain valid states. The failure arises if one treats their record equations as a single reusable device open to all joint controls at each lab.

**Files** [ClockConflict.lean](ClockConflict.lean) · [ClockCorrelations.lean](ClockCorrelations.lean) · [check_clock_reuse.py](check_clock_reuse.py)

## 17. Build two hands without giving them a timetable

Reachability tests precedence. A clock also needs a reading that a second system can use. Return to the one-particle law and add two distinguishable mobile hands, each carrying its own spin. Neither is the data carrier of the earlier transmission test. They measure growth in opposite directions. Both start with the free particle and travel with it on blank hops.

On a write at the next site of one arm, swap the corresponding hand across the receipt edge. Apply its specified finite spin rotation only if it enters the new site. Pay a penalty for a hand on a blank site away from the particle. For each forward link with spin operation $U$ the contribution to the form is

$$
 \|v_{\mathrm{after}}-U v_{\mathrm{before}}\|^2 .
$$

Expanding this square supplies the reverse term as well. No position in the product basis is discarded. Transport is invertible. Peel back to blank. A wrongly placed hand must encounter a penalty there. With valid positions the hands lie at the tips of the arms, including the origin for an empty arm.

Write $L,R$ for the spin rotations and $w$ for the joint spin vector at blank. Rotations on different factors commute. Every interleaving gives [the same trajectory](../../explainer/index.html#proof/ClockNetwork.Hands.kernel),

$$
 v(a,b)=(L^a\otimes R^b)w .
$$

The blank hops require one common $w$ across origins. A local projector at a free particle with both hands present can select its ray. With that boundary choice the [kernel is one-dimensional](../../explainer/index.html#proof/ClockNetwork.Hands.pinned). The two species, the gates, the reference axes and this boundary state are supplied. No external sequence of ticks is supplied.

**Files** [ClockHands.lean](ClockHands.lean) · [ClockRotations.lean](ClockRotations.lean) · [ClockSpinForm.lean](ClockSpinForm.lean) · [ClockTips.lean](ClockTips.lean) · [ClockTrajectory.lean](ClockTrajectory.lean) · [ClockBoundary.lean](ClockBoundary.lean)

## 18. Which joint readings measure relative duration?

Read the two oriented distances from the particle to the hands. They equal the arm lengths $a,b$. Tracing the positions and rows at fixed readings leaves the pure spin ray $v(a,b)$. For $a,b\ge0$ with $a+b\le n-2$ the [joint mass](../../explainer/index.html#proof/ClockNetwork.Hands.joint) is $1/B_n$ except for $2/B_n$ at $(0,0)$. This includes both the free particle and a single occupied source. Exchanging the readings leaves their probabilities unchanged.

Let $d=a-b$ be the signed lag. For $|d|\le n-2$ its mass is

$$
 p_d=\frac{\lfloor (n-|d|)/2\rfloor + \mathbf{1}_{d=0}}{B_n}.
$$

This counts nonnegative solutions to $a=b+d$ under the arm constraint for $d\ge0$. Exchange gives negative lags.

### The matching criterion

Suppose $(L\otimes R)w=cw$ for a phase $c$. For $a=b+d$ the joint spin is $c^b(L^d\otimes I)w$. After ignoring the common advance the ray depends only on $d$. For negative lag the other hand advances.

Conversely let $n\ge4$. Even requiring the **average at lag zero** to equal the input pure state already forces matching. The lag-zero sum includes both $(0,0)$ and $(1,1)$ with positive weights. A positive sum with rank one forces each contributing vector to lie on the same ray. Lean proves the [equivalence](../../explainer/index.html#proof/ClockNetwork.Hands.matching_iff) directly by sums of squares.

For a pure product input, matching forces both factors to stay on their own rays. The [joint density matrix is then constant](../../explainer/index.html#proof/ClockNetwork.Hands.product_static) at every reading. Nontrivial pure matched motion therefore needs entanglement in this model. A lone varying correlator is a weaker requirement.

**Files** [ClockReadings.lean](ClockReadings.lean) · [ClockSpinLaw.lean](ClockSpinLaw.lean) · [ClockDurations.lean](ClockDurations.lean) · [ClockConditional.lean](ClockConditional.lean) · [ClockLag.lean](ClockLag.lean) · [ClockRelative.lean](ClockRelative.lean) · [ClockMatchingRule.lean](ClockMatchingRule.lean) · [ClockProductSpin.lean](ClockProductSpin.lean)

## 19. A fringe, an entanglement test and a hidden clock

Choose $L=R=\operatorname{diag}(1,z)$ with $|z|=1$. Prepare the joint input $(|10\rangle+|01\rangle)/\sqrt2$. At lag $d\ge0$ the normalized spin ray has amplitudes proportional to $z^d|10\rangle+|01\rangle$. Negative lags conjugate the relative phase.

Let $\rho_d$ include the probability of the lag. Its [complex fringe](../../explainer/index.html#proof/ClockNetwork.Hands.fringe_at) is

$$
 F_d=2(\rho_d)_{10,01}=p_d z^d .
$$

The magnitude $p_d$ exceeds the [separable ceiling](../../explainer/index.html#proof/ClockNetwork.Hands.split_bound) $p_d/2$ for a positive-mass lag. The ceiling follows by bounding the product of two local coherences and summing over the mixture. The product input $|+\rangle|+\rangle$ gives [the very same phase at half the amplitude](../../explainer/index.html#proof/ClockNetwork.Hands.half_fringe). Measuring just the phase could miss this difference.

### Ignore both readings

Sum all lag contributions, including the extra free branch. The fringe becomes

$$
 C_n(z)=\frac{1+\sum_{a+b\le n-2} z^a\bar z^b}{B_n}.
$$

Multiplying a column of the triangle by $z-1$ cancels its interior. The remaining edge terms yield

$$
 |(z-1) C_n(z)|\le (2+2n)/B_n.
$$

At any fixed nonidentity step the [unresolved fringe vanishes](../../explainer/index.html#proof/ClockNetwork.Hands.contrast_zero) as the ring grows, while each positive-mass resolved fringe still has unit normalized magnitude. On six sites at $z=-1$, the unresolved value is $1/4$. Failure to record lag can hide a precise relation.

**Files** [ClockFringe.lean](ClockFringe.lean) · [ClockVisibility.lean](ClockVisibility.lean) · [ClockUnresolved.lean](ClockUnresolved.lean) · [ClockContrast.lean](ClockContrast.lean)

## 20. A continuous limit and what a finite bin measures

Instead of keeping the phase step fixed, choose $z_n=\exp(i\omega/n)$. At $d/n\to u$ with $0\le u\le1$ the [scaled law](../../explainer/index.html#proof/ClockNetwork.Hands.scaled_fringe) is

$$
 np_d\longrightarrow 1-u,\qquad
 nF_d\longrightarrow (1-u)e^{i\omega u}.
$$

By exchange the corresponding signed density is $1-|u|$ on $[-1,1]$. A single lag in the interior has probability of order $1/n$. To avoid dividing by a rarer and rarer outcome, take a bin $i\le d<j\le n$ with $i<j$. Summing positive terms gives the [lower mass bound](../../explainer/index.html#proof/ClockNetwork.Hands.bin_lower)

$$
 p_{\mathrm{bin}}\ge (j-i)(n-j)/n^2 .
$$

If every $d/n$ in a positive-mass bin is within $\epsilon$ of $u$, its normalized complex fringe differs from $e^{i\omega u}$ by [at most $|\omega|\epsilon$](../../explainer/index.html#proof/ClockNetwork.Hands.bin_accuracy). Wide bins improve counts at the expense of phase resolution.

### If no lag is recorded

Reflect the triangular sum through its opposite diagonal to fill an $n$ by $n$ square. The two triangular contributions are equal by conjugation symmetry. With $S_n=\sum_{r=0}^{n-1}z^r$ and $D_n=\sum_{r=0}^{n-1}z^r\bar z^{n-1-r}$, the [exact identity](../../explainer/index.html#proof/ClockNetwork.Hands.sweep_identity) is

$$
 2B_n C_n(z)= |S_n|^2+2-D_n.
$$

Since $|D_n|\le n$ and $S_n/n\to(e^{i\omega}-1)/(i\omega)$ for the refined step at $\omega\ne0$, the [unresolved limit](../../explainer/index.html#proof/ClockNetwork.Hands.coarse_limit) is

$$
 \left|\frac{e^{i\omega}-1}{i\omega}\right|^2 .
$$

At zero frequency it is identically one. For $\omega=\pi$ the limit is $4/\pi^2$, while at $2\pi$ it vanishes. The refined coordinate is a dimensionless ratio of counts. The choice of the gate as a function of size supplies its physical scale.

**Files** [ClockSquare.lean](ClockSquare.lean) · [ClockRefinement.lean](ClockRefinement.lean) · [ClockDensity.lean](ClockDensity.lean) · [ClockBins.lean](ClockBins.lean) · [ClockBinError.lean](ClockBinError.lean)

## 21. Two different ways to lose the appearance of motion

**Change the comparison axes.** Supply a local counter. A source displays zero and each new row increments its parent's display modulo $q$. At the two tips the symbols equal $a\bmod q$ and $b\bmod q$. Undo the indicated number of spin steps at each hand. This reversible operation preserves all reading probabilities.

For $q\ge n$ it maps the **entire coherent vector** to the [idle-spin history](../../explainer/index.html#proof/ClockNetwork.Hands.reset). For the phase example $z^q=1$ [also suffices](../../explainer/index.html#proof/ClockNetwork.Hands.cyclic_reset). Even a single parity bit works at $z=-1$. If one also changes the measured observables by conjugation there is no physical disagreement. An experiment reporting a varying phase must say which axes stay fixed. The state identity does not assert equality of the entire Hamiltonian spectra.

**Lose coherence between history lengths.** Resolve a label that determines how many rows are occupied, then ignore its outcome. All spin matrices weighted by any function of the two readings are [unchanged](../../explainer/index.html#proof/ClockNetwork.Hands.same_data). Yet every normalized input after this resolution has [mean propagation plus defect energy at least one](../../explainer/index.html#proof/ClockNetwork.Hands.resolved_cost) in the specified units. Each invalid clock word pays a penalty. Each valid one touches at least one write or erase link that changes the count. On a component with one sharp count the amplitude at the other end of that link must vanish. Summing the disjoint contributions proves the bound.

The latter test needs a label that actually determines total occupancy. Lag alone does not. The [position and spin check](../../explainer/index.html#check/time/check_clock_hands) includes 3,375,000 raw position and record configurations at six sites, a single pinned mode and a count-dephasing cost of $2.625$ there. A further control lets two paths act by incompatible gates on a shared qubit. Going around the square in opposite orders then disagrees, and zero energy is lost. Independent hands avoided that problem by acting on separate spin factors.

**Files** [ClockCounter.lean](ClockCounter.lean) · [ClockAxes.lean](ClockAxes.lean) · [ClockCalibration.lean](ClockCalibration.lean) · [ClockPassage.lean](ClockPassage.lean) · [ClockIncoherent.lean](ClockIncoherent.lean) · [check_clock_hands.py](check_clock_hands.py)

## 22. Making a mobile origin from local frustration

So far one particle was imposed. Can the energy itself select one starting point while the basis is a full product? Keep the same clock rows and replace the particle position by one color $\sigma_i\in\mathbb Z/q$ on the bond before each site. Use exactly the same local preference everywhere,

$$
 \sigma_{i+1}=\sigma_i+1\pmod q.
$$

A failure of this preference at $i$ is called a wall. Cyclic summation shows [at least one wall is unavoidable](../../explainer/index.html#proof/ClockNetwork.Wall.unavoidable) if $q$ does not divide $n$. For $q=2$ this is the impossibility of alternating two colors around an odd ring. A single broken step is possible. Its position $t$ and the color $c$ just before it fix the entire coloring uniquely.

### The same rule for any number of walls

A site at a wall can activate with zero incoming receipts. Any other site requires exactly one. If $i,i+1$ are blank, $i$ broken and $i+1$ normal, a slide repairs $i$ by changing only the intervening color to $\sigma_i+1$. It breaks $i+1$. Include the inverse. No slide tests the total number of walls.

The unshifted Hamiltonian is the Laplacian on writes and slides, plus the number of walls and the number of sites failing local record tests. Its [energy is at least one](../../explainer/index.html#proof/ClockNetwork.Wall.nonnegative) when $q\nmid n$. Equality requires exactly one wall, legal records and equal amplitudes along links. In the valid blank configurations a forward slide sends $(t,c)$ to $(t+1,c+1)$.

For $q>1$ coprime to $n$, this single cycle visits all $nq$ blank configurations by the Chinese remainder property. Peeling writes connects every valid state to one of them. [The full product space now has a unique ground ray](../../explainer/index.html#proof/ClockNetwork.Wall.unique). Subtracting one from the Hamiltonian in the proofs merely moves the minimum to zero. There was no chosen defect, origin, ordered subspace or externally specified total charge.

The construction builds a directional color rule into the **spatial** bonds for general $q$. At $q=2$ it is symmetric under reversing the ring. No spatial color step by itself chooses a direction of time.

**Files** [ClockWall.lean](ClockWall.lean) · [ClockWallMotion.lean](ClockWallMotion.lean) · [ClockWallEnergy.lean](ClockWallEnergy.lean) · [ClockWallGround.lean](ClockWallGround.lean)

## 23. A six-site control that changes the answer

At a single wall each earlier particle diagram has precisely $q$ lifts, indexed by the color $c$. The uniform state on these lifts has the [same marginalized law](../../explainer/index.html#proof/ClockNetwork.Wall.law) as the particle model. Add the blank-site qubit fields. The same reasoning across programs gives a [unique joint ray](../../explainer/index.html#proof/ClockNetwork.Wall.unique_joint) when $q>1$ is coprime to $n$. Its measured setting and row statistics [agree exactly](../../explainer/index.html#proof/ClockNetwork.Wall.records_eq) with the previous formula.

Thus the all-trial probability for input one at $i$ and report one at $j$ is [at least $1/28$](../../explainer/index.html#proof/ClockNetwork.Wall.long_range). This is a theorem about a single local Hamiltonian with input qubits on an unrestricted basis. It concerns the relay table. [The stronger result in section 28](../../explainer/index.html#emergence/28) removes the coprimality restriction on the observable law for all frustrated rings. A different table below tests how much order is visible.

### Change only the compatibility of the colors

When $q\mid n$, the rule closes perfectly. The unshifted minimum is zero. At that energy every [ranked word is blank](../../explainer/index.html#proof/ClockNetwork.Wall.ranked_blank). A first occupied row would require zero predecessors yet there is no wall. With a single output symbol, the two fully directed cycles also satisfy all local rules. Nothing can be erased on a cycle. These are actual ground states.

For six sites with one output symbol, count the configurations at minimum energy and the dimension of the ground space separately.

| Colors | Energy | Words | Dimension |
|:---|---:|---:|---:|
| 2 | 0 | 6 | 6 |
| 4 | 1 | 384 | 2 |
| 5 | 1 | 480 | 1 |

For four colors the origin and its color visit only half the pairs under repeated simultaneous increments. [Section 31](../../explainer/index.html#emergence/31) proves the dimension for every frustrated size, including the model with internal qubits. The table gives an independent [finite calculation](../../explainer/index.html#check/time/check_clock_wall). It checks all colors and slides, then uses positivity to restrict the matrix to configurations with the fewest walls. At five colors this leaves 468,750 of 244,140,625 basis words to check explicitly. The three-site binary check includes all eight input strings.

**Preparation remains an assumption.** The dynamics preserve wall number. Starting in a sector with more defects cannot produce the single-wall ground by unitary evolution under this Hamiltonian alone. Energy minimization explains which sector wins, given a ground-state postulate. It cannot explain why an isolated universe occupies it.

**Files** [ClockWallLaw.lean](ClockWallLaw.lean) · [ClockWallProgram.lean](ClockWallProgram.lean) · [ClockWallStats.lean](ClockWallStats.lean) · [ClockCompatible.lean](ClockCompatible.lean) · [check_clock_wall.py](check_clock_wall.py)

## 24. A local memory test with no privileged source

Use the wall construction with fair independent input qubits at **every** site and the same table at each site. On a valid activation at $i$ write

$$
 y_i=p_i\oplus y_{\mathrm{parent}},
$$

where $p_i$ is the site's setting bit and the missing parent supplies zero. The raw Boolean rule XORs with the OR of all filled slots. A valid row has at most one parent. An occupied row holds its snapshot and output together, so it [recovers $p_i$](../../explainer/index.html#proof/ClockNetwork.Records.recover) exactly. Any later forward write preserves that earlier record. Reversing a write can erase it.

For a fixed pattern, map the full input string to the outputs at occupied sites and the unchanged settings at blank ones. Every input can be reconstructed by XOR with the parent in this diagram. This is a [permutation](../../explainer/index.html#proof/ClockNetwork.Records.one_to_one). Under independent fair inputs, any specified $m$ occupied rows therefore supply $m$ independent fair recovered bits. Their emitted bits [also have the fair product law](../../explainer/index.html#proof/ClockNetwork.Records.independent_bits).

### An intervention with a specified comparison

Toggle one setting while holding all others and the diagram fixed. At the changed site an occupied output toggles. The difference then propagates through each unique-parent link. [Precisely the descendants change](../../explainer/index.html#proof/ClockNetwork.Records.effect) among other emitted bits. [All earlier rows stay identical](../../explainer/index.html#proof/ClockNetwork.Records.past). Averaging over the common diagram law gives [the same $P_n(d)$](../../explainer/index.html#proof/ClockNetwork.Records.paired) as the relay experiment for any fixed background of the other settings.

This comparison uses **paired inputs on the same diagram**. Marginalizing over a fair unknown target input can completely hide that change. The new information belongs to the growing accessible record. The independent alternatives were already present in the state. The proof supplies neither creation of information from nothing nor thermodynamic irreversibility.

**Files** [ClockRecords.lean](ClockRecords.lean) · [ClockPerturb.lean](ClockPerturb.lean) · [ClockTruthTable.lean](ClockTruthTable.lean) · [ClockBits.lean](ClockBits.lean)

## 25. How much order survives hiding the clocks?

Give a reader **only** the known input string $p$ and the vector of outputs $y$, including which sites have no output. Hide every color, origin and receipt slot. Define a candidate explanation to be any valid history for these settings with the identical output vector. On each edge between occupied sites certify a direction if all candidates agree. This is a function of the visible data alone.

If $p_i\ne p_j$ then [a test using just the endpoints](../../explainer/index.html#proof/ClockNetwork.Records.direction) suffices. The direction is $i\to j$ exactly when $y_i\oplus y_j=p_j$. Equal settings require more care.

### Why remote arrows are easier

Suppose an actual edge at depth $k\ge1$ from the origin can be reversed. The new parent choice displaces the old one. Its predecessor must reverse too, and so on back to the actual origin. Every reversed edge requires equal endpoint settings because the same two outputs obey both equations. Consequently [all $k+1$ inputs on the segment agree](../../explainer/index.html#proof/ClockNetwork.Records.same_run). With fair independent inputs this has probability $2^{-k}$. This is an upper bound, since constant inputs need not suffice.

Summing the two geometric series over the finite arms gives [fewer than two disputed arrows in expectation](../../explainer/index.html#proof/ClockNetwork.Records.two_arrows) for **each** pattern. Conversely if there are at least two records, pick any child of the origin. When both settings are zero the origin can [move to that child](../../explainer/index.html#proof/ClockNetwork.Records.alternative), reversing the edge with every visible bit unchanged. Thus the expected disputed count is [at least $1/4$](../../explainer/index.html#proof/ClockNetwork.Records.irreducible) on such a pattern. Disputed counts are counts of uncertain edges. A probabilistic guess could still be right.

### A stronger negative control

Hide the settings as well. Move the origin to any occupied site, first using fictitious all-zero inputs to construct the new diagram. Then invert the input-output permutation for the desired outputs. This matches every old input string to an equally probable new one. [Every output statistic is identical](../../explainer/index.html#proof/ClockNetwork.Records.output_law) for any two origins on that same interval. Every occupied edge [has a possible reversal](../../explainer/index.html#proof/ClockNetwork.Records.reversed). The visible output bits alone cannot prove a single direction.

**Files** [ClockInference.lean](ClockInference.lean) · [ClockAmbiguity.lean](ClockAmbiguity.lean) · [ClockReroot.lean](ClockReroot.lean) · [ClockUnknown.lean](ClockUnknown.lean) · [ClockHidden.lean](ClockHidden.lean)

## 26. A density of recoverable events

Let $A$ be the number of occupied sites. There are $n$ blanks distinguished by origin and $nk$ histories of length $k$ for $1\le k<n$. The ground law, including the dormant branch, gives

$$
 \Pr(A=0)=1/B_n,\qquad \Pr(A=k)=k/B_n,
$$
$$
 \Pr(A\le k)=\frac{1+\binom{k+1}2}{B_n}
 \quad(0\le k<n).
$$

The [short-history probability](../../explainer/index.html#proof/ClockNetwork.Records.short) tends to zero at every fixed cutoff. Each active row can hold a new independent record. The expected count is $(2n-1)\binom n2/(3B_n)$. This uses a memory budget growing linearly with ring size. The fraction of occupied sites fluctuates. For example, the probability of occupying at most half tends to $1/4$.

A nonempty interval with $k$ occupied sites has $k-1$ arrows. Write $C$ for the number certified by visible settings and outputs and $U$ for those disputed. The [accounting identity](../../explainer/index.html#proof/ClockNetwork.Records.balance) on the full stationary ensemble gives

$$
 \mathbb E C+\mathbb E U
 =\frac{(2n-4)\binom n2}{3 B_n}.
$$

Here the [mean ambiguity bound](../../explainer/index.html#proof/ClockNetwork.Records.population_loss) is independent of size,

$$
 0\le\mathbb E U<2.
$$

[Dividing and taking the limit](../../explainer/index.html#proof/ClockNetwork.Records.certified_limit) proves

$$
 \lim_{n\to\infty}\frac{\mathbb E C}{n}=\frac23 .
$$

This is a limit of **means**. It does not say a typical sample has exactly two thirds of the sites active. The theorem covers the normalized flat wall state for any sequence with $q\nmid n$. For coprime parameters it is the unique joint ground state up to phase.

At six sites the [complete enumeration](../../explainer/index.html#check/time/check_clock_wall) covers $96\cdot64=6144$ cases. It gives $5/2$ written arrows on average, $479/256$ certified and $161/256$ disputed. The chance of certifying all existing arrows is $329/512$, including cases with no arrows.

**Files** [ClockCensus.lean](ClockCensus.lean) · [ClockPopulation.lean](ClockPopulation.lean) · [ClockDecoder.lean](ClockDecoder.lean) · [ClockYield.lean](ClockYield.lean)

## 27. What an observer can do with the inputs

A reader need not hope for an especially informative sample. Supply a **known spatial assignment** of setting bits. Use one bit per site. Start with one, then zero, then one, and alternate around the ring. At odd size the endpoints of the cut are both ones.

For $n\ge4$ a setting reveals **every occupied edge on every admissible pattern** if and only if the circular word contains neither `00` nor `111` as a consecutive substring. Here is the [complete criterion](../../explainer/index.html#proof/ClockNetwork.Records.universal_iff).

* With adjacent zeros, use a two-site interval. Either site can be first and both emit zero.
* With three consecutive ones, use that three-site interval. Starting from either end produces `101`. For $n=3$ a full three-site interval is unavailable, which is why the converse has a size restriction.
* Conversely, ambiguity requires equal endpoint settings. If zero pairs are forbidden, the pair must be ones. If triples are forbidden, the pair is isolated. A preceding edge that also reversed would extend the pair to a triple. Each candidate must therefore start from its own end of the pair. The two starts would require outputs `10` and `01`, contradicting identical visible data.

The [alternating construction](../../explainer/index.html#proof/ClockNetwork.Records.single_probe) works at every size from three onward. At six sites exactly five of the 64 assignments pass, the two alternating strings and the three rotations of `011011`. The chosen pattern supplies a spatial reference. It need not identify the actual source or the occupied interval in advance.

### With no designed assignment

Give each site $K$ independent fair input bits and use the **same** underlying arrows for every bit. Take the union of the arrows certified in the separate readings. All are correct. If some arrow is missed every time, then on that arm the first child of the actual source must have matched the source on every bit. This has probability $2^{-K}$ on either side. Hence [for every fixed pattern](../../explainer/index.html#proof/ClockNetwork.Records.repeated),

$$
 \Pr(\text{any written arrow missed})\le 2^{1-K}.
$$

Eight bits give failure at most $1/128$, independently of ring size. This is a product distribution of inputs on a common pattern. Independent draws of the entire clock network would violate that premise. The earlier [reuse test](../../explainer/index.html#emergence/15) explains why the distinction is consequential.

**Files** [ClockProbe.lean](ClockProbe.lean) · [ClockObstruction.lean](ClockObstruction.lean) · [ClockCriterion.lean](ClockCriterion.lean) · [ClockRepeat.lean](ClockRepeat.lean)

## 28. Do extra ground states change the records?

Consider the [six-site control](../../explainer/index.html#emergence/23) with four colors. The energy alone allows two independent ground waves and every superposition of them. Could they tell different stories about which clocks wrote? **Every ground state has the same record law**. This holds for all $n\ge3$ and $q\nmid n$, with arbitrary local tables and independent input fields.

The result also controls imperfect preparations. Let $E$ denote mean energy above the one-wall minimum, in units of the local terms in section 22. For a basis event $A$ on the inputs and rows, write $p_*$ for the prediction of the ideal one-particle experiment. With $B=1+\binom n2$ and $\lambda_n=4\sin^2(\pi/n)$, the [bound on the full basis](../../explainer/index.html#proof/ClockNetwork.Wall.accuracy) is

$$
 |p(A)-p_*(A)|^2\le R_n E,
$$

$$
 R_n=B\big(n+\max(1,\lambda_n^{-1})\big).
$$

The coefficient is **independent of $q$**. The reader may even know where the wall is when there is just one. Configurations with several walls may count as hits or misses. We keep every trial.

### A direct proof for basis measurements

For input string $p$, wall position $t$ and any row word $x$, group the amplitudes by the color $c$ before the wall. Replace this vector by its Euclidean length $v_p(t,x)$. Its square keeps the full probability after summing over colors. A configuration omitted by this transformation has at least two defects and pays [at least one excess unit](../../explainer/index.html#proof/ClockNetwork.Wall.extra).

Writing a row keeps the color. Sliding a wall permutes the colors. The difference of two lengths is bounded by the distance between the original vectors with that permutation. The same calculation at a blank input register replaces the two prescribed amplitudes by their absolute values. Their probabilities stay the same. Thus the projected one-particle energy $E_{\mathrm{part}}$ satisfies the [contraction inequality](../../explainer/index.html#proof/ClockNetwork.Wall.reduce_joint)

$$
 1-\|v\|^2+E_{\mathrm{part}}(v)\le E.
$$

The [arm and program estimates](../../explainer/index.html#proof/ClockNetwork.Circle.near_ray) put $v$ within squared distance $R_n E_{\mathrm{part}}$ of a multiple of the reference vector. The [two-outcome estimate with missing mass](../../explainer/index.html#proof/ClockNetwork.Readout.with_loss) charges $1-\|v\|^2$ once, regardless of how the omitted outcomes are counted. Since $R_n\ge1$, the displayed error bound follows. At zero energy [equality of the two laws](../../explainer/index.html#proof/ClockNetwork.Wall.visible_ground) is exact.

This proof forgets phases. A reader who can interfere two different stored words needs a stronger argument.

**Files** [ClockFiber.lean](ClockFiber.lean) · [ClockRadial.lean](ClockRadial.lean) · [ClockCover.lean](ClockCover.lean) · [ClockRadialEnergy.lean](ClockRadialEnergy.lean) · [ClockRadialField.lean](ClockRadialField.lean) · [ClockLeakage.lean](ClockLeakage.lean) · [ClockCloseness.lean](ClockCloseness.lean) · [ClockWallAccuracy.lean](ClockWallAccuracy.lean)

## 29. Keeping phase coherence in the comparison

Index a single-wall coloring by $r=(t,c)$. Write $r-1=(t-1,c-1)$ with the two entries reduced modulo $n$ and $q$ respectively. A [complete description of the links](../../explainer/index.html#proof/ClockNetwork.Wall.coordinates) has two cases.

* A write or erasure preserves $r$.
* A slide keeps the word fixed and changes both coordinates by a common unit step. The two sites have to be blank.

At each $r$, project the amplitudes on the **all-blank word** onto the specified product of input qubits. Call the resulting complex number $\beta_r$. For any proposed amplitudes $w_r$, form $\Psi(w)$ by putting $w_r$ times the input amplitude on each valid word for that input and position. Put zero elsewhere. Define

$$
 D(w)=\sum_r|w_r-w_{r-1}|^2.
$$

The following two facts will give different answers to questions about the records and about the whole state.

1. **An exact family.** $\|\Psi(w)\|^2=B\sum_r|w_r|^2$ and its [excess energy form equals $D(w)$](../../explainer/index.html#proof/ClockNetwork.Wall.history_energy), before normalization. No write, input projector or diagonal penalty contributes. A slide in a valid word is possible only at the all-blank word.
2. **An approximation for every state.** Let $u$ be the actual normalized wave and take $s\ge1$. Whenever $\sum_r|\beta_r-w_r|^2\le s D(\beta)$, the [comparison theorem](../../explainer/index.html#proof/ClockNetwork.Wall.fit) gives

$$
 \|u-\Psi(w)\|^2\le B(n+s)E.
$$

To see where the constant comes from, use a path of at most $n$ erasures to compare each valid amplitude to its own blank amplitude. At the blank word the input field controls the part perpendicular to the chosen product. Slides control $D(\beta)$ by Cauchy–Schwarz. The [separate charges](../../explainer/index.html#proof/ClockNetwork.Wall.joint_lower) also include the full norm on configurations with extra walls. Incorrect words in a one-wall configuration pay for themselves through failed local tests. Combine the two amplitude differences with

$$
 |a+b|^2\le (n+s)(|a|^2/n+|b|^2/s).
$$

There are $B$ copies per position and color for each input. This is the origin of the factor $B$. Neither comparison assumes that the actual wave was prepared in a chosen wall sector.

**Files** [ClockWallCoordinates.lean](ClockWallCoordinates.lean) · [ClockSheets.lean](ClockSheets.lean) · [ClockWallCycle.lean](ClockWallCycle.lean) · [ClockWallSplit.lean](ClockWallSplit.lean) · [ClockWallBudget.lean](ClockWallBudget.lean) · [ClockWallFit.lean](ClockWallFit.lean) · [ClockWallModes.lean](ClockWallModes.lean) · [ClockWallProfile.lean](ClockWallProfile.lean)

## 30. Can interference reveal the hidden state?

Allow a joint quantum measurement on all the program bits and all the rows. At a fixed coloring this means a complex linear isometry, possibly into a larger output space, followed by a yes or no test on its output coordinates. It can superpose different inputs and records. On a single-wall coloring the measurement may use the position $t$ as a **classical** label but must ignore $c$. On other colorings it is unrestricted within each fixed coloring.

**Even this reader gets the same probability in every ground state.** The [same bound $R_n E$](../../explainer/index.html#proof/ClockNetwork.Wall.coherent) applies to squared error for every such measurement. It extends to [finite mixtures](../../explainer/index.html#proof/ClockNetwork.Wall.mixture) with mean excess energy. A probe that can interfere different bond colorings falls outside this statement.

### Retain only the hidden direction

At fixed $t$ let $b_t$ be the length of the vector of amplitudes $\beta_{t,c}$ over $c$. Choose a unit vector $d_t$ in that direction, with arbitrary direction if the length is zero. Relative to the mean length $\bar b$, choose

$$
 w_{t,c}=\bar b\,d_t(c).
$$

A slide permutes the colors, so the gradient of the lengths around the $n$ sites costs at most $D(\beta)$. The cycle inequality in [section 12](../../explainer/index.html#emergence/12) now gives

$$
 \sum_r|\beta_r-w_r|^2
   =\sum_t|b_t-\bar b|^2\le D(\beta)/\lambda_n.
$$

Apply section 29 with $s=\max(1,1/\lambda_n)$. At each $t$ the comparison state [factors into a unit color vector and the complete reference wave](../../explainer/index.html#proof/ClockNetwork.Wall.embed_observable), up to one common scale. Tracing out that vector leaves every visible interference term intact. The isometry preserves distances and the two-outcome comparison gives the bound.

The argument needs a short cycle of **lengths**. It places no cost on changing a unit direction simply because it differs from a preferred color wave. This is why a small full energy gap need not spoil the visible readout.

**Files** [ClockDirections.lean](ClockDirections.lean) · [ClockWallIsometry.lean](ClockWallIsometry.lean) · [ClockWallEmbedding.lean](ClockWallEmbedding.lean) · [ClockWallCoherence.lean](ClockWallCoherence.lean) · [ClockWallLimit.lean](ClockWallLimit.lean)

## 31. How many stationary alternatives are there?

Return to the **whole** product space, including all bond colors. Let

$$
 g=\gcd(n,q),\qquad L=\operatorname{lcm}(n,q).
$$

The simultaneous step preserves $c-t\bmod g$. It returns to the same pair after exactly $L$ slides. A [bijection](../../explainer/index.html#proof/ClockNetwork.Wall.one_to_one) puts the pairs on $g$ disjoint cycles. Label the cycles by $a=0,\ldots,g-1$. The $k$th pair on cycle $a$ is $(k\bmod n,(k+a)\bmod q)$ for $0\le k<L$.

At zero excess energy, the only allowed spatial amplitudes are constant along each cycle. Conversely every such choice gives a zero of the joint energy, including arbitrary superpositions. More precisely, [every ground wave](../../explainer/index.html#proof/ClockNetwork.Wall.all_ground) is $\Psi(w)$ for a unique vector of $g$ complex amplitudes with $w_{t,c}=w_{c-t\bmod g}$. Thus the [complex dimension is exactly $g$](../../explainer/index.html#proof/ClockNetwork.Wall.dimension). This includes the two modes at six sites and four colors.

### Separate the ground space from the rest

Let $\Delta$ be the infimum of the energy quotient on nonzero waves orthogonal to **every** ground wave. Write $\lambda_L=4\sin^2(\pi/L)$. For $q\nmid n$, $L\ge2n$. The [two-sided estimate](../../explainer/index.html#proof/ClockNetwork.Wall.estimates) is

$$
 \frac{\lambda_L}{B(1+n\lambda_L)}
 \le \Delta\le\frac{\lambda_L}{B}.
$$

For the lower bound use the mean of $\beta$ separately on each cycle. The cycle inequality gives the premise in section 29 with $s=1/\lambda_L\ge1$. A wave orthogonal to the entire kernel is at least as close to zero as to any such comparison. The first harmonic on every cycle gives the upper bound.

Since $L\ge n$, $n\lambda_L$ tends to zero as $n$ grows. Also $B/n^2\to1/2$ and $L^2\lambda_L\to4\pi^2$. The resulting [limit](../../explainer/index.html#proof/ClockNetwork.Wall.gap_limit) allows $q$ and all the tables and input fields to vary with size,

$$
 n^2 L^2\Delta\longrightarrow8\pi^2.
$$

For coprime sizes and colors the leading scale is $8\pi^2/(q^2 n^4)$. For example $q=n+1$ makes the full gap of order $n^{-6}$. Growing $q$ also enlarges the bond Hilbert space. For bounded local dimension one can hold $q=2$ on odd rings.

**Files** [ClockWallOrbits.lean](ClockWallOrbits.lean) · [ClockWallVariance.lean](ClockWallVariance.lean) · [ClockWallDimension.lean](ClockWallDimension.lean) · [ClockWallNormal.lean](ClockWallNormal.lean) · [ClockWallHarmonic.lean](ClockWallHarmonic.lean) · [ClockWallGap.lean](ClockWallGap.lean)

## 32. A perfect readout can miss an orthogonal state

The [hidden phase experiment](../../explainer/index.html#time?lab=hidden) compares three normalized states on the same ring. The distinction between a probability distribution and an energy eigenstate matters even when all visible quantum measurements are available.

* **Uniform ground wave.** All $nq$ pairs of position and color have equal amplitude. In the fair relay test, the joint probability of input one and a one at the opposite site is $1/24$ on six sites.
* **Phase winding.** On each cycle of section 31 multiply the amplitudes by $\exp(2\pi i k/L)$. The phase completes one turn along each cycle. The sum of these phases is zero. This normalized wave is [orthogonal to every ground state](../../explainer/index.html#proof/ClockNetwork.Wall.invisible_normal). Its [energy above the minimum](../../explainer/index.html#proof/ClockNetwork.Wall.invisible_cost) is $\lambda_L/B$. Its [visible probabilities](../../explainer/index.html#proof/ClockNetwork.Wall.invisible_readout) agree with the reference for every measurement of section 30. It is a trial vector. The proof does not assert stationarity for it.
* **Triangular tilt.** Change the magnitudes instead, making amplitudes proportional to the shorter distance from the input site to the wall. This changes the remote record. The next section computes the effect.

### An independent matrix check

Build the single-wall block from all local rows, using a unit graph Laplacian, diagonal failures and input-flip weights $1/2$ for fair qubits. Check that the valid-word subspace is invariant before diagonalizing it. Every omitted word already pays at least one unit. The first positive eigenvalue in the block is smaller than one.

| Six sites, one output symbol | Four colors | Five colors |
|:---|---:|---:|
| Cycle length | 12 | 30 |
| Ground dimension | 2 | 1 |
| Lower bound | 0.006422 | 0.002164 |
| Measured matrix gap | 0.011890 | 0.002564 |
| Winding energy | 0.016747 | 0.002732 |

The [numerical check](../../explainer/index.html#check/time/check_clock_wall) traces colors at each position. The reduced matrix for each ground mode equals that for the winding trial. The partial traces of cross terms between different ground modes vanish. A complex superposition gives the same answer. The separate three-site check includes binary records and all program qubits.

These facts demonstrate a limit on certification. Passing every test on the accessible records can coexist with zero projection onto the ground space.

**Files** [ClockWallInvisible.lean](ClockWallInvisible.lean)

## 33. Two energy scales for one clock experiment

Return to an even frustrated ring $n=2m$. The sender and the opposite receiver use the relay table of section 10 with fair internal input qubits. Keep only the ordinary joint event

$$
 A=\{\text{input at }i=1,\ \text{output at }j=1\}.
$$

A blank output is a miss. No trial is selected by wall position, program or arm length.

The [lifting identity](../../explainer/index.html#proof/ClockNetwork.Wall.uniform_energy) transfers any spatial deformation independent of color to the full product model at the one-particle energy cost. For the triangular profile of [section 14](../../explainer/index.html#emergence/14), normalize by the square root of its total mass. Its [excess energy](../../explainer/index.html#proof/ClockNetwork.Wall.ramp_price) is

$$
 E_{\mathrm{tilt}}=\frac{6}{B(2m^2+1)}.
$$

The input-one branch contributes half of the earlier relay calculation. Thus [the loss in joint probability](../../explainer/index.html#proof/ClockNetwork.Wall.ramp_loss) is at least $1/40$ already at finite size. Six sites give $E_{\mathrm{tilt}}=3/152$ and a joint hit rate of $1/304$. The [ground](../../explainer/index.html#proof/ClockNetwork.Wall.opposite_ground) and [tilted](../../explainer/index.html#proof/ClockNetwork.Wall.opposite_tilt) limits on the same sequence are

$$
 p_*(A)\to\frac1{24},\qquad p_{\mathrm{tilt}}(A)\to\frac1{80}.
$$

The [scaled cost](../../explainer/index.html#proof/ClockNetwork.Wall.scaled_price) satisfies $n^4E_{\mathrm{tilt}}\to24$. On the other hand, $R_n/n^4\to 1/(8\pi^2)$. Thus $E=o(n^{-4})$ [forces vanishing error](../../explainer/index.html#proof/ClockNetwork.Wall.accuracy_limit) for every visible test of section 30. The tilt proves that an $O(n^{-4})$ guarantee alone cannot suffice in general.

**What this settles.** Visible clock records have a sharp worst-case preparation scale, independent of how many colors are hidden. The energy needed to ensure overlap with the entire ground subspace can be parametrically smaller. This quantifies the preparation assumption. A stationary equation by itself gives no reason to satisfy it.

**Files** [ClockWallUniform.lean](ClockWallUniform.lean) · [ClockWallTilt.lean](ClockWallTilt.lean) · [ClockWallThreshold.lean](ClockWallThreshold.lean)

## 34. Can a measurement tell whether the order itself is coherent?

A written arrow can tell us which of two events came first. A classical table can store that answer. Finding quantum correlations in the bits carried along the arrow would still leave the order in doubt. Can we distinguish a classical lottery over directions from a coherent superposition of the directions?

**Two six-site experiments give different answers.** In both, use four colors on a ring of six sites. The local color rule is frustrated, since four does not divide six. Start in a normalized ground state, supply measurement settings independently and score every trial. The [Bell test](../../explainer/index.html#emergence/37) compares two binary readouts at each of two labs. A common classical table of local answers can score at most 2.

| What the labs can measure | Original score | After copying all arrows to an unread environment |
|---|---:|---:|
| A bit and its copy at two adjacent sites | 2.04918 | 2.04918 |
| Clock rows and colors on alternating sites, with no bit to transmit | 2.12132 | 1.23744 |

The settings here are the best axes within the specified [bit test](../../explainer/index.html#emergence/39), and equal axes for the [order test](../../explainer/index.html#emergence/43). The two experiments use different local alphabets and lab access. [Lean instantiates both preparations](../../explainer/index.html#proof/ClockNetwork.Six.both_violate). The [interactive comparison](../../explainer/index.html#time?lab=bell) lets you change the amount of dephasing.

### What does this establish?

In the second experiment the only nonzero interference terms connect two records with **exactly one arrow reversed**. The state can therefore carry coherence between incompatible answers to “which endpoint was first?” even though every individual basis diagram is acyclic. The interpretation uses the specified clock basis, the measurement operators and the local Hamiltonian. A Bell score alone does not identify what an unknown apparatus encoded.

This is a statement about correlations in a stationary state. The measurement requires joint control of all even sites by one observer and all odd sites by another. The theorem does not place two laboratories in spacelike separated regions of a ring, demonstrate the indefinite causal order of laboratory operations, or derive a preferred future. The [four-pair readout cost](../../explainer/index.html#ring/21) concerns a different state, task and resource accounting.

**Files** [ClockSix.lean](ClockSix.lean)

## 35. A clock with only one blank symbol

First remove a possible source of circular reasoning. In the programmed model each blank site already has an input register. Could the apparent arrival of a new bit simply reveal that register? Remove the register from the physical alphabet and keep the bond colors. At each site use one blank and 18 occupied possibilities. Each occupied clock holds two incoming slots, each missing, zero or one, and one outgoing bit. This includes faulty symbols with two parents.

For an occupied row $x_i$, let $d_i$ indicate that some slot contains one. With the parity rule its compatible input is [uniquely determined](../../explainer/index.html#proof/ClockNetwork.Fresh.valid_iff) by

$$
 b_i(x)=\mathrm{out}_i(x)\oplus d_i(x).
$$

Fix local coefficients $h_i(0),h_i(1)$ with squared moduli summing to one. They specify the interaction. At a blank clock the write couples to two alternative rows, both with the actual incoming snapshot. The row for alternative $b$ emits $b\oplus d_i$. The guard requires no references to the blank and the same number of parents as in [section 22](../../explainer/index.html#emergence/22). The contribution for an allowed write from $x$ to its two possible results $y_b$ is

$$
 \sum_{b=0,1}|u(y_b)-h_i(b)u(x)|^2 .
$$

Here and below $x,y$ can include unchanged colors. This is a Hermitian coupling. The reverse transition erases that row. A wall slide still costs the squared amplitude difference. The diagonal penalties count walls above one and failed local tests, with the output test evaluated at the inferred bit.

### Why the smaller operator is exact

For the proof, temporarily attach an auxiliary bit at each site. At a blank use the unit vector $h_i$. At an occupied site use the basis vector for $b_i(x)$. All color and row symbols are untouched. In coordinates the auxiliary amplitude $K_x(p)$ is a product of local factors

$$
 K_i(p_i;x)=
 \begin{cases}
 h_i(p_i)&\text{blank},\\
 [p_i=b_i(x)]&\text{occupied}.
 \end{cases}
$$

The map $u(x)\mapsto K_x(p)u(x)$ [preserves squared norm](../../explainer/index.html#proof/ClockNetwork.Fresh.isometry), including on inconsistent words. Blank field terms vanish. For a write, both endpoints share all spectator factors. Their total squared weight is one. Only $p_i=b_i(y)$ can contribute at the occupied endpoint, giving [one summand above](../../explainer/index.html#proof/ClockNetwork.Fresh.branch). For a slide the entire factor agrees. For a diagonal test, an incompatible input gets zero amplitude. Summing over all transitions proves the [full quadratic-form identity](../../explainer/index.html#proof/ClockNetwork.Fresh.physical).

There is no addressable prior bit in the blank symbol. The two amplitudes are supplied by the Hamiltonian. Nothing in this construction requires irreversible information creation or a clock ticking in an external time.

**Files** [ClockCoins.lean](ClockCoins.lean) · [ClockBlank.lean](ClockBlank.lean) · [ClockMint.lean](ClockMint.lean) · [ClockOptions.lean](ClockOptions.lean) · [ClockBranch.lean](ClockBranch.lean) · [ClockLocalForm.lean](ClockLocalForm.lean)

## 36. Which amplitudes survive the removal of the input layer?

Write $\sigma$ for a coloring, $x$ for the rows and $(t,c)$ for the unique wall and its incoming color. A configuration is allowed when there is exactly one wall and the rows pass all tests using their inferred inputs. For any spatial amplitude $w$ define

$$
 u_w(\sigma,x)=w(t,c)
 \prod_{i\ \mathrm{occupied}}h_i(b_i(x))
$$

on allowed configurations, with zero elsewhere. Each missing site contributes one. A blank ring carries $w(t,c)$.

Attaching the auxiliary vectors gives [exactly the earlier profile](../../explainer/index.html#proof/ClockNetwork.Fresh.image) with the same $w$. The ground states of the larger model are all profiles of this kind. Thus the isometry misses no ground direction. On a frustrated ring, $q\nmid n$, the [whole kernel](../../explainer/index.html#proof/ClockNetwork.Fresh.ground_iff) consists of the $u_w$ with $w$ constant on each simultaneous position and color cycle. Its [complex dimension](../../explainer/index.html#proof/ClockNetwork.Fresh.dimension) is $\gcd(n,q)$.

### What a measurement sees

For each fixed position, any unit color vector gives the same statistical weight to that position after the common normalization. Every [row event](../../explainer/index.html#proof/ClockNetwork.Fresh.ideal_law) then has the law obtained by averaging the one-particle experiment over independent inputs with probabilities $|h_i(b)|^2$. All settings at blank sites have been summed out.

Let $E$ be excess energy and $B=1+\binom n2$. With $R_n$ from [section 28](../../explainer/index.html#emergence/28), every normalized preparation lies within [squared distance](../../explainer/index.html#proof/ClockNetwork.Fresh.approximation) $R_n E$ of some scalar multiple of one of these reference profiles. The color vector can vary with position. This is enough for the local Bell estimate below.

For the spectral gap $\Delta$, the isometry preserves orthogonality to the full ground space. It also retains the [phase winding trial](../../explainer/index.html#emergence/32). The same lower and upper estimates therefore squeeze the [leading gap](../../explainer/index.html#proof/ClockNetwork.Fresh.leading) to

$$
 n^2\mathrm{lcm}(n,q)^2\Delta\ \longrightarrow\ 8\pi^2 .
$$

The asymptotic is along frustrated rings, even if the color count grows.

**Files** [ClockProjected.lean](ClockProjected.lean) · [ClockFreeLaw.lean](ClockFreeLaw.lean) · [ClockFreeGap.lean](ClockFreeGap.lean)

## 37. How the Bell score is computed

Each of two observers chooses setting 0 or 1. Each returns $+1$ or $-1$. Write $E_{ij}$ for the average product at a pair of settings. The Clauser, Horne, Shimony and Holt (CHSH) expression is

$$
 S=E_{00}+E_{01}+E_{10}-E_{11}.
$$

A classical source can distribute an arbitrary shared label. For each fixed label the two answer tables give numbers $a_0,a_1,b_0,b_1$ in $\{-1,1\}$. Exactly one of $b_0+b_1$ and $b_0-b_1$ vanishes. Thus $a_0(b_0+b_1)+a_1(b_0-b_1)$ is always $+2$ or $-2$. [Averaging](../../explainer/index.html#proof/ClockNetwork.Bell.classical) keeps $|S|\le2$. Independent local randomness can be included in the label. This bound uses the same source distribution for all settings and excludes communication about the settings between labs.

### Quantum measurements

For a self-adjoint operator $A$ with $A^2=I$, the two outcome vectors are $(u+Au)/2$ and $(u-Au)/2$. They are orthogonal and their squared norms add to the squared norm of $u$. The operators at different labs commute. Lean [checks the joint probabilities](../../explainer/index.html#proof/ClockNetwork.Bell.correlation) from the four pairs of projectors. Agreement probability minus disagreement probability equals the real part of $\langle u,ABu\rangle$.

Both experiments use [local blocks](../../explainer/index.html#proof/ClockNetwork.Bell.Block.square) of the form

$$
 (Au)_x=a_x u_x+b_x u_{\pi(x)},\qquad \pi^2=I.
$$

The real coefficients obey $a_x^2+b_x^2=1$, $b_{\pi(x)}=b_x$ and $b_x(a_x+a_{\pi(x)})=0$. These rules cover two-by-two reflections and fixed outputs. The [independence check](../../explainer/index.html#proof/ClockNetwork.Bell.together) requires the two permutations to commute and each to preserve the other lab’s coefficients.

For normalized vectors $u,v$ and any complex $\alpha$, the [score stability estimate](../../explainer/index.html#proof/ClockNetwork.Bell.continuity) reads

$$
 |S(u)-S(v)|^2\le64\|u-\alpha v\|^2 .
$$

One common preparation supplies the four settings on separate runs. A coherent test generally disturbs the record. It does not reveal the answer to an incompatible reading on that same run.

**Files** [ClockReflection.lean](ClockReflection.lean) · [ClockBorn.lean](ClockBorn.lean) · [ClockBlocks.lean](ClockBlocks.lean) · [ClockCHSH.lean](ClockCHSH.lean)

## 38. A bit and the neighbor who kept a copy

Set the two write amplitudes to $1/\sqrt2$. Pick consecutive sites $C,A,B$ clockwise. The observers control **only** $A$ and $B$. Site $C$ performs no measurement. At a filled bit, $Z$ gives $+1$ for zero and $-1$ for one. The $X$ measurement exchanges the two labels in the amplitude vector.

* At $A$, setting 0 applies $X$ to its output if it holds a receipt from $C$. Otherwise return $+1$. Setting 1 reads $Z$ on its output, with $+1$ on a blank.
* At $B$, if there is a copy of $A$, the measurements on that slot are $cX+sZ$ and $cX-sZ$ with $c^2+s^2=1$. With no copy, return $+1$ on either setting.

The receipt test uses only the **presence** of a slot. Both [measurements are local](../../explainer/index.html#proof/ClockNetwork.Fresh.separate) even on faulty rows. Expand $S/2$ into its contributions at each configuration. The diagonal $ZZ$ term equals one whenever $B$ has the copy. The interference terms require comparing the amplitudes before and after a change of labels.

| Observed rows | In $S/2$ | Why |
|---|---:|---|
| $B$ has no copy | $1$ | Either $A$ returns a constant or its bit can be flipped freely. |
| $B$ has a copy, $A$ has no parent at $C$ | $s$ | A flip of the copy alone is inconsistent. |
| $C\to A\to B$ | $c+s$ | A paired flip preserves all other records. |

For the last line, $C$ is already earlier than $A$, so $B$ is [the only possible reader](../../explainer/index.html#proof/ClockNetwork.Fresh.only_child) of $A$. Flipping $A$ and the slot at $B$ together keeps their values equal. The inferred choices change, but the active set, every orientation and all colors stay fixed. The two amplitudes are [exactly equal](../../explainer/index.html#proof/ClockNetwork.Fresh.coupled). In the first line, if $A$ read $C$ and $B$ holds no copy, the same argument leaves $A$ with no readers at all.

The table summarizes an operator calculation on the original state. Its [four correlations](../../explainer/index.html#proof/ClockNetwork.Fresh.half_operator) include every trial. The labs do not exchange flags to pick a subset.

**Files** [ClockLatch.lean](ClockLatch.lean) · [ClockToggle.lean](ClockToggle.lean) · [ClockPayloadAxes.lean](ClockPayloadAxes.lean) · [ClockSumRule.lean](ClockSumRule.lean) · [ClockPairFringe.lean](ClockPairFringe.lean)

## 39. An adjacent pair violates the bound at every size from four

In this section write $B_n=1+\binom n2$ for the number of arm pairs and the all-blank option at a fixed position. A clockwise transfer to the next site occupies [one step of the chosen route](../../explainer/index.html#proof/ClockNetwork.Fresh.one_receipt). The two consecutive arrows occupy [two steps](../../explainer/index.html#proof/ClockNetwork.Fresh.two_receipts). The counts from [section 9](../../explainer/index.html#emergence/9) give

$$
 p=\Pr(A\to B)=\frac{\binom n3}{nB_n},
$$

$$
 r=\Pr(C\to A\to B)=\frac{\binom{n-1}3}{nB_n}.
$$

Weight the three lines of the previous table by $1-p,p-r,r$. Every normalized ground state has the [same score](../../explainer/index.html#proof/ClockNetwork.Fresh.score_ground),

$$
 S=2(1-p+cr+sp).
$$

Choose $(c,s)$ parallel to $(r,p)$. The [maximum within these settings](../../explainer/index.html#proof/ClockNetwork.Fresh.best_in_family) and its large-size limit are

$$
 S_* = 2(1-p+\sqrt{p^2+r^2}),
$$

$$
 S_*\longrightarrow 2+\frac{2(\sqrt2-1)}3 .
$$

At three sites $r=0$. From four sites onward $r>0$ gives [strict violation](../../explainer/index.html#proof/ClockNetwork.Fresh.violation). Six sites give $p=5/24$ and $r=5/48$, so the excess is [exactly](../../explainer/index.html#proof/ClockNetwork.Fresh.six) $5(\sqrt5-2)/24$.

For a normalized state of excess energy $E$ the [squared score error](../../explainer/index.html#proof/ClockNetwork.Fresh.robust) is at most $64R_n E$. Along any sequence of frustrated rings, $n^4 E\to0$ therefore suffices for the [same limit](../../explainer/index.html#proof/ClockNetwork.Fresh.robust_limit), about **2.27614**. No global ground-state fidelity or fixed number of colors enters the conclusion.

**Files** [ClockReceivers.lean](ClockReceivers.lean) · [ClockReadoutBell.lean](ClockReadoutBell.lean) · [ClockPeak.lean](ClockPeak.lean) · [ClockBellLimit.lean](ClockBellLimit.lean)

## 40. Which information can leak without changing the score?

An environment can keep a copy of a label $D(z)$ of every basis configuration $z$. Ignoring it leaves blocks $u_d(z)=u(z)$ when $D(z)=d$ and zero otherwise. Sum the scores of these unnormalized vectors. A matrix element connecting $z$ to $y$ survives precisely when $D(z)=D(y)$.

**Copy the structure.** Let $D$ contain the colors, the blank sites and every arrow. The two bit flips in [section 38](../../explainer/index.html#emergence/38) preserve all these entries. The [entire score survives](../../explainer/index.html#proof/ClockNetwork.Fresh.preserved), even for states with faulty records. In particular, this violation can coexist with a classical distribution over all the arrow diagrams.

**Copy the values as well.** Let $D(z)=z$. The interference from the three-site chain is lost. There is a second loss of probability $p-r$ in the half-score. When $C$ wrote to $A$ and $B$ has no copy, the isolated $X$ term at $A$ also disappears. The [diagonal calculation](../../explainer/index.html#proof/ClockNetwork.Fresh.dephased) includes this term.

For an untouched fraction $b\in[0,1]$ and a fully dephased fraction $1-b$, the [result](../../explainer/index.html#proof/ClockNetwork.Fresh.mixed) is

$$
 \frac{S_b}2=1-p-(1-b)(p-r)+cbr+sp.
$$

Keeping the original axes at six sites gives $S_0\simeq1.74768$ and requires $b>0.83688\ldots$ for violation. If the labs can [retune](../../explainer/index.html#proof/ClockNetwork.Fresh.best_noise), they align $(c,s)$ with $(br,p)$. At six sites the exact condition becomes [$b>5/6$](../../explainer/index.html#proof/ClockNetwork.Fresh.six_noise). The [limiting score](../../explainer/index.html#proof/ClockNetwork.Fresh.adjusted_limit) with retuning is $2(2+\sqrt{1+b^2})/3$, greater than two for every fixed positive $b$.

The [numerical check](../../explainer/index.html#check/time/check_clock_bell) keeps all 19 local symbols, groups amplitudes by the untouched environment and contracts the two-site matrices. Its visibility column uses the original axes.

**Files** [ClockPayloadErase.lean](ClockPayloadErase.lean) · [ClockPayloadNoise.lean](ClockPayloadNoise.lean) · [check_clock_bell.py](check_clock_bell.py)

## 41. An order experiment with no data bit

Take the [frustrated color model](../../explainer/index.html#emergence/22) with an even number $n\ge4$ of sites and $q\nmid n$. Give a written value just **one** possible label. Each site can be blank, a root with no receipt, a reader of its previous neighbor, a reader of its next neighbor, or a reader of both. The last option is faulty and remains in the local basis. Neither a program nor a payload bit is available.

Lab $A$ owns all even sites and lab $B$ all odd sites. Each lab owns the incoming color at each of its sites. The [alternating assignment](../../explainer/index.html#proof/ClockNetwork.OrderBell.other) pairs site 0 with 1, site 2 with 3, and so on. The two labs have independent settings. Within each lab, coherent operations on all the owned sites are allowed. Lab $B$ also has a private two-level system initialized to zero.

### One sign measurement and one exchange per lab

For a basis configuration, let $r_A,r_B$ count the roots in each lab, and let $h$ be the private bit. Use the diagonal signs

$$
 Z_A=-(-1)^{r_A},\qquad Z_B=(-1)^{r_B+h}.
$$

The other measurement $X$ permutes basis configurations. Each lab can find the site to change from its own records alone.

| Rule | Lab $A$ | Lab $B$ |
|---|---|---|
| Which sites qualify? | A root or a reader of the next site | A root or a reader of the previous site |
| Mark a qualified site if… | Two steps ahead fails to qualify | Two steps behind fails to qualify |
| Exactly one mark | Toggle the receipt from the next site | Toggle the receipt from the previous site and adjust the color |
| No mark or several | Leave the configuration alone | Toggle the private bit |

At $B$, removing the receipt adds $n$ modulo $q$ to the incoming color. Installing it subtracts $n$. The [marks stay fixed](../../explainer/index.html#proof/ClockNetwork.OrderBell.same_mark) under each lab's toggle. The color changes undo one another. Each [permutation squares to the identity](../../explainer/index.html#proof/ClockNetwork.OrderBell.flip_twice) on the entire basis.

At $B$ the sign [always changes](../../explainer/index.html#proof/ClockNetwork.OrderBell.anti) under the permutation. A unique toggle changes the root count by one. The private bit handles all other inputs, including the all-blank state. Hence $Z_B X_B=-X_B Z_B$, so both $cZ_B\pm sX_B$ square to the identity when $c^2+s^2=1$. The two lab actions [commute](../../explainer/index.html#proof/ClockNetwork.OrderBell.commute) since neither needs or changes the other lab's registers.

**Files** [ClockBipartition.lean](ClockBipartition.lean) · [ClockLocator.lean](ClockLocator.lean) · [ClockHinge.lean](ClockHinge.lean) · [ClockOrderLab.lean](ClockOrderLab.lean) · [ClockOrderParity.lean](ClockOrderParity.lean) · [ClockOrderLocal.lean](ClockOrderLocal.lean)

## 42. An exchange reverses a single arrow

Measure $Z_A$ or $X_A$ at the first lab, and $cZ_B+sX_B$ or $cZ_B-sX_B$ at the second. Write $Z=\langle Z_A Z_B\rangle$ and $X=\langle X_A X_B\rangle$. The [four correlations reduce](../../explainer/index.html#proof/ClockNetwork.OrderBell.score) to $S=2(cZ+sX)$. In $X$, multiply each conjugate amplitude by the amplitude after both exchanges and sum the real parts.

Consider a valid nonempty record. Its only root $t$ is the site at the wall. The two occupied arms grow away from it. A root is always marked. The only possible other mark is at the site paired to it. To see why, follow an arm of readers of the next site. If a reader is two or more steps away from the root, looking two steps toward it finds either another such reader or the root. That site still qualifies, so this reader fails the mark test. The same argument in reverse handles the other arm. [Lean checks the endpoints](../../explainer/index.html#proof/ClockNetwork.OrderBell.partner_marks), including a gap of just one blank.

### When both ends are occupied

Consider the pair $(0,1)$ with root 0. Here is what the operator does to a configuration with incoming color $a$ at site 1.

| Register | Before | After |
|---|---|---|
| Site 0 | Root | Reads 1 |
| Site 1 | Reads 0 | Root |
| Color at 1 | $a$ | $a+n\bmod q$ |
| Every other register | Unchanged | Unchanged |

The new configuration has the same active sites, a [valid order rooted at 1](../../explainer/index.html#proof/ClockNetwork.OrderBell.reroot), and the wall one step farther along the ring. The simultaneous [exchange](../../explainer/index.html#proof/ClockNetwork.OrderBell.exchange) acts in reverse for the opposite orientation. For example, the path $5\leftarrow0\to1\to2$ becomes $5\leftarrow0\leftarrow1\to2$. Only the comparison of 0 and 1 changes.

Why are their amplitudes equal? Follow allowed removals from each diagram to its own blank record. The blank records are a [single wall slide apart](../../explainer/index.html#proof/ClockNetwork.OrderBell.link). A ground state has equal amplitudes along every such move. Thus [each matched term](../../explainer/index.html#proof/ClockNetwork.OrderBell.at_partner) contributes its original basis probability, even when different slide orbits have different complex phases.

### When a partner is missing

If the necessary receipt cannot be exchanged, the private bit changes or the new record is invalid. Either gives [zero overlap](../../explainer/index.html#proof/ClockNetwork.OrderBell.missed) with the initial legal state. The all-blank record also contributes zero to $X$. These rows remain in the normalization and their signs still enter $Z$.

**Files** [ClockOrderAxes.lean](ClockOrderAxes.lean) · [ClockEdgeTurn.lean](ClockEdgeTurn.lean) · [ClockOrderMove.lean](ClockOrderMove.lean) · [ClockOrderMismatch.lean](ClockOrderMismatch.lean) · [ClockOrderProfile.lean](ClockOrderProfile.lean)

## 43. Counting the score for every ground state

Hold the wall and its color fixed. There are $B_n=1+\binom n2$ legal choices. On all but the single blank choice exactly one root exists, so $Z_A Z_B=+1$. With no root its value is $-1$. For the exchange, count the nonempty choices with zero arm length toward the partner. The other arm can have any length from zero through $n-2$. Adding the blank case gives exactly $n$ missing partners.

The [two counts](../../explainer/index.html#proof/ClockNetwork.OrderBell.sum_available) hold for either side of the bipartition. They are identical at every wall and color. The [sum over those labels](../../explainer/index.html#proof/ClockNetwork.OrderBell.average) therefore cancels against normalization. For **every** normalized ground vector,

$$
 Z=1-\frac{2}{B_n},\qquad X=1-\frac n{B_n}.
$$

Taking $c=s=1/\sqrt2$ gives the [exact score](../../explainer/index.html#proof/ClockNetwork.OrderBell.exact_score)

$$
 S=\sqrt2\left(2-\frac{n+2}{B_n}\right).
$$

| Sites | Sign $Z$ | Exchange $X$ | Score |
|---:|---:|---:|---:|
| 4 | $5/7$ | $3/7$ | 1.61624 |
| 6 | $7/8$ | $5/8$ | 2.12132 |
| 8 | $27/29$ | $21/29$ | 2.34077 |
| Large even rings | 1 | 1 | 2.82843 |

At six sites $B_6=16$ and $S=3\sqrt2/2$. The [strict violation](../../explainer/index.html#proof/ClockNetwork.OrderBell.violation) holds on all even rings from six onward, with [limit](../../explainer/index.html#proof/ClockNetwork.OrderBell.score_limit) $2\sqrt2$. The [four-color example](../../explainer/index.html#proof/ClockNetwork.Six.order_test) exhibits a normalized eigenvector of the full unshifted Hamiltonian with eigenvalue one.

An [independent check](../../explainer/index.html#check/time/check_clock_order) follows the two actual permutations on labels, including their actions on the private bit and colors. It uses complex amplitudes on the slide orbits for even sizes through 16.

**Files** [ClockOrderCount.lean](ClockOrderCount.lean) · [ClockOrderAverage.lean](ClockOrderAverage.lean) · [ClockOrderResult.lean](ClockOrderResult.lean) · [check_clock_order.py](check_clock_order.py)

## 44. What a classical lottery over orders loses

Fix these operators and assume support on legal records, with the private bit initially zero. Call a vector **compatible** if no directed edge in its support ever appears in the reverse direction elsewhere in that support. In particular, the vector may superpose any number of records consistent with the same ranking. It can have quantum coherence among the colors, active sets, roots and unrelated arrows.

Whenever two contributing configurations are connected by the exchange, [one edge occurs both ways](../../explainer/index.html#proof/ClockNetwork.OrderBell.opposite). Compatibility rules this out. Thus $X=0$ for [each such vector](../../explainer/index.html#proof/ClockNetwork.OrderBell.classical_order) and for [any finite mixture](../../explainer/index.html#proof/ClockNetwork.OrderBell.mixture) of them. This explains why the calibrated $X$ measurement alone is informative, even for sizes where $S\le2$. The converse can fail because complex phases can cancel. A vanishing $X$ cannot certify a classical order.

### A control that preserves every ordinary reading

Copy **just the directed edges** to a discarded environment. Neither the color nor a list of active sites is needed. Each block is now compatible. This operation [preserves every basis probability](../../explainer/index.html#proof/ClockNetwork.OrderBell.same_table) and [removes all exchange terms](../../explainer/index.html#proof/ClockNetwork.OrderBell.erased). In the six-site example the equal-axis score falls to $7\sqrt2/8$. Measuring any function of a classical snapshot leaves this loss entirely invisible.

For a fraction $b$ of untouched runs and the rest dephased in this way, [the score becomes](../../explainer/index.html#proof/ClockNetwork.OrderBell.diluted)

$$
 S_b=2(cZ+sbX).
$$

Aligning $(c,s)$ with $(Z,bX)$ [attains the maximum](../../explainer/index.html#proof/ClockNetwork.OrderBell.attained) within this family,

$$
 S_{b,*}=2\sqrt{Z^2+b^2 X^2}.
$$

At six sites this exceeds two exactly for [$b>\sqrt{3/5}$](../../explainer/index.html#proof/ClockNetwork.OrderBell.six_threshold). For every fixed $b>0$ the [large-ring limit](../../explainer/index.html#proof/ClockNetwork.OrderBell.peak_limit) is $2\sqrt{1+b^2}>2$. These are thresholds for a specified channel applied to an ideal state. Other disturbances can change the snapshot probabilities, the signs or the relative phases.

The supplied stationarity, record semantics and measurement access all matter. This separates two physical descriptions of a static state that agree on every classical record. Establishing a temporal process would additionally require an account of interventions, repeated use and the direction in which memories become available.

**Files** [ClockOrderWitness.lean](ClockOrderWitness.lean) · [ClockOrderErase.lean](ClockOrderErase.lean) · [ClockOrderLimit.lean](ClockOrderLimit.lean)

## 45. How accurately must the clock be prepared?

The calibrated Bell experiment has a second robustness question. Suppose the Hamiltonian is known, but the prepared state may differ from **every** ground state. Can an energy measurement alone guarantee a violation?

Use the [alternating labs](../../explainer/index.html#emergence/41) with equal axes, no data bit, and $q\nmid n$. The auxiliary bit again starts in zero. Let $E$ denote the mean energy above one in the units of the local Hamiltonian. Even an invalid record is included. For $n$ sites let $B_n=1+\binom n2$ and define

$$
 H=1+\sum_{j=1}^{n-2}\frac1j,\qquad L_n=B_n H.
$$

The [finite guarantee](../../explainer/index.html#proof/ClockNetwork.Layer.robust) for a normalized pure state is

$$
 (S-S_{\mathrm{ideal}})^2\le32 L_n E
 \qquad (L_n E\le1/4).
$$

Here $S_{\mathrm{ideal}}$ is the [equal-axis ground score](../../explainer/index.html#emergence/43). At six sites $L_6=148/3$. An excess of [at most $1/110000$](../../explainer/index.html#proof/ClockNetwork.Layer.sixth) suffices for $S>2$. This conservative guarantee is in model units. Its numerical value is not an optimized tolerance.

| Task | Sufficient condition as $n$ grows |
|---|---|
| Approach the ground space in the color model | Resolve the [gap](../../explainer/index.html#emergence/31), which depends on the number of colors. |
| Recover every visible prediction in the programmable relay | $n^4 E\to0$ by [section 30](../../explainer/index.html#emergence/30). |
| Recover this specific order score | $n^2\log(n)\,E\to0$ by [section 48](../../explainer/index.html#emergence/48). |

The last scale is sharp in the worst case. At cost asymptotic to $4/(n^2\log n)$, two preparations have the **same energy and every snapshot probability in common**. One approaches $2\sqrt2$. The other has score $\sqrt2$ at every size. [Section 50](../../explainer/index.html#emergence/50) gives the construction. The coefficient four is achieved by this example. It need not be the smallest possible coefficient.

**Files** [ClockPairBound.lean](ClockPairBound.lean) · [ClockPairControl.lean](ClockPairControl.lean)

## 46. Why a logarithm appears in the cost

Freeze the wall and its color. Legal records over that origin form a triangle. The blank record at level zero can write one site. With $k$ sites occupied there are $k$ records, one for each clockwise arm length $a=0,\ldots,k-1$. The opposite arm has length $k-1-a$. For $k<n-1$ there are exactly [two outward moves](../../explainer/index.html#proof/ClockNetwork.Layer.options),

$$
 (k,a)\to (k+1,a+j),\quad j\in\{0,1\}.
$$

Both are actual local writes. At $k=n-1$ the last blank has two active neighbors, so writing it would require two receipts. The proof includes the boundary that forbids that move. The [sum of squared differences](../../explainer/index.html#proof/ClockNetwork.Layer.write_sum) along these edges, including the first write, is exactly the kinetic cost on this legal triangle.

### Spread the comparison over the two arms

Let $F(k,a)$ be the complex amplitude minus the amplitude at the blank. Define $h_0=0$, $h_1=1$ and $h_{k+1}=h_k+1/k$ for $k\ge1$. Thus $h_{n-1}=H$. Pick a parent uniformly among the $k$ records. At parent $a$, give its two children probabilities

$$
 \frac{k-a}{k+1},\qquad \frac{a+1}{k+1}.
$$

Every child receives [the same total probability](../../explainer/index.html#proof/ClockNetwork.Layer.split_weight), including the two endpoints. These auxiliary weights are only for the proof. They are not transition probabilities in physical time.

Write the child's difference as $x+y$ with $x$ the parent's difference and $y$ the change on that edge. Weighted [Cauchy–Schwarz](../../explainer/index.html#proof/ClockNetwork.Layer.stair_cauchy) gives

$$
 \frac{|x+y|^2}{h_k+1/k}
 \le \frac{|x|^2}{h_k}+k|y|^2.
$$

Average over the parents and children. The factor $k$ cancels the probability $1/k$ of a parent. Each squared edge change gets coefficient at most one. By [induction](../../explainer/index.html#proof/ClockNetwork.Layer.uniform), the mean of $|F|^2$ at level $k$ is bounded by $h_k$ times the write cost up through that level. Summing the levels gives [at most $B_nH$](../../explainer/index.html#proof/ClockNetwork.Layer.mean_bound) times the cost on the whole branch. Following just one path to each configuration would have had to pay for up to $n-1$ steps.

**Files** [ClockLevels.lean](ClockLevels.lean) · [ClockGrowth.lean](ClockGrowth.lean) · [ClockFrontier.lean](ClockFrontier.lean) · [ClockLayerSum.lean](ClockLayerSum.lean) · [ClockArmCost.lean](ClockArmCost.lean) · [ClockStair.lean](ClockStair.lean) · [ClockUrn.lean](ClockUrn.lean)

## 47. Keep the phase of each blank record

Take any normalized wave $u$ on the full clock basis. Write $r=(t,c)$ for an origin and color. Store the complex blank amplitude $w_r$ and fill all $B_n$ legal records at $r$ with it. Put zero at all other configurations. Call the resulting wave $f$.

Its squared distance $D=\|u-f\|^2$ includes the entire probability of invalid records and extra walls. The potential pays for those errors. The previous estimate pays for variation among valid records. Blank slides supply the remaining term

$$
 K=\sum_r |w_r-w_{r-(1,1)}|^2 .
$$

Together these give the [full fit inequality](../../explainer/index.html#proof/ClockNetwork.Layer.fit)

$$
 D+L_n K\le L_n E.
$$

The comparison preserves phases at individual origins. The argument never requires these phases to line up after many slides.

### What the two laboratories actually compare

Let $m(r)$ increment the origin and color by one for an even origin and decrement both for an odd one. This pairs the blank labels along selected slides. The [sum of squared differences](../../explainer/index.html#proof/ClockNetwork.Layer.match_le) for these pairs is at most $2K$, since traversing both directions counts each selected slide twice.

Write $F=\|f\|^2=B_n\sum_r |w_r|^2$. For the [two correlations](../../explainer/index.html#proof/ClockNetwork.Layer.mode_stats) of the unnormalized wave, let $Z_0,X_0$ be the ground values of [section 43](../../explainer/index.html#emergence/43). Direct summation gives

$$
 Z(f)=Z_0 F,
$$

$$
 X_0 F-X(f)=\frac{B_n-n}{2}
 \sum_r |w_r-w_{m(r)}|^2 .
$$

All phase sensitivity is confined to this last difference. The order test can tolerate a slow change in phase around a long orbit because a contributing exchange compares **one matched step**.

**Files** [ClockLayerFit.lean](ClockLayerFit.lean) · [ClockPairSeeds.lean](ClockPairSeeds.lean) · [ClockLayerMode.lean](ClockLayerMode.lean)

## 48. From the fitted wave to a measured violation

Set $T=L_n E$. When $T\le1/4$, the fit obeys $1\le 2(D+F)$, so $F\ge1/4$. Normalize $f$ by dividing by $\sqrt F$. Its sign correlation is exact. The exchange correlation loses an amount $z$ between zero and $4 B_n K$. Since $B_n\le L_n$, we have $z\le4(T-D)$.

The two observables are [binary reflections](../../explainer/index.html#proof/ClockNetwork.Layer.change). For each, the difference of expectations between $u$ and the normalized comparison is at most $2\sqrt D$. The distance to the unnormalized wave suffices because the [probability estimate](../../explainer/index.html#proof/ClockNetwork.Bell.stable) allows rescaling the reference vector.

Let $y$ be the sum of the two changes. Then $y^2\le16D$. The remaining algebra [keeps both errors in one bound](../../explainer/index.html#proof/ClockNetwork.Layer.loss_sum). Indeed, $(y+2)^2\ge0$ gives $-2y\le2+8D$, so $z-2y\le4$. Hence

$$
 (y-z)^2\le16D+4z\le16T.
$$

The score difference has the additional factor $\sqrt2$, giving the constant 32 in [section 45](../../explainer/index.html#emergence/45). Dropping the restriction on $T$, each correlation is at most one in magnitude. Using this bound for $T>1/4$ gives constant 128, also valid for [finite ensembles](../../explainer/index.html#proof/ClockNetwork.Layer.ensemble) using their mean excess.

### Taking the limit

For $n\ge3$ the [harmonic estimate](../../explainer/index.html#proof/ClockNetwork.Layer.log_bounds) gives $\log n\le H\le2+\log n$. Consequently

$$
 \frac{L_n}{n^2\log n}\longrightarrow\frac12 .
$$

Along **any** family of frustrated even rings with $n\to\infty$, if $n^2\log(n) E\to0$, the [order score tends to $2\sqrt2$](../../explainer/index.html#proof/ClockNetwork.Layer.stable). In particular the [violation eventually persists](../../explainer/index.html#proof/ClockNetwork.Layer.exceeds). The number of colors may grow with the size. The argument makes no independent assumptions about how errors on different sites correlate.

**Files** [ClockPairTests.lean](ClockPairTests.lean) · [ClockPairFit.lean](ClockPairFit.lean) · [ClockLogScale.lean](ClockLogScale.lean) · [ClockPairLimit.lean](ClockPairLimit.lean)

## 49. A low-cost way to lose the order signal

Consider a trial state that assigns amplitude proportional to $h_k$ to each legal record with $k$ active sites. In particular **every blank amplitude is zero**. The state vanishes on faulty records. Put an arbitrary complex factor $w_r$ at the origin and color $r$.

The only slides between legal clock records change the origin at a blank record. These now [cost nothing](../../explainer/index.html#proof/ClockNetwork.Layer.write_only). Within a single branch each of the $2k$ outward moves from level $k\ge1$ changes the profile by $1/k$. There is also the first write of amplitude one. The cost per unit seed mass is

$$
 1+\sum_{k=1}^{n-2}2k(1/k)^2=2H-1 .
$$

Write $m=n-1$ and $C=\binom n2$. There are $k$ records at level $k$. The squared norm per unit seed mass $J=\sum_{k=1}^m k h_k^2$ satisfies

$$
 J = C H^2-(C-1/2)H+\frac{C+m-1}{2}.
$$

[Induction on the last level](../../explainer/index.html#proof/ClockNetwork.Layer.square_formula) proves this identity. Lean separately checks the [physical energy](../../explainer/index.html#proof/ClockNetwork.Layer.paid) and [squared norm](../../explainer/index.html#proof/ClockNetwork.Layer.measured), including the projection onto legal words. They are the two expressions multiplied by the same $\sum_r |w_r|^2$.

After normalization, the [limiting cost](../../explainer/index.html#proof/ClockNetwork.Layer.upper_limit) is

$$
 E=\frac{2H-1}{J},\qquad n^2\log(n) E\longrightarrow4 .
$$

Choosing just **one** nonzero seed gives a [pure counterexample](../../explainer/index.html#proof/ClockNetwork.Layer.fixed_origin) at every size. There is always one root, so $Z=1$. Every possible paired exchange moves the origin outside the support, so $X=0$ and $S=\sqrt2$. Concentrating the origin this way is easy to notice. We can make a much harder comparison.

**Files** [ClockHeightMoments.lean](ClockHeightMoments.lean) · [ClockVacantEnergy.lean](ClockVacantEnergy.lean) · [ClockRadialRows.lean](ClockRadialRows.lean) · [ClockHeightWave.lean](ClockHeightWave.lean) · [ClockHeightLimit.lean](ClockHeightLimit.lean) · [ClockFixedSide.lean](ClockFixedSide.lean)

## 50. One unread bit separates two limiting answers

Give every origin and color the same seed amplitude in the trial of [section 49](../../explainer/index.html#emergence/49). Compare that coherent state with the result of copying just one bit to an inaccessible environment. The bit tells whether the wall belongs to the even lab or the odd lab.

* **Every snapshot probability agrees exactly.** Copying the bit puts each basis amplitude into exactly one branch. The [two probabilities sum to the original](../../explainer/index.html#proof/ClockNetwork.Layer.diagonal).
* **The energy agrees exactly.** Only blank slides could have coupled the two branches in the energy, and they already have zero amplitude.
* **The order test changes.** Each paired exchange changes the copied bit, so [its overlap vanishes](../../explainer/index.html#proof/ClockNetwork.Layer.x_value) in either branch. The sign is always positive. After copying, [the full score is $\sqrt2$](../../explainer/index.html#proof/ClockNetwork.Layer.experiment).

### Could an ordinary observation reject both trials?

[Try the two preparations](../../explainer/index.html#time?lab=bell&test=trial), then compare them to the uniform ground state. To bound the probability difference, start with the coherent trial and rescale its vector so that the amplitude at the last level matches the ground amplitude. At level $k$ their relative difference is $1-h_k/H$. Squaring and summing with multiplicity $k$, plus the missing blank, gives the [distance bound](../../explainer/index.html#proof/ClockNetwork.Layer.close)

$$
 D\le \frac1{B_n}+\frac1{H^2}.
$$

Every event in a [classical snapshot](../../explainer/index.html#proof/ClockNetwork.Layer.snapshot) differs from its ground probability by at most $\sqrt D$. The same statement applies to **any finite coherent measurement of the rows at fixed colors**. It may depend on the entire classical color string. Such a measurement never joins two amplitudes with different colors, so the [copy has no effect on it](../../explainer/index.html#proof/ClockNetwork.Layer.colored). Even a sequence of such tests chosen separately at each size has [vanishing error](../../explainer/index.html#proof/ClockNetwork.Layer.side_limit).

The coherent trial is close enough to the ground state to pass the Bell test too. In the [joint limit](../../explainer/index.html#proof/ClockNetwork.Layer.sharp) the scores separate by $\sqrt2$. Access to a measurement that **changes** a bond color makes the difference.

| $n$ | $E$ | Intact | TV |
|---:|---:|---:|---:|
| 4 | 0.14414 | 2.25510 | 0.24968 |
| 6 | 0.04811 | 2.44938 | 0.17911 |
| 14 | 0.00594 | 2.66360 | 0.10631 |
| Limit | 0 | 2.82843 | 0 |

The intact score varies. The copied score is always $\sqrt2\simeq1.41421$. TV is the total variation distance from the ground snapshot distribution. The [independent calculation](../../explainer/index.html#check/time/check_clock_stability) uses the two actual lab operations for the small rings. The larger checks sum the level populations directly. At finite size the coherent trial can score **higher** than the ground state because its profile favors occupied pairs. Neither the score nor a good set of records suffices to identify a ground state.

**Files** [ClockSplitTrial.lean](ClockSplitTrial.lean) · [ClockTrialPair.lean](ClockTrialPair.lean) · [ClockHeightDistance.lean](ClockHeightDistance.lean) · [ClockSideChannel.lean](ClockSideChannel.lean) · [ClockSharpness.lean](ClockSharpness.lean) · [check_clock_stability.py](check_clock_stability.py)

## 51. Can just two neighboring clocks witness order?

Yes, in this model. Keep the frustrated ring and remove the data bit as in [section 41](../../explainer/index.html#emergence/41). Give one laboratory clock $i$ and its incoming color. Give the other clock $i+1$ and its incoming color. Leave every other site alone. There is **no private bit, postselection or choice of a favorable bond**.

At six sites take any normalized ground state with $q\nmid6$. A [fixed pair of settings](../../explainer/index.html#proof/ClockNetwork.EdgeBell.six_local) gives

$$
 S=2+\frac5{192}\simeq2.02604 .
$$

If an unread environment copies the directions of the arrows, the same settings give $2-25/384\simeq1.93490$. The probability of every complete snapshot is unchanged. Every term responsible for this difference connects opposite orders on **the tested bond itself**.

This experiment works even on odd rings. Every size from four up has [a violation](../../explainer/index.html#proof/ClockNetwork.EdgeBell.violation). There is a price for staying local. The best advantage in these settings decreases as $1/n$. [Section 56](../../explainer/index.html#emergence/56) compares that result with joint access to alternating sites.

### The two laboratories

Write D for a vacant row, R for a root, L for a row reading its left neighbor, and T for one reading its right neighbor. The fifth symbol I reads both. The first lab can exchange R with T. The second exchanges L with R and adds $n$ to its local color on L to R, subtracting $n$ on the reverse move. All color changes are modulo $q$.

In the first lab use the ordered basis (R,T) for each fixed color. In the second use (L at $p$, R at $p+n$). In either basis each of two settings uses a [reflection](../../explainer/index.html#proof/ClockNetwork.EdgeBell.axes) of the form

$$
 M(u,w)=\begin{pmatrix}u&w\\w&-u\end{pmatrix},
 \qquad u^2+w^2=1.
$$

Use $M(a,d)$ and $M(c,s)$ on the first side. The second side uses $M(a,-d)$ and $M(c,-s)$. Here $d$ may be negative. The remaining symbols give definite answers for the two settings.

| Lab | D | Outward reading | I |
|---|---|---|---|
| First | −, + | L gives +, + | +, + |
| Second | +, − | T gives −, − | −, − |

The local operators are [defined on the entire basis](../../explainer/index.html#proof/ClockNetwork.EdgeBell.repeat_act) and [commute across the labs](../../explainer/index.html#proof/ClockNetwork.EdgeBell.independent). Each setting pair uses the original ensemble. All four correlations enter the [same Bell inequality](../../explainer/index.html#emergence/37).

**Files** [ClockSiteFlip.lean](ClockSiteFlip.lean) · [ClockSiteAxes.lean](ClockSiteAxes.lean)

## 52. Why the interference reverses that bond

Start with a legal record. Suppose only one lab exchanges its symbols. If the other clock is blank, the new receipt refers to a missing clock. If both clocks are active, there are now zero or two receipts on the edge. Either way a [single exchange](../../explainer/index.html#proof/ClockNetwork.EdgeBell.alone) cannot connect two legal configurations.

If both can exchange, one endpoint must be the root and the other must have read it. The two alternatives are

$$
 (\mathrm R,\mathrm L)\quad\longleftrightarrow\quad
 (\mathrm T,\mathrm R).
$$

The occupied interval and all other arrows stay fixed. The [joint exchange](../../explainer/index.html#proof/ClockNetwork.EdgeBell.exchange_at) also moves the color defect to the new root. The color shift is essential. The old color string still designates the old root.

### Why the two amplitudes agree

Erase the active interval by reversing legal writes, slide the wall one step on the blank ring, and restore the interval from the other end of that edge. These steps give a path of equal ground amplitudes. The Bell measurement itself acts only on the two endpoints. Lean [proves the equality](../../explainer/index.html#proof/ClockNetwork.EdgeBell.matched) even with complex phases across different ground sectors.

For any pair of settings expand the product into four terms. One keeps both symbols, two change a single symbol and one changes both. The single changes have just been excluded. In every contributing joint term the [recorded order reverses](../../explainer/index.html#proof/ClockNetwork.EdgeBell.opposite). This directly identifies the off-diagonal matrix elements probed by the [correlation](../../explainer/index.html#proof/ClockNetwork.EdgeBell.correlation).

### Which alternatives can this rule out?

Take a mixture of legal states. Within each state suppose no arrow ever occurs in both directions among its nonzero amplitudes. Coherence between different intervals, colors and consistent orderings is allowed. All joint changes then have zero amplitude on the far side. The remaining measurement is described by bounded real local responses, so the [absolute score is at most two](../../explainer/index.html#proof/ClockNetwork.EdgeBell.mixture). This includes the result of [copying the arrows](../../explainer/index.html#proof/ClockNetwork.EdgeBell.dephased).

A Bell violation by itself tests a local classical account with independent settings. The more specific inference about *order* uses the calibrated operations and legal support. The experiment compares two possible records in a stationary state. It does not put the measurement events themselves into a superposition of causal orders.

**Files** [ClockSiteExchange.lean](ClockSiteExchange.lean) · [ClockSiteRead.lean](ClockSiteRead.lean) · [ClockSiteNoise.lean](ClockSiteNoise.lean)

## 53. Count all nine possible readings

Let $b$ be the fraction of trials left untouched. In the other trials an unread environment copies the arrows. Choose the settings independently of that choice. The diagonal contributions are present in both populations. Only the joint exchange gets the factor $b$.

The honest receipt rule leaves [nine pairs](../../explainer/index.html#proof/ClockNetwork.EdgeBell.allowed_pair) at the two clocks. Grouping them by their contributions gives this [full table](../../explainer/index.html#proof/ClockNetwork.EdgeBell.table). It computes the sum of amplitudes in the expectation. It does **not** describe measuring the rows before doing the Bell test.

| Pair | Score term | Count per pair |
|---|---:|---:|
| DD, DT, LD | $2$ | See below |
| RD, DR | $2c$ | $n-1$ |
| LL, TT | $2a$ | $\binom{n-1}3$ |
| RL, TR | $P$ | $\binom{n-1}2$ |

For the last row write

$$
 P_0=a^2+2ac-c^2,
$$

$$
 P=P_0+b(s^2-d^2-2ds).
$$

### Why counts give probabilities

Fix the bond in advance. At a given wall position and color all $B=1+\binom n2$ arm choices have equal amplitude. A blank slide changes the position and color together by one. Summing squared amplitudes over the color makes the total independent of position, even when sectors have unequal weights. Thus [every position and arm choice](../../explainer/index.html#proof/ClockNetwork.EdgeBell.marginal_law) has mass $1/(nB)$. There are $n$ separate all-blank choices.

* A particular site is the root in $B-1$ pictures. Its neighbor is occupied in [exactly $B-n$](../../explainer/index.html#proof/ClockNetwork.EdgeBell.contacts) of those. This gives $\binom{n-1}2$ contacts and $n-1$ solitary contributions.
* Each [directed receipt](../../explainer/index.html#proof/ClockNetwork.EdgeBell.right_arrows) occurs in $\binom n3$ pictures by counting possible origin and arm tips. Subtract the contacts to get $\binom{n-1}3$.
* The first group receives every remaining picture. Their total is fixed by subtracting the other six counts from $nB$. They contribute exactly the classical reference value.

### The formula

Put $K=n-2$ and $p=(n-1)/(nB)$. Relative to the reference score, [the result](../../explainer/index.html#proof/ClockNetwork.EdgeBell.exact_noise) is $S=2+pG$, where

$$
 G=4(c-1)+K(P-2)+U,
$$

$$
 U=\tfrac23 K(K-1)(a-1).
$$

The gain $G$ includes the cost of unfavorable rows. Keeping only the double changes would incorrectly predict a stronger effect.

**Files** [ClockSiteLetters.lean](ClockSiteLetters.lean) · [ClockSiteTable.lean](ClockSiteTable.lean) · [ClockSiteMarginal.lean](ClockSiteMarginal.lean) · [ClockSiteCount.lean](ClockSiteCount.lean) · [ClockSiteArrows.lean](ClockSiteArrows.lean) · [ClockSiteScore.lean](ClockSiteScore.lean)

## 54. Fixed settings and the six-site calculation

Use the sign itself for setting zero, $a=1,\ d=0$. Let $s=\sqrt{1-c^2}$. The [gain simplifies](../../explainer/index.html#proof/ClockNetwork.EdgeBell.straight_gain) to

$$
 G=(1-c)\{K[b(1+c)-(1-c)]-4\}.
$$

For $b=1$ this becomes $2(1-c)(Kc-2)$. The maximizing cosine in this slice for $n\ge4$ is $n/(2K)$. With that choice

$$
 S=2+\frac{(n-1)(n-4)^2}{2nB(n-2)}.
$$

It beats 2 for [every $n\ge5$](../../explainer/index.html#proof/ClockNetwork.EdgeBell.five_up). At four sites tilt **both** settings. Taking $(a,d)=(24/25,-7/25)$ and $(c,s)=(4/5,3/5)$ gives [a strict violation](../../explainer/index.html#proof/ClockNetwork.EdgeBell.four) of about 0.00183 above two.

### Six clocks, one bond

There are 96 equally weighted pictures after summing the hidden color. The two orientations each have $\binom52=10$, giving **20** pictures in the exchange. Another ten have a root next to an empty clock. The others give 2 with these settings. Using $c=3/4$, $s=\sqrt7/4$ gives the [exact interpolation](../../explainer/index.html#proof/ClockNetwork.EdgeBell.six)

$$
 S(b)=2+\frac5{384}(7b-5).
$$

The cutoff is **strictly more than $5/7$ untouched trials**. The [reader experiment](../../explainer/index.html#time?lab=bell&test=neighbors) lets you compare keeping these settings with changing both of them.

| Sites | Original | All arrows copied |
|---:|---:|---:|
| 3 | 2.00000 | 2.00000 |
| 4 | 2.00183 | 1.86949 |
| 5 | 2.01212 | 1.94545 |
| 6 | 2.02604 | 1.93490 |
| 7 | 2.03506 | 1.93571 |
| 12 | 2.04378 | 1.95622 |

The triangle row uses the sign setting $c=1$. The [numerical experiment](../../explainer/index.html#check/time/check_clock_adjacent) traces out the other clocks, then applies matrices on all five row symbols and all local colors. It repeats this after copying the arrows, including when different color sectors have different complex weights. It checks 1,482 settings across 213 bonds in rings of size 3 through 12.

**Files** [ClockSiteSimple.lean](ClockSiteSimple.lean) · [check_clock_adjacent.py](check_clock_adjacent.py)

## 55. The sharp cutoff when both angles can change

At six sites a better visibility threshold is possible. The [exact condition](../../explainer/index.html#proof/ClockNetwork.EdgeBell.six_cutoff) for some choice of these two angles to exceed 2 is

$$
 b>\frac{\sqrt{73}-5}{8}\simeq0.44300 .
$$

At four sites the [cutoff](../../explainer/index.html#proof/ClockNetwork.EdgeBell.four_cutoff) is $(\sqrt{46}-2)/6\simeq0.79706$. On the triangle [no angles in this family](../../explainer/index.html#proof/ClockNetwork.EdgeBell.three) exceed 2. This leaves other measurements open.

### Necessity from a completed square

Write $R=(K+5)/3$, $y=1-a$, $z=1-c$ and $W=b+R$. Because $a^2+d^2=c^2+s^2=1$, the [gain is exactly](../../explainer/index.html#proof/ClockNetwork.EdgeBell.decomposition)

$$
 G=(Kb-2)s^2-2Kbds-KW d^2-L,
$$

$$
 L=2z^2+K(y-z)^2+\frac{K(K-1)}3y^2 .
$$

The loss $L$ is nonnegative. Put

$$
 D=(Kb-2)(b+R)+Kb^2.
$$

Complete the square in $d$ to obtain

$$
 (b+R)(G+L)=Ds^2-K[(b+R)d+bs]^2 .
$$

With $0\le b\le1$, positive gain [requires $D>0$](../../explainer/index.html#proof/ClockNetwork.EdgeBell.necessary). In particular equality never suffices.

### An explicit choice proving sufficiency

With $D>0$ take

$$
 s^2=\frac{D}{2(K+5)(b+R)},\qquad
 d=-\frac b{b+R}s.
$$

Take $s,a,c$ nonnegative. The [angle bounds](../../explainer/index.html#proof/ClockNetwork.EdgeBell.trial_angles) give $0<s^2\le1$, $0\le y\le z\le s^2$ and $Ry\le s^2$. Hence [the whole loss](../../explainer/index.html#proof/ClockNetwork.EdgeBell.loss) is at most $(K+5)s^4$. The completed square vanishes, giving

$$
 G\ge(K+5)s^4>0 .
$$

This proves [both directions for the physical experiment](../../explainer/index.html#proof/ClockNetwork.EdgeBell.physical_cutoff). It gives usable angles even just above threshold. They are designed to certify a violation. The original settings can give a larger score at high visibility. Estimating the visibility for retuning would require separate calibration.

**Files** [ClockSiteQuadratic.lean](ClockSiteQuadratic.lean) · [ClockSiteBound.lean](ClockSiteBound.lean) · [ClockSiteThreshold.lean](ClockSiteThreshold.lean) · [ClockSiteSmall.lean](ClockSiteSmall.lean)

## 56. How large a signal can two sites retain?

Let $S_*(n,b)$ be the supremum of the two-clock score over both angles in [section 51](../../explainer/index.html#emergence/51). For each fixed $0\le b\le1$ the [sharp large-ring prediction](../../explainer/index.html#proof/ClockNetwork.EdgeBell.best_limit) is

$$
 n[S_*(n,b)-2]\ \longrightarrow\
 \frac{2b^2}{1+b}.
$$

At full coherence the coefficient is exactly one. The best settings still give a violation for every finite $n\ge4$, yet the score [approaches 2](../../explainer/index.html#proof/ClockNetwork.EdgeBell.local_limit). At any fixed positive visibility the same conclusion holds for all sufficiently large sizes.

### Why further tuning cannot save a constant advantage

Set $g=b^2/(1+b)$. With the first setting straight, choose $c=1/(1+b)$. This gives [the lower endpoint](../../explainer/index.html#proof/ClockNetwork.EdgeBell.attained) of the following bounds for the supremum gain, valid when $n\ge10$.

$$
 Kg-\frac{4b}{1+b}\le G_*\le Kg+6.
$$

In that straight slice completing a square in $1-c$ gives $G\le Kg$. Freeing the other setting can improve the pair term but also imposes the same-direction cost on many more pictures. With $K\ge8$ and $d^2\le2(1-a)$ the extra gain is bounded by

$$
 2K|d|-\frac{K^2d^2}{6}\le6 .
$$

Lean checks this [uniform bound](../../explainer/index.html#proof/ClockNetwork.EdgeBell.uniform) before taking the supremum. Multiplying both endpoints by $np=(n-1)/B$ proves the limit. This allows different angles at every size.

### Which part of the network must be controlled?

Two neighboring observers exchange the root only when it touches their chosen bond. That event has probability $(n-1)(n-2)/(nB)$, asymptotic to $2/n$. The [alternating laboratories](../../explainer/index.html#emergence/43) can locate a contributing pair almost anywhere in an even ring. Their score tends to $2\sqrt2$ at full coherence, using the same kind of stationary ground state with much broader control.

This comparison places a cost on **access to order coherence**. It does not bound every possible two-clock protocol, and it does not infer a physical time direction from a Bell violation.

**Files** [ClockSiteEnvelope.lean](ClockSiteEnvelope.lean) · [ClockSiteScale.lean](ClockSiteScale.lean)

## 57. Can the observers be part of the stationary system?

At six sites they can. Equip two [neighboring clocks](../../explainer/index.html#emergence/51) with a six-state register each. One part stores which question the observer asks. The other stores a positive answer, a negative answer or a blank. Both registers belong to the same Hamiltonian as the ring.

At 99.5% completion per side, [every normalized ground state](../../explainer/index.html#proof/ClockNetwork.Notebook.six_score) of the four-color example gives a Bell score of about **2.00583** from its memory probabilities. A local switch can put either question in a register with certainty. The [answer table](../../explainer/index.html#time?lab=memory) in that comparison agrees with the conditional table of the original state.

Three claims need separate tests.

1. Can a stationary wave encode settings and reports? [Yes, with local preparation fields](../../explainer/index.html#emergence/58).
2. Does selecting cases with given settings give the right prediction for a specific intervention? [Yes, for the two switches constructed here](../../explainer/index.html#emergence/60).
3. Do the recorded frequencies alone establish that either setting was freely chosen? [No](../../explainer/index.html#emergence/61). And [forcing a setting at fixed Hamiltonian](../../explainer/index.html#emergence/64) costs energy.

### A reversible way to store the answer

Write $A_k$ for the first lab's reflection at setting $k=0,1$. Its positive and negative eigenspaces have projectors

$$
 P_{k,\pm}=(I\pm A_k)/2.
$$

At fixed $k$, if the answer is blank, leave it alone. Otherwise keep the sign in the positive eigenspace and swap the two signs in the negative one. If $F$ flips the sign and fixes blank, this is

$$
 U_A=P_{k,+}\otimes I+P_{k,-}\otimes F .
$$

Use the same rule with $B_l$ at the other site. The settings themselves stay put. The [two gates commute](../../explainer/index.html#proof/ClockNetwork.Notebook.commute). Their product $U$ [preserves norm](../../explainer/index.html#proof/ClockNetwork.Notebook.unitary) and [undoes itself](../../explainer/index.html#proof/ClockNetwork.Notebook.recover) on the whole Hilbert space. The proof allows arbitrary initial signs and entanglement. The gates only use the local record, color and register.

An observer here is a physical register with a calibrated response rule. This definition leaves out decision-making and experience.

**Files** [ClockPointer.lean](ClockPointer.lean) · [ClockTwoPointers.lean](ClockTwoPointers.lean)

## 58. Which Hamiltonian produces the reports?

Start with a normalized setting vector $p$ and a readiness vector $r=(\alpha,\beta)$ of unit norm. Prepare the first register in

$$
 |L\rangle=|p\rangle\otimes
  (\alpha|\mathrm{blank}\rangle+\beta|+\rangle).
$$

Define $R$ with settings $t$ and its own readiness $s$. The two readiness probabilities can differ. Blanks are distinct records with their own amplitudes. The initial positive sign means the pointer is ready to take a reading.

### Two local fields

Use the [wall Hamiltonian](../../explainer/index.html#emergence/22) $H$ with a one-symbol output alphabet, $n\ge3$ and $q\nmid n$. Its least energy is 1. Give each register the unit-strength field $Q_L=I-|L\rangle\langle L|$ or $Q_R$. Tensor identities on other factors are implicit. The measured model is

$$
 H_{\mathrm{obs}}=U(H+Q_L+Q_R)U^\dagger .
$$

This change of basis is a way to specify a fixed operator. Its use in the proof requires no scheduled gate sequence. Each clock term can gain a register on a site it already touches. The [field of either observer](../../explainer/index.html#proof/ClockNetwork.Notebook.separate) changes only that laboratory's term. The combined operator is [complex linear](../../explainer/index.html#proof/ClockNetwork.Notebook.complex_linear) and [Hermitian](../../explainer/index.html#proof/ClockNetwork.Notebook.hermitian), including on invalid words.

### Why this gives all the solutions

Undo $U$ on a general wave, writing the result as clock vectors $w_{ij}$ indexed by the two registers. The first field has quadratic form

$$
 \frac12\sum_{i,k,j}\|L_i w_{kj}-L_k w_{ij}\|^2.
$$

The second uses the same formula with the registers exchanged. The remaining excess is the sum of the original clock excesses on all the vectors. Lean [computes the expectation](../../explainer/index.html#proof/ClockNetwork.Notebook.expectation) and [checks the eigenvalue equation](../../explainer/index.html#proof/ClockNetwork.Notebook.stationary).

Every term is nonnegative. If the fields both vanish, choose a single nonzero component of each pinning vector. The zero differences [force factorization](../../explainer/index.html#proof/ClockNetwork.Notebook.factor) even for questions of zero probability. Thus the [complete set of normalized minimizers](../../explainer/index.html#proof/ClockNetwork.Notebook.classification) consists of

$$
 U(|L\rangle|R\rangle|u\rangle),
 \qquad Hu=u,\quad\|u\|=1.
$$

A ground state [exists for every calibration](../../explainer/index.html#proof/ClockNetwork.Notebook.exists_state). No preferred choice among the old ground sectors is needed.

**Files** [ClockPointerReady.lean](ClockPointerReady.lean) · [ClockPointerField.lean](ClockPointerField.lean) · [ClockProductField.lean](ClockProductField.lean) · [ClockPointerEnergy.lean](ClockPointerEnergy.lean) · [ClockPointerForm.lean](ClockPointerForm.lean) · [ClockPointerOperator.lean](ClockPointerOperator.lean) · [ClockPointerAdjoint.lean](ClockPointerAdjoint.lean) · [ClockPointerHermitian.lean](ClockPointerHermitian.lean)

## 59. From a joint wave to nine reports

Consider a pair of questions $k,l$. Each answer $a,b$ is blank, positive or negative. Write $D^A_{k,a}$ for one of three operations. It is $\alpha I$ for blank and $\beta P_{k,\pm}$ for the two signs, using the readiness amplitudes from [section 58](../../explainer/index.html#emergence/58). Define $D^B$ likewise. The [actual clock vector](../../explainer/index.html#proof/ClockNetwork.Notebook.reading) behind the four register labels is

$$
 p_k t_l D^A_{k,a}D^B_{l,b}u.
$$

The two operations commute and [summing over replies](../../explainer/index.html#proof/ClockNetwork.Notebook.all_reports) preserves mass. The setting probabilities are therefore $|p_k|^2|t_l|^2$. All nine conditional cells are well-defined whenever that product is positive.

### Why the answer survives degeneracy

Let $X,Y$ be the means of $A_k,B_l$ and let $C$ be the mean of their product. With readiness probabilities $\eta_A,\eta_B$, put $f=\eta_A\eta_B$. The four cells with two signs $a,b=\pm1$ have probabilities

$$
 \frac f4 (1+aX+bY+abC).
$$

A first sign and a second blank have probability $\eta_A(1-\eta_B)(1+aX)/2$. Exchange sides for the other two cells. Two blanks occur with probability $(1-\eta_A)(1-\eta_B)$. In particular the [probability of two completed answers](../../explainer/index.html#proof/ClockNetwork.Notebook.both) is $f$.

The two [single-site means](../../explainer/index.html#proof/ClockNetwork.Notebook.mean) have no off-diagonal contribution because no single exchange preserves legality. The [product mean](../../explainer/index.html#proof/ClockNetwork.Notebook.pair_mean) is the count from [section 53](../../explainer/index.html#emergence/53). These three numbers [determine all nine cells](../../explainer/index.html#proof/ClockNetwork.Notebook.same_law) and are identical in [all ground sectors and their superpositions](../../explainer/index.html#proof/ClockNetwork.Notebook.sectors). Thus a change in how the ground state is selected cannot account for a changed response.

A mixture of ground waves gives the same table by averaging. The Lean statement quantifies over normalized waves.

**Files** [ClockPointerRead.lean](ClockPointerRead.lean) · [ClockPointerLaw.lean](ClockPointerLaw.lean) · [ClockPointerBorn.lean](ClockPointerBorn.lean) · [ClockPointerUnique.lean](ClockPointerUnique.lean) · [ClockPointerSectors.lean](ClockPointerSectors.lean) · [ClockObserve.lean](ClockObserve.lean)

## 60. What counts as changing a setting?

There are two distinct ways to get the answer table for questions 0 and 1. Read the fraction of such cases in the fair ensemble. Or set the first question to 0 and the second to 1, and take all the answers in that new ensemble. In this model the predictions agree. This needs a proof because the Hamiltonian has changed.

### The local operation

At one lab, undo just its pointer gate. Reflect the setting vector $(1,1)/\sqrt2$ into the desired basis vector. Reapply that gate. For setting 0 use

$$
 V_0=\frac1{\sqrt2}
 \begin{pmatrix}1&1\\1&-1\end{pmatrix}.
$$

For setting 1 exchange the rows **and** the columns. Both operations [preserve norm](../../explainer/index.html#proof/ClockNetwork.Notebook.turn_mass) and undo themselves. The transformation for setting $k$ is $U_A V_k U_A^\dagger$. The two observers' operations [commute on every input](../../explainer/index.html#proof/ClockNetwork.Notebook.local_commute).

From any normalized fair ground wave, either switch alone produces a ground wave for its changed field. [Using both switches](../../explainer/index.html#proof/ClockNetwork.Notebook.implements) yields the prescribed pair $k,l$ with certainty. The [remote marginal](../../explainer/index.html#proof/ClockNetwork.Notebook.unchanged) stays fixed when only the first switch is used, and [conversely](../../explainer/index.html#proof/ClockNetwork.Notebook.unchanged_first).

### Why the two predictions agree

The controlled operation preserves the original bare clock wave. Even if a fresh preparation with the changed fields picks a different ground wave, [sector independence](../../explainer/index.html#emergence/59) gives the same law. In full, let $W$ be any original ground preparation and $Z$ any ground preparation with these two settings fixed. For a supported pair,

$$
 \Pr_W(a,b\mid k,l)=\Pr_Z(a,b).
$$

[This identity](../../explainer/index.html#proof/ClockNetwork.Notebook.intervention) holds for biased settings too. For fair settings the right side equals four times the original joint probability of those four labels. There is no division by the fraction of successful replies.

The operation is supplied. So far the model says which state a chosen switch would give. It leaves open when and why a switch is applied. Keeping the old fields after acting has an [energy consequence](../../explainer/index.html#emergence/64).

**Files** [ClockDial.lean](ClockDial.lean) · [ClockSwitch.lean](ClockSwitch.lean) · [ClockLocalControl.lean](ClockLocalControl.lean)

## 61. The Bell score and a classical reconstruction

Read each blank as a zero. Average the product of the two answers at each setting pair, then combine the four means with signs $+,+,+,-$. Each mean includes trials with one or two blanks. Using the [nine-cell distribution](../../explainer/index.html#emergence/59), the [observed score](../../explainer/index.html#proof/ClockNetwork.Notebook.score) is

$$
 S_{\mathrm{obs}}=\eta_A\eta_B S.
$$

Here $S$ is the fully coherent two-site score before including memory, with no copied arrows. Use six clocks, four colors and the [fixed angles](../../explainer/index.html#emergence/54). Then $S=389/192$. For fair settings the [precise criterion](../../explainer/index.html#proof/ClockNetwork.Notebook.six_threshold) is

$$
 S_{\mathrm{obs}}>2\iff\eta_A\eta_B>384/389 .
$$

With equal completion both must exceed about 99.355%. At $\eta_A=\eta_B=199/200$, the [exact answer](../../explainer/index.html#proof/ClockNetwork.Notebook.six_score) is

$$
 S_{\mathrm{obs}}=\frac{15404789}{7680000}
 \simeq2.005832.
$$

The [interactive table](../../explainer/index.html#time?lab=memory) shows the discarded mass a success-only calculation would miss. With the specified test, even **one** percent blanks per side loses the violation.

### What the static table proves

There is [no finite shared classical label](../../explainer/index.html#proof/ClockNetwork.Notebook.six_excludes) with one common distribution for all four settings whose bounded local responses reproduce these correlations. The argument is the usual four-term inequality applied to each label and averaged.

Yet the **stored settings being independent of one another** does not imply their independence from a hidden source. For each setting pair draw a shared label $(a,b)$ from that pair's conditional table. Give the first lab $a$ and the second $b$. This [reconstructs all 36 probabilities](../../explainer/index.html#proof/ClockNetwork.Notebook.exact_table). The price is that the distribution used for the hidden draw can depend on both questions.

One can [bound that dependence](../../explainer/index.html#proof/ClockNetwork.Notebook.dependence). Write $\mu_{kl}$ for the distribution conditional on settings and $\nu$ for any one proposed common distribution. Let $D$ be the average of the four total variation distances from $\nu$. Replacing one distribution can change a bounded correlation by at most twice that distance. Thus

$$
 |S_{\mathrm{obs}}|\le 2+8D.
$$

For this [six-clock table](../../explainer/index.html#proof/ClockNetwork.Notebook.six_cost) every such classical account needs $D\ge44789/61440000$, about 0.000729. This is a lower bound. The reconstruction need not attain it. Understanding which interventions a physical observer can perform matters even when every ordinary frequency is known.

**Files** [ClockPointerStats.lean](ClockPointerStats.lean) · [ClockPointerSix.lean](ClockPointerSix.lean) · [ClockDependence.lean](ClockDependence.lean) · [ClockStatic.lean](ClockStatic.lean)

## 62. How rarely may the observers miss a reading?

The Bell advantage at a single bond is small in a large ring. Even if both angles are optimized, a [fixed positive fraction of missed reports](../../explainer/index.html#proof/ClockNetwork.Notebook.fixed_loss) eventually removes the violation. This assumes independent readiness, with each blank still counted as zero.

Let both labs miss the fraction $\kappa/n$ for fixed $\kappa\ge0$, taking $n$ large enough for this to be a probability. With maximum order coherence the [optimized large-size limit](../../explainer/index.html#proof/ClockNetwork.Notebook.scaled_limit) is

$$
 n\left[(1-\kappa/n)^2 S_*(n,1)-2\right]
 \longrightarrow 1-4\kappa.
$$

The factor 4 comes from two different losses, each multiplying a baseline score near 2. [Section 56](../../explainer/index.html#emergence/56) gives the coefficient 1. A positive limiting advantage at this scale guarantees actual angles with a violation. A negative coefficient rules out every choice for sufficiently large $n$.

### The borderline is decided at finite size

When $\kappa=1/4$ the limit alone is silent. Put $K=n-2\ge4$. With setting zero straight, maximizing over the second cosine gives a gain at most $K/2-2+2/K$. Allowing a first sine $d$ adds at most

$$
 2K|d|-\frac{K(K+2)}3d^2
 \ \le\ \frac{3K}{K+2}.
$$

The [additional term](../../explainer/index.html#proof/ClockNetwork.Notebook.finite_credit) includes the penalty on the many equal-direction pairs. Adding these bounds gives $G\le n/2$. The prefactor $(n-1)/(nB)$ from [section 53](../../explainer/index.html#emergence/53) now gives the [strict finite bound](../../explainer/index.html#proof/ClockNetwork.Notebook.finite_upper) $S<2+1/n$ for each choice of angles. Consequently, for every $n\ge6$,

$$
 (1-1/(4n))^2 S < 2 .
$$

So there is an [eventual violation exactly when](../../explainer/index.html#proof/ClockNetwork.Notebook.completion_iff) $\boldsymbol{\kappa<1/4}$. This threshold concerns the neighboring-clock measurements defined here. It makes no claim about the best possible readout of the whole ring.

**Files** [ClockPointerLimit.lean](ClockPointerLimit.lean) · [ClockPointerBorder.lean](ClockPointerBorder.lean)

## 63. The minimum energy for a chosen distribution

Keep the original fair Hamiltonian, including its two unit-strength fields. Measure energy **above 1**. Among all normalized states with a prescribed setting distribution $P_{kl}$, what is the least possible excess? Allow the two choices to be correlated, the rings to be excited and the reports to be wrong.

Take the square roots of the four probabilities, $v_{kl}=\sqrt{P_{kl}}$. Place them on a square, joining pairs that differ in just one bit. The [exact minimum](../../explainer/index.html#proof/ClockNetwork.Notebook.minimum) is half the sum of the four squared edge differences,

$$
 E_A=\tfrac12\sum_l(v_{0l}-v_{1l})^2,
$$

$$
 E_B=\tfrac12\sum_k(v_{k0}-v_{k1})^2.
$$

The two contributions add, $E_{\min}=E_A+E_B$.

For example, a fair common bit shared by both labs costs 1. Its marginals look unchanged. A test that looked only at individual biases would miss that entire cost.

### Lower bound

Undoing the pointers [preserves every setting probability](../../explainer/index.html#proof/ClockNetwork.Notebook.unaltered). In that basis let $J$ swap just the first setting, keeping the answer and everything else fixed. Call the first field's quadratic form $F$. Its pinned vector is even under $J$, so the odd component pays its whole squared norm. By the parallelogram identity,

$$
 4F(w)=\|w-Jw\|^2+F(w+Jw).
$$

[This equality](../../explainer/index.html#proof/ClockNetwork.Notebook.parity) holds on arbitrary complex waves. For each $l$ the two setting slices have norms $v_{0l},v_{1l}$. Their distance is at least the difference in those norms in absolute value. Each edge appears twice in the squared norm. Dropping the last nonnegative term gives $F(w)\ge E_A$. Exchange the two sides and use the nonnegative clock excess for the [full lower bound](../../explainer/index.html#proof/ClockNetwork.Notebook.lower).

### Attaining the bound

Start with any fair ground state. Multiply each setting sector by $2v_{kl}$. The original four masses are $1/4$, so this is normalized even if some sectors disappear. [The rescaling commutes with the pointer gates](../../explainer/index.html#proof/ClockNetwork.Notebook.commute_scale). In the bare basis the slices are parallel, the even sum is pinned and the clock terms stay at zero excess.

Lean [proves attainment and the entire answer law](../../explainer/index.html#proof/ClockNetwork.Notebook.optimal). Each supported setting pair keeps its original conditional probabilities. This is a variational construction. Realizing an arbitrary correlated table may require joint preparation. The independent cases include physically local switches.

**Files** [ClockPointerParity.lean](ClockPointerParity.lean) · [ClockPointerBudget.lean](ClockPointerBudget.lean) · [ClockPointerReshape.lean](ClockPointerReshape.lean) · [ClockPointerOptimum.lean](ClockPointerOptimum.lean)

## 64. A free choice has a cost in this model

If only the two marginal probabilities $x,y$ of setting 1 are prescribed, [independence minimizes the cost](../../explainer/index.html#proof/ClockNetwork.Notebook.biases). The minimum is

$$
 E_{\min}=b(x)+b(y),
$$

where the cost for one setting bit is

$$
 b(x)=\tfrac12-\sqrt{x(1-x)}.
$$

For the first field take the [two rows of square roots](../../explainer/index.html#emergence/63). Their norms are $\sqrt{1-x}$ and $\sqrt x$. Applying the reverse triangle inequality again gives a cost of at least $b(x)$. Do the same for the two columns. Independent probabilities, with nonnegative square-root amplitudes, [saturate both bounds](../../explainer/index.html#proof/ClockNetwork.Notebook.paired).

| Choice law | Excess | Total |
|---|---:|---:|
| Independent, fair | 0 | 1 |
| One fixed, one fair | ½ | 1½ |
| Both fixed | 1 | 2 |
| Shared fair bit | 1 | 2 |

The [actual two local switches](../../explainer/index.html#proof/ClockNetwork.Notebook.switches) attain the second and third lines. The result is independent of the completion rates and ring size. It measures final expected excitation in units of the pinning strength. It does not estimate work dissipated by a controller.

### Why the choice of comparison matters

**Condition on a question.** The conditional answer can be calculated inside the original state. This changes no energy.

**Switch and keep the Hamiltonian.** The same predicted answers now occur with that setting fixed, but the new state has positive excess. No operation preserving the initial minimum energy can force even one setting in this model.

**Switch and change the local field.** The new state is again stationary at the bottom of the corresponding new Hamiltonian. This describes an external intervention or a comparison of two preparation laws. It leaves the physical origin of the intervention unresolved.

### Matrix check

The [independent calculation](../../explainer/index.html#check/time/check_clock_memory) builds the two local unitaries, traces out all other clocks and checks the memory probabilities on every bond of seven rings, from three to eight sites. The readiness amplitudes have a relative complex phase. At six sites and four colors the measured score is 2.005831901.

For three clocks and two colors it also constructs the original 1,000-state wall operator including invalid records and extra walls. It applies the Hamiltonian with both registers on all 36,000 amplitudes. The tests compare the two switch orders, full complex inner products, exact ground waves and variational costs for biased, correlated and phase-shifted states.

**Files** [ClockPointerBias.lean](ClockPointerBias.lean) · [ClockSwitchCost.lean](ClockSwitchCost.lean) · [check_clock_memory.py](check_clock_memory.py)

## 65. Can one stationary ring tell time for another?

Take two identical quantum clocks. Do not start them, couple them or run a list of gates. Pick one stationary state of the pair. Read a number on the first. Can it predict the **entire quantum state** of the second by the ordinary equation of motion of the second clock?

[Try the three readouts](../../explainer/index.html#time?lab=twins). At six sites, even complete snapshots of both rings are identical in distribution for these three preparations.

| Preparation | Read the wall | Read the phase |
|---|---|---|
| Forward winding | Forward | Forward |
| Reverse winding | Reverse | Forward |
| Equal mixture | Fails | Forward |

A pass means that **one** solution of the original second-ring equation visits all six conditional density matrices. A failure means that even allowing arbitrary elapsed times for each label cannot fit the matrices. Forward and reverse refer to site labels increasing or decreasing relative to one chosen convention. A physical arrow would be a stronger conclusion.

### What changes from the earlier models?

Use the [frustrated wall ring](../../explainer/index.html#emergence/22) with one output symbol. The only local data are blank or occupied rows, receipts and bond colors. There are no controlled spin rotations or extra pointer registers. Fix $n\ge 3$ and $q\ge 1$ with $q\nmid n$. Keep the unshifted Hamiltonian $H$. A ground state costs 1.

When a legal basis word has its sole wall at $t$, the active sites grow from $t$ in two arms. A blank word is also allowed. [Translate the records](../../explainer/index.html#proof/ClockNetwork.Resonance.translated) by $t$ to place the wall at zero. The [change of coordinates](../../explainer/index.html#proof/ClockNetwork.Resonance.fixed_graph) is reversible and carries every legal write or erasure to the same move in this frame. Call the remaining row pattern a **shape**.

There are [exactly](../../explainer/index.html#proof/ClockNetwork.Resonance.size)

$$
 B=1+\binom{n}{2}
$$

shapes. Besides the blank, the root can have arm lengths $a,b\ge0$ with $a+b\le n-2$. The bond color just before the wall can be any of $q$ values. Thus the legal subspace has dimension $nqB$, or 384 at $n=6,q=4$. Illegal words remain in the Hamiltonian.

### What the construction supplies

One ring can provide periodic samples of another ring's evolution. We supply a special shared excitation, a reference measurement, a convention for orientation and units with $\hbar=1$. The [sharp energy test](../../explainer/index.html#emergence/70) and the [counterexample with the same clock table](../../explainer/index.html#emergence/71) separate two explanations for these samples. Nothing here prepares the excitation automatically or makes a succession of readings happen.

**Files** [ClockTranslation.lean](ClockTranslation.lean) · [ClockShape.lean](ClockShape.lean)

## 66. What sets the frequency?

Imagine following a wave that winds once around a ring. A slide of the wall advances its phase by $2\pi/n$. The wall can slide **only at the blank shape**. Write $T$ for the ordinary graph Laplacian of the legal shapes, and $o$ for the blank. The slide from each side adds

$$
 r=4\sin^2(\pi/n)
$$

to the blank diagonal. In the moving frame the frequency calculation becomes a real eigenvalue problem,

$$
 (T+r|o\rangle\langle o|)v=\delta v.
$$

Choose a [positive unit eigenvector](../../explainer/index.html#proof/ClockNetwork.Resonance.profile_eq). To construct it, subtract this matrix from a large multiple of the identity. The result is entrywise nonnegative with a connected graph. Its top vector gives the lowest eigenvalue of the original matrix. This argument concerns the shapes in the selected winding sector. The full ring can have a smaller gap.

### Bounding every entry

Sum the equations over all shapes. All write terms cancel in pairs, leaving [the exact identity](../../explainer/index.html#proof/ClockNetwork.Resonance.sum_rule)

$$
 \delta\sum_a v_a=r v_o .
$$

This makes $\delta>0$. Away from the blank a minimum would give $(Tv)_a\le0$, so the minimum is [at the blank](../../explainer/index.html#proof/ClockNetwork.Resonance.at_least). To bound a difference along an edge, sum over the shapes above the smaller endpoint's level. Every term crossing the cut is nonnegative. The contribution of that edge is at most the whole outward sum, bounded by $r v_o$. Every shape is accessible by at most $n$ writes, hence

$$
 v_o\le v_a\le(1+nr)v_o .
$$

Insert this [uniform bound](../../explainer/index.html#proof/ClockNetwork.Resonance.profile_bound) into the exact identity. The frequency is squeezed between

$$
 \frac{r}{B(1+nr)}\le\delta\le\frac rB.
$$

Because $B/n^2\to 1/2$ and $n^2r\to4\pi^2$, the [limiting frequency](../../explainer/index.html#proof/ClockNetwork.Resonance.spacing_limit) satisfies $n^4\delta\to8\pi^2$.

### How much information survives hiding the shape?

The stationary reference has uniform shape amplitude $1/\sqrt B$. Call its overlap with $v$

$$
 V=\frac{\sum_a v_a}{\sqrt B}.
$$

This is `amplitude` in Lean. `visibility` means $V^2$. The variance about the mean is $1-V^2$. Replacing the mean by the blank value increases the squared error, giving [a finite bound](../../explainer/index.html#proof/ClockNetwork.Resonance.contrast_error)

$$
 0\le1-V^2\le(nr)^2.
$$

Consequently [the visibility tends to one](../../explainer/index.html#proof/ClockNetwork.Resonance.visibility_limit). At six sites $V^2\simeq0.968781$. This measures contrast. We will see why even high contrast does very little to localize a single reading.

**Files** [ClockDispersion.lean](ClockDispersion.lean) · [ClockProfileRange.lean](ClockProfileRange.lean) · [ClockProfileVisibility.lean](ClockProfileVisibility.lean)

## 67. Putting the wave back on physical words

Use $t\in\mathbb Z/n$ for the wall site, $c\in\mathbb Z/q$ for its preceding bond color and $a$ for the shape. Let $s=+1$ or $-1$. Assign amplitudes on legal words by

$$
 \chi_s(t)=e^{s\,2\pi i t/n},
$$

$$
 g(t,c,a)=\frac1{\sqrt{nqB}},
$$

$$
 h_s(t,c,a)=\frac{\chi_s(t)v_a}{\sqrt{nq}} .
$$

Extend all three vectors by zero on **every** other word. In Lean `rest` is $g$. `travel false` and `travel true` are $h_+$ and $h_-$.

### Check the actual matrix

Each coordinate triple [selects a distinct physical word](../../explainer/index.html#proof/ClockNetwork.Resonance.injective). On these words there are [just two types of links](../../explainer/index.html#proof/ClockNetwork.Resonance.moves). A write connects shapes without changing $t,c$. A slide joins blanks, changing $t,c$ together by one unit, with separate moduli. There are no couplings across the boundary of this legal set. The full matrix sends the zero extension to [zero outside](../../explainer/index.html#proof/ClockNetwork.Resonance.vanishing).

On the inside the penalty contributes exactly 1. The two slides give a [cyclic second difference](../../explainer/index.html#proof/ClockNetwork.Resonance.oscillation). It is zero on $g$ and contributes $r$ times the amplitude of $h_s$ at a blank. Thus [separation of variables](../../explainer/index.html#proof/ClockNetwork.Resonance.eigen) gives

$$
 Hg=g,\qquad Hh_s=(1+\delta)h_s .
$$

Lean proves both [the reference equation](../../explainer/index.html#proof/ClockNetwork.Resonance.stationary) and [the traveling equation](../../explainer/index.html#proof/ClockNetwork.Resonance.traveling), including unit norm. Summing the phases around the ring gives [orthogonality to the reference](../../explainer/index.html#proof/ClockNetwork.Resonance.orthogonal). The two senses of travel are also [orthogonal to each other](../../explainer/index.html#proof/ClockNetwork.Resonance.opposite) since $n>2$. All these statements hold even when the wall colors split the ground space into several components.

The color phase in the [hidden-mode trial](../../explainer/index.html#emergence/32) and this wave play different roles. Here the phase depends on the **observable wall site**, and the small nonuniform shape correction is required for the exact eigenvalue equation.

**Files** [ClockModeBasis.lean](ClockModeBasis.lean) · [ClockModeAction.lean](ClockModeAction.lean) · [ClockModesExact.lean](ClockModesExact.lean) · [ClockTravelPhase.lean](ClockTravelPhase.lean) · [ClockTravel.lean](ClockTravel.lean)

## 68. One excitation shared between two clocks

Give each ring the same Hamiltonian $H$. The total Hamiltonian has no coupling term,

$$
 H_{AB}=H\otimes I+I\otimes H.
$$

Prepare

$$
 |\Psi_s\rangle=
 \frac{|g,h_s\rangle+|h_s,g\rangle}{\sqrt 2}.
$$

Each term has energy $2+\delta$. Their sum is an [exact stationary vector](../../explainer/index.html#proof/ClockNetwork.Resonance.twin_stationary) and [has norm one](../../explainer/index.html#proof/ClockNetwork.Resonance.twin_unit). Each ring alone has a fixed equal mixture of the two energy levels. The shared phase between the two ways of placing the excitation is part of the preparation.

### Read only the wall on A

Let $P_t$ select a single wall at site $t$. Each mode has probability $1/n$ there. When we sum over **all** hidden shapes and colors the [interference term](../../explainer/index.html#proof/ClockNetwork.Resonance.overlap_at) is

$$
 \langle g|P_t|h_s\rangle=
 \frac{V\chi_s(t)}{n}.
$$

The same readings occur with probability $1/n$ in the shared state. Keep only this answer and trace out A. In the basis $(g,h_s)$ the [conditional state](../../explainer/index.html#proof/ClockNetwork.Resonance.coherence) on B is

$$
 \rho_{s,t}=\frac12
 \begin{pmatrix}
 1&u\\ \overline u&1
 \end{pmatrix},
 \qquad u=V\chi_s(t).
$$

The proof computes each matrix entry in the original product basis, including the zero action off this two-dimensional span.

### Now read the wall on B

The second partial trace adds another factor of $V$. Its [conditional distribution](../../explainer/index.html#proof/ClockNetwork.Resonance.conditional) is

$$
 P(j\mid t)=
 \frac{1+V^2\cos(2\pi(t-j)/n)}{n}.
$$

Both marginal readings are uniform. At six sites a specified pair agrees with probability $(1+V^2)/6\simeq0.32813$ given the first reading, compared with $1/6$ for independent walls. The cosine removes the sign $s$. The conditional matrix retains that sign.

This calculation uses one joint measurement per trial. Reading A, waiting and then measuring B would introduce an external duration and a rule for the back action of a measurement.

**Files** [ClockModeRead.lean](ClockModeRead.lean) · [ClockTwinEnergy.lean](ClockTwinEnergy.lean) · [ClockTwinRead.lean](ClockTwinRead.lean) · [ClockTwinLaw.lean](ClockTwinLaw.lean)

## 69. A conditional state that obeys its own equation of motion

Move off the discrete clock face for a moment. Replace $u$ in [the conditional matrix](../../explainer/index.html#emergence/68) by $V e^{i\delta\tau}$ at real $\tau$. Let $D_s(\tau)$ denote that operator on the full second-ring space.

The diagonal populations are constant. The coefficient of $|g\rangle\langle h_s|$ has derivative $i\delta u/2$ and its adjoint has the conjugate derivative. Multiplying the matrix on the left and right by the **original** $H$ gives the same two terms with the [appropriate opposite signs](../../explainer/index.html#proof/ClockNetwork.Resonance.generator). This proves, entry by entry,

$$
 \frac{dD_s}{d\tau}=-i[H,D_s].
$$

The [complete theorem](../../explainer/index.html#proof/ClockNetwork.Resonance.autonomous) also proves that every actual conditional state lies on that solution. One spacing between readings is

$$
 \Delta=\frac{2\pi}{n\delta},
 \qquad \tau_t=s\,t\Delta .
$$

The integer representative of a label does not matter because [the orbit is periodic](../../explainer/index.html#proof/ClockNetwork.Resonance.periodic) with period $n\Delta$. Using [the asymptotic frequency](../../explainer/index.html#emergence/66) gives

$$
 \frac{\Delta}{n^3}\longrightarrow\frac1{4\pi}.
$$

At six sites $\Delta\simeq42.9877$ in inverse energy units. This conversion between an integer and a real duration comes from a level spacing. A finer set of angular labels on larger rings has a **longer** physical interval per label in the fixed units of this model.

### Which time has been explained?

The state of the whole pair is stationary. The label on A selects a point on an orbit generated by B's independently specified Hamiltonian. This tests the dynamics of every observable on B, including the phase between the two energy levels. It is stronger than fitting a cosine to a list of positions.

It remains an existence result for an interpolation. The labels cannot detect extra complete turns between samples. The derivative is a consistency check against the Hamiltonian law, which was supplied. There is no theorem about an observer experiencing successive readings, the preparation of the shared state, or the origin of the Hamiltonian law itself.

**Files** [ClockTwinGenerator.lean](ClockTwinGenerator.lean) · [ClockTwinEvolution.lean](ClockTwinEvolution.lean) · [ClockTwinTime.lean](ClockTwinTime.lean)

## 70. Can a separable source pass the same test?

Fix a winding $s$ for the test. Read A's wall at $t$ and on B compare its two overlaps with

$$
 \frac{g\ \pm\ \overline{\chi_s(t)}h_s}{\sqrt 2}.
$$

Assign scores $+1,-1$ and score the orthogonal remainder zero. Use a fixed default label on A when it has no unique wall. [Every trial counts](../../explainer/index.html#proof/ClockNetwork.Resonance.keeps). Call the resulting mean $W$. The test is a trusted, phase-sensitive measurement using the known modes on B.

Independently measure the mean squared deviation of total energy from a real reference $E$. For an ensemble of unnormalized waves $w_i$ whose squared norms sum to one, this is

$$
 \sigma_E^2=\sum_i\|(H_{AB}-E)w_i\|^2.
$$

Choose the mean energy for the variance. The bound below holds for **every** choice of $E$. Any finite mixture of product waves obeys

$$
 \boxed{\delta^2 W^2\le4\sigma_E^2}.
$$

There is no legality or mode-support promise on this separable alternative. It can include any number of walls or incorrect records.

### Why the width matters

Consider one product $f\otimes v$ and a physical basis word $x$ of A. Write $a,b$ for the projections of $v$ onto $g,h_s$. Write $c,d$ for the projections of the corresponding row of $(H_{AB}-E)(f\otimes v)$. That row is

$$
 R_x=((H-E)f)_x v+f_xHv .
$$

Take the determinant. The first term cancels, even if A has a very uncertain energy. Self-adjointness and the level spacing give [exactly](../../explainer/index.html#proof/ClockNetwork.Resonance.spacing_identity)

$$
 ad-bc=\delta f_x ab .
$$

The squared modulus of this determinant is at most $\|v\|^2\|R_x\|^2$ by [two-mode projection](../../explainer/index.html#proof/ClockNetwork.Resonance.determinant). The row contribution $W_x$ has magnitude at most $2|f_x|^2 |a||b|$. Thus

$$
 (\delta W_x)^2\le4\|f_xv\|^2\|R_x\|^2 .
$$

Apply the scalar inequality $t\delta W_x\le\|R_x\|^2+t^2\|f_xv\|^2$. Sum over words and ensemble members. Choosing $t=\delta W/2$ gives the [separable bound](../../explainer/index.html#proof/ClockNetwork.Resonance.separable_width). The use of energy and trusted spectral modes makes this a different test from the [Bell experiment](../../explainer/index.html#emergence/51).

**Files** [ClockTwinProjection.lean](ClockTwinProjection.lean) · [ClockTwinWidth.lean](ClockTwinWidth.lean) · [ClockTwinResidual.lean](ClockTwinResidual.lean) · [ClockTwinWitness.lean](ClockTwinWitness.lean)

## 71. A static copy reproduces all the conditional states

For the shared excitation the [exact score](../../explainer/index.html#proof/ClockNetwork.Resonance.coherent_test) is $W=V>0$. Its total energy equals $2+\delta$ with zero width. It violates the separable bound at every size.

Here is an imitation that explains why both parts of the test matter. Let $w(x,y)$ be the amplitude of the original pair. Prepare the classical mixture of unnormalized vectors

$$
 |x\rangle_A\otimes\sum_y w(x,y)|y\rangle_B .
$$

Choose each term with its squared norm and normalize it, or equivalently retain the unnormalized terms as written. This copies the entire basis record of A to a private label and discards that label.

Every quantity with the same A index on its bra and ket is [preserved](../../explainer/index.html#proof/ClockNetwork.Resonance.record_matrix). That includes **the entire conditional density matrix on B at every wall reading**. No improvement in the reconstruction of B or its agreement with the von Neumann equation can separate these sources using only those data.

### The difference appears in energy

The [imitation theorem](../../explainer/index.html#proof/ClockNetwork.Resonance.imitation) simultaneously proves separability, unit mass, preservation of the orbit and score, and an energy cost. Here are the six-site values.

| Source | Score $W$ | RMS error |
|---|---:|---:|
| Shared wave | 0.98427 | 0 |
| Record copy | 0.98427 | 3.29915 |
| Any matching product mixture | 0.98427 | ≥ 0.01199 |

The first two errors use $E=2+\delta$. The copy's value comes from the [finite matrix calculation](../../explainer/index.html#check/time/check_clock_resonance). The [lower bound](../../explainer/index.html#proof/ClockNetwork.Resonance.matching_cost) holds for any reference energy. It does not assert that 0.01199 is achievable.

Since $V\to1$, the required resolution for this sufficient test tightens as $\delta V/2\sim4\pi^2/n^4$. The [squared version](../../explainer/index.html#proof/ClockNetwork.Resonance.global_limit) is proved in Lean. An imprecise measurement that cannot separate these energy widths gives no such certificate.

This witness excludes separable quantum preparations under its assumptions. A table of readings and an unconstrained classical simulation of the apparatus are different questions.

**Files** [ClockTwinTrace.lean](ClockTwinTrace.lean) · [ClockTwinSignal.lean](ClockTwinSignal.lean) · [ClockTwinCopy.lean](ClockTwinCopy.lean)

## 72. Which way does the wave travel?

Complex conjugation exchanges the two winding states and preserves every basis probability. [Even if both observers reveal their entire records](../../explainer/index.html#proof/ClockNetwork.Resonance.same_picture), no diagonal measurement can identify the sign.

For an allowed link $x\leftrightarrow y$ the Hamiltonian coupling is $-1$. Define the oriented probability current for a wave $u$ by

$$
 J_{xy}=2\,\operatorname{Im}(\overline{u_x}u_y).
$$

The difference between the probabilities of the two quadratures $(u_x\mp i u_y)/\sqrt2$ [measures this current](../../explainer/index.html#proof/ClockNetwork.Resonance.quadrature). Reverse the edge and it changes sign. Complex conjugation [also changes its sign](../../explainer/index.html#proof/ClockNetwork.Resonance.reversed). Reading a probability current requires interference.

### Circulation without accumulation

For an eigenstate, use the imaginary part of the eigenvalue equation at each word. [The currents out of each word sum to zero](../../explainer/index.html#proof/ClockNetwork.Resonance.balanced). Pairing opposite links shows zero net drift for any real score assigned to words. This includes the total number of occupied records. In a ground state the stronger [zero current on every link](../../explainer/index.html#proof/ClockNetwork.Resonance.ground_still) follows because linked amplitudes coincide.

In the reduced state of one ring the current on each link is [half the traveling wave's current](../../explainer/index.html#proof/ClockNetwork.Resonance.marginal_entry). At the blank the forward link passes from $(t,c)$ to $(t+1,c+1)$. There are $nq$ such links. Summing each once in this orientation gives

$$
 J_s=s\,v_o^2\sin(2\pi/n).
$$

The result is [strictly positive in one preparation and negative in the other](../../explainer/index.html#proof/ClockNetwork.Resonance.direction). It refers to probability flux across oriented links. A coherent superposition of records need not have an underlying trajectory of writes. The ring is periodic and there is no increasing count of completed turns in this state.

**Files** [ClockContinuity.lean](ClockContinuity.lean) · [ClockReversal.lean](ClockReversal.lean) · [ClockCirculation.lean](ClockCirculation.lean)

## 73. Two calibrations agree only in the limit

One scale comes from the spacing between two energy levels. Another comes from the probability current of one ring. Should the integrated forward flux in a single phase step equal one?

**At every finite size it is strictly smaller.** The reason is visible in the blank amplitude and the discrete phase difference. Write $x=\pi/n$. The sum rule from [the frequency calculation](../../explainer/index.html#emergence/66) gives

$$
 J_+\Delta=
 \frac{x}{\tan x}\,v_o\sum_a v_a .
$$

Because $0<x<\pi/2$, the first factor lies strictly between zero and one. The second factor is positive and at most $\sum_a v_a^2=1$ since $v_o$ is the minimum. This proves the [strict finite inequality](../../explainer/index.html#proof/ClockNetwork.Resonance.slower).

### Large rings

Normalizing the profile between its [pointwise bounds](../../explainer/index.html#proof/ClockNetwork.Resonance.dock_bounds) gives

$$
 \frac1{(1+nr)^2}\le Bv_o^2\le1.
$$

It follows that $n^2v_o^2\to2$ and $n^3J_+\to4\pi$. Combine this with $\Delta/n^3\to1/(4\pi)$ for the [calibration result](../../explainer/index.html#proof/ClockNetwork.Resonance.calibration)

$$
 J_+\Delta\longrightarrow1 .
$$

The approach is slow. At six sites the product is about 0.3424. Even at 48 sites the [numerical check](../../explainer/index.html#check/time/check_clock_resonance) gives about 0.9490.

### Angular resolution

The improved calibration does not make the walls coincide. At a finite size [the visibility is strictly below one](../../explainer/index.html#proof/ClockNetwork.Resonance.partial_contrast). Equality would require a constant shape profile, incompatible with the extra blank potential. Conditional on a wall at $t$, every label on the second ring has [positive probability below](../../explainer/index.html#proof/ClockNetwork.Resonance.broad) $2/n$. Cover any fixed number of labels around the predicted answer. The probability of landing there goes to zero. The angular fringe stays broad.

**Files** [ClockFluxLimit.lean](ClockFluxLimit.lean) · [ClockFiniteRate.lean](ClockFiniteRate.lean)

## 74. A test that no change of time coordinates can evade

The wall readings [fit an orbit](../../explainer/index.html#emergence/69) for either known winding. Perhaps another interpolation could fit any hidden mixture of the two. Permit an experimenter to choose **any real elapsed time** for every reading, even out of order. Require only one solution of the same physical equation on B. Set the time at label 0 to zero by translation.

This is the predicate `Follows` in Lean. There is no assumption that the unknown solution stays in a chosen two-dimensional space.

### An invariant of every solution

Take any two normalized eigenvectors $a,b$ of B with energies $r,s$. For any solution $D(\tau)$ of the von Neumann equation let

$$
 c(\tau)=\langle a|D(\tau)|b\rangle .
$$

Differentiate the finite double sum over physical basis words. The two matrix multiplications give $r c$ and $s c$, respectively. Consequently $c'=i(s-r)c$. Multiply by $e^{-i(s-r)\tau}$. The derivative vanishes everywhere, and [the exact relation](../../explainer/index.html#proof/ClockNetwork.Resonance.same_rate) is

$$
 c(\tau)=e^{i(s-r)\tau}c(0).
$$

Apply this to the two different transitions $g\to h_+$ and $g\to h_-$. They have the same positive gap $\delta$. **Both transition elements must acquire the same phase.** Diagonal energy populations must stay fixed.

### Why there are two tests

The two traveling vectors are orthogonal. Translating both by one site multiplies their overlap by a nontrivial phase, while a change of summation variable leaves it unchanged. The two first-step phases are [different](../../explainer/index.html#proof/ClockNetwork.Resonance.phase_diff) for every $n\ge3$. Thus the transition into one traveling mode [receives nothing](../../explainer/index.html#proof/ClockNetwork.Resonance.separate) from a conditional state supported on the other one and the reference. This makes both elements independently measurable.

**Files** [ClockModeElement.lean](ClockModeElement.lean) · [ClockModeOrbit.lean](ClockModeOrbit.lean) · [ClockWindings.lean](ClockWindings.lean)

## 75. A stationary mixture with a clock table and no orbit

Prepare the forward shared excitation with probability $p$ and its complex conjugate with probability $1-p$. Discard the preparation label. Every pair still has exactly the same total energy. Every complete basis picture [has the same probability](../../explainer/index.html#proof/ClockNetwork.Resonance.mixed_picture) for all $p$. The wall labels therefore show the same strong cosine. This experiment differs from [copying a ring](../../explainer/index.html#emergence/71), which broadens the energy.

At a wall reading $t$, let $c_+,c_-$ be the two transition elements of the conditional state. Writing $\theta_t=2\pi t/n$, the [reduced matrices](../../explainer/index.html#proof/ClockNetwork.Resonance.mixed_density) give

$$
 c_+(t)=\tfrac12 p V e^{i\theta_t},
$$

$$
 c_-(t)=\tfrac12(1-p)V e^{-i\theta_t}.
$$

At label 0 both are real. At label 1 the ratios to their initial values are different whenever both inputs are present. This contradicts [the common phase requirement](../../explainer/index.html#emergence/74).

**Exact result for the wall readout.** All conditional states lie on a single orbit [if and only if](../../explainer/index.html#proof/ClockNetwork.Resonance.oriented_iff) $p=0$ or $p=1$. This statement fixes the readout and the physical Hamiltonian. A different readout [changes the answer](../../explainer/index.html#emergence/77).

### How large is the obstruction?

Allow error even at the starting point. At each reading define $e_t$ as the larger of the absolute errors of the two complex transition elements, comparing the actual conditional state with a proposed orbit. Whatever time the orbit assigns to $t$, Lean proves

$$
 e_0+e_t\ \ge\ p(1-p)V|\sin\theta_t|.
$$

The [proof](../../explainer/index.html#proof/ClockNetwork.Resonance.orbit_error) tracks the magnitude of $(1-p)c_+-pc_-$. It stays fixed along every orbit but goes from zero to the right-hand side in the data. The triangle inequality converts this discrepancy into a bound on the two errors. At six sites, with equal mixing and $t=1$, those errors must sum to at least 0.213. The density matrices matter even though the two experiments agree on all wall statistics.

**Files** [ClockOrientation.lean](ClockOrientation.lean) · [ClockOrbitError.lean](ClockOrbitError.lean)

## 76. The best common phase measurement

Can the same measurement work for both directions without knowing the preparation? Fix the phase convention $\chi(t)=e^{2\pi i t/n}$ for the output labels. Allow an arbitrary measurement on **one entire ring**, with positive effects $E_t$ summing to the identity. In quantum terminology this is a POVM. Define the two first Fourier coefficients

$$
 C_s=\sum_t\overline{\chi(t)}
 \langle g|E_t|h_s\rangle .
$$

These quantify phase response to a fixed convention on the labels. The criterion here is the **smaller squared response**. It does not optimize every possible measure of clock accuracy.

### A budget shared by both signs

For any vector $u$, sum the nonnegative quadratic forms of $E_t$ on $u-\chi(t)g$. The squared pieces give $\|u\|^2+1$ by completeness. Choose

$$
 u=\overline{C_+}h_++\overline{C_-}h_-.
$$

Because the modes are orthogonal, the cross terms subtract twice the squared norm of $u$. What remains is the [universal bound](../../explainer/index.html#proof/ClockNetwork.Resonance.Meter.budget)

$$
 |C_+|^2+|C_-|^2\le1 .
$$

### A measurement reaching equality

Use the symmetric mode $m=(h_++h_-)/\sqrt2$ and the operator $A=|g\rangle\langle m|$. Set

$$
 E_t=\frac{I+\chi(t)A+
 \overline{\chi(t)}A^\dagger}{n}.
$$

To check positivity, resolve a vector along $g,m$ with coefficients $a,b$ and an orthogonal remainder. Multiplying its outcome weight by $n$ gives $|a+\chi(t)b|^2$ plus the squared remainder. Summing the effects cancels the phase terms. The [construction](../../explainer/index.html#proof/ClockNetwork.Resonance.pair_positive) therefore works on every physical input, including invalid words.

The two responses [both equal](../../explainer/index.html#proof/ClockNetwork.Resonance.reaches_half) $1/\sqrt2$. Their smaller square is exactly $1/2$, the [best possible value](../../explainer/index.html#proof/ClockNetwork.Resonance.optimum) over all such measurements. This uses coherent control of two known extended modes. A strictly local alternative appears [below](../../explainer/index.html#emergence/79).

**Files** [ClockMeter.lean](ClockMeter.lean) · [ClockMeterBound.lean](ClockMeterBound.lean) · [ClockMeterForm.lean](ClockMeterForm.lean) · [ClockBalancedMeter.lean](ClockBalancedMeter.lean)

## 77. The same state becomes a clock with a new readout

Keep the mixture from [the failed wall experiment](../../explainer/index.html#emergence/75), including its total energy and its unknown winding. Change only the readout. In either preparation the [balanced effects](../../explainer/index.html#proof/ClockNetwork.Resonance.paired_read) have entries

$$
 \langle g|E_t|g\rangle=
 \langle h_s|E_t|h_s\rangle=1/n ,
$$

$$
 \langle g|E_t|h_s\rangle=
 \frac{\chi(t)}{n\sqrt2} .
$$

The second ring's conditional density for either sign has [the same two-level form](../../explainer/index.html#emergence/68) in its own pair of modes, this time with $u=\chi(t)/\sqrt2$. The two coherences now rotate **together**. Mix the corresponding continuous solutions with weights $p,1-p$. Linearity gives one solution of the unchanged equation on B. It visits every [conditional state](../../explainer/index.html#proof/ClockNetwork.Resonance.decoded_states) at the original positive spacing $\tau_t=t\Delta$.

### Two calibrated readers

Use the same balanced effects to read B. Both clocks have uniform marginal probabilities. Their [conditional law](../../explainer/index.html#proof/ClockNetwork.Resonance.common_clock) is

$$
 P(j\mid t)=
 \frac{1+\tfrac12\cos(\theta_t-\theta_j)}{n}.
$$

It is independent of the proportions of the mixture and of the shape overlap $V$. Every label gives a [different conditional state](../../explainer/index.html#proof/ClockNetwork.Resonance.all_readings), since its distribution has a unique maximum at that label. In particular, even an equal mixture with zero mean circulation passes the full orbit test.

### Is this just relabeling the wall?

No. A wall reading is diagonal in the physical record basis. The balanced measurement compares the reference amplitude to a coherent superposition of two traveling waves. It changes the information accessed. The shared state, the Hamiltonian and the division into two rings stay fixed.

The choice of apparatus is now a substantive input to the emergence question. It can expose a reliable phase relation without assigning the system a unique intrinsic clock observable.

**Files** [ClockMeterTrace.lean](ClockMeterTrace.lean) · [ClockCommonLaw.lean](ClockCommonLaw.lean) · [ClockCommonOrbit.lean](ClockCommonOrbit.lean)

## 78. Why a real detector runs out of readings

The equal mixture is unchanged by complex conjugation in the physical record basis. Consider **any** detector on A whose individual effects are also unchanged. This includes every measurement that merely reads classical words and every classical grouping or randomization of such readings.

If the resulting states of B lie on one Hamiltonian orbit, there can be [at most two distinct conditional states](../../explainer/index.html#proof/ClockNetwork.Resonance.at_most_two). This restriction holds even if every outcome is multiplied by its own real normalization factor. Use nonzero-probability readings when interpreting the normalized states.

### Two phases remain

Conjugation fixes $g$ and exchanges $h_+$ with $h_-$. The shared excitation and the incoherent mixture imply that the conditional matrix has equal populations for the two excited modes, no direct transition between them, and coherence entries $z,\overline z$ from the reference. The [matrix reconstruction](../../explainer/index.html#proof/ClockNetwork.Resonance.mirror_image) holds for the full input space.

On every candidate orbit the three populations are constant. Both coherence entries must rotate by the same unit complex number $r$. At another reading they must still be conjugates, so

$$
 r\overline z=\overline r\,\overline z .
$$

If $z=0$ they never change. Otherwise [the only possibilities](../../explainer/index.html#proof/ClockNetwork.Resonance.two_phases) are $r=1$ and $r=-1$. This proves the restriction on entire matrices, even if an observer invents an arbitrary sequence of durations for the labels. A real detector cannot produce $n\ge3$ distinct states that follow the equation.

### Where did a direction enter?

For the [balanced measurement](../../explainer/index.html#emergence/76), conjugation [maps the effect at $t$ to the effect at $-t$](../../explainer/index.html#proof/ClockNetwork.Resonance.reflected). It preserves the set of outcomes and interchanges some labels. The phase reference in the detector and the decision of which labels increase matter. It would be incorrect to infer from this construction that a reversal-invariant source has selected a future by itself.

**Files** [ClockRealSector.lean](ClockRealSector.lean) · [ClockMirrorMeter.lean](ClockMirrorMeter.lean) · [ClockMirrorOrbit.lean](ClockMirrorOrbit.lean) · [ClockReaderDirection.lean](ClockReaderDirection.lean)

## 79. A detector built from one neighborhood

The optimal measurement uses an entire ring. Can one neighborhood produce a clock even for the equal mixture? Fix a site, called 0. Let $P$ be the projector onto a broken color step there, whether or not any other wall is present. Center the detector and compute its skew commutator,

$$
 S=P-I/n,\qquad K=PH-HP .
$$

Both $S$ and $iK$ are Hermitian. The second measures a signed sum of the currents at site 0. The following detector combines them using a fixed phase convention and the known spacing $\delta$. For outcome $t$ define

$$
 D_t=\delta\cos\theta_t\, S+i\sin\theta_t\, K,
$$

$$
 F_t=\frac1n\left(I+\frac{D_t}{\delta+2}\right).
$$

The output labels are phases of the detector. They are no longer sites at which a wall was found.

### Which sites does it touch?

The diagonal of the Hamiltonian drops out of $K$. For a coupled pair $x,y$ the matrix entry is $P(y)-P(x)$. Writes leave all colors unchanged, so they also drop out. [Only slides at the two incident links](../../explainer/index.html#proof/ClockNetwork.Resonance.incident_iff) can change the flag.

At a link $i,i+1$ the rows must be blank there. The color step is checked at both sites before and after changing just their shared bond color. All other coordinates pass through unchanged. Together the links use rows $-1,0,1$ and incoming bond colors $-1,0,1,2$, with indices taken modulo $n$. The [operator identity](../../explainer/index.html#proof/ClockNetwork.Resonance.local_exchange) holds on the unrestricted basis. Small rings may wrap around the entire system.

### Why these are legitimate probabilities

Each incident slide has [at most one partner](../../explainer/index.html#proof/ClockNetwork.Resonance.one_partner) in each row. The magnitude of the commutator quadratic form is bounded by summing $|u_x u_y|$ over the directed pairs. Replace each product by the average of the two squared magnitudes. The [result](../../explainer/index.html#proof/ClockNetwork.Resonance.exchange_bound) is at most $2\|u\|^2$. Centering a projection gives a bound of $\|u\|^2$ for $S$.

Thus $D_t$ has expectation between $-(\delta+2)$ and $\delta+2$ on every unit vector. This gives [positivity](../../explainer/index.html#proof/ClockNetwork.Resonance.local_positive). Summing over labels cancels sine and cosine, leaving the identity. The background probability is part of the detector. No weak or ambiguous answer is discarded.

**Files** [ClockLocalSlides.lean](ClockLocalSlides.lean) · [ClockWallProbe.lean](ClockWallProbe.lean) · [ClockProbeBound.lean](ClockProbeBound.lean) · [ClockProbeSignal.lean](ClockProbeSignal.lean)

## 80. Local access recovers the orbit at a steep price

On either traveling mode and on the reference the probability of a broken step at zero is $1/n$. Its cross entry is $V/n$. Taking the commutator multiplies that cross entry by the energy difference $\delta$. The [two quadratures](../../explainer/index.html#proof/ClockNetwork.Resonance.cross_probe) therefore have matching gains for either winding, real and imaginary.

Put

$$
 \beta=\frac{\delta V}{n(\delta+2)}.
$$

The local effects have diagonal entries $1/n$ on both modes and [the transition entry](../../explainer/index.html#proof/ClockNetwork.Resonance.local_pair)

$$
 \langle g|F_t|h_s\rangle=
 \frac{\beta e^{i\theta_t}}{n}.
$$

This gives the same argument as for the balanced measurement with $\beta$ replacing $1/\sqrt2$. For every mixture there is one solution passing through [all $n$ distinct states](../../explainer/index.html#proof/ClockNetwork.Resonance.nearby_clock) at $\tau_t=t\Delta$. The first reading is [uniform](../../explainer/index.html#proof/ClockNetwork.Resonance.local_total). With the local device also on B the [conditional law](../../explainer/index.html#proof/ClockNetwork.Resonance.local_law) is

$$
 P(j\mid t)=
 \frac{1+\beta^2\cos(\theta_t-\theta_j)}{n}.
$$

### How much signal remains?

The [one-detector amplitude](../../explainer/index.html#proof/ClockNetwork.Resonance.nearby_limit) satisfies $n^5\beta\to4\pi^2$. With two such detectors the [contrast](../../explainer/index.html#proof/ClockNetwork.Resonance.two_local_limit) falls as $16\pi^4/n^{10}$. These are rates for this construction. The best possible local rate remains open here.

| Sites | Time per step | Local contrast |
|---:|---:|---:|
| 3 | 10.035 | 0.0008362 |
| 4 | 18.473 | 0.0000950 |
| 5 | 29.359 | 0.0000167 |
| 6 | 42.988 | 0.0000039 |

At six sites the agreement probability exceeds chance by just 0.00000065, even though every conditional matrix is distinct. [Compare the same preparation](../../explainer/index.html#time?lab=twins) with coherent access to both whole rings. The resulting contrast is 0.5.

### Checks independent of the proof

The [matrix experiment](../../explainer/index.html#check/time/check_clock_resonance) builds the one-ring operator directly from local writes, slides and defects. It checks all 1,000, 50,625 and 100,000 basis words at sizes three, four and five respectively. At six sites and four colors it uses the 384 legal words, with the allowed links constructed from the same physical rules. It applies both copies to the joint amplitudes, checks the residual, and contracts the readouts. The size sweep through 48 sites uses only the smaller shape problem. Lean supplies the general result.

### What remains to be explained?

A cyclic relation between quantum states can be predicted from a stationary network with a supplied state, local couplings and a measurement rule. A physical direction of passage, a mechanism for preparing that state and an account of what selects an observer's measurement have yet to be derived. Every readout here presumes an available phase convention or a wall basis. No energy eigenstate changes globally in this argument.

**Files** [ClockLocalMeter.lean](ClockLocalMeter.lean) · [ClockLocalResponse.lean](ClockLocalResponse.lean) · [ClockNearbyOrbit.lean](ClockNearbyOrbit.lean) · [ClockNearbyLimit.lean](ClockNearbyLimit.lean) · [check_clock_resonance.py](check_clock_resonance.py)

## 81. How well can one ring guess another’s reading?

A clock can have $n$ distinct states that are hard to tell apart. To test its resolution, ask ring B to guess the label on A in one trial. Allow any fixed $n$-answer measurement on each ring, including access to the entire physical ring. B receives neither the first answer nor the direction of this particular preparation. There is no additional common source. Keep every trial.

The source is the [two-ring mixture](../../explainer/index.html#emergence/75) with probabilities $p_+=p$ and $p_-=1-p$. Both readers know $p$. Require A's labels to be uniform, and require the full conditional states on B to lie on **one orbit of B's Hamiltonian**. Even the elapsed times assigned to the labels may be chosen freely.

With $r=\max(p,1-p)$ the sharp success probability will be

$$
 G_{\max}=\frac{1+r}{n}.
$$

Requiring all $n$ conditional states to be distinct leaves this answer unchanged. The result concerns this one-excitation preparation. A more complicated energy spectrum or a different state can change what a clock can resolve.

### What a single orbit forces

Write $P_t$ for A's effect, $Q_j$ for B's effect. Apply $P_t$ to A's part of the density matrix and trace out A. Let $D_t$ be $n$ times this unnormalized operator on B. With fair labels $D_t$ is already the conditional density matrix. Lean directly requires one orbit for the scaled operators. This version [implies fairness](../../explainer/index.html#proof/ClockNetwork.Resonance.fair_first), since the trace must agree at every reading.

In the basis $g,h_+,h_-$ the only [nonzero entries](../../explainer/index.html#proof/ClockNetwork.Resonance.populations) allowed, besides adjoints, are

$$
\begin{aligned}
(D_t)_{gg}&=\tfrac n2\sum_s p_s (P_t)_{ss},\\
(D_t)_{ss}&=\tfrac n2 p_s (P_t)_{gg},\\
(D_t)_{gs}&=\tfrac n2 p_s (P_t)_{gs}.
\end{aligned}
$$

Each energy population is constant along an orbit. Summing over $t$ uses completeness of $P$. Thus the [three diagonal entries](../../explainer/index.html#proof/ClockNetwork.Resonance.fixed_populations) are $1/2,p/2,(1-p)/2$ for every label. The [two coherences](../../explainer/index.html#proof/ClockNetwork.Resonance.proportional) obey

$$
 (D_t)_{gs}=z_t (D_0)_{gs},
 \qquad |z_t|=1.
$$

Crucially both gaps are $\delta$, so the same $z_t$ occurs in both entries. It need not move by equal increments. This is the constraint that limits synchronization.

**Files** [ClockSectorEntries.lean](ClockSectorEntries.lean) · [ClockGuessState.lean](ClockGuessState.lean) · [ClockGuessOrbit.lean](ClockGuessOrbit.lean)

## 82. A common phase limits agreement

Assign any unit complex number $z_t$ to each measurement label. For a reader $P$ put

$$
 C_s(P)=\sum_t\overline{z_t}\,
   \langle g|P_t|h_s\rangle.
$$

The two coefficients obey [a single bound](../../explainer/index.html#proof/ClockNetwork.Resonance.Meter.arbitrary_budget),

$$
 |C_+(P)|^2+|C_-(P)|^2\le 1.
$$

To see it, take $u=\sum_s\overline{C_s(P)}h_s$. Sum the nonnegative expectations of $P_t$ on the unnormalized vectors $u-z_tg$. Completeness gives the diagonal terms $\|u\|^2+1$. The cross terms subtract $2\sum_s|C_s(P)|^2$. Orthogonality gives $\|u\|^2=\sum_s|C_s(P)|^2$. This argument also works for the decoder $Q$, even when its answers have unequal probabilities.

### Convert that bound into a score

Use the phases forced by [the orbit](../../explainer/index.html#emergence/81). Then $p_s C_s(P)=2(D_0)_{gs}$. This identity works when a weight is zero. Sum $\mathrm{Tr}(Q_t D_t)$ over the possible matching labels. Completeness on B makes the sum of diagonal contributions exactly one. The [full expression](../../explainer/index.html#proof/ClockNetwork.Resonance.score_identity) for $G=\Pr(A=B)$ is

$$
 nG=1+\sum_s p_s\,\mathrm{Re}
   \big(C_s(P)\overline{C_s(Q)}\big).
$$

Each real part is at most half the sum of the two squared magnitudes. Bound each $p_s$ multiplying those squares by the larger prior $r$. Use the coefficient bound twice to get

$$
 G\le (1+r)/n \le 2/n.
$$

The [first bound](../../explainer/index.html#proof/ClockNetwork.Resonance.guess_bound) survives uneven timings, arbitrary decoding and repeated states. It constrains guesses from one pair. Agreement alone cannot establish that a clock is following the required orbit. Sufficiently high agreement can rule one out.

**Files** [ClockPhaseBudget.lean](ClockPhaseBudget.lean) · [ClockGuessTerms.lean](ClockGuessTerms.lean) · [ClockGuessBound.lean](ClockGuessBound.lean)

## 83. How to attain the best synchronized score

Choose the more probable winding $s$ before either ring is read, breaking ties in favor of the forward mode. Let $z_t=e^{2\pi i t/n}$. Use the same device on both rings, with effects

$$
 E_t=\frac{I+z_t |g\rangle\langle h_s|
  +\overline{z_t}|h_s\rangle\langle g|}{n}.
$$

On the selected two-dimensional space the eigenvalues are zero and $2/n$. The orthogonal complement receives equal effects $I/n$. The off-diagonal terms cancel on summing over labels. B needs no message from A.

For the chosen winding the conditional coherence has full gain. For the opposite winding the conditional matrix is [independent of the label](../../explainer/index.html#proof/ClockNetwork.Resonance.tuned_post). It contributes an unchanged diagonal population. Thus the mixture follows [one orbit](../../explainer/index.html#proof/ClockNetwork.Resonance.matched_orbit) at the usual positive sampling interval $\Delta$. The new labels count phase steps in the detector. They need not count displacements of the wall.

The [conditional law](../../explainer/index.html#proof/ClockNetwork.Resonance.selected_law) on B becomes

$$
 \Pr(j\mid t)=\frac{1+r\cos(\theta_t-\theta_j)}{n}.
$$

Its unique maximum is at $j=t$. That distinguishes every pair of conditional states in principle. It also proves that the [upper bound is attained](../../explainer/index.html#proof/ClockNetwork.Resonance.best_guess).

### Three ways to read a clock

| Source at six sites | Balanced | Tuned |
|:--|--:|--:|
| Equal weights | 25% | 25% |
| 90% forward | 25% | 31.67% |
| Pure reverse | 25% | 33.33% |

The [balanced measurement](../../explainer/index.html#proof/ClockNetwork.Resonance.paired_optimal) achieves equality at equal weights while keeping both coherences. At any mixture it still gives $3/(2n)$. The [local detector](../../explainer/index.html#proof/ClockNetwork.Resonance.nearby_score) gives $(1+\beta^2)/n$. [Change the mixture and reader](../../explainer/index.html#time?lab=twins) to see the difference.

### An independent energy check

The forward test of [section 70](../../explainer/index.html#emergence/70) gives $W_+=pV$. The reverse test gives $W_-=(1-p)V$. Orthogonality makes each [blind to the other winding](../../explainer/index.html#proof/ClockNetwork.Resonance.wrong_fringe). The original mixture has [zero energy width](../../explainer/index.html#proof/ClockNetwork.Resonance.mixed_width). A separable imitation matching the stronger signal needs [root mean square error](../../explainer/index.html#proof/ClockNetwork.Resonance.mixed_cost) at least $\delta rV/2$ about any chosen total energy. This is a second experiment using the wall and a phase reading. It is separate from the guessing score.

**Files** [ClockMatchedRead.lean](ClockMatchedRead.lean) · [ClockMatchedOrbit.lean](ClockMatchedOrbit.lean) · [ClockGuessOptimum.lean](ClockGuessOptimum.lean) · [ClockGuessBalanced.lean](ClockGuessBalanced.lean) · [ClockMixedTest.lean](ClockMixedTest.lean)

## 84. Six clocks can agree too often

At equal weights with six sites per ring, [no fair clock on one orbit](../../explainer/index.html#proof/ClockNetwork.Resonance.equal_six) can beat a one-in-four guess. Yet reading the two walls gives **32.813%** agreement. More accurate matching can flag a failure of the proposed dynamics.

The [wall measurement](../../explainer/index.html#proof/ClockNetwork.Resonance.wall_effect) registers the unique broken rule. Give any configuration with multiple defects or no defect label zero to complete the measurement. Neither input has support on those configurations. Thus the [physical agreement](../../explainer/index.html#proof/ClockNetwork.Resonance.wall_score) is

$$
 G_\mathrm{wall}=(1+V^2)/n .
$$

When $V^2>r$, [the data alone exclude a common orbit](../../explainer/index.html#proof/ClockNetwork.Resonance.excess_excludes) within the assumed source and measurement model. As $n$ grows, $V^2$ tends to one. [Eventually this test works](../../explainer/index.html#proof/ClockNetwork.Resonance.eventually_excess) for every fixed nontrivial mixture. When it is inconclusive, [the phase obstruction](../../explainer/index.html#emergence/75) still applies.

### A six-site proof without numerical diagonalization

Write $m$ for the blank amplitude of the positive profile and $S$ for the sum of all 16 amplitudes. Their squares sum to one. Since $4\sin^2(\pi/6)=1$, crossing one edge changes the amplitude by at most $m$. Every legal row [leaves at least one vacancy](../../explainer/index.html#proof/ClockNetwork.Resonance.short_rank). Reversing at most five writes reaches the blank. Consequently every amplitude $x$ lies between $m$ and $6m$.

Sum the following nonnegative slack over all 16 entries,

$$
 (x-m)(6m-x).
$$

If any entry reaches $2m$, a path from the blank must [pass through an entry](../../explainer/index.html#proof/ClockNetwork.Resonance.intermediate_value) between $2m$ and $3m$. Its slack is at least $4m^2$. Hence

$$
 1\le 7mS-100m^2\le 49S^2/400 .
$$

If every entry is smaller than $2m$, use $(x-m)(2m-x)$ instead. This gives $1\le 3mS-32m^2\le9S^2/128$. Both cases give the [rational lower bound](../../explainer/index.html#proof/ClockNetwork.Resonance.six_visibility)

$$
 V^2=S^2/16\ge 25/49>1/2.
$$

The [certified excess](../../explainer/index.html#proof/ClockNetwork.Resonance.six_separation) over one quarter is therefore at least $1/588$. This is a conservative guarantee. The [numerical experiment](../../explainer/index.html#check/time/check_clock_guess) computes the much larger value above from the two physical waves. It also tests the exact score formula against 1,200 random decoders and includes six labels sampled at uneven intervals.

### What the ceiling tells us

Even at a known direction the [best six-label probability](../../explainer/index.html#proof/ClockNetwork.Resonance.forward_six) is only one third. Increasing the ring size in this preparation sends the best exact-label probability to zero. Perfectly predicting a long sequence of distinct ticks would require a different resource.

**Files** [ClockVisibilitySix.lean](ClockVisibilitySix.lean) · [ClockWallMeter.lean](ClockWallMeter.lean) · [ClockGuessSix.lean](ClockGuessSix.lean) · [check_clock_guess.py](check_clock_guess.py)

## 85. Can a stationary system give six perfect ticks?

Yes, if it has enough distinct energies to share. [One pair of rings](../../explainer/index.html#emergence/84) in the earlier preparation allowed six distinct states, yet even the best single-shot guess failed most of the time. Here we give up the restriction to one pair. The construction works for every finite number $d$ of ticks.

**Six ticks use two banks of five rings each.** Each ring can itself have six sites and four colors. There are 60 sites in this example. The [number of rings needed](../../explainer/index.html#emergence/89) counts copies of a two-level system. It is unrelated to the cost of measuring a six-station phase loop with extra Bell pairs.

### The ingredients

Keep the same microscopic wall Hamiltonian $H$ from [section 65](../../explainer/index.html#emergence/65). Fix its size $n$ and number of colors $q$ with $n\ge3$ and $q\nmid n$. Retain all physical states, including multiple defects. Use just two orthonormal waves when preparing one ring,

$$
 g,\qquad h=\frac{h_++h_-}{\sqrt2}.
$$

Here $g$ is the constant legal wave. The two traveling waves have conjugate coefficients and equal energy. Therefore both $g$ and $h$ can be taken real. The [energies](../../explainer/index.html#proof/ClockNetwork.Register.bright_energy) are $1$ and $1+\delta$, where $\delta>0$ depends on $n$. The standing wave $h$ selects neither direction of travel.

Supply $m=d-1$ identical rings per bank. The free Hamiltonian of each bank [acts on one ring at a time](../../explainer/index.html#proof/ClockNetwork.Register.copies_apply) and sums the results. For a product, [overlaps multiply](../../explainer/index.html#proof/ClockNetwork.Register.tensor_dot) and [energies add](../../explainer/index.html#proof/ClockNetwork.Register.tensor_eigen). These statements hold on the unrestricted tensor product.

### Share the excitation count

For $k=0,\ldots,m$, let $b_k$ have $h$ on the first $k$ rings of B and $g$ elsewhere. Put $h$ on the complementary $m-k$ rings of A, giving $a_k$. The two energies are

$$
 E_B(k)=m+k\delta,
$$

$$
 E_A(k)=m+(m-k)\delta.
$$

Both banks have $d$ orthonormal vectors. Every pair has total energy $m(2+\delta)$. Use the normalized state

$$
 |\Omega\rangle=\frac1{\sqrt d}\sum_{k=0}^m
 |a_k\rangle|b_k\rangle.
$$

Its [amplitudes are real](../../explainer/index.html#proof/ClockNetwork.Register.real_preparation). It is an [exact energy eigenstate](../../explainer/index.html#proof/ClockNetwork.Register.sharp) of the two uncoupled banks. A global evolution only multiplies the wave by a common phase. This step specifies the state. The free Hamiltonian does not energetically prefer this superposition over the individual pairs.

**Files** [ClockCopies.lean](ClockCopies.lean) · [ClockProducts.lean](ClockProducts.lean) · [ClockLadder.lean](ClockLadder.lean) · [ClockSeparation.lean](ClockSeparation.lean) · [ClockStanding.lean](ClockStanding.lean)

## 86. Read the same state as a set of matching times

Use $\chi(t)=e^{2\pi i t/d}$. Take two Fourier bases with opposite signs,

$$
 |A_t\rangle=\frac1{\sqrt d}\sum_k
     \chi(tk)|a_k\rangle,
$$

$$
 |B_t\rangle=\frac1{\sqrt d}\sum_k
     \overline{\chi(tk)}|b_k\rangle .
$$

The [finite character sum](../../explainer/index.html#proof/ClockNetwork.Register.four_orth) makes different labels orthogonal. On summing $|A_t\rangle|B_t\rangle$ over $t$, every term with two different counts cancels. Thus [the very same wave](../../explainer/index.html#proof/ClockNetwork.Register.time_decomposition) also equals

$$
 |\Omega\rangle=\frac1{\sqrt d}\sum_t
     |A_t\rangle|B_t\rangle .
$$

### The actual measurement

A's effect for $t$ is the projector onto $A_t$ plus $1/d$ of the identity on the unused subspace. Use the same rule for B. The [effects are positive](../../explainer/index.html#proof/ClockNetwork.Register.Family.element_positive) and [sum to the identity](../../explainer/index.html#proof/ClockNetwork.Register.Family.element_total) on the entire space. They can require coherent control across many rings in the same bank.

A's label is uniform. Contracting with that effect, tracing out A and dividing by $1/d$ gives exactly [the projector onto $B_t$](../../explainer/index.html#proof/ClockNetwork.Register.sample_exact). B can identify it in one shot. The [joint probabilities](../../explainer/index.html#proof/ClockNetwork.Register.joint_table) are

$$
 \Pr(t,j)=\begin{cases}
   1/d & t=j,\\
   0 & t\ne j.
 \end{cases}
$$

Every trial counts. A classical agreement device could reproduce those numbers. The [dynamical test](../../explainer/index.html#emergence/87) and the [coherence test](../../explainer/index.html#emergence/90) ask different questions about the same state.

**Files** [ClockExpansion.lean](ClockExpansion.lean) · [ClockRegisterPhase.lean](ClockRegisterPhase.lean) · [ClockRegisterMeter.lean](ClockRegisterMeter.lean) · [ClockRegisterSource.lean](ClockRegisterSource.lean) · [ClockRegisterRead.lean](ClockRegisterRead.lean)

## 87. The conditional clock follows its own equation

Label zero of B is the equal superposition of the $b_k$. Evolve it using the sum of the actual one-ring Hamiltonians, in units with $\hbar=1$,

$$
 u_B(\tau)=\frac1{\sqrt d}\sum_k
     e^{-i(m+k\delta)\tau}|b_k\rangle .
$$

Differentiate each summand. This gives [the Schrödinger equation](../../explainer/index.html#proof/ClockNetwork.Register.second_runs) at every real time. Its projector satisfies the [von Neumann equation](../../explainer/index.html#proof/ClockNetwork.Register.projector_run). At

$$
 \tau_t=t\,\frac{2\pi}{d\delta}
$$

the coefficient of $b_k$ is a common phase $e^{-im\tau_t}$ times the coefficient in $B_t$. The common phase cancels from the projector. The resulting density is [exactly B conditioned on A](../../explainer/index.html#proof/ClockNetwork.Register.second_tick). The complementary slope of A's energy gives the opposite Fourier sign at the **same positive times**. This proves the [converse conditioning](../../explainer/index.html#proof/ClockNetwork.Register.first_tick) as well.

### What is observed?

There are $d$ distinct, exactly readable samples of one period. The [combined theorem](../../explainer/index.html#proof/ClockNetwork.Register.synchronized) proves that one global energy and these two conditional laws coexist. For a fixed Hamiltonian and initial vector, [uniqueness](../../explainer/index.html#proof/ClockNetwork.Register.unique_run) holds for the continuous solution on the entire space. The discrete correlations by themselves cannot identify the Hamiltonian.

For six-site rings $\delta\approx0.0243604$. A period takes about 257.93 inverse energy units. Each extra ring per bank lets the construction subdivide this same period more finely. It does not count how many periods have elapsed.

Under complex conjugation the prepared state is unchanged and [both labels reverse](../../explainer/index.html#proof/ClockNetwork.Register.reading_reversal). Consequently the agreement and evolution tests can hold with **no preferred direction supplied by the state**. Label direction is a convention of the readout. Comparing conditionals does not establish what a single observer would remember after repeated invasive measurements.

**Files** [ClockRegisterEvolution.lean](ClockRegisterEvolution.lean) · [ClockRegisterTime.lean](ClockRegisterTime.lean) · [ClockRegisterModel.lean](ClockRegisterModel.lean) · [ClockUnitary.lean](ClockUnitary.lean)

## 88. An offset can be measured without reading either clock

Can the measuring apparatus secretly supply the time standard? One way to sharpen the question is to permit only effects $Q_j$ that commute with the free energy $G$ of the measured system. Such an effect is unchanged by a common shift of its time origin.

### One bank alone

If $u,v$ have different energies, then $(E_u-E_v)\langle u|Q_j|v\rangle=0$. A commuting effect [cannot see their relative phase](../../explainer/index.html#proof/ClockNetwork.Register.superselection). This also holds in the presence of degeneracy. For any superposition the expectation [stays fixed](../../explainer/index.html#proof/ClockNetwork.Register.fixed_expectation). With a fair label, success [falls to chance](../../explainer/index.html#proof/ClockNetwork.Register.local_bound), $1/d$.

In particular the perfect local readings of [section 86](../../explainer/index.html#emergence/86) require a phase-sensitive operation on each bank. An apparatus that can only measure locally invariant effects cannot perform them.

### Both banks together

Insert a relative offset $s$ in the state,

$$
 |\Omega_s\rangle=\frac1{\sqrt d}\sum_k
  \chi(sk)|a_k\rangle|b_k\rangle .
$$

The state still has one total energy. In the two time bases its nonzero amplitudes pair $A_t$ with $B_{t-s}$. So $s$ is precisely [the difference of the readings](../../explainer/index.html#proof/ClockNetwork.Register.offset_law), modulo $d$.

The $\Omega_s$ form an orthonormal family, all at the same energy. Project on these vectors and divide the remaining space uniformly among the answers. This [joint measurement](../../explainer/index.html#proof/ClockNetwork.Register.relative_clock) commutes with the total Hamiltonian on the entire two-bank space and returns $s$ with probability one. For example, a relative reading of two with six labels is equally consistent with $(2,0)$ and $(0,4)$.

This gives a measurable relative quantity compatible with total energy. The measurement acts on both banks. It neither yields an absolute time nor demonstrates that two separated observers can implement it with their local resources.

**Files** [ClockReadoutEnergy.lean](ClockReadoutEnergy.lean) · [ClockResponseSum.lean](ClockResponseSum.lean) · [ClockInvariantGuess.lean](ClockInvariantGuess.lean) · [ClockRelativeTime.lean](ClockRelativeTime.lean) · [ClockCompare.lean](ClockCompare.lean)

## 89. How many rings are necessary?

Restrict each ring's initial state space to the same two selected energies. Within the tensor product allow any pure superposition, including arbitrary entanglement among a bank's $m$ rings. Allow a collective measurement of the whole bank and arbitrary times for the $d$ fair labels. Then

$$
 \Pr(\text{correct})\le\frac{m+1}{d}.
$$

For six ticks, four such rings cannot do better than $5/6$. Five suffice for certainty. This is the [exact minimum](../../explainer/index.html#proof/ClockNetwork.Register.five_needed) within this class. The bound does not address a single ring exploiting many other energy levels, different spacings on different rings, or a different generator.

### Count distinct energies

Each of the $2^m$ product vectors has energy $m+k\delta$ for a count $k$ from zero to $m$. [Group terms with the same count](../../explainer/index.html#proof/ClockNetwork.Register.eigen_block) into one vector $v_k$. Its internal superposition never changes except for a common phase. The squared norms of the groups [sum to one](../../explainer/index.html#proof/ClockNetwork.Register.block_mass).

Write $Q_t$ for a positive guessing effect. For vectors $w_k$ carrying any phases, positivity on each difference $w_k-w_l$ gives

$$
 \left\|\sum_k w_k\right\|_{Q_t}^2
 \le (m+1)\sum_k\|w_k\|_{Q_t}^2 ,
$$

where $\|w\|_{Q_t}^2=\langle w|Q_t|w\rangle$. This [finite inequality](../../explainer/index.html#proof/ClockNetwork.Register.coherent_bound) also covers singular effects. Put $w_k=e^{-iE_k\tau_t}v_k$ for the time of the correct answer $t$. Each squared term on the right loses its phase. Sum over labels and use $\sum_t Q_t=I$. Dividing by $d$ proves the [claimed probability bound](../../explainer/index.html#proof/ClockNetwork.Register.ring_bound). More generally, [any $K$ such energy groups](../../explainer/index.html#proof/ClockNetwork.Register.resolution) give $K/d$.

At $m=d-1$ [the clock of section 85](../../explainer/index.html#emergence/85) reaches one. The [minimum theorem](../../explainer/index.html#proof/ClockNetwork.Register.minimum) includes both inequalities. The [numerical check](../../explainer/index.html#check/time/check_clock_register) also tries uneven timings and random decoders.

**Files** [ClockEnergyCount.lean](ClockEnergyCount.lean) · [ClockMultiplicities.lean](ClockMultiplicities.lean) · [ClockRegisterMinimum.lean](ClockRegisterMinimum.lean) · [ClockRegisterSix.lean](ClockRegisterSix.lean)

## 90. Copy the time or copy the energy?

The same clock can be subjected to two different projective measurements with the answer discarded. Compare both with the coherent source. Use a separate yes-or-no measurement that projects onto $\Omega$ and accepts that vector. This is a [complete physical test](../../explainer/index.html#proof/ClockNetwork.Register.accepts) compatible with [total energy](../../explainer/index.html#proof/ClockNetwork.Register.commutes).

| Six ticks | Agree | Accept |
|:--|--:|--:|
| Coherent | 100% | 100% |
| Copy time | 100% | 16.67% |
| Copy energy | 16.67% | 16.67% |

### Copy the time

Make a uniform lottery of the product vectors $A_t\otimes B_t$. This [preserves the entire state of B conditioned on A](../../explainer/index.html#proof/ClockNetwork.Register.imitation_test) for the specified time readout. The ideal clock table survives intact.

The amplitude of each product against $\Omega$ has magnitude $1/\sqrt d$, giving acceptance $1/d$. This is the [best possible for any separable mixture](../../explainer/index.html#proof/ClockNetwork.Register.separable_test). Indeed, for a product $u\otimes v$, Cauchy–Schwarz bounds its squared overlap by $\|u\|^2\|v\|^2/d$. The same estimate sums over the mixture. The lottery has a spread in total energy because within each product the two counts are independent and uniform.

### Copy the energy count

Discard interference between the different $a_k\otimes b_k$ terms. Every component [retains the exact total energy](../../explainer/index.html#proof/ClockNetwork.Register.counted_energy) and the time readings become [independent and uniform](../../explainer/index.html#proof/ClockNetwork.Register.flat_table). With probability $b$ of keeping the original state and $1-b$ of making this copy, the [probability of agreement](../../explainer/index.html#proof/ClockNetwork.Register.match_probability) and the [acceptance rate](../../explainer/index.html#proof/ClockNetwork.Register.match_probability_test) are both

$$
 b+(1-b)/d.
$$

Any positive $b$ beats the separable acceptance bound for $d>1$. Even perfect agreement does not certify the shared excitation, and sharp total energy alone does not make two clocks agree.

### Independent calculations

The [register experiment](../../explainer/index.html#check/time/check_clock_register) checks the standing waves against physical ring matrices for three through six sites. It checks the time samples, offsets, both copies and success probabilities for two through twelve labels. For up to eight rings per bank it also constructs all $2^m$ two-level basis states of one bank. The large product calculations use selected energy coordinates. Lean handles the full ambient measurement and tensor-space statements.

[Explore the three sources](../../explainer/index.html#time?lab=register) and compare agreement against the invariant test.

**Files** [ClockReferenceTest.lean](ClockReferenceTest.lean) · [ClockRegisterCopy.lean](ClockRegisterCopy.lean) · [ClockEnergyCopy.lean](ClockEnergyCopy.lean) · [ClockRegisterNoise.lean](ClockRegisterNoise.lean) · [check_clock_register.py](check_clock_register.py)

## 91. Can the law select the clock?

[The two banks](../../explainer/index.html#emergence/85) keep a perfect common time if prepared in one vector $\Omega$. The free energy of that vector is high. Why would the two banks be found there? We can now give one sufficient interaction, find **exactly how strong it must be**, and quantify sensitivity to preparation error. The proposal supplies the layout and couplings. It does not explain how those arise.

### Use only three consecutive pairs

Set $m=d-1\ge1$. Pair each ring in A with its partner in B. In every pair designate two orthogonal states

$$
 |0\rangle=|h,g\rangle,\quad |1\rangle=|g,h\rangle.
$$

The modes $g,h$ have energies $1,1+\delta$ with $\delta>0$. Both pair states have energy $2+\delta$. The [wire permutation](../../explainer/index.html#proof/ClockNetwork.Selection.same_clock) takes the balanced energy terms of $\Omega$ to the strings

$$
 |k\rangle=|1^k 0^{m-k}\rangle,\qquad 0\le k\le m.
$$

For four cells these read `0000`, `1000`, `1100`, `1110`, `1111`. String labels count excitations on B. The clock labels are the Fourier superpositions of these counts. The construction uses a unary clock as a preparation device. Stepping across the string is not the evolution predicted by conditioning on a reading.

### Three positive terms

Write $P_b=|b\rangle\langle b|$, $P=P_0+P_1$, and $D=|0\rangle-|1\rangle$. Sum the following operators over their available positions to make $K$.

* Charge every cell outside the chosen two modes with $I-P$.
* Charge adjacent `01` with $P_0\otimes P_1$.
* Couple the two center choices with

$$
 P_1\otimes DD^\dagger\otimes P_0.
$$

Drop a missing guard at an endpoint. In the one-cell case both guards drop. This [last operator](../../explainer/index.html#proof/ClockNetwork.Selection.move_act) subtracts amplitudes only when the immediate left neighbor is 1 and the right neighbor is 0. On the allowed strings it joins precisely consecutive $k$. Lean uses half the squared test because $(DD^\dagger)^2=2DD^\dagger$.

Each term [commutes with the free energy](../../explainer/index.html#proof/ClockNetwork.Selection.each_conserves). All three refer to at most three **pairs of rings**. A projector onto $g$ or $h$ can require a whole ring. The construction makes no claim of locality at a single physical site.

**Files** [ClockSelectorPairs.lean](ClockSelectorPairs.lean) · [ClockSelectorWiring.lean](ClockSelectorWiring.lean) · [ClockSelectorBits.lean](ClockSelectorBits.lean) · [ClockSelectorEdges.lean](ClockSelectorEdges.lean) · [ClockSelectorAlgebra.lean](ClockSelectorAlgebra.lean) · [ClockSelectorSupport.lean](ClockSelectorSupport.lean) · [ClockSelectorBasis.lean](ClockSelectorBasis.lean) · [ClockSelectorTests.lean](ClockSelectorTests.lean) · [ClockSelectorRules.lean](ClockSelectorRules.lean) · [ClockSelectorMoves.lean](ClockSelectorMoves.lean) · [ClockSelectorHamiltonian.lean](ClockSelectorHamiltonian.lean)

## 92. Why no other vector can have zero cost

Project an arbitrary, possibly unnormalized vector $u$ onto the string path of [the previous section](../../explainer/index.html#emergence/91). Write $x_k=\langle k|u\rangle$ and $R=\|u\|^2-\sum_k |x_k|^2$. Let $L$ be the sum of the leakage penalties and $F$ the sum of the `01` penalties, each evaluated in $u$.

There are two separate estimates.

$$
 R\le L+F,
$$
$$
 \langle K\rangle_u\ge L+F+S(x),
$$
$$
 S(x)=\sum_{i=0}^{m-1}|x_{i+1}-x_i|^2.
$$

For the [first estimate](../../explainer/index.html#proof/ClockNetwork.Selection.away), project the cells one at a time onto the two allowed modes. The norm squared lost in each step is bounded by the leakage originally present there because the other projectors commute and contract. Expand the final projection in all binary strings. Every string off the path contains at least one `01`. Summing the penalties counts each such string at least once.

For the [second estimate](../../explainer/index.html#proof/ClockNetwork.Selection.ground_bound), look at the guarded move at position $i$ with cells numbered from zero. The amplitudes of its output along strings $i,i+1$ are $x_i-x_{i+1}$ and its negative. No other input amplitude can cancel either of them. Half the squared output norm thus pays for this entire difference. On a superposition supported on the path the [bound is exact](../../explainer/index.html#proof/ClockNetwork.Selection.exact_energy).

### The implication

At zero cost the first inequality puts all the weight on the path. The second forces every amplitude there to be the same complex number. Conversely this constant superposition kills every test. Thus the [kernel](../../explainer/index.html#proof/ClockNetwork.Selection.selection) in the original tensor space is exactly the span of $\Omega$. This argument includes arbitrary wrong local states, entangled errors, and leakage into other states at exactly the same energy.

**Files** [ClockSelectorComplete.lean](ClockSelectorComplete.lean) · [ClockSelectorLeakage.lean](ClockSelectorLeakage.lean) · [ClockSelectorPath.lean](ClockSelectorPath.lean) · [ClockSelectorGradient.lean](ClockSelectorGradient.lean) · [ClockSelectorExact.lean](ClockSelectorExact.lean) · [ClockSelectorGround.lean](ClockSelectorGround.lean) · [ClockSelectorStatic.lean](ClockSelectorStatic.lean)

## 93. The exact coupling threshold

Keep the full free Hamiltonian $H_0$ and add the interaction with strength $a\ge0$.

$$
 H_a=H_0+aK,\quad E_*=m(2+\delta).
$$

The desired state has energy $E_*$ for every $a$. For **every** vector of norm one,

$$
 \langle H_0\rangle\ge E_*-\delta L.
$$

To see this, each pair has free energy at least two, and exactly $2+\delta$ in the selected two-mode subspace. The subspace is invariant, so there is no cross term. The [pairwise estimate](../../explainer/index.html#proof/ClockNetwork.Selection.all_pairs) sums even for an entangled input. Using [the selector bound](../../explainer/index.html#emergence/92) and $0\le L\le m$ gives

$$
 \langle H_a\rangle\ge E_*+(a-\delta)L.
$$

### Compare a vacancy

Put the first $j$ pairs in `1`, then leave the other $m-j$ pairs in $|g,g\rangle$. For $j<m$ the first vacancy blocks any move of the last occupied pair. Vacant centers give zero under $DD^\dagger$. Every vacancy saves exactly $\delta$ and costs exactly $a$. These [orthogonal competitors](../../explainer/index.html#proof/ClockNetwork.Selection.vacancy_energy) have energy $E_*+(m-j)(a-\delta)$.

| Coupling | Minimum | Example |
|---|---|---|
| $a<\delta$ | $m(2+a)$ | all vacant |
| $a=\delta$ | $E_*$ | at least $d$ rays |
| $a>\delta$ | $E_*$ | only $\Omega$ |

For the last row, equality forces zero leakage and zero remaining penalty, giving [uniqueness](../../explainer/index.html#emergence/92). Even the degeneracy of free ring ground states cannot change this conclusion. The [threshold theorem](../../explainer/index.html#proof/ClockNetwork.Selection.threshold) uses the full wall Hamiltonian when $n\ge3$ and $q$ does not divide $n$.

### What this explains

The extra interaction selects a specific synchronized state without a timing schedule. The state is stationary under **both** energies. The [conditional evolution](../../explainer/index.html#emergence/87) follows each bank's **free** Hamiltonian. It does not say that coupling a probe to one bank leaves that evolution undisturbed. A physical preparation mechanism or a reason for the postulated interaction still needs a separate argument.

**Files** [ClockSelectorFloor.lean](ClockSelectorFloor.lean) · [ClockSelectorDiscount.lean](ClockSelectorDiscount.lean) · [ClockSelectorInteraction.lean](ClockSelectorInteraction.lean) · [ClockSelectorAbove.lean](ClockSelectorAbove.lean) · [ClockSelectorVacancy.lean](ClockSelectorVacancy.lean) · [ClockSelectorCompetitor.lean](ClockSelectorCompetitor.lean) · [ClockSelectorVacantStates.lean](ClockSelectorVacantStates.lean) · [ClockSelectorThreshold.lean](ClockSelectorThreshold.lean) · [ClockSelectorPhysical.lean](ClockSelectorPhysical.lean)

## 94. Two mistakes set the preparation gap

How much energy separates $\Omega$ from all orthogonal vectors of norm one? With $a\ge\delta$ the [exact answer](../../explainer/index.html#proof/ClockNetwork.Selection.gap) is

$$
 \Gamma=\min\{a-\delta,\ a r_d\},
$$
$$
 r_d=4\sin^2(\pi/(2d)).
$$

### A missing excitation

Above [threshold](../../explainer/index.html#emergence/93), one vacancy at the end costs $a-\delta$. This competitor is orthogonal to the clock. It sets the gap immediately above threshold.

### A slow drift across the counts

On the path use amplitudes proportional to

$$
 x_k=\cos(\pi(k+1/2)/d).
$$

These add to zero. Their [Rayleigh quotient](../../explainer/index.html#proof/ClockNetwork.Selection.wave_rate) above $E_*$ is $a r_d$. Reflecting a path and repeating both endpoint values gives a cycle of length $2d$. The norm squared doubles, the sum doubles and the strain doubles. The sharp cyclic Poincaré inequality gives

$$
 S(x)\ge r_d\sum_k|x_k|^2
$$

for every centered path. The [first harmonic and its reflection](../../explainer/index.html#proof/ClockNetwork.Selection.first_mode) give equality. Lean works with a complex multiple of the displayed cosine.

### Why a mixture of errors cannot do better

Any vector orthogonal to $\Omega$ has centered path amplitudes. Using [the two estimates](../../explainer/index.html#emergence/92), its energy excess is at least

$$
 (a-\delta)(L+F)+aS(x)
$$

and hence at least $\Gamma(R+\sum_k|x_k|^2)$. This [lower bound](../../explainer/index.html#proof/ClockNetwork.Selection.lower_gap) includes all physical modes. At $a=\delta$ the quotient zero records degeneracy. The first positive excitation above the whole ground space is a separate question.

### A six-tick example

With $n=6,q=4$ and five rings in each bank, $r_6=2-\sqrt3$. At $a=2\delta$ the [exact gap](../../explainer/index.html#proof/ClockNetwork.Selection.twice_spacing) is $(4-2\sqrt3)\delta\approx0.0130547$. The first wave costs less than a vacancy. At $1.05\delta$ a vacancy wins.

**Files** [ClockSelectorReflection.lean](ClockSelectorReflection.lean) · [ClockSelectorPoincare.lean](ClockSelectorPoincare.lean) · [ClockSelectorHarmonic.lean](ClockSelectorHarmonic.lean) · [ClockSelectorMode.lean](ClockSelectorMode.lean) · [ClockSelectorCoercive.lean](ClockSelectorCoercive.lean) · [ClockSelectorWave.lean](ClockSelectorWave.lean) · [ClockSelectorGap.lean](ClockSelectorGap.lean)

## 95. From measured energy to a clock test

In a repeatable preparation with $a>\delta$, measure the mean energy on one sample and the [binary coherence test](../../explainer/index.html#emergence/90) on another. The test accepts the ray $\Omega$. It [commutes with the interacting energy](../../explainer/index.html#proof/ClockNetwork.Selection.invariant) as well as the free energy.

Let $\epsilon=\langle H_a\rangle-E_*$. Removing the component along $\Omega$ changes neither the absolute excess nor the orthogonality of the remainder to $\Omega$. Apply [the sharp gap](../../explainer/index.html#emergence/94) to the remainder and average over any finite mixed preparation. Lean gives

$$
 \Pr(\mathrm{accept})\ge 1-\epsilon/\Gamma .
$$

The [bound](../../explainer/index.html#proof/ClockNetwork.Selection.stable) is tight between zero excess and one gap by mixing the clock with a minimizing competitor. No small error assumption enters the inequality. If $\epsilon>\Gamma$, its right side gives no information.

### A test of entanglement

Every separable mixture has acceptance at most $1/d$. Consequently its [energy excess](../../explainer/index.html#proof/ClockNetwork.Selection.separable_cost) is at least $\Gamma(1-1/d)$. For the six-tick example, excess below $0.01087$ is evidence of entanglement **given this Hamiltonian and calibration**. That sufficient test need not be an optimal separability threshold.

### Scaling

At fixed $a>\delta$, $d^2\Gamma\to a\pi^2$. If the rings also grow and the coupling tracks the excitation spacing, $a=c\delta_n$ with fixed $c>1$, the sharp joint limit is

$$
 n^4d^2\Gamma\longrightarrow8c\pi^4.
$$

There is [no restriction on the relative growth](../../explainer/index.html#proof/ClockNetwork.Selection.double_limit) of $d$ and $n$. Increasing the number of perfectly distinguishable readings costs energy resolution.

### Independent checks

The [spectrum experiment](../../explainer/index.html#check/time/check_clock_selector) uses the spacing computed from the ring matrix for six sites. It constructs all products of two levels per ring through twelve rings, plus a three-level example and complex basis rotations. It diagonalizes the whole resulting matrix, using exact connected blocks for the larger cases. At threshold the ten-ring two-level model has 105 minimizing directions. The theorem guarantees at least six and permits further degeneracy in the full ring model. The numerical count applies only to the stated finite example.

**Files** [ClockSelectorRemainder.lean](ClockSelectorRemainder.lean) · [ClockSelectorFidelity.lean](ClockSelectorFidelity.lean) · [ClockSelectorScale.lean](ClockSelectorScale.lean) · [ClockSelectorCalibration.lean](ClockSelectorCalibration.lean) · [check_clock_selector.py](check_clock_selector.py)

## 96. Can an internal witness remember the time?

The [two banks](../../explainer/index.html#emergence/85) agree on every trial. Can a third observer, with no access to the banks, know their common reading? If this were possible at no cost, the stationary state could distribute many independent records of a time label.

**In this model the answer is no.** Suppose

* The two clock Hamiltonians and the memory Hamiltonian add. The memory may have any finite dimension and internal dynamics.
* The joint state is a mixture of eigenvectors of that sum. Coherences within an eigenspace are allowed.
* Both complete Fourier detectors produce the same answer with probability one. There are $d\ge2$ labels and the energy spacing $\delta$ is nonzero.

Then [every possible measurement on the memory](../../explainer/index.html#proof/ClockNetwork.Witness.stationary) guesses the common label with probability exactly $1/d$. At six ticks that is [one chance in six](../../explainer/index.html#proof/ClockNetwork.Witness.six_hidden). The conclusion concerns a record already present inside the state. A message reporting a clock reading to the witness would change the experiment.

### Where the assumptions enter

The clocks have complementary energy ladders. Keep the notation $a_i,b_j$ for the two sets of count states. The energy on $a_i\otimes b_j$ is

$$
 E_*+(j-i)\delta,
$$

with the difference taken in the integers from $-(d-1)$ to $d-1$. This is the [physical bank Hamiltonian](../../explainer/index.html#proof/ClockNetwork.Witness.bank_ladder) without a selection term. Other energies and degeneracies can exist. The memory is an additional system. Its readout is completely unrestricted, even if that readout uses a phase reference.

The state is stationary, while the hypotheses of [internal intervention](../../explainer/index.html#internal) ask for more. Calling a label a switch also calls for a replacement operation and a test of what changes. Here we first ask the weaker question of whether the memory contains a label at all.

### What remains possible

The [relative offset](../../explainer/index.html#emergence/88) is a different variable. All terms of a fixed offset state have the same energy. One can correlate different offsets with distinct memory states of a common energy. On each trial the memory can then tell how far the banks differ. It still cannot tell which absolute label one bank reads. The [coupled example](../../explainer/index.html#emergence/101) identifies exactly how much interaction suffices to escape the common-label restriction.

**Files** [ClockWitnessNoCopy.lean](ClockWitnessNoCopy.lean) · [ClockWitnessBanks.lean](ClockWitnessBanks.lean)

## 97. Why perfect agreement forces a special state

Consider one pure component of the preparation. Denote the orthogonal time vectors by $A_t$ and $B_t$. They live inside the actual clock spaces. The detectors also return uniformly random answers on their orthogonal complements.

For a unit vector let $N$ be the weight inside both time subspaces, and let $M$ be the weight on the span of the matching products $A_t\otimes B_t$. The [full probability table](../../explainer/index.html#proof/ClockNetwork.Witness.table), traced over the memory, gives

$$
 P(\mathrm{agree})=M+(1-N)/d.
$$

The first term is the probability of two matching sharp labels. If at least one detector uses its uniform part, the chance of a match is $1/d$. Cross terms between the sharp and complementary subspaces vanish because each measurement effect is block diagonal. A memory can be correlated with both the sharp and the remaining parts.

Since $M\le N\le1$, perfect agreement implies $M=N=1$. This holds separately in every component of a mixture because none can score above one. Thus [the most general pure state](../../explainer/index.html#proof/ClockNetwork.Witness.agrees_iff) compatible with perfect agreement is

$$
 u=\sum_t A_t\otimes B_t\otimes w_t,
$$
$$
 \sum_t\|w_t\|^2=1.
$$

The memory vectors $w_t$ need not be normalized, distinct or even nonzero. Their squared norms give the prior probabilities. Measuring A and ignoring B leaves the [unnormalized memory density](../../explainer/index.html#proof/ClockNetwork.Witness.observed) $|w_t\rangle\langle w_t|$. A witness using any complete measurement $\{Q_t\}$ therefore scores

$$
 G=\sum_t\langle w_t|Q_t|w_t\rangle.
$$

The reduction has used only actual probabilities. It assumes neither an ideal initial clock state nor a restriction to the two levels of each physical ring.

**Files** [ClockWitnessOutcome.lean](ClockWitnessOutcome.lean) · [ClockWitnessTotal.lean](ClockWitnessTotal.lean) · [ClockWitnessSupport.lean](ClockWitnessSupport.lean) · [ClockWitnessAgreement.lean](ClockWitnessAgreement.lean) · [ClockWitnessGuess.lean](ClockWitnessGuess.lean)

## 98. Two energies for the same memory vector

The clock labels repeat modulo $d$. The energy ladder has ends. That difference is the entire obstruction.

Take the discrete Fourier transform of the [memory vectors](../../explainer/index.html#emergence/97),

$$
 v_q=d^{-1/2}\sum_t e^{2\pi i qt/d} w_t .
$$

Because the clocks use opposite Fourier signs, the [coefficient](../../explainer/index.html#proof/ClockNetwork.Witness.energy_form) of $a_i\otimes b_j$ in the global vector is $v_q/\sqrt d$ with $q=i-j\bmod d$. Each residue has $d$ count pairs. Their energy shifts in units of $\delta$ are

| Shift | Multiplicity |
|---|---|
| $-q$ | $d-q$ |
| $d-q$ | $q$ |

At $d=6,q=1$ five pairs differ by $-1$ and the wraparound pair differs by $+5$. A nonzero $v_1$ would have to compensate both shifts at exactly the same total energy. A fixed Hamiltonian cannot give one vector two distinct eigenvalues.

### An identity that also prices errors

Write $F$ for the free two-bank operator, $H$ for the memory operator and $J=F\otimes I+I\otimes H$. Let $\sigma^2(e)$ denote $\|(J-E_*-e)u\|^2$. The [exact identity](../../explainer/index.html#proof/ClockNetwork.Witness.variance) is

$$
 \sigma^2(e)=D(e)+\delta^2 C,
$$
$$
 D(e)=\sum_t\|(H-e)w_t\|^2,
$$
$$
 C=\sum_q q(d-q)\|v_q\|^2.
$$

For each $q$ the two integer shifts [average to zero](../../explainer/index.html#proof/ClockNetwork.Witness.average). Their [mean square](../../explainer/index.html#proof/ClockNetwork.Witness.second) is $q(d-q)$. Expanding the squared norms cancels the cross terms even for nonorthogonal memory vectors. Fourier norm preservation gives $D(e)$ in the original labels.

At an exact total energy both nonnegative terms vanish. For $\delta\ne0$ only $v_0$ remains. Inverting the transform gives $w_t=v_0/\sqrt d$ at every label. Thus the full state [factors](../../explainer/index.html#proof/ClockNetwork.Witness.independent) as $\Omega\otimes v_0$. A mixture can mix memory states and energies, but every component has the same pure clock factor. This proves [the chance result](../../explainer/index.html#emergence/96).

**Files** [ClockWitnessFourier.lean](ClockWitnessFourier.lean) · [ClockWitnessBundle.lean](ClockWitnessBundle.lean) · [ClockWitnessMatched.lean](ClockWitnessMatched.lean) · [ClockWitnessAdditive.lean](ClockWitnessAdditive.lean) · [ClockWitnessColumns.lean](ClockWitnessColumns.lean) · [ClockWitnessMoments.lean](ClockWitnessMoments.lean) · [ClockWitnessCancellation.lean](ClockWitnessCancellation.lean) · [ClockWitnessVariance.lean](ClockWitnessVariance.lean) · [ClockWitnessSilence.lean](ClockWitnessSilence.lean) · [ClockWitnessSharp.lean](ClockWitnessSharp.lean)

## 99. The energy cost of a readable timestamp

Suppose a memory can identify the tick with certainty while both clocks still agree. This forces $w_t$ and $w_s$ to be orthogonal whenever $t\ne s$.

Indeed each wrong outcome has zero probability. For a positive measurement effect, vanishing expectation in one vector makes its matrix element against every other vector vanish. Apply this [positivity argument](../../explainer/index.html#proof/ClockNetwork.Witness.orthogonal) to each effect and add them to the identity. It still works if some ticks have zero prior probability.

Consequently every Fourier component has [squared norm](../../explainer/index.html#proof/ClockNetwork.Witness.flat) $1/d$ for a normalized source. Substituting in [the energy identity](../../explainer/index.html#emergence/98),

$$
 \sum_q q(d-q)/d=(d^2-1)/6.
$$

This gives an [energy width bound](../../explainer/index.html#proof/ClockNetwork.Witness.width) even when the center is chosen optimally. For a memory with any private Hamiltonian the standard deviation of the **additive** energy must satisfy

$$
 \sigma\ge|\delta|\sqrt{(d^2-1)/6}.
$$

At six ticks the variance costs at least $35\delta^2/6$. A memory with all its energies equal and orthogonal labels $w_t=|t\rangle/\sqrt d$ attains it. Tracing out this memory leaves exactly the [time lottery](../../explainer/index.html#emergence/90). Its energy expectation can equal the desired energy even while the variance reveals the record.

This is a statement about an existing correlation. A proof that physically operating a particular instrument creates the record would have to supply that instrument.

**Files** [ClockWitnessPerfect.lean](ClockWitnessPerfect.lean) · [ClockWitnessFlat.lean](ClockWitnessFlat.lean) · [ClockWitnessMean.lean](ClockWitnessMean.lean) · [ClockWitnessWidth.lean](ClockWitnessWidth.lean)

## 100. How well can a partial record do?

Keep the clocks in perfect agreement and allow the observer to make mistakes. Let $c_q=q(d-q)$ and $p_q=\|v_q\|^2$. These masses sum to one. For any positive numbers $b_q$, every possible memory detector obeys

$$
 G\le\left(\frac1d\sum_q b_q^{-1}\right)
       \sum_q b_q p_q .
$$

This [weighted inequality](../../explainer/index.html#proof/ClockNetwork.Witness.score_bound) follows by expanding each positive effect in the Fourier components of $w_t$. Bound each cross term by the two diagonal terms with reciprocal weights. Sum over the guesses and use completeness. No assumption of a projective meter or a pure conditional memory enters the upper bound.

### Choose the weights to test energy

For any $\lambda\ge0$ take $b_q=1+\lambda c_q$. With $R=d^{-1}\sum_q b_q^{-1}$ and the free energy variance $\sigma^2$, [the resulting line](../../explainer/index.html#proof/ClockNetwork.Witness.linear_bound) gives

$$
 G\le R(1+\lambda\sigma^2/\delta^2).
$$

### A memory that saturates the bound

Give the memory $d$ orthogonal states of equal energy. Use amplitudes

$$
 r_q=\frac{b_q^{-1}}{\sqrt{\sum_j b_j^{-2}}},
 \qquad v_q=r_q|q\rangle .
$$

Read the conjugate Fourier basis on the memory. The [actual score](../../explainer/index.html#proof/ClockNetwork.Witness.written_score) and variance are

$$
 G_*=\frac{(\sum_q r_q)^2}{d},
 \quad \sigma_*^2=\delta^2\sum_q c_q r_q^2 .
$$

These choices give equality. At any free variance budget $\sigma_*^2$, [no other memory](../../explainer/index.html#proof/ClockNetwork.Witness.limited) can achieve a larger score. The same [bound for mixtures](../../explainer/index.html#proof/ClockNetwork.Witness.mixed_limit) holds by summing the unnormalized inequalities. At $\lambda=0$ the memory is perfect. As $\lambda$ increases without bound the variance goes to zero. A [continuity proof](../../explainer/index.html#proof/ClockNetwork.Witness.coverage) shows that **every intermediate positive budget occurs**. The zero endpoint is [chance](../../explainer/index.html#emergence/96).

So a prediction rate and a measured energy width can test this particular account of what the observer knows. For six ticks $\lambda=0.1$ gives roughly 94.42% success.

**Files** [ClockWitnessWeights.lean](ClockWitnessWeights.lean) · [ClockWitnessScore.lean](ClockWitnessScore.lean) · [ClockWitnessPointer.lean](ClockWitnessPointer.lean) · [ClockWitnessOptimal.lean](ClockWitnessOptimal.lean) · [ClockWitnessSupportLine.lean](ClockWitnessSupportLine.lean) · [ClockWitnessTradeoff.lean](ClockWitnessTradeoff.lean) · [ClockWitnessRange.lean](ClockWitnessRange.lean) · [ClockWitnessMixed.lean](ClockWitnessMixed.lean)

## 101. How much interaction makes the record stationary?

The [free bound](../../explainer/index.html#emergence/99) has a direct implication for an internal controller. Suppose $u$ has unit norm and is an exact eigenstate of $J+V$ at energy $r$, where $J$ is the additive energy. Then

$$
 (J-r)u=-Vu.
$$

The free squared error is at most $\|V\|^2$, with the operator norm taken on the full space. Every [partial-record upper bound](../../explainer/index.html#emergence/100) therefore applies with $\|V\|$ as the width budget. Lean proves it also for [mixtures of interacting eigenstates](../../explainer/index.html#proof/ClockNetwork.Witness.mixed_ceiling).

### A matching interaction

Pick the optimal record of the previous section with memory Hamiltonian zero. Write $z=(J-E_*)u$. This residual is [orthogonal to the target](../../explainer/index.html#proof/ClockNetwork.Witness.centered). The Hermitian term

$$
 V=-|z\rangle\langle u|-|u\rangle\langle z|
$$

sends $u$ to $-z$ and vanishes outside their span. Its [exact norm](../../explainer/index.html#proof/ClockNetwork.Witness.correction) is $\|z\|$. This realizes the [entire optimal curve](../../explainer/index.html#proof/ClockNetwork.Witness.attainable) in stationary eigenstates. In particular, the **minimum interaction norm** for two agreeing clocks and a [perfectly readable third record](../../explainer/index.html#proof/ClockNetwork.Witness.perfectly_readable) is

$$
 g_*=\delta\sqrt{(d^2-1)/6}
$$

for positive spacing. The constructed term generally acts on both banks and the memory. It is global, state dependent in its design and fixed once chosen. It need not select a ground state, provide a causal writing process or satisfy [the intervention conditions](../../explainer/index.html#internal). A local replacement of the recording device is a stronger physical requirement.

### Does a slower clock make it free?

Use the [interval between readings](../../explainer/index.html#emergence/87) $\Delta t=2\pi/(d\delta)$. In units with $\hbar=1$ the [product](../../explainer/index.html#proof/ClockNetwork.Witness.action) obeys

$$
 g_*\Delta t=2\pi\sqrt{(1-d^{-2})/6}.
$$

It is at least $\pi/\sqrt2$ and tends to $2\pi/\sqrt6$. Six ticks with $n=6,q=4$ give $g_*\approx0.058836$, $\Delta t\approx42.9877$ and product $2.52922$. Reducing the spacing makes the necessary coupling weaker while stretching the clock period. This product compares two scales. It does not measure elapsed preparation time.

The [matrix experiment](../../explainer/index.html#check/time/check_clock_witness) tests all sizes from 2 to 12 ticks. It includes nonorthogonal tags, a zero prior, arbitrary memory energies, general measurement effects, extra clock states and the action of the optimal correction. Through six ticks it also diagonalizes the explicit interaction for two choices of parameter. [Try the observer](../../explainer/index.html#time?lab=memory-copy).

**Files** [ClockWitnessCenter.lean](ClockWitnessCenter.lean) · [ClockWitnessCancel.lean](ClockWitnessCancel.lean) · [ClockWitnessPerturb.lean](ClockWitnessPerturb.lean) · [ClockWitnessCoupling.lean](ClockWitnessCoupling.lean) · [ClockWitnessAction.lean](ClockWitnessAction.lean) · [check_clock_witness.py](check_clock_witness.py)

## 102. What happens if the clocks disagree sometimes?

The [third observer](../../explainer/index.html#time?lab=memory-copy) could predict a perfectly shared tick only by paying for an interaction. Restore the free additive energy and change the question. What is the best probability that all three reports agree, if we tolerate some disagreements?

Let $A,B$ be the clocks of [section 85](../../explainer/index.html#emergence/85) with $d\ge2$ possible readings. They use the complete time measurements from [section 97](../../explainer/index.html#emergence/97). The third system $C$ can have any finite dimension, any Hamiltonian and any measurement with $d$ outcomes. The joint state is stationary under the sum of the three energies. We count **every trial**, including a random report from a detector outside its intended modes.

* $S$ is the probability that $A$ and $B$ agree.
* $T$ is the probability that $A,B,C$ all report the same tick. The memory has no access to either clock's report.

### Three clocks with six ticks

| Minimum required $S$ | Best possible $T$ | How the value is established |
| --- | --- | --- |
| None | $3/4$ | An upper bound and [three identical banks](../../explainer/index.html#proof/ClockNetwork.Witness.six_realizes) meeting it |
| $99/100$ | Between 0.30946712 and 0.30946713 | [Rational bounds](../../explainer/index.html#proof/ClockNetwork.Witness.six_certificates) differing by $10^{-8}$ |
| $1$ | $1/6$ | [Perfect agreement](../../explainer/index.html#proof/ClockNetwork.Witness.exact_end) prevents any advantage for the third observer |

In the first row the optimal example has $S=127/162$. A stricter requirement on the first two clocks can reduce the number of trials on which all three agree. [Move the requirement](../../explainer/index.html#time?lab=triple) to see the transition. A frequency among just the agreeing pairs would be $T/S$ for $S>0$. That is a different statistic.

### Full detector accounting

For each clock, project onto the sharp time vectors and retain a separate branch for every coordinate of the orthogonal remainder. Return the sharp label if present, otherwise choose a uniform label independently. The sum over these alternatives [recovers the detector effects](../../explainer/index.html#proof/ClockNetwork.Witness.reports_effect) even on off-diagonal operators. The [total weight](../../explainer/index.html#proof/ClockNetwork.Witness.branch_total) is one.

Write $N$ for the weight in the two clock subspaces together and $M$ for the weight on equal sharp labels. The full pair score is $S=M+(1-N)/d$. Let $w_t$ be the remaining memory vector in the branch with both sharp labels equal to $t$, and $Q_t$ the memory effect. Then

$$
 T_{\mathrm{sharp}}=\sum_t\langle w_t,Q_t w_t\rangle,
$$

$$
 T_{\mathrm{sharp}}\le T\le T_{\mathrm{sharp}}+\frac{1-N}{d}.
$$

The [second bound](../../explainer/index.html#proof/ClockNetwork.Witness.three_le) holds because a single uniform report matches the memory with probability $1/d$ at most. On the sharp grid ($N=1$) the two bounds coincide.

**Files** [ClockWitnessRefinement.lean](ClockWitnessRefinement.lean) · [ClockWitnessAllTrials.lean](ClockWitnessAllTrials.lean) · [ClockWitnessBranches.lean](ClockWitnessBranches.lean) · [ClockWitnessThree.lean](ClockWitnessThree.lean)

## 103. Why a wrapped diagonal cannot stay coherent

Resolve a stationary preparation into pure vectors of definite total energy. Their squared norms carry the mixing probabilities, so a linear inequality for these vectors can be summed. Different energies may occur and the eigenspaces may be degenerate.

For one such vector $u$ let $z_{ij}$ be the memory vector obtained by projecting the two banks onto count states $a_i,b_j$. For $q=i-j$ modulo $d$, define

$$
 N_q=\sum_i\|z_{i,i-q}\|^2,\qquad M_q=\|v_q\|^2,
$$

$$
 v_q=\frac1{\sqrt d}\sum_i z_{i,i-q}.
$$

Here $i-q$ in a subscript is reduced to the range from $0$ through $d-1$. Each $v_q$ is exactly [one Fourier component](../../explainer/index.html#proof/ClockNetwork.Witness.readback) of the equal-time memory vectors $w_t$. Thus $\sum_q M_q=M$ and $\sum_q N_q=N$. The calculation applies to general states even when $M<N$.

### One residue, two energies

For a given $q$ the ordinary energy difference divided by $\delta$ can be $-q$ in $d-q$ positions or $d-q$ in $q$ positions. A projected memory vector must have exactly the [complementary energy](../../explainer/index.html#proof/ClockNetwork.Witness.complement). The two possible memory energies differ by $d\delta$. Since $\delta\ne0$, vectors in different groups are orthogonal.

Within each group, Cauchy–Schwarz bounds the norm squared of the sum by the size of the group times the sum of norms squared. Add the two bounds and use the larger size. With

$$
 c_q=\max(q,d-q),\qquad \alpha_q=c_q/d
$$

this gives the [central constraint](../../explainer/index.html#proof/ClockNetwork.Witness.constrained)

$$
 M_q\le\alpha_q N_q,\qquad
 \sum_q M_q/\alpha_q\le N .
$$

For six ticks and $q=2$, four terms can interfere at one energy and two at the other. Hence $M_2\le 2N_2/3$. For $q=0$ all six can add. This argument is why exact energy conservation matters even though the tick labels themselves are periodic.

**Files** [ClockWitnessReadback.lean](ClockWitnessReadback.lean) · [ClockWitnessExtract.lean](ClockWitnessExtract.lean) · [ClockWitnessMultiplicity.lean](ClockWitnessMultiplicity.lean) · [ClockWitnessCoherent.lean](ClockWitnessCoherent.lean) · [ClockWitnessSameSpan.lean](ClockWitnessSameSpan.lean) · [ClockWitnessWeightsGrid.lean](ClockWitnessWeightsGrid.lean) · [ClockWitnessConstraint.lean](ClockWitnessConstraint.lean)

## 104. How much synchronization does agreement certify?

Imagine measuring the clocks on many copies and finding $S=1-\varepsilon$. How often would a fresh copy pass the [joint check](../../explainer/index.html#emergence/90) for the original synchronized state $\Omega$?

The answer for these additive stationary states is [at least](../../explainer/index.html#proof/ClockNetwork.Witness.mixed_robust)

$$
 F=\operatorname{Tr}(\rho_{AB}|\Omega\rangle\langle\Omega|)
 \ \ge\ 1-d\varepsilon.
$$

The zero Fourier component is [exactly the projection onto $\Omega$](../../explainer/index.html#proof/ClockNetwork.Witness.overlap), with the memory ignored. Thus $F=M_0$. All the other residues have capacity at most $(d-1)/d$. On each of those residues $dM_q\le(d-1)N_q$. At zero, $dM_0\le(d-1)N_0+M_0$. The weight outside the grid contributes $1/d$ per unit to agreement, also at most $(d-1)/d$. Summing proves the result.

For six ticks and 99% agreement, this gives at least 94% acceptance. The separable ceiling from [section 90](../../explainer/index.html#emergence/90) is $1/6$. This inference needs stationarity. A classical lottery of matching time states can reach $S=1$ if the additive stationarity condition is dropped.

### Why the factor d is sharp

For $0\le\varepsilon\le1/d$, use the [three-bank construction](../../explainer/index.html#emergence/106) on two residues only. Set $M_0=1-d\varepsilon$ and $M_1=(d-1)\varepsilon$. Their required populations add to one since $\alpha_1=(d-1)/d$. The two banks agree with probability $1-\varepsilon$ and [the bound is attained](../../explainer/index.html#proof/ClockNetwork.Witness.exact_overlap). A fixed absolute error in the measured agreement becomes less informative as the number of ticks increases.

**Files** [ClockWitnessOverlap.lean](ClockWitnessOverlap.lean) · [ClockWitnessRobust.lean](ClockWitnessRobust.lean) · [ClockWitnessSharpness.lean](ClockWitnessSharpness.lean)

## 105. The exact ceiling for a shared tick

For an adjustable $a\ge0$ choose the positive weights

$$
 b_q=\alpha_q^{-1}+a(\alpha_q^{-1}-1),
$$

$$
 L(a)=\frac1d\sum_q b_q^{-1}.
$$

Apply the [weighted prediction inequality](../../explainer/index.html#emergence/100) to the sharp part of the score. Since $\sum_q M_q/\alpha_q\le N$, it gives

$$
 T\le L(a)\big((1+a)N-aM\big)+(1-N)/d .
$$

The zero residue alone gives $L(a)\ge 1/d$. Substitute $S=M+(1-N)/d$. As $a\ge0$, the remaining leakage term is covered by the right side of the [following bound](../../explainer/index.html#proof/ClockNetwork.Witness.mixed_three), valid for mixtures too.

$$
 \boxed{T\le L(a)\big(1+a(1-S)\big)}
$$

Each choice of $a$ gives a straight line above every achievable pair $(S,T)$. If only $S\ge b$ is known, substitute $b$ in the bound.

### No requirement on the first pair

Set $a=0$. The resulting horizontal ceiling is $\sum_q c_q/d^2$. To sum the larger counts, start with $\sum_{q=0}^{d-1}q$ and add $d-2q$ whenever $q<(d+1)/2$ with integer division. This yields [two exact values](../../explainer/index.html#proof/ClockNetwork.Witness.parity_ceiling)

$$
 T\le
 \begin{cases}
 3/4 & d\text{ even},\\
 3/4 + 1/(4d^2)&d\text{ odd}.
 \end{cases}
$$

Three ticks give $7/9$. Six give $27/36=3/4$. Even at the smallest nontrivial size $d=2$ the three clocks cannot all agree on every trial. The next section constructs states reaching both ceilings.

**Files** [ClockWitnessTangent.lean](ClockWitnessTangent.lean) · [ClockWitnessLimit.lean](ClockWitnessLimit.lean) · [ClockWitnessCeiling.lean](ClockWitnessCeiling.lean) · [ClockWitnessThreeMixed.lean](ClockWitnessThreeMixed.lean)

## 106. Three ordinary banks attain the bound

Put $m=d-1$ identical two-level rings in each bank. In the first bank use count $m-i$ and in the other two use counts $j,k$. Let $\ell=\lfloor m/2\rfloor$. Keep just the triples with

$$
 (m-i)+j+k=m+\ell .
$$

Every term has [the same energy](../../explainer/index.html#proof/ClockNetwork.Witness.array_energy), namely $3m+(m+\ell)\delta$. The third system can therefore use the same Hamiltonian and the same Fourier detector as the second. The banks do not interact.

For each residue $q=i-j\bmod d$ there are $c_q$ retained triples. To see why, note that $k=q+\ell\bmod d$ must be an integer from $0$ through $m$. If $q\le d-q$, keep the $d-q$ ordinary differences $j-i=-q$. Otherwise keep the $q$ with $j-i=d-q$. This chooses exactly the [larger group](../../explainer/index.html#proof/ClockNetwork.Witness.majority_card) and compensates it with the third bank.

### Six ticks

With five rings per bank and seven excitations in total, $k=2+i-j$. The table shows the third count $k$ at each allowed pair of indices. A dash means the required count is out of range.

| $i$ / $j$ | 0 | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- | --- |
| 0 | 2 | 1 | 0 | — | — | — |
| 1 | 3 | 2 | 1 | 0 | — | — |
| 2 | 4 | 3 | 2 | 1 | 0 | — |
| 3 | 5 | 4 | 3 | 2 | 1 | 0 |
| 4 | — | 5 | 4 | 3 | 2 | 1 |
| 5 | — | — | 5 | 4 | 3 | 2 |

Use the **coherent** equal-amplitude superposition of all 27 cells. Each common-time amplitude gets 27 contributions with the same phase. The sum over all six possible common labels gives $T=27/36=3/4$. To compute $S$, add coherently only within fixed $k$. The six multiplicities are $4,5,6,5,4,3$. Their squares sum to 127, so [pair agreement](../../explainer/index.html#proof/ClockNetwork.Witness.six_agreement) is $127/(6\cdot27)$. A lottery over these same cells would give independent uniform times.

### Other weights

Assign amplitude $\sqrt d\, r_q/c_q$ to each retained triple in group $q$, where $r_q$ are real and $\sum_q r_q^2/\alpha_q=1$. The matched memory component becomes $r_q|q+\ell\bmod d\rangle$. The shift by $\ell$ contributes a common phase in the memory measurement. The full readouts give

$$
 S=\sum_q r_q^2,\qquad T=\frac{(\sum_q r_q)^2}{d}.
$$

These are [exact equalities](../../explainer/index.html#proof/ClockNetwork.Witness.array_score) on the physical spaces with both sharp and fallback detector effects.

**Files** [ClockWitnessDominant.lean](ClockWitnessDominant.lean) · [ClockWitnessDistribution.lean](ClockWitnessDistribution.lean) · [ClockWitnessArray.lean](ClockWitnessArray.lean) · [ClockWitnessArrayEnergy.lean](ClockWitnessArrayEnergy.lean) · [ClockWitnessArrayRead.lean](ClockWitnessArrayRead.lean) · [ClockWitnessSixScore.lean](ClockWitnessSixScore.lean)

## 107. How much must the first pair give up?

For a required pair agreement $S\ge b$, choose the [weights of section 105](../../explainer/index.html#emergence/105) and put

$$
 r_q=\frac{b_q^{-1}}{\sqrt{\sum_j b_j^{-2}/\alpha_j}} .
$$

This choice normalizes the physical state from [section 106](../../explainer/index.html#emergence/106). It makes the score equal to the [upper line](../../explainer/index.html#proof/ClockNetwork.Witness.optimal_score) at the corresponding $S$. Because that line decreases or stays flat as agreement increases, no other state or meter can give a better three-way score at the same or a stricter requirement.

### How to read the optimum

1. At $a=0$ every occupied cell has the same amplitude. Let $S_0=\sum_q c_q^2/(d\sum_q c_q)$. If $b\le S_0$, the [unrestricted optimum](../../explainer/index.html#proof/ClockNetwork.Witness.plateau) remains possible.
2. As $a$ increases, $S$ is continuous and tends to one. For $S_0<b<1$, some [finite parameter](../../explainer/index.html#proof/ClockNetwork.Witness.range_of_accuracy) gives $S=b$. This attains the best possible $T=L(a)(1+a(1-b))$.
3. At $b=1$ only the zero residue is needed. The [exact endpoint](../../explainer/index.html#proof/ClockNetwork.Witness.exact_end) is $1/d$. This agrees with the earlier [no-information theorem](../../explainer/index.html#emergence/96).

[The definition of Best](../../explainer/index.html#source/studies/formal/ClockWitnessExact.lean) packages both halves of the statement. It requires an explicit attaining state with three identical banks. Its competitor can be any mixture of additive eigenstates with any finite memory, Hamiltonian and measurement. The [existence theorem](../../explainer/index.html#proof/ClockNetwork.Witness.best_exists) covers every admissible requirement. The conclusion depends on the original two Fourier detectors. For example, reading the energy count on all three banks would be a different task.

### A certificate at 99 percent

For six ticks, take $a=32950891/1000000$. The construction has $S>0.99$ and $T\ge0.30946712$. The same parameter in the upper line gives $T\le0.30946713$ for every competitor at $S\ge0.99$. Lean verifies [both rational inequalities](../../explainer/index.html#proof/ClockNetwork.Witness.six_value) and [the resulting interval for the physical optimum](../../explainer/index.html#proof/ClockNetwork.Witness.six_certificates).

The [matrix calculation](../../explainer/index.html#check/time/check_clock_triple) computes the full detector table, then maximizes the corresponding linear objective in each fixed-energy subspace. It checks all sectors for 2 to 12 ticks. Separate tests include degenerate extra levels outside both clock spaces, randomly rotated memory energies, general memory effects and mixtures. The [interactive curve](../../explainer/index.html#time?lab=triple) uses numerical inversion. The interval above is independent of plotting precision.

A reliable pair is a poor source of an already recorded common label in this additive stationary model. Relative offsets remain available. The existence of any of these correlations still leaves open which records a physical observer can write or replace.

**Files** [ClockWitnessCoefficients.lean](ClockWitnessCoefficients.lean) · [ClockWitnessAttain.lean](ClockWitnessAttain.lean) · [ClockWitnessContinuity.lean](ClockWitnessContinuity.lean) · [ClockWitnessExact.lean](ClockWitnessExact.lean) · [ClockWitnessPrecision.lean](ClockWitnessPrecision.lean) · [ClockWitnessPriceResult.lean](ClockWitnessPriceResult.lean) · [check_clock_triple.py](check_clock_triple.py)

## 108. What can an internal switch actually write?

A stationary observer cannot already hold a perfect copy of the common tick in the [additive model](../../explainer/index.html#emergence/96). Here is a different task with an exact solution. Change the relative alignment of two banks, then leave a record that another observer can read with zero free energy. Test the change by replacing a physical source term as in [Theorem 2 of Internal Interventions](../../explainer/index.html#page/internal/3).

For the [banks of section 88](../../explainer/index.html#emergence/88), let $\chi(r)=e^{2\pi i r/d}$ and
$$
 |\Omega_s\rangle=d^{-1/2}\sum_k\chi(sk)|a_k b_k\rangle,
$$

$$
 |s,j\rangle=|\Omega_s\rangle|j\rangle_M .
$$
Here $s=t_A-t_B$ and all labels are modulo $d$. The pointer $M$ has $d$ orthogonal labels and a zero Hamiltonian. Changing the first bank by $x$ multiplies $a_k$ by $\chi(xk)$. Changing the second by $y$ multiplies $b_k$ by $\chi(-yk)$. The two actions have disjoint supports. Starting in $|0,0\rangle$, [either order](../../explainer/index.html#proof/ClockNetwork.Offset.both_orders) gives $|x-y,0\rangle$ before comparison.

### A joint operation with no external phase reference

On pointer Fourier mode $i$ and offset $s$, apply phase $\chi(-si)$. Act as the identity on the remaining space. Fourier inversion gives the [unitary](../../explainer/index.html#proof/ClockNetwork.Offset.write_unitary)
$$
 W|s,j\rangle=|s,j+s\rangle.
$$
The comparison [preserves free energy](../../explainer/index.html#proof/ClockNetwork.Offset.clock_record) and leaves a definite offset unchanged. A superposition of different offsets can become entangled with the pointer. A bank by itself cannot implement this comparison. The construction assumes access to both banks together, the chosen energy eigenvectors and a pointer initialized in a specified label.

**Files** [ClockOffsetGate.lean](ClockOffsetGate.lean) · [ClockOffsetUnitary.lean](ClockOffsetUnitary.lean) · [ClockOffsetPointer.lean](ClockOffsetPointer.lean) · [ClockOffsetNondemolition.lean](ClockOffsetNondemolition.lean) · [ClockOffsetLocal.lean](ClockOffsetLocal.lean) · [ClockOffsetProgram.lean](ClockOffsetProgram.lean)

## 109. A stationary constraint with two independent controls

Use three binary flags $a,b,c$ for the two dials and the comparison. Keep all eight words in the Hilbert space. Let $p=(x,y)$ be the two settings. The following table gives the device vector $D_{p,l}$ at flag word $l$.

| Word | Bank offset | Pointer | Preceding constraints |
| --- | --- | --- | --- |
| 000 | 0 | 0 | Initialize to $\Omega_0$ with a blank pointer |
| 100 | $x$ | 0 | First dial from 000 |
| 010 | $-y$ | 0 | Second dial from 000 |
| 110 | $x-y$ | 0 | Second dial from 100 and first dial from 010 |
| 111 | $x-y$ | $x-y$ | Compare from 110 |

For each $p$, penalize the component at 000 perpendicular to the initial vector. On each of the five edges penalize $\|u_{\mathrm{target}}-Uu_{\mathrm{source}}\|^2$ with the corresponding gate. Add the squared norms at 001, 011 and 101. This defines the common part $H_c$ by [nine residuals](../../explainer/index.html#source/studies/formal/ClockOffsetRules.lean). Swapping the endpoints and using $U^\dagger$ gives the same edge cost.

At zero cost, the initial amplitude determines every other vector for a fixed setting. The two ways of reaching 110 agree. The [full kernel](../../explainer/index.html#proof/ClockNetwork.Offset.full_kernel) consists of
$$
 Vz=\frac1{\sqrt5}\sum_{p,l\ \mathrm{valid}} z_p |p,l\rangle D_{p,l}.
$$
Any complex table $z$ is allowed, including correlated policies. [Inner products agree](../../explainer/index.html#proof/ClockNetwork.Offset.encode_dot) with those of the setting tables. Thus the common kernel has dimension $d^2$. Each allowed word occurs once. Counting 110 and 111 twice because there are two possible paths would give the wrong probabilities.

The graph supplies a preparation boundary and a comparison rule. Solving its constraints needs no external sequence of pulses. Which operations have been enabled is already part of the design.

**Files** [ClockOffsetFlags.lean](ClockOffsetFlags.lean) · [ClockOffsetRules.lean](ClockOffsetRules.lean) · [ClockOffsetKernel.lean](ClockOffsetKernel.lean) · [ClockOffsetIsometry.lean](ClockOffsetIsometry.lean)

## 110. Two fifths of a source, including its coherences

Each private source acts on its own setting while its own dial flag is zero. Call these readiness projections $R_A,R_B$. At 000 and 010, the first dial has not acted. Holding $y$ fixed, changing $x$ leaves the entire device vector there unchanged. For the second source the same statement holds at 000 and 100.

For an arbitrary complex matrix $M$ acting on the first setting, this proves the [compression identity](../../explainer/index.html#proof/ClockNetwork.Offset.compressed)
$$
 V^\dagger R_A M_A V=\tfrac25(M\otimes I),
$$

$$
 V^\dagger R_B M_B V=\tfrac25(I\otimes M).
$$
The factor is $2/5$ because two allowed words are ready. Taking $M=I$ gives [uniform readiness](../../explainer/index.html#proof/ClockNetwork.Offset.ready_identity) over the entire common space. Taking off-diagonal matrix units also checks coherence between different settings. Counting ready words alone would miss the second test.

A source with normalized vector $\phi$ adds $R_A (I-|\phi\rangle\langle\phi|)_A$. Its expectation on $Vz$ is [two fifths of the input penalty](../../explainer/index.html#proof/ClockNetwork.Offset.source_cost). Zero requires every column of $z$ to be parallel to $\phi$. The other source with vector $\psi$ fixes every row. The only possibilities are [multiples of the product](../../explainer/index.html#proof/ClockNetwork.Offset.pin_product) $z_{xy}=\phi_x\psi_y$. This argument allows complex entries and zeros.

**Files** [ClockOffsetPort.lean](ClockOffsetPort.lean) · [ClockOffsetCompression.lean](ClockOffsetCompression.lean) · [ClockOffsetPin.lean](ClockOffsetPin.lean) · [ClockOffsetPinCost.lean](ClockOffsetPinCost.lean) · [ClockOffsetProduct.lean](ClockOffsetProduct.lean)

## 111. When a selected branch equals a replacement

Write $P_\phi=I-|\phi\rangle\langle\phi|$ and similarly for $\psi$. Define the stationary preparation Hamiltonian
$$
 K_{\phi,\psi}=H_c+R_A P_{\phi,A}+R_B P_{\psi,B}.
$$
All the terms are positive. The [explicit operator](../../explainer/index.html#proof/ClockNetwork.Offset.implements) is built as a sum of squared test maps. The [unique ground ray](../../explainer/index.html#proof/ClockNetwork.Offset.selection) has normalized representative $u_{\phi,\psi}=V(\phi\otimes\psi)$. Neither $H_c$ nor the other source changes when one source is replaced.

### Compare two different operations

* Select the part of the original state with $x=i$.
* Change the first source term to prepare $|i\rangle$ and solve the new stationary law.

The first operation gives $\phi_i u_{|i\rangle,\psi}$ exactly. Both sources may also be fixed at once, giving $\phi_i\psi_j u_{|i\rangle,|j\rangle}$. Any of these projections [remains in the common kernel](../../explainer/index.html#proof/ClockNetwork.Offset.masks_close). The [squared norm](../../explainer/index.html#proof/ClockNetwork.Offset.independent) is the product of the selected probabilities. Whenever this is positive, the [normalized branch and the new ground state](../../explainer/index.html#proof/ClockNetwork.Offset.intervention) agree up to phase. At zero probability the replacement law still has a solution, while there is no branch to condition on.

These identities verify the private controls directly in this example. The choice of tensor factors and the terms that may be replaced are physical inputs to the argument. They cannot in general be inferred from a single stationary state, as illustrated by the [two incompatible responses](../../explainer/index.html#page/internal/2) in the supplied manuscript.

**Files** [ClockOffsetLaw.lean](ClockOffsetLaw.lean) · [ClockOffsetQuadratic.lean](ClockOffsetQuadratic.lean) · [ClockOffsetPenalties.lean](ClockOffsetPenalties.lean) · [ClockOffsetHamiltonian.lean](ClockOffsetHamiltonian.lean) · [ClockOffsetMasks.lean](ClockOffsetMasks.lean) · [ClockOffsetControl.lean](ClockOffsetControl.lean)

## 112. When a real change leaves no visible trace

Read the setting registers, the flags and the pointer in their label bases. Tracing out the banks gives the [joint probability](../../explainer/index.html#proof/ClockNetwork.Offset.readout)
$$
 P(x,y,l,m)=\frac{|\phi_x|^2|\psi_y|^2}{5}
$$
for a valid word with $m=0$ before comparison or $m=x-y$ at 111. All other entries vanish. A blank pointer and a written zero are distinct because the flag differs.

[Try the experiment](../../explainer/index.html#time?lab=offset). At six ticks, forcing $x=4$ and $y=1$ gives a written 3 with probability $1/5$. The remaining $4/5$ is the probability of an unfinished record. The comparison is always correct when it is complete.

If the observer can read the second setting, then $m+y=x$. Summing over $y$, the [unconditional probability](../../explainer/index.html#proof/ClockNetwork.Offset.decoded_law) of reporting $x$ is $|\phi_x|^2/5$. A forced first setting is [recovered exactly on completion](../../explainer/index.html#proof/ClockNetwork.Offset.visible).

When only the pointer and completion bit are read, the law with $x$ forced is
$$
 P(111,m\mid \mathrm{force}\ x)=|\psi_{x-m}|^2/5 .
$$
A [fixed second source](../../explainer/index.html#proof/ClockNetwork.Offset.detects) makes the first setting visible. A [uniform hidden second source](../../explainer/index.html#proof/ClockNetwork.Offset.hides) gives $1/(5d)$ for every written value regardless of $x$. At six ticks each label has probability $1/30$. The physical change and its recoverability have different tests. This calculation concerns the stated label measurements. A coherent detector requires a separate analysis.

**Files** [ClockOffsetReadout.lean](ClockOffsetReadout.lean) · [ClockOffsetResponse.lean](ClockOffsetResponse.lean)

## 113. How much preparation error can go unnoticed?

Use coefficient one for every test in $K_{\phi,\psi}$. For any vector $v$ on all the settings, flags, banks and pointer, Lean proves the [stability inequality](../../explainer/index.html#proof/ClockNetwork.Offset.stability)
$$
 t\left(\|v\|^2-|\langle u_{\phi,\psi}|v\rangle|^2\right)
       \le \langle v|K_{\phi,\psi}|v\rangle .
$$
Here $t$ is the root of $t^3-8t^2+16t-2=0$ in the [rational interval](../../explainer/index.html#proof/ClockNetwork.Offset.bracket)
$$
 0.133801737490\le t\le0.133801737491 .
$$
For example, mean penalty $0.001$ guarantees squared overlap above $0.9925$ for a normalized state. Averaging the inequality gives the same guarantee for mixtures.

### From all physical coordinates to five scalars

At 000 subtract the multiple of $u_{\phi,\psi}$ that cancels the projection onto $\phi\otimes\psi\otimes|0,0\rangle$. This [preserves the total penalty](../../explainer/index.html#proof/ClockNetwork.Offset.shift_energy). Its remaining squared norm is at least the distance squared to the ground ray. At this one word the two private tests and the device initialization test commute. Their sum dominates the projector perpendicular to the product. This [pays for the full remaining mass at 000](../../explainer/index.html#proof/ClockNetwork.Offset.root_bound), even with entanglement between settings and device.

On each valid edge with unitary $U$ use positive endpoint weights $a,b$. Expanding $\|a v-bUu\|^2\ge0$ gives
$$
 \|v-Uu\|^2\ge(1-\tfrac ba)\|u\|^2+(1-\tfrac ab)\|v\|^2.
$$
Individual coefficients can be negative. Assign the weights $(r,a,a,c,e)$ in the order of the [table](../../explainer/index.html#emergence/109). Use $r=2$ and $a=3-t$, then set
$$
 c=(2-t)a-2,\qquad e=\frac{c}{1-t}.
$$
The balance equations $3r-2a=tr$, $2a-r-c=ta$, $3c-2a-e=tc$ and $e-c=te$ give coefficient $t$ at every valid word after including the initial mass. The three invalid words have coefficient one. This [edge sum](../../explainer/index.html#proof/ClockNetwork.Offset.walk) works with arbitrary sector amplitudes. The [final step](../../explainer/index.html#proof/ClockNetwork.Offset.stable_if) applies the private tests only after the sum over setting pairs.

**Files** [ClockOffsetProductBound.lean](ClockOffsetProductBound.lean) · [ClockOffsetInitial.lean](ClockOffsetInitial.lean) · [ClockOffsetTransport.lean](ClockOffsetTransport.lean) · [ClockOffsetProfile.lean](ClockOffsetProfile.lean) · [ClockOffsetEdge.lean](ClockOffsetEdge.lean) · [ClockOffsetWalk.lean](ClockOffsetWalk.lean) · [ClockOffsetPinned.lean](ClockOffsetPinned.lean) · [ClockOffsetStability.lean](ClockOffsetStability.lean)

## 114. An incorrect pointer attains the bound

Suppose $d\ge2$. Use the intended product sources, start the pointer at a nonzero $j$, and transport this state along the same edges. Scale each word by its positive weight from [section 113](../../explainer/index.html#emergence/113). At the end the pointer is $j+x-y$. It is [orthogonal to the intended record](../../explainer/index.html#proof/ClockNetwork.Offset.orth_trial) at every word. Both sources [still cost zero](../../explainer/index.html#proof/ClockNetwork.Offset.trial_sources) because their ready factors are unchanged.

The resulting ratio of energy to squared norm is
$$
 \frac{r^2+2(a-r)^2+2(c-a)^2+(e-c)^2}{r^2+2a^2+c^2+e^2}=t .
$$
The first term in the numerator pays for the wrong initial pointer. The other terms are the five scalar edge costs. The [exact equality](../../explainer/index.html#proof/ClockNetwork.Offset.trial_cost) and the universal lower bound identify the [least orthogonal energy](../../explainer/index.html#proof/ClockNetwork.Offset.preparation_gap) for **every** pair of pure source vectors. This also proves that the preparation gap stays fixed as the tick count grows in this normalization. It does not bound the cost of implementing a whole-bank projector with short-range couplings.

**Files** [ClockOffsetTrial.lean](ClockOffsetTrial.lean) · [ClockOffsetTrialNorm.lean](ClockOffsetTrialNorm.lean) · [ClockOffsetTrialEnergy.lean](ClockOffsetTrialEnergy.lean) · [ClockOffsetGap.lean](ClockOffsetGap.lean)

## 115. Does the preparation require a timing signal?

Write $F$ for the sum of the free ring energies on the two banks. Settings, flags and pointer have zero free Hamiltonian. All $\Omega_s$ have the same energy $E=(d-1)(2+\delta)$, so [every encoded policy](../../explainer/index.html#proof/ClockNetwork.Offset.policy_energy) has energy $E$. There is a stronger test. On the **whole** physical Hilbert space,
$$
 [K_{\phi,\psi},F]=0.
$$
To see it, collect the nine residuals into a linear map $T$. The dials and comparison commute with device energy. The initial state is an eigenvector. Hence [applying free energy before the tests](../../explainer/index.html#proof/ClockNetwork.Offset.checks_intertwine) is the same as applying device energy $F'$ to each output, $TF=F'T$. Taking adjoints gives $[T^\dagger T,F]=0$. The two private terms commute separately. Lean [proves the relation](../../explainer/index.html#proof/ClockNetwork.Offset.commutes) and [instantiates the full experiment](../../explainer/index.html#proof/ClockNetwork.Offset.experiment) for the frustrated rings with $n\ge3$ and $q\nmid n$.

The [independent calculation](../../explainer/index.html#check/time/check_clock_offset) verifies the physical two-level spacing on the six-site, four-color ring. It assembles complete preparation matrices on reduced bank spaces, with every setting pair, all eight words and all pointer values. A two-tick test adds a spare coordinate per bank to probe the action outside the chosen ladder. It has dimension 576. Three ticks on the ladder give dimension 1,944. The common kernels have dimensions four and nine. Both selected laws have a single ground ray and gap $0.133801737491$ to displayed precision. The separate label calculations run through twelve ticks.

### What was supplied

An internal setting can control a measurable displacement while all terms preserve free energy. The preparation Hamiltonian specifies the initial alignment, the two possible controls, the joint comparison and the blank pointer. Energy conservation alone cannot supply these choices. The gap above concerns $K$ alone. Adding the free energy to the preparation Hamiltonian produces a [sharp crossing](../../explainer/index.html#emergence/118). Neither a physical relaxation process nor a preferred future follows from this construction.

**Files** [ClockOffsetTensor.lean](ClockOffsetTensor.lean) · [ClockOffsetInvariance.lean](ClockOffsetInvariance.lean) · [ClockOffsetSourceEnergy.lean](ClockOffsetSourceEnergy.lean) · [ClockOffsetRuleEnergy.lean](ClockOffsetRuleEnergy.lean) · [ClockOffsetPhysical.lean](ClockOffsetPhysical.lean) · [ClockOffsetResult.lean](ClockOffsetResult.lean) · [check_clock_offset.py](check_clock_offset.py)

## 116. How visible is the intervention?

Compare two different forced inputs $x$ and $z$. Let $b$ vary from zero to one. Prepare a [pure second source](../../explainer/index.html#proof/ClockNetwork.Offset.biased_unit) with label probabilities
$$
 p_y=(1-b)/d+b\,\mathbf{1}_{y=y_*}.
$$
Its amplitudes are the nonnegative square roots of those numbers. The setting $y_*$ is just the label favored by the preparation. At $b=0$ the source is uniform. At $b=1$ the label is fixed.

Report one symbol for an unfinished comparison and the pointer label $m$ for a finished one. For input $x$ the probability of each finished label is
$$
 P_x(m)=\frac{1-b}{5d}+\frac b5\,\mathbf{1}_{m=x-y_*}.
$$
The two distributions differ only at the two favored outputs. Total variation, half the sum of absolute probability differences, is [exactly $b/5$](../../explainer/index.html#proof/ClockNetwork.Offset.hidden_distance). The unfinished probability $4/5$ is the same in both experiments. With access to the actual $y$, report $m+y$ on completion. Total variation becomes [exactly $1/5$](../../explainer/index.html#proof/ClockNetwork.Offset.public_distance) for **every** normalized second source.

The [interactive comparison](../../explainer/index.html#time?lab=offset) uses $z=x+1$ modulo $d$. Its bars show probabilities over all trials. Dividing by $1/5$ gives the corresponding separation among the completed trials. The score is for these reports. [A joint measurement](../../explainer/index.html#emergence/128) can do better if coherence survives.

**Files** [ClockOffsetBias.lean](ClockOffsetBias.lean) · [ClockOffsetDetectability.lean](ClockOffsetDetectability.lean)

## 117. Restoring the free clock Hamiltonian

An interaction can favor a beautiful clock state and still lose to an idle device. In the [two-source comparison](../../explainer/index.html#emergence/109), write $K$ for the preparation law including both private sources, $F$ for the sum of the free ring Hamiltonians and $a\ge0$ for the strength multiplying $K$. Use the same normalized sources, degenerate flags and pointer in
$$
 H_a=F+aK.
$$
The [earlier selector](../../explainer/index.html#emergence/93) used different penalties and did not write this comparison. Its threshold does not apply here.

There are $m=d-1$ rings on each side, $d\ge2$. A ring has a level at $1$ and a standing wave at $1+\delta$. With the intended controls the prepared state $u$ has exactly $m$ excitations between the two banks. Every offset written by the controls has the same energy. So $K u=0$ and
$$
 H_a u=E u,\qquad E=2m+m\delta.
$$
Yet [all the rings can rest](../../explainer/index.html#proof/ClockNetwork.Offset.vacuum_energy) with free energy $2m$. This is the [floor on the whole space](../../explainer/index.html#proof/ClockNetwork.Offset.floor_all), including the unused states of each ring. Both banks at rest means index $d-1$ on the descending ladder and $0$ on the ascending one. The energy difference makes that initial device [orthogonal](../../explainer/index.html#proof/ClockNetwork.Offset.vacuum_orth) to the intended one.

We have to compare these two energy savings on the **same vector**. Send any initial device through the five legal flag words, acting on it with the dials and the write gate whenever required. The two independent dials commute on the entire device. Their order gives the same state at the join. Since [each branch preserves energy](../../explainer/index.html#proof/ClockNetwork.Offset.sector), a vector beginning in any free energy sector stays in it even after weighting the five branches unequally. In particular, the at-rest alternative can follow every instruction.

**Files** [ClockOffsetFloor.lean](ClockOffsetFloor.lean) · [ClockOffsetCarry.lean](ClockOffsetCarry.lean) · [ClockOffsetSectors.lean](ClockOffsetSectors.lean) · [ClockOffsetVacuum.lean](ClockOffsetVacuum.lean) · [ClockOffsetJoint.lean](ClockOffsetJoint.lean)

## 118. A sharp threshold for an internal intervention

Let $t=0.13380173749\ldots$ be the [gap of the preparation law](../../explainer/index.html#emergence/113). The lowest energy of a normalized state orthogonal to $u$ is **exactly**
$$
 C=2m+at.
$$
The lower bound follows by adding $F\ge2m I$ and $K\ge t I$ on that subspace. To attain it, start both banks at rest, use the indicated source amplitudes and weight the legal words by the [positive five-site profile](../../explainer/index.html#emergence/114). The profile pays one initial pin and the propagation differences. The private pins vanish because a source has not acted on any branch where it is tested. The [same trial](../../explainer/index.html#proof/ClockNetwork.Offset.competitor) has free energy $2m$ and preparation cost $t$.

Decomposing an arbitrary unit vector $v$ along and across $u$ gives the [sharp inequality](../../explainer/index.html#proof/ClockNetwork.Offset.joint_bound)
$$
 \langle H_a\rangle_v \ge E p+C(1-p),
$$

$$
 p=|\langle u,v\rangle|^2.
$$
The [minimum](../../explainer/index.html#proof/ClockNetwork.Offset.ground_minimum) is $\min(E,C)$. Subtracting $E$ defines the signed surplus
$$
 s=at-m\delta.
$$

- **Positive.** The prepared clock is the unique ground ray and the spectral gap above it is $s$.
- **Zero.** The clock ties an orthogonal ground state. Energy minimization cannot select it uniquely.
- **Negative.** The clock remains stationary, but the ground energy lies below it by $-s$.

The [full result](../../explainer/index.html#proof/ClockNetwork.Offset.transition) includes both attainable minima. For each [frustrated physical ring](../../explainer/index.html#proof/ClockNetwork.Offset.physical) the critical coupling is
$$
 a_*=\frac{(d-1)\delta}{t}.
$$
The clock wins strictly above $a_*$. This holds equally for a fixed input, a supported mask, or new normalized sources with no initial support. The last case requires a replacement of the source law. It cannot be implemented by conditioning on a zero-probability outcome.

**Files** [ClockOffsetJointBound.lean](ClockOffsetJointBound.lean) · [ClockOffsetJointSharp.lean](ClockOffsetJointSharp.lean) · [ClockOffsetCrossover.lean](ClockOffsetCrossover.lean) · [ClockOffsetThreshold.lean](ClockOffsetThreshold.lean)

## 119. A frequency certificate made of sixteen integers

A tiny numerical error at a crossing can reverse which state wins. For six sites we can [enclose the splitting](../../explainer/index.html#proof/ClockNetwork.Offset.six_rate) without trusting an eigensolver.

Use the [shape problem](../../explainer/index.html#emergence/66). The sixteen shapes consist of the blank and a triangle of rows $k=1,\ldots,5$, with positions $0\le i<k$. A write takes $(k,i)$ to $(k+1,i)$ or $(k+1,i+1)$ while there is another row. The blank has just one neighbor. Lean proves the [enumeration](../../explainer/index.html#proof/ClockNetwork.Offset.tiles) and the [edge test](../../explainer/index.html#proof/ClockNetwork.Offset.edge_iff) describe the original shapes. The blank pin $4\sin^2(\pi/6)$ equals one. The resulting matrix $M$ has integer entries.

Compute an approximate lowest eigenvector and scale the blank to $10^{21}$. Round all entries to give a positive integer vector $v$. For
$$
 L_0=24360395953998750,
$$
Lean [checks every row](../../explainer/index.html#proof/ClockNetwork.Offset.six_rows) of the [integer table](../../explainer/index.html#source/studies/formal/ClockOffsetSixTable.lean) by reduction to integer arithmetic.
$$
 L_0 v_i\le10^{18}(Mv)_i
$$

$$
 10^{18}(Mv)_i\le(L_0+1)v_i
$$

Why does this certify the physical frequency? Pair these inequalities with the true positive mode $w$. Symmetry moves $M$ onto $w$ and $Mw=\delta w$. Now divide by $10^{18}\langle w,v\rangle>0$. The [enclosure argument](../../explainer/index.html#proof/ClockNetwork.Offset.enclosure) gives
$$
 \frac{L_0}{10^{18}}\le\delta\le
 \frac{L_0+1}{10^{18}}.
$$
Only positivity and the exact rows enter the final proof. This is the level spacing of the chosen wave. Other sectors of the free ring can have smaller splittings.

**Files** [ClockOffsetTriangle.lean](ClockOffsetTriangle.lean) · [ClockOffsetBranches.lean](ClockOffsetBranches.lean) · [ClockOffsetTestVector.lean](ClockOffsetTestVector.lean) · [ClockOffsetSixTable.lean](ClockOffsetSixTable.lean) · [ClockOffsetSixRate.lean](ClockOffsetSixRate.lean)

## 120. Six ticks win and seven lose

Take six sites and four colors on each ring. Let $d$ count the different time labels. In this experiment $d$ also controls how many rings we use. With unit coupling, [uniqueness holds exactly for $2\le d\le6$](../../explainer/index.html#proof/ClockNetwork.Offset.six_cutoff), for every pair of input states. The six sites here specify the device that supplies a level spacing. The [six-party Bell cost](../../explainer/index.html#cost) addresses a separate measurement task.

To see how close the choice is, use the small positive root $t$ of $x^3-8x^2+16x-2=0$. Monotonicity below one [bounds it](../../explainer/index.html#proof/ClockNetwork.Offset.pin_interval) within $10^{-18}$. Combining both rational enclosures at six ticks gives
$$
 0.9103168767012991\le a_*
$$

$$
 a_*\le0.9103168767012992 .
$$
At $a=1$ the [positive margin](../../explainer/index.html#proof/ClockNetwork.Offset.six_surplus) is about $0.011999758$. A seventh label requires another ring on **each** side, adding one excitation in total. The margin drops by $\delta$ to about $-0.012360638$. [Try the threshold](../../explainer/index.html#time?lab=coupling).

For general $a\ge0$, $\delta>0$, the [largest allowed count](../../explainer/index.html#proof/ClockNetwork.Offset.fits_bank) is
$$
 d_{\max}=\left\lceil\frac{at}{\delta}\right\rceil .
$$
A result below two means no qualifying clock. Rounding up follows from the strict inequality $d-1<at/\delta$. If that ratio is already an integer, the next count creates a tie.

### An energy test for the prepared state

Let $\rho$ be any normalized mixture, with measured mean energy $E+\epsilon$. When $s>0$ the [fidelity guarantee](../../explainer/index.html#proof/ClockNetwork.Offset.certified) is
$$
 \langle u|\rho|u\rangle\ge1-\epsilon/s.
$$
It follows by averaging the bound on vectors. An equal energy excess becomes less informative as the crossing approaches. At six ticks and unit coupling an excess of $0.0001$ still certifies more than $99.16\%$ weight on the intended state.

**Files** [ClockOffsetPrecision.lean](ClockOffsetPrecision.lean) · [ClockOffsetCapacity.lean](ClockOffsetCapacity.lean) · [ClockOffsetFidelity.lean](ClockOffsetFidelity.lean)

## 121. How large is the preparation interaction?

Saying $a=1$ chooses a coefficient. To compare energy budgets, we also need the largest possible cost of the whole preparation law. For every pair of normalized sources and every $d\ge2$, the [exact operator norm](../../explainer/index.html#proof/ClockNetwork.Offset.norm_exact) is
$$
 \|K\|=L=5.91728599309\ldots
$$
Here $L$ is the [root in the stated interval](../../explainer/index.html#proof/ClockNetwork.Offset.top_exists) of
$$
 L^3-8L^2+13L-4=0.
$$

### Upper bound

Each private pin costs at most the weight on which its source is ready. The initial pin costs at most the weight of the blank word. This gives diagonal allowances $(3,1,1,0,0)$ on the five valid words in the order $000,100,010,110,111$. Each forbidden word costs at most three including its own rejection. For an edge with isometry $U$ and positive heights $h,k$, set $P=1+k/h$ and $Q=1+h/k$. Expanding $\|hv+kUu\|^2\ge0$ gives
$$
 \|v-Uu\|^2 \le P\|u\|^2+Q\|v\|^2 .
$$
Choose the heights $(2,b,b,c,e)$ where
$$
 b=L-5,\qquad c=(L-3)b-2,
$$

$$
 e=c/(L-1).
$$
They are positive. The cubic makes the coefficient of each legal word after summing [exactly $L$](../../explainer/index.html#proof/ClockNetwork.Offset.upper_walk).

### A state reaching the bound

Choose each input perpendicular to the corresponding requested source. Start with the wrong pointer. Propagate the device along the same paths, with signed heights $(2,-b,-b,c,-e)$. The signs alternate across every edge. The initialization pin, both source bounds and every edge inequality [attain equality together](../../explainer/index.html#proof/ClockNetwork.Offset.saturate). Normalizing gives an eigenstate at $L$. This also proves that [the norm of $aK$](../../explainer/index.html#proof/ClockNetwork.Offset.calibration) is $aL$, independent of the number of time labels.

**Files** [ClockOffsetTop.lean](ClockOffsetTop.lean) · [ClockOffsetBudget.lean](ClockOffsetBudget.lean) · [ClockOffsetUpperWalk.lean](ClockOffsetUpperWalk.lean) · [ClockOffsetUpperState.lean](ClockOffsetUpperState.lean) · [ClockOffsetUpperMass.lean](ClockOffsetUpperMass.lean) · [ClockOffsetCeiling.lean](ClockOffsetCeiling.lean) · [ClockOffsetNorm.lean](ClockOffsetNorm.lean) · [ClockOffsetStrength.lean](ClockOffsetStrength.lean)

## 122. Does the energy zero count against the budget?

Adding a multiple of the identity moves all energies by the same amount. Eigenvectors, energy differences and the predicted records stay fixed. There are two useful ways to price the same apparatus.

1. Charge the positive Hamiltonian exactly as written. This costs $aL$.
2. Allow the zero of energy to float. The [least possible norm](../../explainer/index.html#proof/ClockNetwork.Offset.centered) becomes
$$
 \min_z\|aK-zI\|=aL/2.
$$

For the lower bound, look at the actual endpoint states. The norm is at least $\max(|z|,|aL-z|)$. To [attain the bound](../../explainer/index.html#proof/ClockNetwork.Offset.least_shift), center at $z=aL/2$. Expand the squared norm of the shifted operator on an arbitrary vector and use
$$
 \|Kv\|^2 \le L\langle v,Kv\rangle .
$$
The terms containing $\langle v,Kv\rangle$ cancel. This proves the bound on the entire device.

Given a centered norm budget $B\ge0$, one can afford at most $a=2B/L$. At that coupling, the [necessary and sufficient condition](../../explainer/index.html#proof/ClockNetwork.Offset.under_budget) is
$$
 d\le \left\lceil\frac{2Bt}{L\delta}\right\rceil .
$$
For the original positive operator, remove the factor of two. With six-site, four-color rings the six-tick crossing occurs near $5.386605304$ in the first convention and $2.693302652$ in the second. The exact inequalities at the crossing remain strict.

With $B=1$ the [unshifted rule](../../explainer/index.html#proof/ClockNetwork.Offset.six_unshifted) admits no $d\ge2$ at this ring size. The [centered rule](../../explainer/index.html#proof/ClockNetwork.Offset.six_centered) admits exactly $d=2$. These are constraints on a single family of preparation operators. Different architectures or requirements on spatial locality can change their cost.

**Files** [ClockOffsetCenter.lean](ClockOffsetCenter.lean) · [ClockOffsetConvention.lean](ClockOffsetConvention.lean) · [ClockOffsetUnitBudget.lean](ClockOffsetUnitBudget.lean)

## 123. More labels at a fixed energy budget

Do larger rings give a finer physical time grid? Hold $a>0$ fixed. Require an energy surplus above a chosen margin $\mu$, with $0\le\mu<at$. The [interval between successive conditional readings](../../explainer/index.html#emergence/87) of the free clock bank is
$$
 \Delta\tau=\frac{2\pi}{d\delta}.
$$
The intended history includes branches with different known offsets. For a given offset the conditional orbit has this same interval, with its origin shifted. This calibration makes no prediction for how long an intervention takes.

Define $b=at-\mu$. For every design in this family with $s\ge\mu$, the [finite bound](../../explainer/index.html#proof/ClockNetwork.Offset.fastest) follows from $d\delta\le b+\delta$.
$$
 \Delta\tau\ge\frac{2\pi}{b+\delta}.
$$
Choose $d=\lceil b/\delta\rceil$ as soon as this is at least two. Then $b\le d\delta<b+\delta$ and the [actual surplus](../../explainer/index.html#proof/ClockNetwork.Offset.reserve) obeys
$$
 \mu<s\le\mu+\delta.
$$
Along any sequence of growing ring sizes $n$ with frustrated color choices, the [frequency law](../../explainer/index.html#emergence/66) gives $n^4\delta\to8\pi^2$. Lean proves both the [attained limits](../../explainer/index.html#proof/ClockNetwork.Offset.optimal_rate) and [optimality](../../explainer/index.html#proof/ClockNetwork.Offset.interval_floor) among convergent intervals respecting that margin.
$$
 \frac{d}{n^4}\longrightarrow\frac{b}{8\pi^2},
$$

$$
 s\longrightarrow\mu,\qquad
 \Delta\tau\longrightarrow\frac{2\pi}{b}.
$$

At unit coupling, taking as many labels as possible drives the surplus toward zero and gives an asymptotic interval of about $46.958922$. Setting $\mu=0.01$ instead gives $50.751996$. Finite counts round up, so particular intervals can lie below the limit. The [calculation](../../explainer/index.html#check/time/check_clock_coupling) checks the small matrices, the sixteen integers and the shape problem through 128 sites.

More distinguishable readings fit because the period $2\pi/\delta$ grows. At fixed interaction budget the limiting interval stays positive. This tradeoff concerns the specified rings, wave, private preparation terms and comparison gate. It places no universal lower bound on time.

**Files** [ClockOffsetReserve.lean](ClockOffsetReserve.lean) · [ClockOffsetScaling.lean](ClockOffsetScaling.lean) · [ClockOffsetResolution.lean](ClockOffsetResolution.lean) · [check_clock_coupling.py](check_clock_coupling.py)

## 124. What if the observer waits to read the flag?

The [label experiment](../../explainer/index.html#emergence/116) asks whether a comparison finished and then reads the pointer. Suppose the observer has the **same two registers** but can measure them together. No bank, input dial or earlier flag is available. Does asking about completion first throw away information?

With $x,y$ forced, write $j=x-y$. Denote a blank report by $r=|0,0\rangle$ and a completed one by $z_j=|1,j\rangle$. Their first coordinate is the last flag. Even $z_0$ is orthogonal to $r$. The observer's space has dimension $2d$ because all pointer values exist with either flag.

### Take the partial trace before measuring

Group the [five legal words](../../explainer/index.html#emergence/109) by their first two flags. The first three groups, 00, 10 and 01, each contain only one word. Those three terms therefore contribute separate copies of $|r\rangle\langle r|$. The last group, 11, contains 110 and 111. The joint state of the banks is identical in those two words, since writing a known offset leaves it unchanged. Their amplitudes **add before squaring**. The [reduced state](../../explainer/index.html#proof/ClockNetwork.Flag.local_trace) is
$$
 \rho_j=\frac{3P_r+P_{r+z_j}}{5},
 \qquad P_v=|v\rangle\langle v|.
$$
Here $P_v$ includes the length of $v$. Thus the last term has trace $2/5$ after division by five. The formula follows from the amplitudes of the physical registers. Lean proves it for the response of an arbitrary detector by [partitioning the full vector](../../explainer/index.html#proof/ClockNetwork.Flag.slices), keeping both last-flag amplitudes in each part.

### Six possibilities

A reader that checks completion first succeeds on one fifth of the trials and guesses on the other four fifths, when the second setting is known. For six equally likely inputs that gives $1/3$. A joint measurement can reach about $0.424764$. Both values include every trial. [Explore the difference](../../explainer/index.html#time?lab=flag).

**Files** [ClockFlagWindow.lean](ClockFlagWindow.lean) · [ClockFlagSlice.lean](ClockFlagSlice.lean) · [ClockFlagTrace.lean](ClockFlagTrace.lean)

## 125. What dephasing and a hidden dial remove

Let visibility $\eta$ run from zero to one. With probability $(1-\eta)/2$, reverse the sign of every amplitude in the idle flag block. All label probabilities are unchanged. The interference terms between the two flag values are multiplied by $\eta$. The [observed state](../../explainer/index.html#proof/ClockNetwork.Flag.forced) becomes
$$
 \rho_j(\eta)=\frac{(4-\eta^2)P_r+P_{w_j}}{5},
$$

$$
 w_j=\eta r+z_j .
$$
The definition models phase loss on this register. No classical record of the random sign is supplied. For any later detector, [reading the flag first](../../explainer/index.html#proof/ClockNetwork.Flag.collapsed) and keeping both outcomes is equivalent to $\eta=0$. The subsequent detector can use the flag value, since its two diagonal blocks can be chosen independently.

Now let the second dial have the [biased preparation](../../explainer/index.html#emergence/116). The preferred label $y_*$ is public, the actual $y$ is hidden. With probability $b$ the label is $y_*$, otherwise it is uniform. Tracing out this source gives
$$
 (1-b)\bar\rho+b\,\rho_{x-y_*}(\eta),
$$
where $\bar\rho$ averages over offsets. This [identity for every detector outcome](../../explainer/index.html#proof/ClockNetwork.Flag.biased_report) also covers the original pure coherent source. The orthogonal $y$ records eliminate the cross terms.

When $b=0$, [no measurement here](../../explainer/index.html#proof/ClockNetwork.Flag.blind) can distinguish two forced first settings. When $b>0$, a measurement designed to guess $x-y_*$ also guesses $x$ by adding the known $y_*$. Its success for a uniform $x$ is the [weighted mean](../../explainer/index.html#proof/ClockNetwork.Flag.interpolates) of chance $1/d$ and its performance on the fixed-second-dial problem.

**Files** [ClockFlagVisibility.lean](ClockFlagVisibility.lean) · [ClockFlagRead.lean](ClockFlagRead.lean) · [ClockFlagCollapse.lean](ClockFlagCollapse.lean) · [ClockFlagHidden.lean](ClockFlagHidden.lean) · [ClockFlagGame.lean](ClockFlagGame.lean)

## 126. The best guess of an unknown input

Take $b=1$ first. Let $M_j$ be the measurement effect for answering $j$. A detector can report any of the $d$ offsets, and $\sum_j M_j=I$. Since every state contains the same idle term, that term contributes exactly $(4-\eta^2)/(5d)$ whatever the detector. The problem is to maximize the remaining contribution from $w_j$.

### Upper bound for every detector

Take the unitary Fourier transform of the list $w_j$. Its constant mode has length
$$
 R=\sqrt{1+d\eta^2}
$$
and the other $d-1$ modes have [length one](../../explainer/index.html#proof/ClockNetwork.Flag.mode_weight). This happens because the shared idle amplitude adds coherently only in the constant mode. The written labels are orthogonal. Denote the mode lengths by $\ell_q$. For each effect, apply weighted Cauchy to the inverse Fourier sum with weights $1/\ell_q$. Summing over the answers uses completeness and gives
$$
 \sum_j\langle w_j,M_j w_j\rangle
 \le \frac{(\sum_q\ell_q)^2}{d}.
$$
This is an application of the [same inequality](../../explainer/index.html#proof/ClockNetwork.Witness.score_bound) that bounds a third observer's knowledge of a synchronized time. The mean length is $D=(d-1+R)/d$. Restoring the common term and accounting for the prior and the five words gives the [success ceiling](../../explainer/index.html#proof/ClockNetwork.Flag.bound)
$$
 G_d(\eta)=\frac{(4-\eta^2)/d+D^2}{5}.
$$

**Files** [ClockFlagModes.lean](ClockFlagModes.lean) · [ClockFlagBound.lean](ClockFlagBound.lean)

## 127. A measurement that reaches the ceiling

Write $Z=\sum_k z_k$ and use $R$ from the [mode calculation](../../explainer/index.html#emergence/126). Rotate the written labels to
$$
 h_j=z_j+\frac{\eta}{R}r-\frac{1-1/R}{d}Z.
$$
Taking inner products gives [orthonormal vectors](../../explainer/index.html#proof/ClockNetwork.Flag.orthogonal), with $\langle h_j,w_j\rangle=D$. Project onto the $h_j$ and distribute the unused subspace uniformly among the answers. This defines a complete positive measurement. The projectors alone supply at least the claimed success. Since the [upper bound](../../explainer/index.html#proof/ClockNetwork.Flag.bound) is for all detectors, they [attain it](../../explainer/index.html#proof/ClockNetwork.Flag.exact_reading).

With a hidden biased dial the [exact optimum](../../explainer/index.html#proof/ClockNetwork.Flag.optimal) is
$$
 S_d(\eta,b)=(1-b)/d+bG_d(\eta).
$$
The same detector works at every bias. At zero visibility it reads the written label and guesses uniformly on the blank. The [advantage over that strategy](../../explainer/index.html#proof/ClockNetwork.Flag.gain_formula) simplifies to
$$
 S_d(\eta,b)-S_d(0,b)
$$

$$
 {}=\frac{2b(d-1)(R-1)}{5d^2}.
$$
For $d\ge2$ this is [positive exactly when](../../explainer/index.html#proof/ClockNetwork.Flag.improvement) $b>0$ and $\eta>0$. For a known second setting and six ticks, [the exact interval](../../explainer/index.html#proof/ClockNetwork.Flag.six_rates) for the coherent optimum is
$$
 0.4247639617<S_6(1,1)
$$

$$
 S_6(1,1)<0.4247639618.
$$

The vectors implement a square-root measurement on the signal columns. Its role here is specific to the reduced clock states. In particular, the same calculation would give the wrong result for a detector with access to the actual second setting if one still averaged over that hidden label.

**Files** [ClockFlagCoefficients.lean](ClockFlagCoefficients.lean) · [ClockFlagReader.lean](ClockFlagReader.lean) · [ClockFlagOptimum.lean](ClockFlagOptimum.lean) · [ClockFlagGain.lean](ClockFlagGain.lean)

## 128. Detect a particular change

A second question promises only two possible inputs, $x$ and $z$. Choose one binary test. How far apart can its probabilities of “yes” be? Any grouping of detector outputs into yes or no is covered. This is a distance between distributions, with values from zero to one. Equal-prior success for deciding which experiment ran is one half plus half this distance.

Let $i=x-y_*$ and $j=z-y_*$ be distinct. The common background drops out. By [linearity in the bias](../../explainer/index.html#proof/ClockNetwork.Flag.affine) the difference operator is
$$
 \rho_x-\rho_z=\frac b5(P_{w_i}-P_{w_j}).
$$
Use $F=\sqrt{1+2\eta^2}$ here. It is independent of how many other labels exist. Define
$$
 p=(1/F+1)/2,\qquad q=(1/F-1)/2 .
$$
The two vectors $p w_i+q w_j$ and $q w_i+p w_j$ are [orthogonal](../../explainer/index.html#proof/ClockNetwork.Flag.separate) and have length one. The difference of their projectors multiplied by $F$ equals $P_{w_i}-P_{w_j}$. Thus any event probability difference is bounded by $bF/5$. A detector that [separates these two vectors](../../explainer/index.html#proof/ClockNetwork.Flag.reads_binary) achieves equality. The [optimal separation](../../explainer/index.html#proof/ClockNetwork.Flag.separation) is
$$
 T(\eta,b)=\frac{b\sqrt{1+2\eta^2}}5 .
$$
Checking completion first recovers the [earlier result](../../explainer/index.html#emergence/116) of $b/5$. With full coherence and the second setting known, the separation is $\sqrt3/5$, about 34.64%. This means a correct binary decision about 67.32% of the time. Applying that percentage to six unknown inputs would change the game.

**Files** [ClockFlagPair.lean](ClockFlagPair.lean) · [ClockFlagBinary.lean](ClockFlagBinary.lean) · [ClockFlagBinaryMeter.lean](ClockFlagBinaryMeter.lean) · [ClockFlagSeparation.lean](ClockFlagSeparation.lean)

## 129. What does an energy-preserving observation mean?

So far the local detector is an arbitrary measurement on the comparison flag and pointer. Both registers have zero bare Hamiltonian. The [free bank Hamiltonian](../../explainer/index.html#proof/ClockNetwork.Flag.free) acts on different coordinates, so **all** these effects commute with the free energy. In particular, one can measure the two local registers together without mixing the energy levels of the bare banks.

What if an allowed observable must commute with the [full preparation Hamiltonian](../../explainer/index.html#emergence/117)? Call the lift of a local Hermitian operator $M$ to the entire device $Q$. Lean [identifies the expectation](../../explainer/index.html#proof/ClockNetwork.Flag.probability) for a lifted measurement effect with the full-visibility response in the game. Write
$$
 H_a=F+a(K_c+K_A+K_B)
$$
for the free, common and two private terms. Each private term acts on its own source and its own flag. A [reordering of the test outputs](../../explainer/index.html#proof/ClockNetwork.Flag.transmit) proves $Q$ commutes with both private terms, including on forbidden words.

It follows that when $a\ne0$, the condition $[H_a,Q]=0$ implies [commutation with $K_c$](../../explainer/index.html#proof/ClockNetwork.Flag.shared). This is an operator identity, tested over the whole space. It immediately holds for every [replacement](../../explainer/index.html#proof/ClockNetwork.Flag.change_sources) of the two sources in the sense that $Q$ commutes with the new preparation law as well. No second operating assumption about the replacement states is needed.

**Files** [ClockFlagLift.lean](ClockFlagLift.lean) · [ClockFlagOperator.lean](ClockFlagOperator.lean) · [ClockFlagWiring.lean](ClockFlagWiring.lean) · [ClockFlagCommutation.lean](ClockFlagCommutation.lean)

## 130. An invariant pointer cannot report the intervention

For any nonzero coupling the [exact equivalence](../../explainer/index.html#proof/ClockNetwork.Flag.scalar_iff) is
$$
 [H_a,Q]=0 \quad\Longleftrightarrow\quad M=cI
$$
for a Hermitian operator confined to the comparison flag and pointer. The scalar is real by Hermiticity. Here is why the conclusion extends even to unused states.

1. Choose two uniform sources. By the [previous step](../../explainer/index.html#emergence/129), $Q$ commutes with that preparation law $K$. Its kernel is one-dimensional. Acting on the corresponding history with $Q$ must therefore [multiply it by a scalar](../../explainer/index.html#proof/ClockNetwork.Flag.scalar_on_history). This uses the unique zero of $K$ alone. The ground-state crossing of $H_a$ is immaterial.
2. Inspect the unobserved coordinates of the history. Every offset occurs with nonzero amplitude. The [same scalar](../../explainer/index.html#proof/ClockNetwork.Flag.on_labels) acts on $r$ and on each $r+z_j$, hence on all the $z_j$. By Hermitian symmetry the entire output block with flag one is multiplied by $c$, for **any** input.
3. The [stored row](../../explainer/index.html#proof/ClockNetwork.Flag.stored_row) of $K_c$ on a vector $v$ is $v_{111}-Wv_{110}$, where $W$ is the joint write gate. Commute $Q$ across this row and cancel the stored terms. This gives
$$
 W(Qv)_{110}=cWv_{110}.
$$
The gate $W$ is an isometry. Cancelling it [forces the same scalar](../../explainer/index.html#proof/ClockNetwork.Flag.previous) on the flag-zero output, including every unused pointer value. Both blocks together [exhaust the local space](../../explainer/index.html#proof/ClockNetwork.Flag.exhaustive).

For an invariant measurement each outcome now has a [constant probability](../../explainer/index.html#proof/ClockNetwork.Flag.invariant_effect) on all normalized inputs. Given one fixed detector, a uniform first input can only be guessed with probability $1/d$. Even the simpler preliminary flag measurement fails the invariance requirement.

**Scope.** This conclusion addresses exactly local effects commuting with the full Hamiltonian. Merely preparing a stationary state does not impose that measurement rule. Access to a larger part of the apparatus, changing the interaction, or supplying a physical timing reference poses a different question.

**Files** [ClockFlagSupport.lean](ClockFlagSupport.lean) · [ClockFlagLastRow.lean](ClockFlagLastRow.lean) · [ClockFlagAllRows.lean](ClockFlagAllRows.lean) · [ClockFlagScalar.lean](ClockFlagScalar.lean)

## 131. Independent checks of the detector bounds

The [matrix experiment](../../explainer/index.html#check/time/check_clock_flag) uses every pair of settings through twelve ticks. It traces the first two flags and the clocks from explicit five-word vectors. It also checks the small full gate products, including unused bank coordinates at two ticks.

For each of five visibilities and four hidden-setting biases the calculation builds the measurement using a singular-value decomposition of the columns $w_j$. It then constructs a second matrix $Y$ that satisfies
$$
 Y\ge \rho_j/d \quad\text{for every }j.
$$
This is an independent upper bound. Multiply by each positive measurement effect, take traces, then sum. The average probability of success cannot exceed $\operatorname{tr}Y$. In the fixed-setting problem the choice is
$$
 5dY=(4-\eta^2)P_r+D\sqrt{VV^\dagger},
$$
where $V$ has columns $w_j$ and $D$ is the mean length in the [mode calculation](../../explainer/index.html#emergence/126). The mixed problem adds the weighted common background and scales the second contribution by the bias. The test checks the eigenvalues of every slack matrix and agreement between the achieved score and this trace. For two named inputs it diagonalizes the state difference directly.

Finally collect the matrix blocks of $K_c$ between all pairs of hidden coordinates. Commutation on the last two registers requires commutation with every such block. The two- and three-tick examples have local operator spaces of dimensions 16 and 36. The numerical nullity is one in each case. The [general proof](../../explainer/index.html#emergence/130) gives the reason and removes any dependence on numerical rank tolerances.

**Files** [check_clock_flag.py](check_clock_flag.py)

## 132. Can a timing reference restore the signal?

The [local obstruction](../../explainer/index.html#emergence/130) says the flag and pointer become useless when their effects have to conserve the interacting energy. Now give the apparatus its own quantum system, in a state chosen independently of the unknown input. This tests how much timing information the observer has to bring.

[Try the reference bounds](../../explainer/index.html#time?lab=apparatus) at six settings and full visibility. With no energy spread, guessing the input succeeds one time in six. The best possible unrestricted success is about $42.48\%$. Even with a reference, approaching that second number has a cost. These sections derive upper bounds on the score. They do not assume either bound is attained. A [finite construction](../../explainer/index.html#emergence/176) later settles how quickly the required energy variance must grow.

### What must the apparatus reproduce?

Let $H$ be the [coupled Hamiltonian](../../explainer/index.html#emergence/117) for one fixed pair of private terms. Let $R$ act on a finite reference in a unit vector $\xi$. Write
$$
 \mu=\langle\xi,R\xi\rangle,\qquad
 \sigma^2=\|(R-\mu)\xi\|^2,
$$

$$
 J=H\otimes I+I\otimes R.
$$
For a local result represented by the effect $M$ on the last flag and pointer, let $\widehat M$ act by identity on all other clock coordinates. Require a joint effect $0\le T\le I$ satisfying
$$
 [J,T]=0,
$$

$$
 \langle u\otimes\xi,T(u\otimes\xi)\rangle
    =\langle u,\widehat M u\rangle
\quad (\forall u).
$$
This [calibration rule](../../explainer/index.html#source/studies/formal/ClockApparatusReference.lean) permits the apparatus to touch the entire system. Only the effective measurement is local. For a lower bound on required resources we even allow a separate joint test of each outcome with the same reference. Any joint measurement reproducing the requested local measurement obeys this requirement.

**The quantifier matters.** Matching a table on a few selected histories permits a detector to read a dial directly. The results below require matching on arbitrary inputs, including illegal flag words and superpositions. The scores use the same effective detector for all choices in the game. Its calibration for even one fixed Hamiltonian is necessary if it must work throughout a family of source replacements. The theorems do not supply a device that switches those Hamiltonians. Visibility loss describes the states reaching the detector. Preparing the reference and introducing noise are separate operations.

### A physical measurement model

An isometry $V$ into a larger space with $VJ=J'V$, followed by an effect $S$ commuting with $J'$, gives $T=V^\dagger S V$. Lean [checks positivity and commutation](../../explainer/index.html#proof/ClockNetwork.Apparatus.implemented) and the resulting calibration. This includes an energy-preserving unitary and an invariant pointer. No repeatability or return of an unchanged reference is assumed.

**Files** [ClockApparatusEffect.lean](ClockApparatusEffect.lean) · [ClockApparatusProduct.lean](ClockApparatusProduct.lean) · [ClockApparatusReference.lean](ClockApparatusReference.lean) · [ClockApparatusPullback.lean](ClockApparatusPullback.lean)

## 133. The cost of two opposite answers

Choose orthogonal unit inputs $u,v$ on the whole clock. Suppose a local result should be nearly certain on $u$ and nearly impossible on $v$. Write $m(u)=\langle u,\widehat M u\rangle$. For any real center $e$ suppose
$$
 \|(H-e)u\|^2,\ \|(H-e)v\|^2\le C.
$$
The [conservation inequality](../../explainer/index.html#proof/ClockNetwork.Apparatus.Reference.penalty) is
$$
 \big(\operatorname{Re}\langle u,(H-e)v\rangle\big)^2
$$

$$
 {}\le 2(C+\sigma^2)\big(1-m(u)+m(v)\big).
$$
To see this, put $U=u\otimes\xi$, $V=v\otimes\xi$ and $D=J-(e+\mu)I$. Because $T$ commutes with $D$, [split the matrix element](../../explainer/index.html#proof/ClockNetwork.Apparatus.cancel) as
$$
 \langle U,DV\rangle=
 \langle (I-T)U,DV\rangle+\langle DU,TV\rangle.
$$
By positivity and contraction the squared lengths of $(I-T)U$ and $TV$ are bounded by $1-m(u)$ and $m(v)$. On the other side, each [squared length](../../explainer/index.html#proof/ClockNetwork.Apparatus.centered_product) is at most $C+\sigma^2$ because the reference deviation has mean zero. Cauchy–Schwarz and $(x+y)^2\le2(x^2+y^2)$ finish the proof. Orthogonality removes the reference term on the left.

### How to use this on the clock

We may test the local detector on vectors $f,g$ of our choice. Their [embedding](../../explainer/index.html#proof/ClockNetwork.Apparatus.same) into the clock uses both dials at zero and the bank state $\Omega_0$ of zero relative displacement. On the **first two flags** take
$$
 E=(|00\rangle+|11\rangle)/\sqrt2,
$$

$$
 O=(|01\rangle+|10\rangle)/\sqrt2 .
$$
Use $E$ with $f$ and $O$ with $g$. This makes the full inputs orthogonal regardless of $\langle f,g\rangle$. The [two local probabilities](../../explainer/index.html#proof/ClockNetwork.Apparatus.probe_mean) are exactly the ones on $f$ and $g$. Both inputs have the [same free energy](../../explainer/index.html#proof/ClockNetwork.Apparatus.probe_energy), even when the last flag and pointer are arbitrary.

**Files** [ClockApparatusConservation.lean](ClockApparatusConservation.lean) · [ClockApparatusProbes.lean](ClockApparatusProbes.lean) · [ClockApparatusAction.lean](ClockApparatusAction.lean)

## 134. Why the four dial edges matter

For a local vector $f$ write $f_0(j)=f(0,j)$, its entire idle block. Between the [two probes](../../explainer/index.html#emergence/133) the [Hamiltonian matrix element](../../explainer/index.html#proof/ClockNetwork.Apparatus.across) is
$$
 \langle E,f|(H-e)|O,g\rangle=-2a\langle f_0,g_0\rangle.
$$
The notation suppresses the dials and the banks. In each private term the earlier flags are unchanged, so it has zero matrix element. Initialization and the three illegal words also preserve those flags. Writing the comparison keeps both earlier flags equal to one. Only the [four dial edges](../../explainer/index.html#proof/ClockNetwork.Apparatus.edge_total) connect opposite parities. Each contributes $-1/2$ times the idle overlap before scaling by $a$. Both dial operations act trivially at setting zero.

Let $L=5.917285993\ldots$ be the [exact top energy](../../explainer/index.html#emergence/121) of the preparation term $K$, with normalized private sources and $d\ge2$. Center at the common free energy plus $aL/2$. On either probe $(H-e)$ now acts as $a(K-LI/2)$. The [centered norm estimate](../../explainer/index.html#proof/ClockNetwork.Apparatus.controlled) gives
$$
 C=(aL/2)^2,\qquad W=(aL/2)^2+\sigma^2 .
$$
For any outcome and any two unit vectors on the flag and pointer, [combine both facts](../../explainer/index.html#proof/ClockNetwork.Apparatus.budget) to obtain
$$
 2a^2\big(\operatorname{Re}\langle f_0,g_0\rangle\big)^2
$$

$$
 {}\le W \big(1-\langle f,Mf\rangle+\langle g,Mg\rangle\big).
$$
The right side counts both kinds of error. The result uses the bound on $K$ only. There is no factor for the full energy range of the free banks.

**Files** [ClockApparatusSegments.lean](ClockApparatusSegments.lean) · [ClockApparatusEdges.lean](ClockApparatusEdges.lean) · [ClockApparatusHamiltonian.lean](ClockApparatusHamiltonian.lean) · [ClockApparatusLocal.lean](ClockApparatusLocal.lean)

## 135. Why the best binary test needs unbounded spread

Use a nonzero coupling $a$, a second dial with bias $0\le b\le1$ and visibility $0\le\eta\le1$. In the [binary detection game](../../explainer/index.html#emergence/128) the change in probability of one event is
$$
 \Delta = \frac{bF}{5}
 \big(\langle f,Mf\rangle-\langle g,Mg\rangle\big),
$$

$$
 F=\sqrt{1+2\eta^2},
$$
where $f$ and $g$ are the two orthogonal modes of the state difference. Each has [the same idle component](../../explainer/index.html#proof/ClockNetwork.Apparatus.idle_plus), namely $(\eta/F)|0\rangle$. Thus $\langle f_0,g_0\rangle=(\eta/F)^2$, even though $\langle f,g\rangle=0$.

Apply the [probe inequality](../../explainer/index.html#emergence/134) in both orders to get the [event bound](../../explainer/index.html#proof/ClockNetwork.Apparatus.event)
$$
 |\Delta| \le T - C_T/W,
$$

$$
 T=bF/5,\qquad C_T=2Ta^2(\eta/F)^4.
$$
With $b,\eta>0$ the shortfall is strictly positive for every finite reference. The bound holds for every named outcome. A binary grouping of a single physical measurement also obeys it, since the sum of the effects for the grouped outcomes is an effect. For equally likely alternatives, the corresponding probability of a correct decision is at most $(1+T-C_T/W)/2$.

The correction here vanishes at zero visibility because the binary modes then have no idle component. That says only that this argument stops giving a strict loss. A [second estimate](../../explainer/index.html#emergence/139) applies even at zero visibility.

**Files** [ClockApparatusIdle.lean](ClockApparatusIdle.lean) · [ClockApparatusBinary.lean](ClockApparatusBinary.lean)

## 136. Guessing all settings nearly perfectly on the rotated basis

The [optimal detector](../../explainer/index.html#emergence/127) distinguishes $d$ orthogonal vectors $h_i$. Could another measurement attain the same score without separating them? The following quantitative argument tests **all** detectors.

Keep $R=\sqrt{1+d\eta^2}$ and $D=(d-1+R)/d$ from the guessing problem. Here $R$ denotes a length. The reference Hamiltonian enters only through its variance. Let $s=\sum_j h_j$ and $\kappa=D-1\ge0$. The [packet identity](../../explainer/index.html#proof/ClockNetwork.Apparatus.split_tag) gives
$$
 w_i=h_i+\kappa s,\qquad \|s\|^2=d.
$$
Write $m_i(v)=\langle v,M_i v\rangle$ for outcome $i$ of a measurement. Dropping the nonnegative term $\kappa m_i(h_i-s)$ gives
$$
 m_i(w_i)\le Dm_i(h_i)+\kappa Dm_i(s).
$$
By completeness $\sum_i m_i(s)=d$. With $P=\sum_i m_i(h_i)$ this implies [stability](../../explainer/index.html#proof/ClockNetwork.Apparatus.stability) of the optimum,
$$
 dD^2-\sum_i m_i(w_i)\ge D(d-P).
$$
In particular, the ideal coherent score at positive bias requires zero total error $d-P$ on the orthogonal directions.

### Count all the errors once

Compare each $h_i$ for $i\ne0$ with the same $h_0$, using outcome $i$. The idle overlap is $(\eta/R)^2$. The sum of the wrong reports on $h_0$ is $1-m_0(h_0)$, so the [combined bound](../../explainer/index.html#proof/ClockNetwork.Apparatus.errors) counts the errors for all $d$ inputs exactly once,
$$
 2(d-1)a^2(\eta/R)^4 \le W(d-P).
$$
The success formula contributes the factor $b/(5d)$. Therefore the [actual score](../../explainer/index.html#proof/ClockNetwork.Apparatus.guessing) satisfies
$$
 S_{\mathrm{obs}}\le S_d(\eta,b)-C_S/W,
$$

$$
 C_S=\frac{2bD(d-1)a^2}{5d}(\eta/R)^4.
$$
This shows a [strict loss](../../explainer/index.html#proof/ClockNetwork.Apparatus.loss_pos) for $d\ge2$ with $b,\eta>0$. All $d$ guesses and all five legal words count.

**Files** [ClockApparatusDiagonal.lean](ClockApparatusDiagonal.lean) · [ClockApparatusNear.lean](ClockApparatusNear.lean) · [ClockApparatusErrors.lean](ClockApparatusErrors.lean) · [ClockApparatusGuess.lean](ClockApparatusGuess.lean)

## 137. What changes when the reference barely moves?

Near $\sigma=0$, the [large-spread estimate](../../explainer/index.html#emergence/135) still permits a sizable signal. To see what a nearly stationary reference can actually do, examine the commutator itself.

For arbitrary clock vectors $u,v$ write
$$
 B(u,v)=\operatorname{Re}\langle Hu,\widehat M v\rangle
         -\operatorname{Re}\langle\widehat M u,Hv\rangle .
$$
This is the real matrix element of $[H,\widehat M]$. Calibration on $u,v$ and $u+v$ gives equality of the corresponding [real cross terms](../../explainer/index.html#proof/ClockNetwork.Apparatus.compressed) for the effective and joint detectors. Expanding $[J,T]=0$ on product inputs cancels all contributions from the mean energy of the reference. Only $\zeta=(R-\mu)\xi$ remains, with $\langle\xi,\zeta\rangle=0$.

Each of the two remaining terms is a real matrix element between a vector containing $\xi$ and one containing $\zeta$. We can [subtract $I/2$ from $T$](../../explainer/index.html#proof/ClockNetwork.Apparatus.half_bound) because those vectors are orthogonal. The operator left over has norm at most $1/2$. Adding the two bounds gives
$$
 |B(u,v)|\le \sigma\|u\|\|v\|.
$$
Lean proves the [squared inequality](../../explainer/index.html#proof/ClockNetwork.Apparatus.spread) without requiring $u$ and $v$ to be normalized.

When $\sigma=0$, testing every real matrix element [forces commutation](../../explainer/index.html#proof/ClockNetwork.Apparatus.stationary) on the clock itself. The [local scalar theorem](../../explainer/index.html#emergence/130) now makes every [effective outcome](../../explainer/index.html#proof/ClockNetwork.Apparatus.powerless) input independent. This eliminates the signal even if the joint effect acts globally, provided it reproduces a local effect on all inputs.

**Files** [ClockApparatusCompression.lean](ClockApparatusCompression.lean) · [ClockApparatusDeviation.lean](ClockApparatusDeviation.lean) · [ClockApparatusResponse.lean](ClockApparatusResponse.lean) · [ClockApparatusInvariant.lean](ClockApparatusInvariant.lean)

## 138. One probability hidden in a matrix element

A near-commuting detector need not be exactly scalar. We can get a numerical prediction without estimating the distance to the scalar operators. For one outcome of a local detector put
$$
 m_r=\langle r,Mr\rangle,\quad m_j=\langle z_j,Mz_j\rangle,
$$

$$
 c_j=\operatorname{Re}\langle r,Mz_j\rangle.
$$
The [probability](../../explainer/index.html#emergence/125) for offset $j$ is $p_j=(4m_r+m_j+2\eta c_j)/5$. We seek a matrix element measuring precisely $p_j-m_r$.

Again fix both input dials to zero. Use bank displacement $j$ on both sides of the matrix element. That choice is allowed as a test of calibration even if the prepared history uses another displacement. Choose the unnormalized clock inputs
$$
 u=(|11\rangle+(1+\eta)(|10\rangle+|01\rangle))\otimes r,
$$

$$
 v=|11\rangle\otimes z_j
$$
with the bank and dial factors suppressed. Only the first two flags appear outside the local vectors. The second norm is one and the [first squared norm](../../explainer/index.html#proof/ClockNetwork.Apparatus.terminal_mass) is $1+2(1+\eta)^2$.

The [free and private terms cancel](../../explainer/index.html#proof/ClockNetwork.Apparatus.shared_part) in $B(u,v)$. To see the rest, [evaluate the tests](../../explainer/index.html#proof/ClockNetwork.Apparatus.junction) at the comparison with a general side amplitude $g$.

- Two adjacent edges contribute $2(1-g)c_j$. Setting $g=1+\eta$ gives $-2\eta c_j$.
- The [write gate](../../explainer/index.html#proof/ClockNetwork.Apparatus.jump_entry) carries the blank pointer to label $j$. Its contribution is $m_r-m_j$. The real cross terms from this edge cancel by Hermiticity.
- All other terms have a zero endpoint on one side.

It follows that [the exact matrix element](../../explainer/index.html#proof/ClockNetwork.Apparatus.contrast) is
$$
 B(u,v)=a(m_r-m_j-2\eta c_j)
$$

$$
 {}=5a(m_r-p_j).
$$
Choosing the side amplitude to match the surviving coherence makes this one test work even when visibility is zero.

**Files** [ClockApparatusShared.lean](ClockApparatusShared.lean) · [ClockApparatusTerminal.lean](ClockApparatusTerminal.lean) · [ClockApparatusJunction.lean](ClockApparatusJunction.lean) · [ClockApparatusJump.lean](ClockApparatusJump.lean) · [ClockApparatusImprint.lean](ClockApparatusImprint.lean) · [ClockApparatusContrast.lean](ClockApparatusContrast.lean)

## 139. Two ceilings for one detector

Combine [the commutator estimate](../../explainer/index.html#emergence/137) with [the probability identity](../../explainer/index.html#emergence/138). Every event obeys
$$
 |p_j-m_r|\le A,
$$

$$
 A=\frac{\sigma}{5|a|}\sqrt{1+2(1+\eta)^2}.
$$
The idle probability is the same for every $j$. Comparing two different inputs therefore [costs at most twice this radius](../../explainer/index.html#proof/ClockNetwork.Apparatus.low_event). For guessing, the idle probabilities of the $d$ answers sum to one. Dividing the sum of the $d$ bounds by $d$ gives a [single radius of advantage](../../explainer/index.html#proof/ClockNetwork.Apparatus.low_guess). The uniform part of the second dial gives zero advantage in either case.

The [interactive plot](../../explainer/index.html#time?lab=apparatus) takes the smaller upper bound at each spread,
$$
 |\Delta|\le \min(2bA,\ T-C_T/W),
$$
$$
 S_{\mathrm{obs}}\le \min(1/d+bA,\ S_d-C_S/W).
$$
At $d=6$, $a=b=\eta=1$ and $\sigma=0.01$, this limits the success probability to $17.27\%$ after rounding. The event separation is at most $1.20\%$. With zero spread, uniform random guessing and an input-independent binary report attain the two ceilings exactly.

The change of slope in the plot is where the better inequality changes. It does not certify a physical transition. These are bounds on two different objectives and their respective optimal detectors may differ.

**Files** [ClockApparatusLow.lean](ClockApparatusLow.lean)

## 140. Does a classical lottery of energies help?

Choose reference preparations $\xi_i$ with probabilities $\pi_i$ independent of the unknown input. Let $R_i$ have mean $\mu_i$ and variance $\sigma_i^2$ in its preparation. Even allow the apparatus to **know** the label and choose a different invariant joint test $T_i$. Require only the average response to be calibrated for every clock input.

Keep the classical label in an orthogonal register. For this proof take the auxiliary pure vector and block Hamiltonian
$$
 |\Xi\rangle=\sum_i\sqrt{\pi_i}|i\rangle|\xi_i\rangle,
$$

$$
 R'=\bigoplus_i(R_i-\mu_i I).
$$
The direct sum of the tests commutes with the new total energy. Subtracting a scalar in a block leaves that block's commutator unchanged. The [test average](../../explainer/index.html#proof/ClockNetwork.Apparatus.pool_mean) equals the response of the old lottery because the joint effect has no off-diagonal label blocks. This gives an [equivalent calibrated test](../../explainer/index.html#proof/ClockNetwork.Apparatus.pooled_effect) for the purpose of the bound, with [variance](../../explainer/index.html#proof/ClockNetwork.Apparatus.pool_variance)
$$
 \sigma_{\mathrm{eff}}^2=\sum_i\pi_i\sigma_i^2.
$$
This is a mathematical reduction. No coherent preparation of the lottery is required in the experiment.

Use $\sigma_{\mathrm{eff}}$ throughout the [two bounds](../../explainer/index.html#emergence/139). In particular, [guessing](../../explainer/index.html#proof/ClockNetwork.Apparatus.mixed_guess) and [change detection](../../explainer/index.html#proof/ClockNetwork.Apparatus.mixed_event) cannot exploit the classical variance of the different block means to evade the charge. For an arbitrary mixture on the same finite apparatus take its pure-state ensemble with the same Hamiltonian and the same test in each block. Every such decomposition gives a valid bound. A [mixture of energy eigenstates](../../explainer/index.html#proof/ClockNetwork.Apparatus.incoherent) has zero usable spread, however broad its energy histogram.

**Files** [ClockApparatusBlocks.lean](ClockApparatusBlocks.lean) · [ClockApparatusPool.lean](ClockApparatusPool.lean) · [ClockApparatusEnsemble.lean](ClockApparatusEnsemble.lean) · [ClockApparatusMixture.lean](ClockApparatusMixture.lean)

## 141. How much spread does a requested accuracy demand?

Fix $a\ne0$, $b>0$, $\eta>0$ and $d\ge2$. Let $\epsilon>0$ be an allowed absolute shortfall from the unrestricted score. The [guessing](../../explainer/index.html#proof/ClockNetwork.Apparatus.guess_cost) and [binary](../../explainer/index.html#proof/ClockNetwork.Apparatus.event_cost) inequalities have the same form,
$$
 C\le \epsilon \big((aL/2)^2+\sigma^2\big).
$$
Here $C$ is $C_S$ from [the guessing proof](../../explainer/index.html#emergence/136) or $C_T$ from [the binary proof](../../explainer/index.html#emergence/135). Both are strictly positive in this range. As $\epsilon$ decreases to zero, the variance must tend to infinity. Lean allows a **different** finite reference space, Hamiltonian and initial state at every step, along with different calibrated detectors. See the [limit for guessing](../../explainer/index.html#proof/ClockNetwork.Apparatus.near_guess) and the [limit for an event](../../explainer/index.html#proof/ClockNetwork.Apparatus.near_event). A growing number of internal levels does not by itself ensure the required growth in spread.

### A six-setting numerical target

At $a=b=\eta=1$, $d=6$, the exact charges simplify to
$$
 C_S=\frac{5+\sqrt7}{882},\qquad C_T=\frac{2\sqrt3}{45}.
$$
Aim for an absolute shortfall of $0.0001$, or $0.01$ percentage points. Insert the [upper endpoint for $L$](../../explainer/index.html#emergence/121) and rational lower endpoints for both square roots. On the two banks of five six-site rings each, Lean proves
$$
 S_{\mathrm{obs}}\ge S_6-0.0001\quad\Longrightarrow\quad \sigma\ge8.82796,
$$
$$
 |\Delta|\ge T-0.0001\quad\Longrightarrow\quad \sigma\ge27.58707.
$$
Both certified values round **down**. [The first](../../explainer/index.html#proof/ClockNetwork.Apparatus.six_guess) concerns a probability of guessing among six labels. [The second](../../explainer/index.html#proof/ClockNetwork.Apparatus.six_event) concerns the difference in a yes probability between two named inputs. The same error tolerance for binary *success* would allow twice the shortfall in the second line.

These numbers measure reference **energy standard deviation** in the clock units. They are necessary conditions for these detectors. They give neither the time to run the experiment nor an energy bill per invocation.

**Files** [ClockApparatusCost.lean](ClockApparatusCost.lean) · [ClockApparatusPrecision.lean](ClockApparatusPrecision.lean) · [ClockApparatusSix.lean](ClockApparatusSix.lean) · [ClockApparatusLimit.lean](ClockApparatusLimit.lean)

## 142. Independent apparatus checks

[See the matrix checks](../../explainer/index.html#check/time/check_clock_apparatus). The program tests three parts separately.

1. Generate positive contractions on equal-total-energy sectors of a four-level system and a four-level reference. Compress them onto random reference states, then onto energy eigenstates. Compare the commutator norm and the two-state inequality with their predicted bounds. A second calculation keeps a classical label and verifies both the weighted effective effect and the within-label variance.
2. Build the common eight-word clock Hamiltonian with extra unused bank coordinates at two and three settings. These matrices have dimensions 144 and 384. The program tests the even-to-odd block and the end-of-comparison commutator directly, including partial visibility. It adds random operators on the hidden registers to check the cancellation independently.
3. At two through twelve settings, a singular value decomposition reconstructs the rotated directions. The script mixes the ideal detector with random measurements and checks the error count and stability inequality. It then obtains $L$ by diagonalizing the five-word matrix and evaluates both ceilings.

For example, at unit spread the two six-setting ceilings at full visibility and bias are approximately $0.42387519$ for guessing and $0.33851766$ for separation. The [Lean proof](../../explainer/index.html#emergence/141) covers arbitrary finite reference dimension. The finite matrix examples check numerical interpretations of its formulas.

**Files** [check_clock_apparatus.py](check_clock_apparatus.py)

## 143. One detector across different interventions

A source can write a relative reading into a pointer. Can the same observer read it while conserving energy after *any* allowed change of source? The [reference bounds](../../explainer/index.html#emergence/132) kept one Hamiltonian fixed. Here the tests use different Hamiltonians. Hold the entire detector fixed, including its coupling to its own reference.

**Result for this clock.** One joint detector that conserves energy for a small list of settings loses all sensitivity to the legal clock history. It can act on the whole machine and carry a reference of any finite size and energy spread. [Try the settings](../../explainer/index.html#time?lab=universal) to see which inputs it can still tell apart when some tests are removed.

### Which laws have to agree?

Use $d\ge2$ and the [controlled clock](../../explainer/index.html#emergence/117). The two private sources are normalized vectors $\phi,\psi$ on $d$ labels. Let $F$ denote the free operator and $R$ a Hermitian reference Hamiltonian. With nonzero real coupling $a$, set
$$
 H_{\phi,\psi}=F+aK_{\phi,\psi},
$$
$$
 J_{\phi,\psi}=H_{\phi,\psi}\otimes I+I\otimes R .
$$
Each outcome is a single effect $0\le T\le I$. The requirement $[J_{\phi,\psi},T]=0$ is imposed separately at each listed setting on the **whole** space. There is no switching of $T$, $R$ or the initial reference state in response to the unknown input. A different apparatus for each Hamiltonian defines a different task.

* Start with $2d-1$ **sharp settings**. Use $(|x\rangle,|0\rangle)$ and $(|0\rangle,|y\rangle)$ for all $x,y$, counting the common baseline once.
* One additional **joint setting** suffices if both vectors have every amplitude nonzero. For instance take each to be $d^{-1/2}\sum_x|x\rangle$. This is a coherent superposition. Randomly drawing a sharp setting does not impose the extra commutation equation.
* If only one dial can change at a time, two extra settings suffice. Vary each to that same superposition with the other fixed at zero.

These are sufficient lists. The [model](../../explainer/index.html#source/studies/formal/ClockUniversalModel.lean) includes the physical bank Hamiltonian, with the chosen energy sector preserved by the gates. No assumption of a unique ground state enters this proof. Ground preparation at a given coupling remains subject to the [energy threshold](../../explainer/index.html#emergence/118).

**Files** [ClockUniversalModel.lean](ClockUniversalModel.lean)

## 144. Five stages for each ordered input

Put $p=(x,y)$. In the [five allowed flag words](../../explainer/index.html#emergence/108) let $e_{p,\ell}$ be the unit cell with dial pair $p$, word $\ell$ and its prescribed bank and pointer state. The allowed words and offsets are

| Word | Enabled operation | Bank offset | Pointer |
| --- | --- | --- | --- |
| $000$ | start | $0$ | $0$ |
| $100$ | A | $x$ | $0$ |
| $010$ | B | $-y$ | $0$ |
| $110$ | both | $x-y$ | $0$ |
| $111$ | stored | $x-y$ | $x-y$ |

The [cells are orthonormal](../../explainer/index.html#proof/ClockNetwork.Universal.pair_cell). Let $\mathcal C$ be their $5d^2$ dimensional span. It contains the prescribed preparations
$$
 U_{\phi,\psi}=\frac1{\sqrt5}
 \sum_{x,y}\phi_x\psi_y\sum_{\ell\ \mathrm{valid}} e_{(x,y),\ell}.
$$
It also contains arbitrary superpositions, including unequal stage weights, individual stages and sign changes on the final stage. The three invalid words still exist in the physical space.

### How the Hamiltonian acts here

The free operator has one energy on these cells. The common penalty acts as the [graph Laplacian](../../explainer/index.html#proof/ClockNetwork.Universal.graph_action) of the square $000,100,110,010$ with a single final edge $110$ to $111$. On a propagation edge $i\to j$ the gate carries the prescribed source state to the prescribed target state. Testing the squared residual against an *arbitrary* vector gives the difference of the two cell coordinates. The initial and forbidden penalties vanish. This proves the action in the full space, including the absence of leakage from these vectors.

On this span the A pin acts as $I-|\phi\rangle\langle\phi|$ on the first dial when the A bit is off. It vanishes when that bit is on. The [wire identity](../../explainer/index.html#proof/ClockNetwork.Universal.wire_cell) uses the fact that changing a dial before its operation leaves the prescribed bank state untouched. The B pin obeys the corresponding rule. Thus every listed Hamiltonian preserves $\mathcal C\otimes\mathcal H_R$.

**Files** [ClockUniversalCell.lean](ClockUniversalCell.lean) · [ClockUniversalMoves.lean](ClockUniversalMoves.lean) · [ClockUniversalEdge.lean](ClockUniversalEdge.lean) · [ClockUniversalGraph.lean](ClockUniversalGraph.lean) · [ClockUniversalPort.lean](ClockUniversalPort.lean) · [ClockUniversalPrivate.lean](ClockUniversalPrivate.lean) · [ClockUniversalCode.lean](ClockUniversalCode.lean)

## 145. What the sharp tests force

Keep reference matrix elements, so energy degeneracies or resonances are allowed. Write $T_{p\ell,qm}$ for the operator on the reference between two clock cells. The [sharp classification](../../explainer/index.html#proof/ClockNetwork.Universal.classification) is
$$
 T_{p\ell,qm}=\mathbf 1_{p=q}\,\mathbf 1_{\ell=m}\,Q_p,
$$
$$
 0\le Q_p\le I,\qquad [Q_p,R]=0.
$$
Thus even a detector with access to all registers loses the stage label. It may still see the dial pair. The equation specifies the compression to the legal subspace. There is no claim about how $T$ acts on every state of the banks.

### Step 1. Separate cells with the source switches

Subtract any two A settings in the list. The free dynamics, reference, graph and B pin cancel. After dividing by $a$ the difference reads
$$
 \Pi_{\text{A off}}\bigl(|z\rangle\langle z|-|x\rangle\langle x|\bigr).
$$
The detector must commute with all these [diagonal differences](../../explainer/index.html#proof/ClockNetwork.Universal.fixed_value). The list of eigenvalues distinguishes an off bit from an on bit. For an off bit it also identifies the value on that dial. This works even at $d=2$. Matrix elements between different first or second bits therefore [vanish](../../explainer/index.html#proof/ClockNetwork.Universal.hidden). At the start, both bits are off and entries between different $p$ and $q$ [vanish](../../explainer/index.html#proof/ClockNetwork.Universal.initial_cross) too.

### Step 2. Use the graph to reach the written word

At a zero matrix block, diagonal clock terms and both occurrences of $R$ drop out of the commutation equation. Thus the [neighbor sums match](../../explainer/index.html#proof/ClockNetwork.Universal.match_edges) on its two sides. The pair $100,111$ gives zero for the block $110,111$ since every other term has mismatched bits. Its reverse also vanishes. This removes the one ambiguity left by the two bits.

Apply the same equation across each edge. With the other off-diagonal terms gone, the two diagonal blocks agree. The graph connects all five words, so [the initial block repeats everywhere](../../explainer/index.html#proof/ClockNetwork.Universal.structure_sharp), including its zeros for distinct dial pairs. Finally the diagonal equation gives [commutation with the reference](../../explainer/index.html#proof/ClockNetwork.Universal.reference_only). These steps do not require resolving the reference energy levels.

**Files** [ClockUniversalBasis.lean](ClockUniversalBasis.lean) · [ClockUniversalColumns.lean](ClockUniversalColumns.lean) · [ClockUniversalContrast.lean](ClockUniversalContrast.lean) · [ClockUniversalSeparation.lean](ClockUniversalSeparation.lean) · [ClockUniversalFree.lean](ClockUniversalFree.lean) · [ClockUniversalTensor.lean](ClockUniversalTensor.lean) · [ClockUniversalBalance.lean](ClockUniversalBalance.lean) · [ClockUniversalRows.lean](ClockUniversalRows.lean) · [ClockUniversalWrite.lean](ClockUniversalWrite.lean) · [ClockUniversalPropagation.lean](ClockUniversalPropagation.lean) · [ClockUniversalStructure.lean](ClockUniversalStructure.lean) · [ClockUniversalAncilla.lean](ClockUniversalAncilla.lean)

## 146. A detector that reads the source directly

Does the previous argument leave an opening that a real operator can exploit? Yes. Take **any** family $Q_p$ of effects commuting with $R$. On the full space, apply $Q_p$ to the reference conditional on the input pair $p$. The [controlled effect](../../explainer/index.html#proof/ClockNetwork.Universal.control_effect) is positive and at most identity. It [commutes with all sharp laws](../../explainer/index.html#proof/ClockNetwork.Universal.control_allowed), even when both sharp dials change at once. The common tests and free energy leave the input coordinates untouched, and every sharp pin is diagonal there.

This proves the [converse](../../explainer/index.html#proof/ClockNetwork.Universal.sharp_iff). Every allowed family of blocks occurs. More concretely, guess $p$ with the projector onto that dial pair. The projectors [sum to identity](../../explainer/index.html#proof/ClockNetwork.Universal.exhaustive) and give the [right answer with certainty](../../explainer/index.html#proof/ClockNetwork.Universal.perfect) on the corresponding sharp preparations. This measurement can read the selected inputs even before a clock comparison takes place. Its success alone supplies no evidence of elapsed time.

For a reference vector $\xi$, the [equivalence on the legal subspace](../../explainer/index.html#proof/ClockNetwork.Universal.equivalent) also gives a useful classical formula. On $U_{\phi,\psi}\otimes\xi$ the probability of an outcome is
$$
 \sum_{x,y} |\phi_x|^2|\psi_y|^2
       \langle\xi,Q_{(x,y)}\xi\rangle.
$$
The full operator may be more complicated. Its statistics here depend only on the source populations and the reference.

**Files** [ClockUniversalDial.lean](ClockUniversalDial.lean) · [ClockUniversalDirect.lean](ClockUniversalDirect.lean) · [ClockUniversalControlled.lean](ClockUniversalControlled.lean) · [ClockUniversalClassification.lean](ClockUniversalClassification.lean) · [ClockUniversalRead.lean](ClockUniversalRead.lean) · [ClockUniversalEquivalent.lean](ClockUniversalEquivalent.lean)

## 147. A pointer observer cannot use that opening

There is a simple operational way to exclude the previous shortcut. Ask for equal outcome probabilities on all the initial cells, with the reference in the same state $\xi$. That assumption alone is sufficient. The sharp classification [propagates initial blindness](../../explainer/index.html#proof/ClockNetwork.Universal.no_signal) to every normalized legal superposition.

A detector calibrated to a fixed effect on the final flag and pointer meets this assumption automatically. Each initial cell reduces to the same idle vector $|0,0\rangle$ on these registers. Lean [derives its matrix element](../../explainer/index.html#proof/ClockNetwork.Universal.window_value) by summing out the hidden coordinates. Thus the [effective outcome on every legal state](../../explainer/index.html#proof/ClockNetwork.Universal.window_blind) equals the idle probability.

With only these sharp tests, this observer cannot distinguish the two inputs of the [binary game](../../explainer/index.html#emergence/128) or beat chance on the [uniform guessing game](../../explainer/index.html#emergence/126), irrespective of reference spread. A classical mixture of legal states preserves the conclusion by linearity. This includes the sign-flip visibility model. The result depends on a **common** joint measurement. A device reconfigured at each intervention is outside the hypothesis.

**Files** [ClockUniversalWindow.lean](ClockUniversalWindow.lean) · [ClockUniversalBlind.lean](ClockUniversalBlind.lean)

## 148. A single joint superposition closes the gap

Now let the observer access everything again. For $p=(x,y)$ and $q=(z,y)$ with $x\ne z$, change the two pins simultaneously. At the initial word the new law couples the two cells by
$$
 -a\phi_x\overline{\phi_z}.
$$
The second pin contributes zero since it cannot change $x$. Thus the two changes cannot cancel. Insert the [sharp block formula](../../explainer/index.html#emergence/145) in the commutation equation. The result is
$$
  a\phi_x\overline{\phi_z}\bigl(Q_{(x,y)}-Q_{(z,y)}\bigr)=0.
$$
Every pair of nonzero amplitudes on the first wire [equates two responses](../../explainer/index.html#proof/ClockNetwork.Universal.along_rows) at each fixed second value. The [same argument on the second wire](../../explainer/index.html#proof/ClockNetwork.Universal.along_columns) works for every fixed first value. Complex phases do not matter for exact conservation.

Consequently [one extra joint test](../../explainer/index.html#proof/ClockNetwork.Universal.one_extra) with full support on both sources forces $Q_p=Q$ for every pair. For the uniform choice Lean proves the following [factorization](../../explainer/index.html#proof/ClockNetwork.Universal.combined) for arbitrary legal $u,v$ and reference vectors $r,s$.
$$
 \langle u\otimes r,T(v\otimes s)\rangle
       =\langle u,v\rangle\langle r,Qs\rangle .
$$
In particular $T$ can reveal only the reference's reduced state on this subspace. A reference already correlated with the answer would change the experiment. With an independent common reference there is no signal. This remains true for a classical randomization over such fixed apparatuses chosen independently of the input.

### A version with one private change at a time

If simultaneous replacement is unavailable, add the uniform source on one wire and then the other, each time holding the opposite dial fixed at zero. Direct expansion gives the [same factorization](../../explainer/index.html#proof/ClockNetwork.Universal.common_test) for these $2d+1$ settings. That proof also covers a general linear observable. The [prepared-state corollary](../../explainer/index.html#proof/ClockNetwork.Universal.prepared) allows arbitrary normalized preparation vectors, even when they were never included in the list of tests.

**Files** [ClockUniversalLink.lean](ClockUniversalLink.lean) · [ClockUniversalAmplitude.lean](ClockUniversalAmplitude.lean) · [ClockUniversalTogether.lean](ClockUniversalTogether.lean) · [ClockUniversalEqual.lean](ClockUniversalEqual.lean) · [ClockUniversalSupport.lean](ClockUniversalSupport.lean) · [ClockUniversalSuperposition.lean](ClockUniversalSuperposition.lean) · [ClockUniversalInitial.lean](ClockUniversalInitial.lean) · [ClockUniversalCommon.lean](ClockUniversalCommon.lean) · [ClockUniversalFactor.lean](ClockUniversalFactor.lean)

## 149. The exact rule for partial support

For each dial draw one vertex per input label. Join two whenever **one** extra source vector on that dial has both amplitudes nonzero. Take connected components, including isolated vertices. For example supports $\{0,1\}$ and $\{1,2\}$ connect all three labels even when no vector contains both $0$ and $2$. The two dials give separate graphs.

**Classification.** A family of response blocks is possible precisely when each is a reference effect commuting with $R$ and it is constant on each pair of components. The [joint test theorem](../../explainer/index.html#proof/ClockNetwork.Universal.exact_tests) allows any indexed collection of extra settings. The [equivalence relation](../../explainer/index.html#proof/ClockNetwork.Universal.grouping) gives the transitive closure. The sharp settings of [§143](../../explainer/index.html#emergence/143) are always included.

Necessity follows from the two single-coordinate equations. For sufficiency, use the direct construction from [§146](../../explainer/index.html#emergence/146). A controlled reference operation commutes with a system term if it agrees at both ends of every nonzero matrix entry. For a private pin, the [full-space entry calculation](../../explainer/index.html#proof/ClockNetwork.Universal.neighbors) shows that any entry changing a dial connects two values in the same support. The controlled effect therefore [commutes separately](../../explainer/index.html#proof/ClockNetwork.Universal.extra) with the extra changes. This proves sufficiency even outside the five-stage subspace.

**Files** [ClockUniversalBySite.lean](ClockUniversalBySite.lean) · [ClockUniversalExtension.lean](ClockUniversalExtension.lean) · [ClockUniversalFamily.lean](ClockUniversalFamily.lean) · [ClockUniversalComponents.lean](ClockUniversalComponents.lean)

## 150. How many input pairs can the observer identify?

The conservation list and the test ensemble have different roles. Pick the actual inputs **uniformly from all $d^2$ sharp pairs**, prepare their histories, and ask for the ordered pair in one shot. Each outcome must obey all the conservation tests, which can include superpositions never used as game inputs. The guesses must form one normalized measurement. Give the observer the entire clock and an independent reference in any fixed state.

If $c_A,c_B$ count the components on the two wires, the [exact success maximum](../../explainer/index.html#proof/ClockNetwork.Universal.best) is
$$
 P_{\mathrm{pair}}^{\max}=\frac{c_A c_B}{d^2}.
$$
For each pair of components, the same output distribution applies to every input in it. The sum of its correct guess probabilities cannot exceed one. Summing over classes gives the [upper bound](../../explainer/index.html#proof/ClockNetwork.Universal.ceiling). Choose one representative per class and report it with certainty after measuring the class. This [single admissible measurement](../../explainer/index.html#proof/ClockNetwork.Universal.achievable) succeeds on exactly one input per class and [reaches the bound](../../explainer/index.html#proof/ClockNetwork.Universal.reached). Class sizes need not be equal.

| Six-tick example | Laws tested | Classes | Best guess |
| --- | ---: | ---: | ---: |
| Sharp baseline only | 11 | 36 | $1$ |
| Add one setting with supports of sizes 5 and 4 | 12 | 6 | $1/6$ |
| Add every consecutive pair on both wires | 16 | 1 | $1/36$ |
| Add both uniform sources together | 12 | 1 | $1/36$ |

[Change the two supports](../../explainer/index.html#time?lab=universal) to see which pairs still have distinct statistics. The score is for two inputs. The earlier [pointer game](../../explainer/index.html#emergence/126) asked for just one, and restricted the observable to the comparison window.

**Files** [ClockUniversalDecision.lean](ClockUniversalDecision.lean) · [ClockUniversalCount.lean](ClockUniversalCount.lean) · [ClockUniversalOptimum.lean](ClockUniversalOptimum.lean)

## 151. How exact must conservation be?

A nonzero tail of arbitrarily small amplitude joins labels in the exact theorem. Real devices can have a residual commutator. Keep the baseline sharp settings exact and allow
$$
 \|T J_{\phi,\psi}-J_{\phi,\psi} T\|_{\mathrm{op}}\le\varepsilon
$$
at one extra setting. Let $m(x,y)$ be the probability of that outcome on the sharp history at $(x,y)$. For any two first inputs, the [weighted contrast bound](../../explainer/index.html#proof/ClockNetwork.Universal.weighted_contrast) gives
$$
 |a|\,|\phi_x\phi_z|\,|m(x,y)-m(z,y)|\le\varepsilon .
$$
The [exact matrix element](../../explainer/index.html#proof/ClockNetwork.Universal.residual_entry) at the initial word is the complex coupling coefficient times this probability difference. Bounding it by the operator norm gives the inequality. Thus a tiny link can give a very weak constraint. There is an analogous bound on the other dial.

For both sources uniform, walk between any two pairs by changing one coordinate at a time. Lean [proves](../../explainer/index.html#proof/ClockNetwork.Universal.stable)
$$
 |m(p)-m(q)|\le\frac{2d\varepsilon}{|a|}.
$$
At $d=6$, $a=1$ and $\varepsilon=10^{-4}$, the difference is at most $0.0012$. This is a bound on one binary event. It assumes exact conservation at the eleven baseline settings.

### Why the amplitude matters

Take a first source with amplitude $b$ at each of the $d-1$ nonzero labels and $\sqrt{1-(d-1)b^2}$ at zero. Directly test whether the first input equals zero. This distinguishes label zero perfectly from every other sharp value. Its only noncommuting term is the first pin on the ready sector. The commutator with the projection onto zero has one pair of off-diagonal blocks, with norm
$$
 |a|\,|b|\sqrt{(d-1)(1-(d-1)b^2)}.
$$
At six ticks, $a=1$ and $b=10^{-6}$ this is about $2.24\cdot10^{-6}$. This last example is a separate elementary calculation and matrix check. The Lean bound uses the actual link amplitudes.

**Files** [ClockUniversalResidual.lean](ClockUniversalResidual.lean) · [ClockUniversalError.lean](ClockUniversalError.lean) · [ClockUniversalStable.lean](ClockUniversalStable.lean)

## 152. Independent checks and what is still missing

The [matrix experiment](../../explainer/index.html#check/time/check_clock_universal) builds all eight flag sectors at two and three ticks. It generates each legal cell by propagating a physical input through the gates and checks the action of the full coupled Hamiltonian on those vectors. The original dimensions are 576 and 1,944. The legal subspaces have dimensions 20 and 45.

To test the classification independently, diagonalize the baseline joint law on that subspace. Keep **all** entries between equal energies. Compute the nullspace of the sum of squared remaining commutators on those coordinates, imposing no block pattern from the proof. For three ticks the complex dimensions are

| Settings | No reference | Resonant |
| --- | ---: | ---: |
| Sharp | 9 | 45 |
| One link on A | 6 | 30 |
| Both dense | 1 | 5 |
| Consecutive links | 1 | 5 |

The resonant column adds a three-dimensional reference with two degenerate levels and a third matching the first positive transition from the baseline ground. This reference alone has $2^2+1^2=5$ independent commuting operators. The resonant gap introduces no additional distinguishing direction. The program also checks components and representative measurements through twelve ticks, residuals on random reference effects through six ticks, and the weak-link example. Numerical ranks are cross-checks. The exact proof works without a singular-value cutoff.

**Implication for internal time.** A stationary preparation can contain a perfect clock correlation and a readable relative offset. A single energy-conserving detector used unchanged across these interventions loses the very distinction the pointer records. The extra assumption about a shared detector matters. A laboratory might change its dynamics together with the controls, or the apparatus and its program might themselves be degrees of freedom of a larger autonomous system. A model of that kind must specify its preparation, its accessible record and the resources that let it distinguish operations. The result here concerns the five-stage subspace. Measuring an individual clock hand can take a state outside it. This leaves the possibility of other internal observables open.

**Files** [check_clock_universal.py](check_clock_universal.py)

## 153. When the common detector nearly conserves energy

With [one joint superposition](../../explainer/index.html#emergence/148) added to the sharp baseline, exact conservation leaves only a random guess of the ordered pair. How quickly can that change? [Vary the allowed error](../../explainer/index.html#time?lab=tolerance) to see the exact maximum, including when the best rule stops getting both labels wrong.

Keep $d\ge2$, $a\ne0$, the same $2d-1$ sharp tests and an independent finite reference in a fixed unit state. Write $J_+$ for the joint Hamiltonian with a uniform coherent source on each dial. One measurement reports a pair $p$ on every run. Its positive effects $T_p$ sum to identity. They commute with every sharp test exactly. Require
$$
 \|T_p J_+-J_+T_p\|_{\mathrm{op}}\le\varepsilon
$$
for **each of the $d^2$ final answers**, with $\varepsilon\ge0$. This is an energy-unit tolerance. It applies to arbitrary vectors, including invalid flag sectors, and refers to the final effects after any merging of raw outcomes. It does not bound every sum of the final effects. A bound on an entire measurement channel would be another assumption.

### Result for this preparation

The [best success probability](../../explainer/index.html#proof/ClockNetwork.Tolerance.best) for the uniform sharp pair game is independent of the reference. A randomized reading of the input dials attains it. Perfect success occurs [if and only if](../../explainer/index.html#proof/ClockNetwork.Tolerance.perfect)
$$
 \varepsilon\ge g,\qquad g=\frac{|a|\sqrt{2(d-1)}}d .
$$
At six ticks and unit coupling the threshold is $\sqrt{10}/6$, about $0.527046$. A tolerance of $0.1$ permits about $24.93\%$ success. These are probabilities of identifying the selected inputs. The winning detector need never inspect the clock hands.

The proof will reduce an unrestricted quantum measurement to three real numbers, optimize them and lift the result back to the full operator. The construction uses global access. An observer who has [no input information at the start](../../explainer/index.html#emergence/147) remains blind as long as the sharp baseline is exact.

**Files** [ClockToleranceOptimum.lean](ClockToleranceOptimum.lean)

## 154. Compressing the commutator to three numbers

Fix a reported answer $p$. For actual input $q$, let $f(q)$ be the probability of reporting $p$. Put $m=d-1$. Separate the input grid into the single correct pair, the set $B$ of $2m$ pairs with one wrong label, and the set $D$ of $m^2$ pairs with two wrong labels. Define
$$
 t=f(p),\qquad s=\frac{\sum_B f}{2m},\qquad
 u=\frac{\sum_D f}{m^2}.
$$
These are averages over true inputs for one outcome. At this stage we have no symmetry or normalization across a row.

In the initial cells with the same reference state, the [commutator entry](../../explainer/index.html#proof/ClockNetwork.Tolerance.element) between distinct $q,w$ is zero when both labels differ. If exactly one label differs it is
$$
 (a/d)\bigl(f(w)-f(q)\bigr).
$$
This follows from [the exact residual](../../explainer/index.html#emergence/151) and the uniform amplitudes. No assumption about the behavior of the measurement outside these cells has entered.

### Why a coherent probe gives a stronger bound

Let $v_q$ be the initial cell for $q$ tensored with the reference vector. Apply $C_p=T_pJ_+-J_+T_p$ to
$$
 b=\frac{\sum_{q\in B}v_q}{\sqrt{2m}}.
$$
Project the output onto the two orthogonal unit vectors $v_p$ and $w=m^{-1}\sum_{q\in D}v_q$. The [first component](../../explainer/index.html#proof/ClockNetwork.Tolerance.center) is $(a/d)\sqrt{2m}(s-t)$. For the [second](../../explainer/index.html#proof/ClockNetwork.Tolerance.outer_sum), each point of $D$ touches two points of $B$, and each point of $B$ touches $m$ points of $D$. The result is $(a/d)\sqrt{2m}(s-u)$.

The squared lengths add, so [every row satisfies](../../explainer/index.html#proof/ClockNetwork.Tolerance.necessary)
$$
 g^2\big((t-s)^2+(s-u)^2\big)\le\varepsilon^2 .
$$
Lean uses the unnormalized sum of the $2m$ cells and the equivalent squared inequality. A single entry bound would miss the joint restriction on the two differences.

**Files** [ClockToleranceGrid.lean](ClockToleranceGrid.lean) · [ClockToleranceAverages.lean](ClockToleranceAverages.lean) · [ClockToleranceSide.lean](ClockToleranceSide.lean) · [ClockToleranceProbe.lean](ClockToleranceProbe.lean) · [ClockToleranceElement.lean](ClockToleranceElement.lean) · [ClockToleranceEven.lean](ClockToleranceEven.lean) · [ClockToleranceRemote.lean](ClockToleranceRemote.lean) · [ClockToleranceProjection.lean](ClockToleranceProjection.lean) · [ClockToleranceNecessary.lean](ClockToleranceNecessary.lean)

## 155. Why a quantum reference cannot lift the ceiling

Average $t,s,u$ over all $d^2$ reported answers, retaining the same letters. The first number is the desired success rate. Each true input has total outcome probability one, so the averages [satisfy](../../explainer/index.html#proof/ClockNetwork.Tolerance.normalized)
$$
 t+2ms+m^2u=1,\qquad t,s,u\ge0 .
$$
A square of an average is at most the average of squares. Apply that [twice](../../explainer/index.html#proof/ClockNetwork.Tolerance.table_cost), to $t-s$ and $s-u$. The averaged point obeys the same disk constraint as each row. That proves the [upper bound](../../explainer/index.html#proof/ClockNetwork.Tolerance.upper) without assuming that the original detector treats labels symmetrically.

Now write $x=t-s$ and $y=s-u$. Solving for the probabilities gives
$$
 d^2t=1+m\big((m+2)x+my\big),
$$
$$
 d^2u=1-x-(2m+1)y,\qquad s=u+y.
$$
Thus $x^2+y^2\le r^2$ with $r=\varepsilon/g$. Also $x+(2m+1)y\le1$ since the probability of a particular double error cannot be negative. Even if the original measurement favored wrong answers in some rows, this reduction remains valid.

**Files** [ClockToleranceConvex.lean](ClockToleranceConvex.lean) · [ClockToleranceTable.lean](ClockToleranceTable.lean) · [ClockToleranceUpper.lean](ClockToleranceUpper.lean) · [ClockToleranceScheme.lean](ClockToleranceScheme.lean)

## 156. Two ways the optimal rule spends its allowance

Let $c=2m+1$, $L=\sqrt{(m+2)^2+m^2}$ and $D=m+2+cm$. The change in behavior happens at $r_0=L/D$, strictly between zero and one. The optimal success probability $t$ has a short [piecewise formula](../../explainer/index.html#proof/ClockNetwork.Tolerance.scalar).

### While both labels can be wrong

For $0\le r\le r_0$, the furthest point of the disk in the direction $(m+2,m)$ still has $u\ge0$. By [Cauchy–Schwarz](../../explainer/index.html#proof/ClockNetwork.Tolerance.radial),
$$
 (x,y)=\frac{r}{L}(m+2,m),\qquad
 t=\frac{1+mrL}{d^2}.
$$
At zero error all pairs are equally likely. At $r_0$ the double errors disappear.

### Once one label is always right

For $r_0\le r\le1$, take $u=0$, so $x=1-cy$ and $s=y$. The [smaller root](../../explainer/index.html#proof/ClockNetwork.Tolerance.smaller) of $(1-cy)^2+y^2=r^2$ gives
$$
 y=\frac{c-\sqrt{(c^2+1)r^2-1}}{c^2+1},
 \quad t=1-2my .
$$
Why can't a different rule that still makes double errors do better? At this point $(x,y)$ the objective vector can be written as
$$
 (m+2,m)=\lambda(x,y)+\mu(1,c)
$$
with
$$
 \lambda=\frac{c(m+2)-m}{cx-y},\quad
 \mu=\frac{mx-(m+2)y}{cx-y}.
$$
Both coefficients are [nonnegative](../../explainer/index.html#proof/ClockNetwork.Tolerance.sign) on the chosen segment. Moving to any other feasible point has nonpositive dot product with each of $(x,y)$ and $(1,c)$, by the disk and the line constraint respectively. This [certifies the maximum](../../explainer/index.html#proof/ClockNetwork.Tolerance.support), even against competitors with negative differences. For $r\ge1$, always answering correctly is feasible.

**Files** [ClockToleranceCertificate.lean](ClockToleranceCertificate.lean) · [ClockToleranceRadius.lean](ClockToleranceRadius.lean) · [ClockToleranceFirst.lean](ClockToleranceFirst.lean) · [ClockToleranceBoundary.lean](ClockToleranceBoundary.lean) · [ClockToleranceSecond.lean](ClockToleranceSecond.lean) · [ClockToleranceScalar.lean](ClockToleranceScalar.lean)

## 157. Turning the rule into one measurement

Use the same rule for every reported pair $p$. Assign the value $f_p(q)=t,s,u$ according to whether the true pair $q$ differs in zero, one or two places. At fixed $q$ these values [sum to one](../../explainer/index.html#proof/ClockNetwork.Tolerance.payouts). For every complete configuration $(q,h)$, with $h$ collecting the flags, device and reference coordinates, set
$$
 (T_p v)(q,h)=f_p(q)v(q,h).
$$
These are [positive effects](../../explainer/index.html#proof/ClockNetwork.Tolerance.effect) and their [sum is identity](../../explainer/index.html#proof/ClockNetwork.Tolerance.total). They commute with [every sharp law](../../explainer/index.html#proof/ClockNetwork.Tolerance.sharp). Each sharp history has a fixed pair $q$ throughout, so this detector [reproduces](../../explainer/index.html#proof/ClockNetwork.Tolerance.realizes) exactly the prescribed table. It reads the dials and uses a classical randomizer.

### Where the energy error enters

The graph, the free part and the reference all commute with the detector. Only the source selectors change. For a uniform source, the one-dial projection replaces a function by its [average](../../explainer/index.html#proof/ClockNetwork.Tolerance.flat_mean). Fix $h$. Put $\alpha,\beta$ equal to one when the corresponding dial selector acts and zero otherwise. For adjacent pairs $q,w$ that differ on A or B let $b_{qw}$ be $\alpha$ or $\beta$ respectively. Then [the commutator acts](../../explainer/index.html#proof/ClockNetwork.Tolerance.output_eq) on this slice as
$$
 (C_p v)_q=\frac{a}{d}\sum_{w\sim q}
 b_{qw}\big(f_p(w)-f_p(q)\big)v_w .
$$
Only edges between the one-error set and its complement contribute. This formula holds for every word of the three flags. No restriction to a low-energy sector is needed.

**Files** [ClockToleranceGuess.lean](ClockToleranceGuess.lean) · [ClockToleranceDetector.lean](ClockToleranceDetector.lean) · [ClockToleranceReady.lean](ClockToleranceReady.lean) · [ClockToleranceDifference.lean](ClockToleranceDifference.lean)

## 158. Why the compressed bound is sharp on the whole space

Work in one slice from [§157](../../explainer/index.html#emergence/157) and remove the factor $a/d$ temporarily. Call the resulting matrix $K$. Write $v_B$ for the part supported on the $2m$ one-error neighbors. The output on the central pair is a sum of at most $2m$ entries with coefficient $-x$. Hence
$$
 |(K v_B)_p|^2\le 2m x^2\|v_B\|^2 .
$$
Each point with two errors receives at most two contributions, of coefficient $y$. Each one-error input appears at most $m$ times. Summing $|z+w|^2\le2(|z|^2+|w|^2)$ gives
$$
 \sum_{q\in D}|(K v_B)_q|^2
 \le 2m y^2\|v_B\|^2 .
$$
This [bounds the block](../../explainer/index.html#proof/ClockNetwork.Tolerance.outside_bound) going from the one-error set to its complement. The reverse block is its negative adjoint, so has the same norm. Lean also [bounds it directly](../../explainer/index.html#proof/ClockNetwork.Tolerance.stripes) by applying Cauchy–Schwarz along each row and column.

The two outputs have disjoint support. Restore $a/d$, square and [sum over slices](../../explainer/index.html#proof/ClockNetwork.Tolerance.sufficient). Combining this with [the lower bound](../../explainer/index.html#proof/ClockNetwork.Tolerance.exact_price) gives the full price for **any** symmetric rule,
$$
 \|C_p\|_{\mathrm{op}}=g\sqrt{(t-s)^2+(s-u)^2}.
$$
The scalar optimum is therefore attainable as a physical effect on the whole model. Together [§§154–158](../../explainer/index.html#emergence/154) show why the answer is exact even when the competing detectors use a quantum reference or behave differently on every label.

**Files** [ClockToleranceLines.lean](ClockToleranceLines.lean) · [ClockToleranceEntries.lean](ClockToleranceEntries.lean) · [ClockToleranceCauchy.lean](ClockToleranceCauchy.lean) · [ClockToleranceCorner.lean](ClockToleranceCorner.lean) · [ClockToleranceStripe.lean](ClockToleranceStripe.lean) · [ClockToleranceFull.lean](ClockToleranceFull.lean) · [ClockToleranceRealization.lean](ClockToleranceRealization.lean)

## 159. Six ticks and the limit of many labels

Set $d=6$ and $a=1$. Here “six” counts *dial values*. The number of sites on the underlying rings and the [six-station Bell cost](../../explainer/index.html#cost) are independent parameters.

* From zero up to $\varepsilon_0=\sqrt{185}/186$, the [success rate](../../explainer/index.html#proof/ClockNetwork.Tolerance.six_low) is $1/36+\varepsilon\sqrt{185}/6$.
* At that [transition](../../explainer/index.html#proof/ClockNetwork.Tolerance.six_kink) it is $6/31$. The remaining $25/31$ is spread uniformly over the ten one-error answers.
* At $\varepsilon=0.1$ the [exact rate](../../explainer/index.html#proof/ClockNetwork.Tolerance.six_tenth) is $(6+5\sqrt{424/125})/61$, about $0.249323$.
* [Perfect reading](../../explainer/index.html#proof/ClockNetwork.Tolerance.six_perfect) first becomes possible at $\sqrt{10}/6$.

### What happens at fixed error

As $d$ increases at fixed $|a|$, the price $g$ for reading a specific pair falls like $|a|\sqrt{2/d}$. In particular, for any positive $\varepsilon$ there is [a perfect detector](../../explainer/index.html#proof/ClockNetwork.Tolerance.large_test) as soon as
$$
 d\ge 2a^2/\varepsilon^2 .
$$
This is a sufficient size and need not be the first such integer. At exactly zero error the optimal score $1/d^2$ instead tends to zero. The order of the two limits matters.

This statement holds for the prepared histories, which remain stationary. Keeping them **unique ground states** as $d$ grows requires a separate check of [the preparation threshold](../../explainer/index.html#emergence/117). In particular one cannot hold the ring spacing and coupling fixed and assume that ground-state condition for arbitrarily many ticks.

**Files** [ClockToleranceSix.lean](ClockToleranceSix.lean) · [ClockToleranceResolution.lean](ClockToleranceResolution.lean)

## 160. What gets counted as one answer

At $d=6$ and $a=1$ a perfect reading of both dials costs $\sqrt{10}/6$ for each final effect. Now turn that exact same reading into a single yes-or-no question. Does the sum of the labels have even parity? The energy error can grow.

For even $d$, let $s$ be the normalized alternating-sign vector on one dial and $e$ the uniform vector. The even-parity projector maps $e\otimes e$ to
$$
 \tfrac12(e\otimes e+s\otimes s).
$$
With both sources ready, the two uniform-source penalties have sum zero on the first vector and two on the second. Their commutator with that projector therefore has norm **at least one** at unit coupling. The two vectors are orthogonal. All other terms commute with a diagonal reading of the sources. The increase is already present in the same detector, without a change to the clock or reference.

Consequently a tolerance for each answer must specify the final alphabet. One could demand the bound for every event, including all ways of merging outcomes. The [stronger test](../../explainer/index.html#emergence/161) has a different sharp threshold.

### Numerical cross-checks

The [experiment](../../explainer/index.html#check/time/check_clock_tolerance) varies $d$ from 2 through 12 and independently minimizes the cost for fixed $t$, then searches for the largest affordable $t$. It checks the full 256-dimensional two-tick matrix with both signs of the coupling, the different ready sectors, and nonsymmetric measurements with a degenerate reference spectrum. The parity check uses the sum of the selected projectors. [Try the three regions](../../explainer/index.html#time?lab=tolerance) and compare the probability of a particular wrong answer to the total mass of errors.

**Files** [check_clock_tolerance.py](check_clock_tolerance.py)

## 161. An error budget that survives combining answers

Suppose an observer publishes the offset between two clock dials. A reader can ask whether the offset lies in a chosen set, even after the observer finishes. If the conservation guarantee is to survive that step, it must hold for the sum of the effects in the set. [Compare the tests](../../explainer/index.html#time?lab=event).

We keep the setup of [§153](../../explainer/index.html#emergence/153). The same global measurement with a fixed independent reference must conserve the sharp settings exactly. At the extra uniform joint setting require, for each tested event $S$,
$$
 T_S=\sum_{i\in S} T_i,\qquad
 \|[T_S,J_+]\|_{\mathrm{op}}\le\varepsilon .
$$
A binary test has the same error for yes and no since their effects add to identity. For many outcomes the distinction between separate answers and **every event** matters.

### What can be recovered

Put $p_*=\lfloor d/2\rfloor/d$ and define
$$
 G(p)=2|a|\sqrt{p(1-p)},\qquad G_*=G(p_*).
$$

* With every event tested, the exact threshold for perfect recovery is $G_*$ for [both input labels](../../explainer/index.html#proof/ClockNetwork.Event.perfect) and also for [their difference](../../explainer/index.html#proof/ClockNetwork.Event.lag_perfect). It equals $|a|$ when $d$ is even.
* With a smaller allowance, the optimal [offset success](../../explainer/index.html#proof/ClockNetwork.Event.best) is
$$
 \frac{1+(d-1)\min(1,\varepsilon/G_*)}{d}.
$$
* Testing each offset separately replaces $G_*$ by $G(1/d)$. The per-pair threshold in [§153](../../explainer/index.html#emergence/153) is different again. The alphabet and permitted combinations are part of the experiment.

These results concern the response probabilities of a single measurement when the inputs are definite and uniformly distributed. The coherent setting is a conservation test. It is never counted as an additional pair to guess.

**Files** [ClockEventGroups.lean](ClockEventGroups.lean) · [ClockEventThreshold.lean](ClockEventThreshold.lean)

## 162. What one row of the detector can reveal

For a direct yes probability $f(q)\in[0,1]$ at each pair $q$, use the [diagonal effect](../../explainer/index.html#proof/ClockNetwork.Event.test_reads) on the input registers. At the extra setting only the two uniform selectors contribute to its commutator. Fix all other coordinates and look along one line of the grid.

Let $e$ be the unit uniform vector on that line and $w_i=(f_i-c)e_i$ for a real constant $c$. Removing the coupling and an inessential sign, the [line operator](../../explainer/index.html#proof/ClockNetwork.Event.line_eq) is
$$
 K=e w^\dagger-w e^\dagger .
$$
A constant shifts $w$ along $e$ and cancels from $K$. Taking $c$ equal to the mean makes $w$ orthogonal to $e$. On their span $K$ is a rotation by a right angle times $\|w\|$ when $w\ne0$, and it vanishes outside. Thus its squared norm is the variance of the response along the line. Lean proves the [upper bound](../../explainer/index.html#proof/ClockNetwork.Event.line_bound) for any centering constant. The vector $e$ witnesses equality at the mean.

### Two simultaneous directions

For a zero-or-one question with $k$ yes entries on a line, the variance is [exactly](../../explainer/index.html#proof/ClockNetwork.Event.at_fraction) $(k/d)(1-k/d)$. Its [maximum](../../explainer/index.html#proof/ClockNetwork.Event.highest) occurs at a nearest integer to $d/2$. On each fixed flag, device and reference slice, either direction may be off. Add the two line bounds in norm. This [bounds every binary grouping](../../explainer/index.html#proof/ClockNetwork.Event.group_bound) of a direct pair reading by $G_*$ on the whole space, including all illegal words.

**Files** [ClockEventPair.lean](ClockEventPair.lean) · [ClockEventLine.lean](ClockEventLine.lean) · [ClockEventCoin.lean](ClockEventCoin.lean) · [ClockEventSlices.lean](ClockEventSlices.lean) · [ClockEventAny.lean](ClockEventAny.lean) · [ClockEventHalves.lean](ClockEventHalves.lean)

## 163. A sharp test of a single change

Hold B fixed at $y$ and replace $x$ by $z\ne x$ on A. For an arbitrary yes effect $T$, let $f(q)$ denote its yes probability on input $q$. The [largest possible contrast](../../explainer/index.html#proof/ClockNetwork.Event.binary) is
$$
 |f(x,y)-f(z,y)|_{\max}
 =\min\left(1,\frac{\sqrt{2d}\,\varepsilon}{|a|}\right).
$$
Here we require the single yes-or-no question to pass. This improves the [single-entry estimate](../../explainer/index.html#emergence/151).

### Use the whole row as one probe

Compress $[T,J_+]$ to the initial cells with the fixed reference. By [§154](../../explainer/index.html#emergence/154) its real matrix $C$ has entries $(a/d)(f(w)-f(q))$ from column $w$ to row $q$ on neighboring pairs. [Diagonal real parts vanish](../../explainer/index.html#proof/ClockNetwork.Event.diagonal) by skew symmetry. On real coefficient vectors,
$$
 |u^T C v|\le\varepsilon\|u\|\|v\|.
$$
Use the row indicator for $u$ and the signed difference of the two chosen cells for $v$. Their norms are $\sqrt d$ and $\sqrt 2$. All other responses [cancel](../../explainer/index.html#proof/ClockNetwork.Event.difference), leaving $a(f(x,y)-f(z,y))$. The probability range supplies the remaining cap of one.

### A binary rule that attains it

Call the displayed maximum $\lambda$. Answer yes with probability $(1+\lambda)/2$ at $x$, $(1-\lambda)/2$ at $z$, and $1/2$ elsewhere. Ignore B. The line variance is [exactly](../../explainer/index.html#proof/ClockNetwork.Event.tilted_cost) $\lambda^2/(2d)$. The [one-dial bound](../../explainer/index.html#proof/ClockNetwork.Event.single) puts its error within budget. At six ticks and unit coupling, $\varepsilon=0.0001$ allows a probability difference of approximately $0.0003464102$.

**Files** [ClockEventMatrix.lean](ClockEventMatrix.lean) · [ClockEventSigns.lean](ClockEventSigns.lean) · [ClockEventBound.lean](ClockEventBound.lean) · [ClockEventOptimal.lean](ClockEventOptimal.lean)

## 164. The hardest question about a pair

Choose a binary pattern $F$ with a fraction $p$ of yes cells on **every** row and column, where $0<p<1$. For example, ask whether $x+y$ modulo $d$ belongs to a set of $k$ residues. Translation is a bijection, so [every line has density](../../explainer/index.html#proof/ClockNetwork.Event.sum_regular) $p=k/d$.

For a detector with actual yes probability $f(q)$ define
$$
 B=\frac{\sum_q (F(q)-p) f(q)}{d^2 p(1-p)} .
$$
Under uniform inputs, $B$ is the difference between the average yes rates on the two true classes. Perfect classification gives $B=1$.

### Eliminate the two marginal responses

Take $v$ to be the all-ones vector and $u=F-p$ in the [bilinear bound](../../explainer/index.html#proof/ClockNetwork.Event.bilinear). Each output $(Cv)_q$ equals $a$ times the sum of the row and column means of $f$ minus $2af(q)$. Both means [cancel](../../explainer/index.html#proof/ClockNetwork.Event.cancel) against $u$. Since $\|v\|=d$ and $\|u\|=d\sqrt{p(1-p)}$, the remaining term gives the reference-independent [contrast inequality](../../explainer/index.html#proof/ClockNetwork.Event.response_bound)
$$
 G(p)|B|\le\varepsilon .
$$

A perfect pair reading would answer the question for $k=\lfloor d/2\rfloor$ perfectly, so it costs at least $G_*$. [§162](../../explainer/index.html#emergence/162) proves the matching upper bound. For [even $d$](../../explainer/index.html#proof/ClockNetwork.Event.even) the price is $|a|$. For [odd $d$](../../explainer/index.html#proof/ClockNetwork.Event.odd_sq) it is $|a|\sqrt{1-1/d^2}$. In either case the price tends to $|a|$ at fixed coupling. This resolves the [parity example](../../explainer/index.html#emergence/160) for every possible joint detector.

The proof also covers imperfect guesses. Correctly reporting a pair guarantees correct group membership. The [resulting bound](../../explainer/index.html#proof/ClockNetwork.Event.robust) on pair success is $1-p_*(1-\varepsilon/G_*)$. Reporting just the difference of the pair gives [a stronger restriction](../../explainer/index.html#proof/ClockNetwork.Event.pair_bound_by_lag) below. Neither argument claims an exact intermediate score for both labels with every group tested.

**Files** [ClockEventRegular.lean](ClockEventRegular.lean) · [ClockEventCorrelation.lean](ClockEventCorrelation.lean) · [ClockEventSignal.lean](ClockEventSignal.lean) · [ClockEventUnion.lean](ClockEventUnion.lean) · [ClockEventAccuracy.lean](ClockEventAccuracy.lean)

## 165. Guess the offset without guessing the two settings

The intervention [writes the difference](../../explainer/index.html#emergence/109) $D(q)=x-y$ modulo $d$. Suppose the observer has the same global access as before but now reports only this difference. Fix an integer $1\le k<d$. Impose the error bound on every group of $k$ possible reports. Continue to require positivity, normalization and exact conservation of the sharp settings for every answer.

Let $P(j\mid q)$ be the report probabilities and $A$ the mean of $P(D(q)\mid q)$ over all inputs. The [exact maximum](../../explainer/index.html#proof/ClockNetwork.Event.with_size) is
$$
 \begin{aligned}
 A_{\max}&=\frac{1+(d-1)\lambda}{d},\\
 \lambda&=\min(1,\varepsilon/G(k/d)).
 \end{aligned}
$$
In particular this covers $k=1$. It is the optimal probability of guessing the offset on **every run**. There is no conditioning on the stored flag. This observer can see both source registers, which is a different access assumption from [a local pointer](../../explainer/index.html#emergence/124).

### Reduction to binary questions

Choose a set $S$ of $k$ offsets. Define $F_S$ to indicate whether the true difference lies in $S$. It [has density](../../explainer/index.html#proof/ClockNetwork.Event.same_density) $p=k/d$ in every row and column. The probability that the reported difference lies in $S$ is
$$
 f_S(q)=\sum_{j\in S} P(j\mid q).
$$
The [previous bound](../../explainer/index.html#emergence/164) gives $B_S\le\varepsilon/G(p)$ for each such set. We need to relate these binary contrasts to $A$ without assuming symmetry of the original errors.

**Files** [ClockEventLag.lean](ClockEventLag.lean) · [ClockEventLagUpper.lean](ClockEventLagUpper.lean)

## 166. Shuffling the question removes the unknown error pattern

Shuffle a fixed set of $k$ labels by a uniform random permutation. Write $I_i$ for membership of label $i$ in the shuffled set. Each label is [present with probability](../../explainer/index.html#proof/ClockNetwork.Event.frequency) $p$. For a true label $i$ and report $j$,
$$
 \mathbb E[(I_i-p)I_j]=
 \begin{cases}
 p(1-p) & j=i,\\
 -\frac{p(1-p)}{d-1} & j\ne i .
 \end{cases}
$$
The first case uses $I_i^2=I_i$. The second follows because all the other labels can be [exchanged](../../explainer/index.html#proof/ClockNetwork.Event.common_value) while fixing $i$. The sum over $j$ vanishes since the number of yes labels is constant. This is sampling without replacement.

Multiply each identity by $P(j\mid q)$ with $i=D(q)$ and sum over reports, then over inputs. All wrong probabilities for that input enter only through their total. Lean [evaluates the sum](../../explainer/index.html#proof/ClockNetwork.Event.average) over the permutation group, giving
$$
 \mathbb E[B_S]=\frac{dA-1}{d-1}.
$$
Every $B_S$ obeys the upper bound from [§165](../../explainer/index.html#emergence/165). Taking the expectation proves the required ceiling. The shuffling is part of the proof. No randomized choice of the actual intervention or exchangeability of the physical detector has been assumed.

**Files** [ClockEventShuffle.lean](ClockEventShuffle.lean) · [ClockEventCovariance.lean](ClockEventCovariance.lean) · [ClockEventAverage.lean](ClockEventAverage.lean)

## 167. A detector that meets every group constraint

With probability $\lambda$ read the source labels and report their true difference. Otherwise give an independent uniform answer. For any set $S$ of possible answers its effect is
$$
 T_S=\lambda\,\Pi_S+
 (1-\lambda)\frac{|S|}{d}\,\mathbf 1 ,
$$
where $\Pi_S$ projects onto inputs with difference in $S$. This is a single [normalized detector](../../explainer/index.html#proof/ClockNetwork.Event.normalized) before any question is chosen. The constant term [drops out](../../explainer/index.html#proof/ClockNetwork.Event.blend_defect) of the commutator. Every line of $\Pi_S$ has the same density, so [the whole error](../../explainer/index.html#proof/ClockNetwork.Event.priced) is at most $\lambda G(|S|/d)$.

For sets of fixed size $k$, take $\lambda=\min(1,\varepsilon/G(k/d))$. This proves [attainment](../../explainer/index.html#proof/ClockNetwork.Event.meets). To handle **every** set at once, use $G_*$ in place of $G(k/d)$. The same detector [passes all tests](../../explainer/index.html#proof/ClockNetwork.Event.all_accepted) and saturates the bound at the group size closest to half.

A detector that reports both inputs under every group constraint can [always be used](../../explainer/index.html#proof/ClockNetwork.Event.forget_valid) to report the difference. Any correctly identified pair yields a correct difference. Consequently the optimum for the offset also [bounds the pair score](../../explainer/index.html#proof/ClockNetwork.Event.pair_bound_by_lag). The reverse conversion would require more information.

**Files** [ClockEventDialQuestion.lean](ClockEventDialQuestion.lean) · [ClockEventRandom.lean](ClockEventRandom.lean) · [ClockEventLagOptimal.lean](ClockEventLagOptimal.lean) · [ClockEventLagAll.lean](ClockEventLagAll.lean) · [ClockEventForget.lean](ClockEventForget.lean)

## 168. What six ticks tell an observer

At $d=6$, $a=1$ and $\varepsilon=0.1$, the exact rates depend on the question. Each row refers to its own measurement task.

* **Name both inputs**, checking only individual pairs. The [best score](../../explainer/index.html#emergence/159) is about $24.93\%$ and perfect reading costs $\sqrt{10}/6$ per pair.
* **Name the difference**, checking only individual offsets. The [score](../../explainer/index.html#proof/ClockNetwork.Event.six_single) is $1/6+\sqrt5/20$, about $27.85\%$. The [perfect threshold](../../explainer/index.html#proof/ClockNetwork.Event.six_one) is $\sqrt5/3$.
* **Name the difference**, checking every group. The [score](../../explainer/index.html#proof/ClockNetwork.Event.six_quarter) is exactly $1/4$, up from a blind $1/6$. The price of perfect reading is [one](../../explainer/index.html#proof/ClockNetwork.Event.six_fee).
* **Name both inputs**, checking every group. Perfect reading also costs one. At this intermediate allowance the individual-pair ceiling still applies, since singletons are groups too.

### Checks and interpretation

The [independent calculation](../../explainer/index.html#check/time/check_clock_event) enumerates every binary response table up to four ticks, exploiting equal costs for complements. It computes singular values for offset groups through twelve ticks. Through six ticks it maximizes over arbitrary stochastic tables with only the relevant coherent-probe inequalities, testing sizes through half the alphabet. This relaxation agrees with the physical construction. The program separately checks that construction on the source slices.

[Change the number of ticks or the tested group](../../explainer/index.html#time?lab=event). At fixed coupling the price of a single offset falls toward zero, while protecting all combinations keeps the perfect threshold near $|a|$. The calculations expose a possible source of apparent time information. An observer with access to the controls can reconstruct a difference without watching time pass. The [local observer with exact sharp conservation](../../explainer/index.html#emergence/147) is still blind. To test for time available from the clock itself, it matters which degrees of freedom the observer can read.

**Files** [ClockEventRates.lean](ClockEventRates.lean) · [check_clock_event.py](check_clock_event.py)

## 169. Who can read the written record?

An observer with access to the two inputs can calculate the answer without checking the pointer. Suppose instead that a sealed device exposes only its pointer. A second version also exposes a lamp saying whether the write has finished. Does the lamp help an observer subject to an energy constraint? [Compare both observers](../../explainer/index.html#time?lab=monitor).

### The experiment

Use the [intervention circuit](../../explainer/index.html#emergence/108) with $d\ge2$ ticks. Draw $x,y$ independently and uniformly. Ask for the offset $s=x-y$ modulo $d$ on **every trial**. For the observed state take the corresponding sharp stationary history. We also consider the change in the probability of a yes answer between two different offsets.

The observer has an independent finite reference $Y$ in a fixed unit state $r$. A measurement on the pointer and $Y$ may depend on the last flag $c$ if the lamp is visible. In operator language there is one block $M_c$ at each flag value, with no matrix elements between different flag values. With the lamp hidden $M_0=M_1$. Every other wire is untouched. This allows arbitrary joint effects within a block, including interference between pointer values.

For every group of answers require
$$
 \|[T,J_{\phi,\psi}]\|_{\mathrm{op}}\le\varepsilon,
 \qquad b=\varepsilon/|a|,
$$
where $a\ne0$ is the interaction coefficient. The same detector must work for **all** normalized source settings $(\phi,\psi)$. Here $J$ includes both banks, the full preparation Hamiltonian and the reference Hamiltonian. The bare pointer energy is zero.

This changes two conditions from the [global detector](../../explainer/index.html#emergence/161). We restrict the accessible wires, and allow the same error at the sharp settings as everywhere else. Exact conservation at even one sharp setting would force this local observer back to chance.

**Files** [ClockMonitorLocal.lean](ClockMonitorLocal.lean) · [ClockMonitorReport.lean](ClockMonitorReport.lean)

## 170. One matrix element constrains every pair of readings

Write $f_c(j)$ for the yes probability on the pointer value $j$ and reference $r$, conditional on the bit being $c$. The fully interacting problem implies
$$
 \boxed{|f_1(k)-f_0(j)|\le b}
 \quad\text{for every }j,k .
$$

### Why test a pointer that starts away from zero?

The commutator is bounded on the **entire** Hilbert space. Fix the source labels and set $s=k-j$. Use two unit vectors with the same reference and the same bank state $\Omega_s$.

* Put $u$ at the both-ready stage with pointer $j$.
* Put $v$ at the stored stage with pointer $k$.

The write carries the first device vector to the second. The only matrix element of $J$ connecting these stages is the [write term](../../explainer/index.html#proof/ClockNetwork.Monitor.last), with coefficient $-a$. The measurement leaves the stages intact. Hence
$$
 \operatorname{Re}\langle v,[T,J]u\rangle
 =a\big(f_0(j)-f_1(k)\big).
$$

[Taking absolute values](../../explainer/index.html#proof/ClockNetwork.Monitor.necessary) proves the constraint at any one normalized source setting. It holds even when $Y$ has a large energy spread. A check confined to legal input histories with initial pointer zero would miss most of these tests.

On a [sharp history](../../explainer/index.html#proof/ClockNetwork.Monitor.response), four stages have probability $1/5$ each and show $c=0,j=0$. The fifth shows $c=1,j=s$. Thus on the entire trial
$$
 P(\text{yes}\mid x,y)=\frac{4 f_0(0)+ f_1(x-y)}5.
$$
The first four terms have the same response for all offsets. Conditioning on completion would divide out the factor of five and change the task.

**Files** [ClockMonitorPacket.lean](ClockMonitorPacket.lean) · [ClockMonitorLast.lean](ClockMonitorLast.lean) · [ClockMonitorTransfer.lean](ClockMonitorTransfer.lean) · [ClockMonitorNecessary.lean](ClockMonitorNecessary.lean) · [ClockMonitorResponse.lean](ClockMonitorResponse.lean)

## 171. Why the pointer bound is exact on the full space

Take any two rows of real probabilities $f_0,f_1$ obeying the preceding inequalities. Multiply each pointer component by $f_c(j)$, independently of the reference. This is a [positive contraction](../../explainer/index.html#proof/ClockNetwork.Monitor.paint_effect) with exactly the desired responses.

The meter commutes with the source pins, the free banks and the reference. The [initial projector](../../explainer/index.html#proof/ClockNetwork.Monitor.start_row) commutes because its vector has pointer zero. Each of the four side operations carries the pointer unchanged. The illegal-word penalties commute too. The [only surviving terms](../../explainer/index.html#proof/ClockNetwork.Monitor.weak_change) are the off-diagonal blocks of the write edge.

### No loss in a norm estimate

Let $D_c$ denote the multiplier, $W$ the write unitary and $B=D_1 W-WD_0$. Put $h$ at the midpoint of the smallest and largest entries in $f_0$, with $r_0$ half their distance. Every number in $f_1$ must be within $b$ of **both** endpoints of this interval. Consequently
$$
 \|D_0-hI\|\le r_0,\qquad
 \|D_1-hI\|\le b-r_0 .
$$
Subtract $hI$ inside each term of $B$. The two scalar contributions cancel. Unitarity and the triangle inequality give [the bound](../../explainer/index.html#proof/ClockNetwork.Monitor.jump_bound) $\|B\|\le b$, including the part of the banks outside the clock subspace.

The two surviving blocks are $B$ and $-B^\dagger$ up to sign and the coupling. Their inputs and outputs occupy disjoint stages. Their norms therefore do not add. Lean [bounds the full form](../../explainer/index.html#proof/ClockNetwork.Monitor.graph_bound) on arbitrary vectors and [restores the coupling and the reference](../../explainer/index.html#proof/ClockNetwork.Monitor.sufficient). Together with the probe, this gives the exact operator cost for a diagonal effect,
$$
 |a|\max_{j,k}|f_1(k)-f_0(j)|.
$$
More generally the [table theorem](../../explainer/index.html#proof/ClockNetwork.Monitor.tables) classifies the achievable yes probabilities. Other operators realizing the same table may cost more.

**Files** [ClockMonitorDiagonal.lean](ClockMonitorDiagonal.lean) · [ClockMonitorEstimates.lean](ClockMonitorEstimates.lean) · [ClockMonitorMidpoint.lean](ClockMonitorMidpoint.lean) · [ClockMonitorSelector.lean](ClockMonitorSelector.lean) · [ClockMonitorEdges.lean](ClockMonitorEdges.lean) · [ClockMonitorWeak.lean](ClockMonitorWeak.lean) · [ClockMonitorFull.lean](ClockMonitorFull.lean) · [ClockMonitorTables.lean](ClockMonitorTables.lean)

## 172. Replacing the reference by a table of probabilities

For $d$ answers let $P_{cj}$ be the whole distribution of answers for each column $(c,j)$. There is a single [necessary and sufficient test](../../explainer/index.html#proof/ClockNetwork.Monitor.exactly).

1. Each column is a probability vector.
2. When the completion bit is hidden, the two columns at the same $j$ coincide.
3. For every $j,k$ the total variation distance between $P_{0j}$ and $P_{1k}$ is at most $b$.

Here total variation means the maximum absolute probability difference over **all** events. Applying [the probe](../../explainer/index.html#emergence/170) to each sum of effects gives necessity. Conversely, build a diagonal meter for every answer. Its columns sum to one. Each event is a diagonal effect to which [the full bound](../../explainer/index.html#emergence/171) applies. These meters [preserve every answer probability](../../explainer/index.html#proof/ClockNetwork.Monitor.same_law) on every sharp history.

In particular, for this task a reference of any finite size can be eliminated. The statement concerns statistics on the designated histories. It does not give equality of the physical operators on general input states. A detector with coherent access to the flag, or a global conserving apparatus whose **induced** probabilities reproduce a local measurement, has more freedom. Those are the questions of [coherent readout](../../explainer/index.html#emergence/124) and [apparatus calibration](../../explainer/index.html#emergence/132).

**Files** [ClockMonitorEvents.lean](ClockMonitorEvents.lean) · [ClockMonitorMenu.lean](ClockMonitorMenu.lean) · [ClockMonitorEquivalent.lean](ClockMonitorEquivalent.lean)

## 173. How often can the pointer name the correct offset?

Let $u=1/d$ be the chance score and $R=1-u$ the improvement available on a completed write. The [exact probabilities](../../explainer/index.html#proof/ClockNetwork.Monitor.best) of naming the offset are
$$
 \begin{aligned}
 P_{\mathrm{pointer}}&=u+\tfrac15 R\min(1,b),\\
 P_{\mathrm{lamp}}&=u+\tfrac15\min(R,b).
 \end{aligned}
$$
The [same ceilings](../../explainer/index.html#proof/ClockNetwork.Monitor.best_single) hold even if each separate answer is checked at only one common setting. A single meter for each access rule attains the bound with every event and every setting tested. [Apply the result to the physical clock banks](../../explainer/index.html#proof/ClockNetwork.Monitor.physical).

### Upper bound

Let $A$ be the average success on completed writes. The [all-trial score](../../explainer/index.html#proof/ClockNetwork.Monitor.actual) is $(4u+A)/5$. For each label $i$, compare its hit probability at $(1,i)$ with the probability of answering $i$ at $(0,0)$. The latter probabilities sum to one. Each difference is at most $b$. With a hidden flag **one of these differences vanishes** because $i=0$ uses the same pointer value twice. Summing gives $A\le u+b$ with the lamp, or $A\le u+Rb$ without it. Always $A\le1$.

### Attainment

With probability $t$ return the pointer, otherwise draw uniformly from all labels. Choose
$$
 \begin{aligned}
 t_{\mathrm{pointer}}&=\min(1,b),\\
 t_{\mathrm{lamp}}&=\min(1,b/R).
 \end{aligned}
$$
When the lamp is visible and off, always draw uniformly. Without the lamp, the largest event difference between two columns is $t$. With the lamp, a point mass differs from uniform by at most $R$ on every event, so the worst difference is $tR$. Thus [the proposed measurement passes](../../explainer/index.html#proof/ClockNetwork.Monitor.allowed). Its conditional accuracy is $u+tR$, giving [equality](../../explainer/index.html#proof/ClockNetwork.Monitor.achieved).

**Files** [ClockMonitorUpper.lean](ClockMonitorUpper.lean) · [ClockMonitorCoin.lean](ClockMonitorCoin.lean) · [ClockMonitorContrast.lean](ClockMonitorContrast.lean) · [ClockMonitorRate.lean](ClockMonitorRate.lean) · [ClockMonitorOptimum.lean](ClockMonitorOptimum.lean) · [ClockMonitorPhysical.lean](ClockMonitorPhysical.lean)

## 174. A yes-or-no test gains more from the flag

Take any two inputs with different offsets. Optimize the absolute change in the probability of a yes answer. The [two sharp contrasts](../../explainer/index.html#proof/ClockNetwork.Monitor.distinguish) are
$$
 \begin{aligned}
 C_{\mathrm{pointer}}&=\tfrac15\min(1,b),\\
 C_{\mathrm{lamp}}&=\tfrac15\min(1,2b).
 \end{aligned}
$$

The unfinished terms cancel. A pointer-only observer has to keep any two readings within $b$. An observer with the lamp can give the two completed readings opposite displacements of size $b$ from the **same** unfinished response. Probability bounds clip the separation at one. All contrasts on histories get the same factor $1/5$.

To attain either result, set $w=5C$. Give the first offset the response $(1+w)/2$ and every other offset $(1-w)/2$. With the lamp, answer yes half of the time before the write. Otherwise use the same table at both stages. The [midpoint construction](../../explainer/index.html#proof/ClockNetwork.Monitor.midway_ok) works even when every source setting must pass.

The contrast is a difference of probabilities. With equal prior odds the corresponding best binary guessing probability is $(1+C)/2$. Thus a contrast of $0.04$ means 52% correct.

**Files** [ClockMonitorBinary.lean](ClockMonitorBinary.lean) · [ClockMonitorMidway.lean](ClockMonitorMidway.lean) · [ClockMonitorDistinguish.lean](ClockMonitorDistinguish.lean)

## 175. Six ticks behind a sealed interface

Take $|a|=1$ and $\varepsilon=0.1$. [Vary the allowance](../../explainer/index.html#time?lab=monitor) or jump to the [proof of the gap](../../explainer/index.html#proof/ClockNetwork.Monitor.six_gap).

| Access | Correct offset | Yes contrast |
| --- | ---: | ---: |
| Pointer | $11/60$ | $1/50$ |
| Pointer and light | $14/75$ | $1/25$ |

The lamp buys one additional correct offset per 300 trials on average. It doubles the binary contrast. Both offset curves [saturate at one third](../../explainer/index.html#proof/ClockNetwork.Monitor.six_ceiling), the chance contribution on four trials in five plus a perfect completed reading. At zero allowance both fall to one sixth. Reaching the ceiling takes an allowance of $1$ for the pointer alone or $5/6$ with the light.

Here we guess the actual difference $x-y$. Every pair with that difference gives the same reduced state. This produces the same uniform ensemble of offsets as fixing $y$ and varying $x$. With [coherent flag access](../../explainer/index.html#emergence/124) and no restriction from the interacting law, the same six-tick ensemble permits about 42.48% correct.

### Where is the lamp worth the most?

The [largest increase in accuracy](../../explainer/index.html#proof/ClockNetwork.Monitor.most) occurs at $b=1-1/d$. It equals $(d-1)/(5d^2)$, or $1/36$ at six ticks. The [largest increase in binary contrast](../../explainer/index.html#proof/ClockNetwork.Monitor.binary_most) occurs at $b=1/2$ and equals $1/10$ regardless of dial size. Each gain grows until the observer with the light reaches the ceiling. Then the pointer alone catches up.

### Independent checks

The [numerical experiment](../../explainer/index.html#check/time/check_clock_monitor) solves 272 linear programs for two through six ticks, keeping a separate variable for every conditional probability. It tests single answers and arbitrary events, without imposing a symmetric solution. Separately it checks the full commutator in dimension 1,152 at two ticks. The matrix includes both inputs, all eight flag words, unused bank levels and a two-level reference. Random diagonal tables attain the predicted cost. An effect that couples the reference to the pointer satisfies the lower bound. The full write matrix is also tested through six ticks.

These are limits on the ability to **read** a stationary comparison. Completion is part of the preparation rule. The flag alone gives no reason to regard one side of the comparison as the future.

**Files** [ClockMonitorAdvantage.lean](ClockMonitorAdvantage.lean) · [check_clock_monitor.py](check_clock_monitor.py)

## 176. A finite reference that actually works

The [earlier obstruction](../../explainer/index.html#emergence/141) forces unbounded energy spread as an observer approaches the best coherent score. It did not tell us whether **any** finite reference could get arbitrarily close. For one fixed interacting Hamiltonian, the answer is yes. [Build the reference](../../explainer/index.html#time?lab=reservoir) and compare adjacent sizes.

For either of the two [clock games](../../explainer/index.html#emergence/124), let $V_*(\epsilon)$ be the infimum of the energy variance of a finite, independently prepared reference that achieves a score within $\epsilon$ of the unrestricted optimum. Both games require one joint measurement that conserves the total energy exactly and is calibrated on **every input**.

At fixed system size, nonzero coupling, positive visibility and positive bias, the [guessing](../../explainer/index.html#proof/ClockNetwork.Reservoir.guess_order) and [binary](../../explainer/index.html#proof/ClockNetwork.Reservoir.event_order) costs obey
$$
 c/\epsilon\le V_*(\epsilon)\le C/\epsilon
$$
for sufficiently small positive $\epsilon$. The constants are positive and independent of the desired accuracy. The required **standard deviation** therefore grows like the inverse square root of the score shortfall. No optimal coefficient is asserted.

### Which Hamiltonian is fixed?

Choose the two private terms and coupling once. Demand that the joint measurement commute with that Hamiltonian plus the reference energy. Calibrate its effective action on all vectors, then evaluate that action on the same test ensembles as before. The construction may use the chosen Hamiltonian. It makes no promise of conservation at a different source law. That stronger requirement is central to the [common detector obstruction](../../explainer/index.html#emergence/143).

The construction below works for **any finite-dimensional Hermitian Hamiltonian** and any measurement with finitely many outcomes. Conservation is exact. The approximation consists of deliberately replacing some outcomes by a uniform guess.

**Files** [ClockReservoirOrder.lean](ClockReservoirOrder.lean) · [ClockReservoirScaling.lean](ClockReservoirScaling.lean)

## 177. Move the energy and keep the label

Let $H$ act on a space of dimension $D$. Choose a complete orthonormal energy basis indexed by $i$, with energies $E_i$. Lean [transports the finite spectral theorem](../../explainer/index.html#proof/ClockNetwork.Reservoir.symmetric) into the clock representation, including repeated energies. The basis change [preserves inner products](../../explainer/index.html#proof/ClockNetwork.Reservoir.parseval).

Give the reference an input Hamiltonian $R$, a normalized state $\xi$ and an output space with law $R'$. Suppose for now there are isometries $U_i$ from the input to the output satisfying
$$
 R'U_i=U_i R+E_i U_i.
$$
This lets us move the energy associated with $i$ into the reference and keep $i$ as an ordinary label. Define the map
$$
 V(|i\rangle\otimes u)=|i\rangle\otimes U_i u.
$$
The label on the right has zero energy. The map [preserves norms](../../explainer/index.html#proof/ClockNetwork.Reservoir.deposit_iso) and [intertwines the energies](../../explainer/index.html#proof/ClockNetwork.Reservoir.transfers) on the entire joint input, including entangled vectors.

### A measurement on the remaining label

Take any measurement $W_k$ on that label. On the original joint space, use
$$
 T_k=V^\dagger(W_k\otimes I)V.
$$
Each $T_k$ [commutes with total energy](../../explainer/index.html#proof/ClockNetwork.Reservoir.reading_invariant), and the effects [sum to the identity](../../explainer/index.html#proof/ClockNetwork.Reservoir.joint_measurement). One interaction and one complete set of joint effects suffice for all answers. For this statement the isometry is a way to define a joint measurement. Its existence does not imply a spatially local implementation, a particular readout time or reuse of an unchanged reference.

**Files** [ClockReservoirBasis.lean](ClockReservoirBasis.lean) · [ClockReservoirSpectrum.lean](ClockReservoirSpectrum.lean) · [ClockReservoirShift.lean](ClockReservoirShift.lean) · [ClockReservoirIsometry.lean](ClockReservoirIsometry.lean) · [ClockReservoirRead.lean](ClockReservoirRead.lean) · [ClockReservoirPOVM.lean](ClockReservoirPOVM.lean)

## 178. Correct the leftover diagonal bias

Suppose that the displaced reference states have the same real overlap $t\in[0,1]$ for each pair of **different basis indices**. For any measurement $W_k$ on the remaining label the [effective effect](../../explainer/index.html#proof/ClockNetwork.Reservoir.reduce) in the energy basis is
$$
 tW_k+(1-t)\mathcal D(W_k),
$$
where $\mathcal D$ keeps just the diagonal in this basis. Indeed the matrix element between $i$ and $j$ gets multiplied by $\langle U_i\xi,U_j\xi\rangle$. The diagonal is unchanged.

For an intended measurement $M_k$ on a small part of the clock, the extra diagonal term could depend on the hidden part. This would violate calibration to a local detector on general inputs. We can remove that bias exactly.

### A positive correction

For $m$ outcomes, use
$$
 W_k=\frac{M_k+(1-t)(I-\mathcal D(M_k))}
 {t+m(1-t)} .
$$
Each numerator is [positive](../../explainer/index.html#proof/ClockNetwork.Reservoir.positive_backup) because each diagonal entry of $M_k$ is at most one. The numerators [sum to the denominator times identity](../../explainer/index.html#proof/ClockNetwork.Reservoir.restored_total). In particular these are effects of [one measurement](../../explainer/index.html#proof/ClockNetwork.Reservoir.corrected_measurement).

Inserting this expression into the previous display [cancels the unwanted diagonal](../../explainer/index.html#proof/ClockNetwork.Reservoir.calibrated). The effective result on arbitrary inputs is
$$
 (1-p)M_k+\frac p m I,\qquad
 p=\frac{m(1-t)}{t+m(1-t)}.
$$
Every event probability changes by at most $p$. The [joint implementation](../../explainer/index.html#proof/ClockNetwork.Reservoir.measurement) gives all outcomes simultaneously, even though an earlier necessary bound would have allowed a different measurement for each effect.

**Files** [ClockReservoirVisibility.lean](ClockReservoirVisibility.lean) · [ClockReservoirDilution.lean](ClockReservoirDilution.lean) · [ClockReservoirComplement.lean](ClockReservoirComplement.lean) · [ClockReservoirRestore.lean](ClockReservoirRestore.lean) · [ClockReservoirCalibration.lean](ClockReservoirCalibration.lean) · [ClockReservoirInstrument.lean](ClockReservoirInstrument.lean)

## 179. A finite ladder with soft edges

Number the $n$ levels by $k=1,\ldots,n$, set $M=n+1$ and choose the unnormalized real amplitudes
$$
 a_k=k(M-k),\qquad a_0=a_M=0 .
$$
They are symmetric about $M/2$. The zeros are useful when the state moves by one level. Let $D_0=\sum_k a_k^2$ and $A_0=\sum_k a_k a_{k+1}$ with the same range of summation. The [two](../../explainer/index.html#proof/ClockNetwork.Reservoir.sum_square) [sums](../../explainer/index.html#proof/ClockNetwork.Reservoir.sum_neighbor) give
$$
 \begin{aligned}
 D_0&=M(M^2-1)(M^2+1)/30,\\
 A_0&=M(M^2-1)(M^2-4)/30 .
 \end{aligned}
$$
Divide the amplitudes by $\sqrt{D_0}$. The [overlap with a one-step shift](../../explainer/index.html#proof/ClockNetwork.Reservoir.neighbors) and the [variance of the level number](../../explainer/index.html#proof/ClockNetwork.Reservoir.second) are
$$
 h=1-\frac5{M^2+1},
 \qquad v_n=\frac{h(M^2+5)}{28}.
$$

### Checking the finite identities

The summands are polynomials. For each one the proof supplies a polynomial $G$ with $G(0)=0$ and $G(k)-G(k-1)$ equal to the summand. Adding the differences gives $G(n)$. In particular the [centered first moment](../../explainer/index.html#proof/ClockNetwork.Reservoir.sum_center) is zero, and the unnormalized [second moment](../../explainer/index.html#proof/ClockNetwork.Reservoir.sum_width) is $A_0(M^2+5)/28$. This argument includes $n=1$, where the only state has zero variance and zero overlap with its shift.

**Files** [ClockReservoirParabola.lean](ClockReservoirParabola.lean) · [ClockReservoirMoments.lean](ClockReservoirMoments.lean) · [ClockReservoirProfile.lean](ClockReservoirProfile.lean)

## 180. One shift for each possible system energy

Take a tensor product of $D$ identical ladders, one per basis index. Give ladder $i$ energy spacing $E_i-c$ for a common origin $c$. Its energy at level $k$ is $(E_i-c)(k-M/2)$. These coordinates allow signed energies. A common constant can be added to both input and output energies without changing commutators or variances.

The input is the [normalized product](../../explainer/index.html#proof/ClockNetwork.Reservoir.normal) of the ladder states. In the enlarged output each coordinate can run from 1 through $n+1$. On branch $i$, increment just coordinate $i$ and leave the other coordinates alone. Add $c$ once to the output energy. The [energy difference](../../explainer/index.html#proof/ClockNetwork.Reservoir.balance_energy) is then exactly $E_i$, even when gaps have no common unit.

A translated state has zero amplitude at its new first level. Every untranslated coordinate has zero amplitude at the new last level. Extending by zero is an [isometry](../../explainer/index.html#proof/ClockNetwork.Reservoir.scatter_iso). There is no wraparound. The [one-coordinate overlap](../../explainer/index.html#proof/ClockNetwork.Reservoir.one_step) includes both boundaries. Any two different branches disagree on exactly two coordinates, hence their [common overlap](../../explainer/index.html#proof/ClockNetwork.Reservoir.overlap) is
$$
 t=h^2 .
$$

This is an existence proof with a significant size cost. The input reference has [dimension](../../explainer/index.html#proof/ClockNetwork.Reservoir.dimensions) $n^D$, where $D$ counts all input basis vectors, including repeated energies and illegal clock words. Even a finite example can be far outside direct simulation. There is no claim that this dimension is necessary.

**Files** [ClockReservoirScatter.lean](ClockReservoirScatter.lean) · [ClockReservoirEndpoint.lean](ClockReservoirEndpoint.lean) · [ClockReservoirArray.lean](ClockReservoirArray.lean) · [ClockReservoirEnergy.lean](ClockReservoirEnergy.lean)

## 181. What this reference costs

Put $\bar E=D^{-1}\sum_i E_i$ on a nonempty system. Subtracting the average minimizes
$$
 S=\sum_i (E_i-\bar E)^2
$$
over choices of common origin. The [exact variance](../../explainer/index.html#proof/ClockNetwork.Reservoir.variance) for this [choice](../../explainer/index.html#proof/ClockNetwork.Reservoir.cheapest) is $v_n S$. This is a sum over the spectrum with multiplicities. It is not the energy variance of the unknown input. Cross terms vanish by [independence](../../explainer/index.html#proof/ClockNetwork.Reservoir.covariance) of the ladder positions.

### A finite accuracy guarantee

Write $F=(n+1)^2+1$. Then $h=1-5/F$ and
$$
 p\le m(1-h^2)\le 10m/F,\qquad
 v_n\le F/28 .
$$
For $0<\delta\le1$ the [integer choice](../../explainer/index.html#proof/ClockNetwork.Reservoir.tolerance)
$$
 n=\left\lfloor\sqrt{10m/\delta}\right\rfloor
$$
gives $10m/\delta\le F\le20m/\delta$. Therefore the [finite reference theorem](../../explainer/index.html#proof/ClockNetwork.Reservoir.precision) supplies a state that works for any requested $m$-outcome measurement, with the joint effects chosen for that measurement. It has
$$
 p\le\delta,\qquad
 \sigma^2\le 5mS/(7\delta).
$$

For these particular states, the product $p v_n$ is [at most](../../explainer/index.html#proof/ClockNetwork.Reservoir.product_bound) $5m/14$ and [tends to](../../explainer/index.html#proof/ClockNetwork.Reservoir.limit_product) that number. Substitute $x=1/F$ in the exact expression. The numerator after cancellation is $m(10-25x)(1-5x)(1+4x)$. The denominator tends to 28. Multiplying by $S$ gives the limit for $p\sigma^2$. This is a coefficient of the construction, separate from optimization over all possible references.

**Files** [ClockReservoirIndependence.lean](ClockReservoirIndependence.lean) · [ClockReservoirVariance.lean](ClockReservoirVariance.lean) · [ClockReservoirOrigin.lean](ClockReservoirOrigin.lean) · [ClockReservoirTradeoff.lean](ClockReservoirTradeoff.lean) · [ClockReservoirLength.lean](ClockReservoirLength.lean) · [ClockReservoirUniversal.lean](ClockReservoirUniversal.lean) · [ClockReservoirLimit.lean](ClockReservoirLimit.lean)

## 182. Match the lower bound on the clock games

The [local detector](../../explainer/index.html#proof/ClockNetwork.Reservoir.joint_local) of interest is a measurement of the last flag and pointer. The apparatus may act jointly on the full clock and reference. Calibration makes the effective effects equal to the local ones with uniform fallback everywhere on the system. The apparatus therefore satisfies the [same requirement](../../explainer/index.html#proof/ClockNetwork.Reservoir.local_rule) used for the lower bound.

### Which scores suffer?

Let $S_*$ denote the [best guessing score](../../explainer/index.html#emergence/126), and $T_*$ the [best binary contrast](../../explainer/index.html#emergence/128). Choose an optimal ideal measurement in each game. The exact losses are
$$
 \begin{aligned}
 S_*-S_{\mathrm{obs}}&=p_d(S_*-1/d),\\
 T_*-T_{\mathrm{obs}}&=p_2 T_* .
 \end{aligned}
$$
Here $p_m$ is the fallback probability with $m$ outcomes at the same ladder length. A uniform answer is right once in $d$ attempts and cancels in the difference of the two yes probabilities. Lean [proves the first identity](../../explainer/index.html#proof/ClockNetwork.Reservoir.guess_loss) and [the second](../../explainer/index.html#proof/ClockNetwork.Reservoir.event_loss) with arbitrary visibility and bias in the unit interval. Either loss is at most its corresponding fallback probability.

### The infimum over all reference designs

For a requested shortfall $0<\epsilon\le1$, choose $\delta=\epsilon$ in [the reference theorem](../../explainer/index.html#emergence/181). The price set is nonempty by the [guessing](../../explainer/index.html#proof/ClockNetwork.Reservoir.finite_guess) and [binary](../../explainer/index.html#proof/ClockNetwork.Reservoir.finite_event) constructions. Let $C_{\mathrm{game}}$ be the corresponding [probe coefficient](../../explainer/index.html#emergence/141) and $L$ the [norm of the preparation operator](../../explainer/index.html#emergence/121). Combining the estimates yields
$$
 \frac{C_{\mathrm{game}}}{\epsilon}-(aL/2)^2
 \le V_*(\epsilon)
 \le \frac{5mS}{7\epsilon}.
$$

The [two](../../explainer/index.html#proof/ClockNetwork.Reservoir.guess_bounds) [inequalities](../../explainer/index.html#proof/ClockNetwork.Reservoir.event_bounds) use the infimum. There is no assumption that a minimizing instrument exists. If $C_{\mathrm{game}}>0$, sufficiently small errors absorb the additive term into half of the leading lower bound. That proves [the order statement](../../explainer/index.html#emergence/176). At zero visibility, zero bias or zero coupling the positive lower coefficient used here vanishes.

**Files** [ClockReservoirDiluted.lean](ClockReservoirDiluted.lean) · [ClockReservoirLocal.lean](ClockReservoirLocal.lean) · [ClockReservoirScores.lean](ClockReservoirScores.lean) · [ClockReservoirGaps.lean](ClockReservoirGaps.lean) · [ClockReservoirAccuracy.lean](ClockReservoirAccuracy.lean) · [ClockReservoirPrices.lean](ClockReservoirPrices.lean) · [ClockReservoirSandwich.lean](ClockReservoirSandwich.lean)

## 183. The first working ladders for six ticks

Set the coupling, bias and visibility to one. Take the [six-tick target](../../explainer/index.html#emergence/141) of at most $0.0001$ absolute shortfall. [Switch between games](../../explainer/index.html#time?lab=reservoir) to see where each construction first passes.

| Game | Levels | Shortfall |
| --- | ---: | ---: |
| Guess, last miss | 392 | 0.0001002303 |
| Guess, first pass | 393 | 0.0000997224 |
| Binary, last miss | 262 | 0.0001001439 |
| Binary, first pass | 263 | 0.0000993868 |

The adjacent checks and [monotonicity](../../explainer/index.html#proof/ClockNetwork.Reservoir.decreases) settle the first successful sizes for [guessing](../../explainer/index.html#proof/ClockNetwork.Reservoir.guessing_physical) and [binary detection](../../explainer/index.html#proof/ClockNetwork.Reservoir.binary_physical) on the actual clock model. At those sizes the reference variances are about $5544.14 S$ and $2489.14 S$, respectively. Here $S$ still depends on the entire fixed Hamiltonian. Counting the [distinct energies of the preparation](../../explainer/index.html#emergence/184) will give a different measure of size. The [previous numbers](../../explainer/index.html#emergence/141), 8.82796 and 27.58707, were **lower bounds on standard deviation**. They cannot be compared directly with ladder lengths.

### Checking the physical interpretation

The [independent calculation](../../explainer/index.html#check/time/check_clock_reservoir) constructs complete joint matrices for small systems. It uses random complex energy bases and normalized measurements, a degenerate spectrum, and one with gaps of 1 and $\sqrt2$ above the lowest level. It checks positivity, normalization, energy conservation and the **full induced matrix** of every effect, both before and after the correction.

For the large example it sums one-dimensional ladder amplitudes and checks all shorter lengths. The exact tensor factors avoid allocating the full ten-ring matrix. Nothing here supplies a free internal reference. Preparing the auxiliary state already supplies coherence across energies. The cost of that resource is precisely what this experiment quantifies.

**Files** [ClockReservoirCutoff.lean](ClockReservoirCutoff.lean) · [ClockReservoirSix.lean](ClockReservoirSix.lean) · [ClockReservoirPhysical.lean](ClockReservoirPhysical.lean) · [check_clock_reservoir.py](check_clock_reservoir.py)

## 184. A fixed spectrum for the whole preparation rule

The [finite reference](../../explainer/index.html#time?lab=reservoir) uses one ladder for every energy **basis vector**. Even at six ticks the number of vectors can swamp the useful scale of the experiment. How many different energy labels does the preparation itself need?

Let $K$ be the [nine common constraints and two private penalties](../../explainer/index.html#emergence/109), each at unit strength. For any $d\ge2$, any orthonormal families for the two banks and any normalized sources, $K$ has [exactly 28 distinct energies](../../explainer/index.html#proof/ClockNetwork.Spectrum.count). This includes the unused part of each bank, all pointer values and all eight flag words. The number of states at each energy can grow. [Inspect the eight blocks](../../explainer/index.html#time?lab=spectrum) to see how they reuse the same energies.

### What the count describes

The full energy is $H=F+aK$, with $F$ the energy of the uncoupled banks. The 28 count applies to $K$. Adding $F$ can produce many more levels. Replacing a source can rotate the eigenspaces of $K$ even though it preserves the entire list of eigenvalues. A spectrum by itself therefore cannot tell us which setting was chosen or which way time runs.

At one tick, some of the required perpendicular directions may be missing. The [inclusion in the 28 labels](../../explainer/index.html#proof/ClockNetwork.Spectrum.label) still holds. The equality theorem uses $d\ge2$.

**Files** [ClockSpectrumIndex.lean](ClockSpectrumIndex.lean)

## 185. Undo the writes on every input

Write $p=(x,y)$ for a pair of source labels. On each [valid flag word](../../explainer/index.html#emergence/109), transport an arbitrary initial device vector $w$ by the gates already applied at that word. On each of the three forbidden words use the identity. Denote these maps by $U_{p,l}$. They [preserve inner products](../../explainer/index.html#proof/ClockNetwork.Spectrum.preserves) and are [onto](../../explainer/index.html#proof/ClockNetwork.Spectrum.onto). Thus choosing the transported coordinates is just a change of basis.

The two side operations act on different banks. Consequently the two ways of reaching 110 [give the same map](../../explainer/index.html#proof/ClockNetwork.Spectrum.transitions) on every vector. For a legal edge from $l$ to $m$ with gate $V$, we have $V U_{p,l}=U_{p,m}$. Its energy on a pair of transported amplitudes $z_l,z_m$ becomes
$$
 \|U_{p,m}z_m - V U_{p,l}z_l\|^2
 =\|z_m-z_l\|^2.
$$
The [bilinear calculation](../../explainer/index.html#proof/ClockNetwork.Spectrum.wire) establishes the operator action as well as this energy identity.

### Where the penalties go

The initial penalty $I-P_{\mathrm{init}}$ acts at 000, where transport is the identity. Here $P_{\mathrm{init}}$ is projection onto the normalized initial device state. A forbidden word carries a unit penalty, even when a private penalty is active there too.

While a source wire is ready, [transport does not depend](../../explainer/index.html#proof/ClockNetwork.Spectrum.idle) on the value on that wire. Its penalty $I-P_\phi$ or $I-P_\psi$ therefore passes through the change of basis. Together the common and private terms still test every coordinate of the physical space.

**Files** [ClockSpectrumTransport.lean](ClockSpectrumTransport.lean) · [ClockSpectrumFiber.lean](ClockSpectrumFiber.lean) · [ClockSpectrumPenalty.lean](ClockSpectrumPenalty.lean) · [ClockSpectrumCommon.lean](ClockSpectrumCommon.lean)

## 186. Three yes-or-no penalties give eight small matrices

Choose a direction on each source and on the initial device. Take each one either along its requested vector or perpendicular to it. Write $p,q,r$ for the corresponding three costs, zero or one, in that order. The choice of labels $(x,y)$ is still summed over. The letters $p,q$ now denote costs.

Let $f_l$ be the amplitude of word $l$. A vector with these costs and word amplitudes has components
$$
 \alpha_x\beta_y f_l (U_{(x,y),l}w)_z .
$$
The [invariant subspace calculation](../../explainer/index.html#proof/ClockNetwork.Spectrum.invariant) leaves only the word coordinates to diagonalize. In the order 000, 100, 010, 110, 111, start with the graph Laplacian
$$
 L=\begin{pmatrix}
 2&-1&-1&0&0\\
 -1&2&0&-1&0\\
 -1&0&2&-1&0\\
 0&-1&-1&3&-1\\
 0&0&0&-1&1
 \end{pmatrix}.
$$
Add $p+q+r$ to the first diagonal entry, $q$ to the second and $p$ to the third. The last two additions vanish. The forbidden words 001, 101, 011 have no edges. Their respective energies are $1+p+q,1+q,1+p$.

### Why this covers the whole space

Start with any nonzero physical eigenvector. Some coordinate has nonzero overlap with it. Use the inverse transport to test that coordinate. Split the first source test into its parallel and perpendicular pieces and keep a piece with nonzero overlap. Repeat for the second source and the device. The eight overlaps, one per word with the same three chosen directions, are [a nonzero solution](../../explainer/index.html#proof/ClockNetwork.Spectrum.complete) of one of the eight scalar systems. This proves exhaustiveness without requiring the state to be a prepared history.

**Files** [ClockSpectrumSheet.lean](ClockSpectrumSheet.lean) · [ClockSpectrumSources.lean](ClockSpectrumSources.lean) · [ClockSpectrumBlocks.lean](ClockSpectrumBlocks.lean) · [ClockSpectrumSplit.lean](ClockSpectrumSplit.lean) · [ClockSpectrumComplete.lean](ClockSpectrumComplete.lean)

## 187. A determinant test that keeps dark modes

For a proposed energy $t$, use diagonal entries
$$
 \begin{aligned}
 A&=t-2-p-q-r,\\
 B&=t-2-q,\quad C=t-2-p,\\
 D&=t-3,\quad E=t-1 .
 \end{aligned}
$$
Writing $x,y,z,u,v$ for the five legal amplitudes, [the equations](../../explainer/index.html#proof/ClockNetwork.Spectrum.system) become
$$
 \begin{aligned}
 Ax+y+z&=0,\\
 By+x+u&=0,\\
 Cz+x+u&=0,\\
 Du+y+z+v&=0,\\
 Ev+u&=0 .
 \end{aligned}
$$
The determinant is
$$
 \begin{aligned}
 P&=ABC(DE-1)\\
 &\quad-(B+C)(AE+DE-1).
 \end{aligned}
$$

### What if the final word is absent?

Combining the rows with the last cofactor column gives $Pv=0$. If $v=0$, the final two equations give $u=0$ and $z=-y$. A nonzero solution then needs $y\ne0$. The remaining equations force $B+C=0$ and $AB=0$, so [again the determinant vanishes](../../explainer/index.html#proof/ClockNetwork.Spectrum.required).

Conversely when $P=0$, use the cofactor vector
$$
 \begin{pmatrix}
 -B-C\\ AC\\ AB\\ -ABC+B+C\\
 ABCD-(A+D)(B+C)
 \end{pmatrix}.
$$
If $B+C=0$ and $AB=0$, use $(B,-1,1,0,0)$ instead. This gives a [nonzero solution in all cases](../../explainer/index.html#proof/ClockNetwork.Spectrum.sufficient). Setting the forbidden amplitudes to zero works for every such mode.

### Returning to the banks

A normalized vector in dimension at least two has a [nonzero perpendicular direction](../../explainer/index.html#proof/ClockNetwork.Spectrum.directions). At two or more ticks this applies to both sources and, thanks to the pointer alone, to the device. Choose the three directions, multiply by the legal word amplitudes and redo the controlled writes. The result is [nonzero](../../explainer/index.html#proof/ClockNetwork.Spectrum.occupied) and [has the required energy](../../explainer/index.html#proof/ClockNetwork.Spectrum.presence). This proves the reverse implication for all eight blocks.

**Files** [ClockSpectrumSecular.lean](ClockSpectrumSecular.lean) · [ClockSpectrumSystem.lean](ClockSpectrumSystem.lean) · [ClockSpectrumCharacteristic.lean](ClockSpectrumCharacteristic.lean) · [ClockSpectrumSynthesis.lean](ClockSpectrumSynthesis.lean) · [ClockSpectrumOccupied.lean](ClockSpectrumOccupied.lean) · [ClockSpectrumPresence.lean](ClockSpectrumPresence.lean)

## 188. Which energies are shared?

Exchanging the two sources swaps two coordinates of the matrix. The [eight factorizations](../../explainer/index.html#proof/ClockNetwork.Spectrum.covers) can therefore be listed by $p+q$ and $r$.

| $p+q$ | $r$ | Five legal roots from |
| ---: | ---: | --- |
| 0 | 0 | $t(t-2) f_0(t)$ |
| 0 | 1 | $(t-1)(t-2) f_1(t)$ |
| 1 | 0 | $f_2(t)$ |
| 1 | 1 | $f_3(t)$ |
| 2 | 0 | $(t-3) f_4(t)$ |
| 2 | 1 | $(t-3)(t-4) f_5(t)$ |

The integer energies 1, 2 and 3 of forbidden words already occur on legal words. The remaining factors are
$$
 \begin{aligned}
 f_0&=t^3-8t^2+18t-10,\\
 f_1&=t^3-8t^2+16t-2,\\
 f_2&=t^5-12t^4+51t^3\\
 &\quad -92t^2+64t-11,\\
 f_3&=t^5-13t^4+60t^3\\
 &\quad -118t^2+91t-18,\\
 f_4&=t^4-11t^3+38t^2\\
 &\quad -44t+12,\\
 f_5&=t^3-8t^2+13t-4 .
 \end{aligned}
$$

A vanishing factor in this table is [necessary and sufficient](../../explainer/index.html#proof/ClockNetwork.Spectrum.exact_levels) for a real energy to occur, given at least two ticks. Counting five integer values and the degrees gives at most 28. We still have to rule out missing, repeated and coinciding roots.

**Files** [ClockSpectrumFactors.lean](ClockSpectrumFactors.lean)

## 189. Separate 28 roots without rounded comparisons

For each nonlinear factor choose rational intervals with endpoints $k/10^{15}$ and $(k+1)/10^{15}$. Lean checks the two signs by exact arithmetic and uses [continuity](../../explainer/index.html#source/studies/formal/ClockSpectrumIntervals.lean) to obtain a root in each interval. For example, the first positive value lies between 0.133801737490977 and 0.133801737490978.

### How to exclude further roots

Suppose a monic polynomial begins $t^n+A t^{n-1}+B t^{n-2}$. Remove a root $x$ by dividing by $t-x$. The next two coefficients are $A+x$ and $B+x(A+x)$ when the quotient has degree at least two. Every larger root remains a root of this quotient. Continuing to the quadratic proves three claims at once.

1. The ordered list exhausts the roots.
2. Their sum is $-A$.
3. Their squared values sum to $A^2-2B$.

The [quadratic](../../explainer/index.html#proof/ClockNetwork.Spectrum.quadratic), [cubic](../../explainer/index.html#proof/ClockNetwork.Spectrum.degree_three), [quartic](../../explainer/index.html#proof/ClockNetwork.Spectrum.degree_four) and [quintic](../../explainer/index.html#proof/ClockNetwork.Spectrum.degree_five) arguments use exact identities. For all six factors the intervals are disjoint from each other and from the five integers. The resulting [ordered list](../../explainer/index.html#proof/ClockNetwork.Spectrum.ordered) is [exhaustive](../../explainer/index.html#proof/ClockNetwork.Spectrum.indexed). No floating-point comparison enters the count.

**Files** [ClockSpectrumVieta.lean](ClockSpectrumVieta.lean) · [ClockSpectrumCubics.lean](ClockSpectrumCubics.lean) · [ClockSpectrumDeflation.lean](ClockSpectrumDeflation.lean) · [ClockSpectrumIntervals.lean](ClockSpectrumIntervals.lean) · [ClockSpectrumRootA.lean](ClockSpectrumRootA.lean) · [ClockSpectrumRootB.lean](ClockSpectrumRootB.lean) · [ClockSpectrumRootC.lean](ClockSpectrumRootC.lean) · [ClockSpectrumRootD.lean](ClockSpectrumRootD.lean) · [ClockSpectrumRootE.lean](ClockSpectrumRootE.lean) · [ClockSpectrumRootF.lean](ClockSpectrumRootF.lean) · [ClockSpectrumList.lean](ClockSpectrumList.lean)

## 190. Recover the old endpoints and center the new list

The second entry is [exactly the gap](../../explainer/index.html#proof/ClockNetwork.Spectrum.second_level) from the original preparation estimate. The final entry [agrees with the operator norm](../../explainer/index.html#proof/ClockNetwork.Spectrum.last_level) from the coupling budget. Their approximate values are 0.133802 and 5.917286.

Write $\kappa_i$ for the 28 ordered values, counting each once. The six nonlinear factors and five integer roots give
$$
 \sum_i\kappa_i=70,\qquad
 \sum_i\kappa_i^2=264.
$$
For interaction strength $a$, a [change of origin](../../explainer/index.html#proof/ClockNetwork.Spectrum.any_origin) gives
$$
 \begin{aligned}
 &\sum_i(a\kappa_i-c)^2\\
 &\quad=89a^2+28(5a/2-c)^2.
 \end{aligned}
$$
The [minimum](../../explainer/index.html#proof/ClockNetwork.Spectrum.centered) is $89a^2$. This computation counts **distinct labels**. It cannot simply replace the sum over basis vectors in the [previous implementation](../../explainer/index.html#emergence/181). The [next construction](../../explainer/index.html#emergence/191) treats repeated eigenspaces together and accounts for the free energy as well.

### Independent matrix check

The [program](../../explainer/index.html#check/time/check_clock_spectrum) forms all eight real blocks and checks their characteristic coefficients by integer traces. It then constructs the original complex matrices with both definite and superposed source choices. For bank dimension $N$ the device dimension is $m=dN^2$. Choosing a perpendicular source multiplies the number of copies by $d-1$, and choosing a perpendicular device by $m-1$. Parallel choices contribute one copy. The program compares the full sorted list **with** these multiplicities.

At dimensions 256, 576 and 1,944 every eigenvalue agrees. These examples include two and three ticks. At one tick and bank dimension one, the numerical count is six. With a spare bank state it rises to nine. The one-tick examples illustrate why a proof of equality for arbitrary banks needs a size hypothesis.

**Files** [ClockSpectrumMoments.lean](ClockSpectrumMoments.lean) · [ClockSpectrumExtrema.lean](ClockSpectrumExtrema.lean) · [check_clock_spectrum.py](check_clock_spectrum.py)

## 191. Charge the reference once per distinct energy

The [first finite detector](../../explainer/index.html#emergence/181) uses a ladder per basis vector. The same accuracy survives with **28 ladders at any bank size**. The [energy list](../../explainer/index.html#emergence/190) fixes their spacings. The proof has two requirements.

1. Move the interaction energy to the reference without disturbing the free bank law.
2. Preserve coherences between vectors with the same interaction energy.

Write $H=F+aK$ for the free energy plus the scaled preparation law. The two summands commute. In each eigenspace of $K$, the free operator $F$ can mix the basis vectors. Erasing the off-diagonal entries in that basis can destroy commutation with $F$.

### Keep a whole eigenspace together

For each listed value $\kappa_i$ take the [orthogonal projector](../../explainer/index.html#proof/ClockNetwork.Grouped.part_eigen) $P_i$ onto its eigenspace, including zero projectors for any missing levels. They [sum to the identity](../../explainer/index.html#proof/ClockNetwork.Grouped.resolve). A symmetric $F$ commuting with $K$ preserves the eigenspace and its orthogonal complement, so it [commutes with every projector](../../explainer/index.html#proof/ClockNetwork.Grouped.Bands.commute). The same construction works for any finite list of distinct energies containing the spectrum.

**Files** [ClockGroupedBands.lean](ClockGroupedBands.lean) · [ClockGroupedProject.lean](ClockGroupedProject.lean) · [ClockGroupedPartition.lean](ClockGroupedPartition.lean)

## 192. Transfer only the interaction energy

Let $U_i$ raise ladder $i$ by one slot in the [larger array](../../explainer/index.html#emergence/180). Its output law satisfies $R'U_i=U_i R + a\kappa_i U_i$. Keep the system and use
$$
 V=\sum_i P_i\otimes U_i .
$$
Each term acts on one orthogonal part of the system. Products of different parts vanish. Thus $V^*V=\sum_i P_i\otimes I=I$, even when two shifted reference vectors overlap.

The [conservation identity](../../explainer/index.html#proof/ClockNetwork.Grouped.conserves) can be read as
$$
 \begin{aligned}
 &(F\otimes I+I\otimes R')V\\
 &\qquad=V(H\otimes I+I\otimes R).
 \end{aligned}
$$
Each term follows from $P_iF=FP_i$, $P_iK=\kappa_iP_i$ and the shift law. The [Lean proof](../../explainer/index.html#proof/ClockNetwork.Grouped.isometry) first checks inner products on product inputs and [extends](../../explainer/index.html#proof/ClockNetwork.Grouped.extend_dot) the result by expanding arbitrary vectors into columns.

If $W$ commutes with $F$, the effect $V^*(W\otimes I)V$ [commutes](../../explainer/index.html#proof/ClockNetwork.Grouped.respects) with the original total energy. The larger space only defines this effect. No extra prepared state on that space is counted.

**Files** [ClockGroupedTensor.lean](ClockGroupedTensor.lean) · [ClockGroupedInner.lean](ClockGroupedInner.lean) · [ClockGroupedTransfer.lean](ClockGroupedTransfer.lean) · [ClockGroupedConserve.lean](ClockGroupedConserve.lean)

## 193. Restore the same uniform guessing probability

Let $t$ be the overlap between any two different shifted arrays and write
$$
 D(Q)=\sum_i P_i Q P_i .
$$
For one answer $Q$ of an $m$-outcome measurement, use
$$
 W=\frac{Q+(1-t)(I-D(Q))}{t+m(1-t)} .
$$
The [block sum](../../explainer/index.html#proof/ClockNetwork.Grouped.kept) takes a normalized measurement to another normalized measurement. Consequently each numerator is positive. The numerators add to the denominator times $I$. All corrected effects still [commute](../../explainer/index.html#proof/ClockNetwork.Grouped.aligned) with $F$.

### Check the induced measurement

The shifted array has overlap 1 with itself. Every off-diagonal block gets the same factor $t$. Summing the [two contributions](../../explainer/index.html#proof/ClockNetwork.Grouped.attenuation) gives
$$
 \begin{aligned}
 &t W+(1-t)D(W)\\
 &\qquad =\frac{t Q+(1-t)I}{t+m(1-t)} .
 \end{aligned}
$$
Here $D(D(Q))=D(Q)$ by orthogonality. The [identity](../../explainer/index.html#proof/ClockNetwork.Grouped.calibrated) holds on every input, even a superposition of different bands. The [single joint measurement](../../explainer/index.html#proof/ClockNetwork.Grouped.measurement) gives the same uniform fallback as [the larger construction](../../explainer/index.html#emergence/181). At $t=0$ it guesses on every trial.

**Files** [ClockGroupedPinch.lean](ClockGroupedPinch.lean) · [ClockGroupedCorrection.lean](ClockGroupedCorrection.lean) · [ClockGroupedDiagonal.lean](ClockGroupedDiagonal.lean) · [ClockGroupedOverlap.lean](ClockGroupedOverlap.lean) · [ClockGroupedCalibrate.lean](ClockGroupedCalibrate.lean) · [ClockGroupedRealize.lean](ClockGroupedRealize.lean)

## 194. Use the same auxiliary state across source choices

Take $n$ slots per ladder with spacings $a(\kappa_i-5/2)$. This choice fixes **both the state and the reference Hamiltonian** once $a$ and $n$ are fixed. The [input dimension](../../explainer/index.html#proof/ClockNetwork.Grouped.dimension) is $n^{28}$. Its [variance](../../explainer/index.html#proof/ClockNetwork.Grouped.variance) is
$$
 \sigma^2=89 a^2 v_n,\qquad
 v_n=\frac{h_n((n+1)^2+5)}{28},
$$
where $h_n=1-5/((n+1)^2+1)$ is the one-step overlap. The two-shift overlap is $t=h_n^2$.

For any normalized sources and every measurement on the completion light and pointer, [the physical construction](../../explainer/index.html#proof/ClockNetwork.Grouped.local_rule) works on the full space, including forbidden states. It uses the fact that those targets commute with the free banks. The joint effects can act on the entire device. Changing a source may change the projectors $P_i$ even though the list of energies stays fixed. The result therefore respects the [impossibility of a common detector](../../explainer/index.html#emergence/147).

### How the bound changes

For a shortfall $0<\varepsilon\le 1$, take $n=\lfloor\sqrt{10m/\varepsilon}\rfloor$. The previous overlap estimate now gives
$$
 V_*(\varepsilon)\le
 \frac{445ma^2}{7\varepsilon}.
$$
For [guessing](../../explainer/index.html#proof/ClockNetwork.Grouped.guess_price), $m=d$. For [binary contrast](../../explainer/index.html#proof/ClockNetwork.Grouped.event_price), $m=2$, so even the constant is independent of the number of ticks. This bounds the variance of the input reference. It says nothing about constructing the joint effects with only short-range interactions.

**Files** [ClockGroupedReference.lean](ClockGroupedReference.lean) · [ClockGroupedClock.lean](ClockGroupedClock.lean) · [ClockGroupedScores.lean](ClockGroupedScores.lean)

## 195. Put upper and lower costs in the same units

Use unit coupling, six ticks, a known second setting, full visibility and $0.0001$ absolute shortfall. The [guess](../../explainer/index.html#proof/ClockNetwork.Grouped.six_guess) and [contrast](../../explainer/index.html#proof/ClockNetwork.Grouped.six_event) cutoffs survive. The [28-ladder calculation](../../explainer/index.html#time?lab=reservoir) now puts a number on the apparatus energy.

| Quantity | Guess | Contrast |
| --- | ---: | ---: |
| First passing length | 393 | 263 |
| Necessary spread | 8.82796 | 27.58707 |
| Sufficient spread | 702.44482 | 470.67369 |

The last two rows bracket the square root of the least possible variance, interpreted as an infimum. Lean checks the intervals for [guessing](../../explainer/index.html#proof/ClockNetwork.Grouped.guess_interval) and [contrast](../../explainer/index.html#proof/ClockNetwork.Grouped.event_interval), with the lower endpoints rounded down and the upper ones up. These are different tasks. The intervals overlap. Neither the optimal constants nor a ranking of the optimal costs follows.

### Check degeneracy directly

The [matrix test](../../explainer/index.html#check/time/check_clock_grouped) uses a six-dimensional system with three bands of rank two. It rotates the free law inside each band. Correcting separately for each basis vector breaks free conservation in this example. Correcting by band preserves it. The program checks every entry of the joint effects and the induced measurement.

On a full two-tick model of dimension 256 the program recovers all 28 bands, uses complex source choices and contracts the reference by the exact overlap rule. The six-tick figures use that same rule. The first passing guess array alone has about $4.4\times10^{72}$ input states. Neither test allocates it. The [next step](../../explainer/index.html#emergence/196) reduces its dimension.

**Files** [ClockGroupedCutoffs.lean](ClockGroupedCutoffs.lean) · [ClockGroupedBrackets.lean](ClockGroupedBrackets.lean) · [check_clock_grouped.py](check_clock_grouped.py)

## 196. How much space does the timing reference occupy?

The [28-ladder design](../../explainer/index.html#emergence/191) uses $n^{28}$ basis states. Some of them have exactly the same energy. We can prepare a much smaller reference with **the same law of observed energies, the same variance and the same answer probabilities for every system input**.

The [six-tick comparison](../../explainer/index.html#time?lab=reservoir) uses $n=393$ for guessing and $n=263$ for binary contrast. Here are the input dimensions, rounded up.

| Design | Guess | Contrast |
| --- | ---: | ---: |
| Array | $4.396\times10^{72}$ | $5.739\times10^{67}$ |
| Reduced | $1.964\times10^{51}$ | $1.406\times10^{48}$ |

The reduced counts are [proved exact](../../explainer/index.html#emergence/217) before rounding. The [exact integers](../../explainer/index.html#proof/ClockNetwork.Compressed.guess_dimension) for guessing and [binary contrast](../../explainer/index.html#proof/ClockNetwork.Compressed.event_dimension) fit in spaces of 171 and 160 qubits respectively. This is a dimension comparison. These capacities are [minimal for an exact copy](../../explainer/index.html#emergence/219). A qubit count alone says nothing about the difficulty of preparing the state, implementing its Hamiltonian or accessing the whole clock for the final measurement.

### The relevant size

The bound concerns the independent reference supplied as input to the detector. We keep the same physical clock, the same source settings, and the same target measurement on its two final registers. One can choose a different joint effect for another setting. A single reference state still works across settings.

**Files** [ClockCompressedSix.lean](ClockCompressedSix.lean)

## 197. Keep the occupied direction at each energy

Write the original reference state as $r$ and its Hamiltonian as $R$. For a label $b$ let $P_b$ project onto all positions carrying that label. Choose labels that cover the array and have constant energy $E_b$ within each group. The ladder amplitudes are all [nonzero](../../explainer/index.html#proof/ClockNetwork.Compressed.full). For each occupied label set
$$
 q_b=\|P_b r\|,\qquad
 U|b\rangle=P_b r/q_b .
$$
The columns of $U$ have disjoint support and unit length. Thus $U$ is an [isometry](../../explainer/index.html#proof/ClockNetwork.Compressed.isometry), $Uq=r$ [exactly](../../explainer/index.html#proof/ClockNetwork.Compressed.recover) and $U R'=R U$, where $R'$ is diagonal with entries $E_b$. This [preserves the variance](../../explainer/index.html#proof/ClockNetwork.Compressed.Copy.same_variance). Choosing one arbitrary basis ket per energy would generally lose the relative amplitudes inside the group.

### Why the detector survives

Pull back each original joint effect $T$ to
$$
 T'=(I\otimes U)^*T(I\otimes U).
$$
The new effects stay positive and add to the identity. The [intertwining law](../../explainer/index.html#proof/ClockNetwork.Compressed.Copy.preserve) means that exact conservation passes through this formula. Substituting $Uq=r$ gives the original answer probabilities for every input. The [measurement theorem](../../explainer/index.html#proof/ClockNetwork.Compressed.Copy.reproduce) preserves an entire measurement at once.

For the array we can take the actual energy as label. To bound the resulting dimension it suffices to give a finite code that determines the energy. If two codes agree in energy, one occupied direction suffices for both.

**Files** [ClockCompressedPacket.lean](ClockCompressedPacket.lean) · [ClockCompressedIsometry.lean](ClockCompressedIsometry.lean) · [ClockCompressedCopy.lean](ClockCompressedCopy.lean) · [ClockCompressedBin.lean](ClockCompressedBin.lean)

## 198. Encode the array energy with 18 integers

Let $k_i$ be the position of ladder $i$, from $0$ to $n-1$. By the [sum of the 28 levels](../../explainer/index.html#emergence/190),
$$
 \rho(k)=a\sum_i(\kappa_i-5/2)k_i .
$$
The common displacement by $(n-1)/2$ cancels. Five levels are the integers $0$ to $4$. Each of the other six families is the set of roots of [one factor](../../explainer/index.html#emergence/188). The sums below are exact.

| Family | Size | Sum | Coefficient |
| --- | ---: | ---: | ---: |
| $f_0$ | 3 | 8 | 1 |
| $f_1$ | 3 | 8 | 1 |
| $f_2$ | 5 | 12 | −1 |
| $f_3$ | 5 | 13 | 1 |
| $f_4$ | 4 | 11 | 2 |
| $f_5$ | 3 | 8 | 1 |

In each family of $d_g$ roots with sum $s_g$, choose the largest root as anchor $r$. Retain $k_i-k_r$ for each other root. The omitted part of the **doubled** energy sum is $(2s_g-5d_g)k_r$. Its integer coefficient is in the last column. The five integer levels add coefficients $-5,-3,-1,1,3$.

### Count the coordinates

Together those integer terms give one number $b$ between $-10(n-1)$ and $10(n-1)$. The [17 remaining coordinates](../../explainer/index.html#proof/ClockNetwork.Compressed.account) are the differences. They [recover the energy](../../explainer/index.html#proof/ClockNetwork.Compressed.exact_energy) by
$$
 \begin{aligned}
 2\rho(k)&=ab+{}\\
 &a
 \sum_{i\ \mathrm{retained}}(2\kappa_i-5)(k_i-k_r).
 \end{aligned}
$$
Using the anchor of each summand's family, [counting this box](../../explainer/index.html#proof/ClockNetwork.Compressed.dimension) gives
$$
 [20(n-1)+1](2n-1)^{17}.
$$
This already reduces the power of $n$ from 28 to 18. The bound uses equality of root sums. It needs no assumption that distinct codes have different energies.

**Files** [ClockCompressedCoordinates.lean](ClockCompressedCoordinates.lean) · [ClockCompressedDecode.lean](ClockCompressedDecode.lean) · [ClockCompressedSize.lean](ClockCompressedSize.lean)

## 199. Count the shifts left after fixing the differences

Suppose three positions are $(3,1,4)$ in a five-slot array. Subtracting their minimum gives $(2,0,3)$. Both tuples have the same differences. The second tuple can shift up by zero or one, so its remaining room is one.

In a family of size $k$, subtract the minimum to obtain a tuple $x$ with at least one zero. It records all the differences. Write $w(x)=n-1-\max_i x_i$ for its remaining room. Two counts follow.

* The [number of tuples touching zero](../../explainer/index.html#proof/ClockNetwork.Compressed.count) is $B_k=n^k-(n-1)^k$, by removing those with all entries positive.
* The [sum of their remaining room](../../explainer/index.html#proof/ClockNetwork.Compressed.total_width) is $(n-1)^k$. Indeed a tuple $x$ and an upward displacement from 0 to $w(x)$ specify one original tuple uniquely. Thus $\sum_x(w(x)+1)=n^k$.

### What remains of the integer contribution?

Fix the six tuples $x_g$. The five individual integer levels have weights $-5,-3,-1,1,3$. Their total ranges from $-9(n-1)$ to $4(n-1)$. Shifting each family up may add to either end of the interval according to its coefficient $c_g$. The [number of available labels](../../explainer/index.html#proof/ClockNetwork.Compressed.span) is at most
$$
 13(n-1)+1+\sum_g |c_g|w(x_g).
$$
Adding over all six tuples and writing $t=n-1$ gives the [count](../../explainer/index.html#proof/ClockNetwork.Compressed.ledger_size)
$$
 \begin{aligned}
 L_n={}&(13t+1)B_3^3 B_4 B_5^2\\
 &+3t^3 B_3^2 B_4 B_5^2\\
 &+2t^4 B_3^3 B_5^2\\
 &+2t^5 B_3^3 B_4 B_5 .
 \end{aligned}
$$
The [dimension is at most this count](../../explainer/index.html#proof/ClockNetwork.Compressed.smaller). A [later argument](../../explainer/index.html#emergence/216) proves equality at nonzero coupling. At $n=2$ the count is 72,318,071. The original array has 268,435,456 basis states. At $n=1$ both counts give one.

**Files** [ClockCompressedShapes.lean](ClockCompressedShapes.lean) · [ClockCompressedWidths.lean](ClockCompressedWidths.lean) · [ClockCompressedLabels.lean](ClockCompressedLabels.lean) · [ClockCompressedRows.lean](ClockCompressedRows.lean) · [ClockCompressedRange.lean](ClockCompressedRange.lean) · [ClockCompressedSharpSize.lean](ClockCompressedSharpSize.lean)

## 200. Guarantee accuracy, variance and storage together

For $n\ge1$, [each count](../../explainer/index.html#proof/ClockNetwork.Compressed.family_bound) obeys $B_k\le k n^{k-1}$. Substitution gives $L_n\le 40230 n^{18}$. Choose $n=\lfloor\sqrt{10m/\varepsilon}\rfloor$ for $m$ answers and $0<\varepsilon\le1$.

The [same reference](../../explainer/index.html#proof/ClockNetwork.Compressed.simultaneous) then satisfies
$$
 \begin{aligned}
 \Pr(\text{uniform guess}) &\le \varepsilon,\\
 \sigma^2\varepsilon &\le 445ma^2/7,\\
 D\varepsilon^9 &\le 40230(10m)^9.
 \end{aligned}
$$
Here $D$ is the dimension of the reference input. The first inequality bounds every event probability error on every input. The [power of nine](../../explainer/index.html#proof/ClockNetwork.Compressed.ninth) comes from eighteen integer coordinates and a quadratic overlap estimate. For a sharp binary question there is a [complementary lower bound](../../explainer/index.html#emergence/201) on the storage required by any detector.

### Checks on the construction

The [independent calculation](../../explainer/index.html#check/time/check_clock_compressed) pulls back four joint effects from dimension 21 to 12 on a small system and preserves their full complex response matrices. Retaining just the first basis state at each energy fails this check. The program also enumerates tuples in each family at lengths one through six, combines histograms by remaining room and verifies the exact counts at lengths 263 and 393. It checks energy reconstruction for randomly sampled positions against the numerical roots.

**Files** [ClockCompressedRate.lean](ClockCompressedRate.lean) · [ClockCompressedPhysical.lean](ClockCompressedPhysical.lean) · [check_clock_compressed.py](check_clock_compressed.py)

## 201. Can a finite reference read the completion light?

The light is a single bit. Its ideal yes probability is the total weight in all words with completion bit 1. A reader that always says yes will pass if we only hand it completed runs. To test it as a measuring device, ask for the right probability **on every input**, including superpositions of finished and unfinished states.

Fix the clock Hamiltonian $H=F+aK$ and its two source states. The detector has a finite, separately prepared reference with Hamiltonian $R$ and unit vector $r$. Its joint yes effect $T$ is a positive contraction obeying
$$
 [T,H\otimes I+I\otimes R]=0.
$$
Let $Vu=u\otimes r$. Write $P$ for the ideal projector of the light. The [error condition](../../explainer/index.html#source/studies/formal/ClockStorageQuestion.lean) is
$$
 |\langle Vu,T Vu\rangle-\langle u,Pu\rangle|
 \le \varepsilon\|u\|^2.
$$
The same $T$ and $r$ must work for all $u$. The reference can be used up. $D$ counts its Hilbert space dimension before use. The model allows arbitrary energy spacings and degeneracies. It does not charge for implementing the conserved effect.

### What changes when we ask for a bit?

A binary projector can be much harder to implement than a score on a particular family of inputs. With two or more ticks and nonzero coupling, [no finite reference reads this bit perfectly](../../explainer/index.html#proof/ClockNetwork.Storage.no_perfect). One transition already proves that. Many independent transitions give a [power law for the dimension](../../explainer/index.html#emergence/204).

This question belongs to the conservation constraints on quantum measurements studied by Navascués and Popescu (arXiv 1211.2101). We count all the independent energy differences seen by a particular projector of the internal clock. The [earlier score](../../explainer/index.html#emergence/195) concerned guessing and discrimination on selected states.

**Files** [ClockStorageQuestion.lean](ClockStorageQuestion.lean) · [ClockStorageLight.lean](ClockStorageLight.lean) · [ClockStoragePhysical.lean](ClockStoragePhysical.lean)

## 202. From probability error to action on a superposition

A small probability error is a statement about an expectation. We need a bound on the vector $D_u=TVu-VPu$. This step uses the fact that $P$ is sharp.

Split $u$ into $p=Pu$ and $q=(I-P)u$. These two vectors are orthogonal. The first must give yes and the second must give no. Since $T^2\le T$, expanding the square gives
$$
 \begin{aligned}
 \|D_u\|^2
 &\le \langle Vu,T Vu\rangle+\|p\|^2\\
 &\quad -2\operatorname{Re}\langle Vp,T Vu\rangle\\
 &=\|p\|^2-\langle Vp,T Vp\rangle\\
 &\quad +\langle Vq,T Vq\rangle .
 \end{aligned}
$$
The cross terms [cancel](../../explainer/index.html#proof/ClockNetwork.Storage.leftover). These two mistakes are nonnegative and together cost at most $\varepsilon(\|p\|^2+\|q\|^2)$. We get the [vector bound](../../explainer/index.html#proof/ClockNetwork.Storage.squared)
$$
 \|TVu-VPu\|\le\sqrt{\varepsilon}\,\|u\|.
$$
No repeatability condition is imposed on the joint instrument. This estimate uses only the statistics of the yes effect. Replacing the ideal projector by a general nonprojective effect would lose the split into two certain answers.

**Files** [ClockStorageError.lean](ClockStorageError.lean)

## 203. A visible transition forces the reference distribution to move very little

Let $Hu=xu$ and $Hv=yv$ with $\langle u,Pv\rangle\ne0$. Call $g=x-y$ a visible gap. Write $\mu$ for the energy distribution of the reference. A repeated eigenvalue collects all its probabilities. For an event $A$ and shift $s$, let $\mu_s(A)=\Pr(R+s\in A)$ in state $r$.

Filter the joint system to the total energies in $A$. On $Vu$ this is just $u$ times the reference vector restricted to energies in $A-x$. Call the result $S_u$. Then
$$
 \|S_u\|^2=\|u\|^2\mu_x(A).
$$
An [exactly conserved effect](../../explainer/index.html#proof/ClockNetwork.Storage.restriction) has zero matrix elements between unequal total energies. We can [move the filter](../../explainer/index.html#proof/ClockNetwork.Storage.crossing) from one side of a matrix element to the other,
$$
 \langle S_u,T Vv\rangle=\langle Vu,T S_v\rangle .
$$
Substitute the two action errors. The resulting [identity](../../explainer/index.html#proof/ClockNetwork.Storage.identity) is
$$
 \begin{aligned}
 &\langle u,Pv\rangle(\mu_x(A)-\mu_y(A))\\
 &\qquad =\langle D_u,S_v\rangle-\langle S_u,D_v\rangle .
 \end{aligned}
$$
Each term on the right is at most $\sqrt\varepsilon\,\|u\|\|v\|$ in absolute value. Translating $A$ gives the same bound at every origin $s$. Thus the [total variation distance](../../explainer/index.html#proof/ClockNetwork.Storage.Link.displacement) satisfies
$$
 \begin{aligned}
 \sup_A|\mu_{s+g}(A)-\mu_s(A)|
 &\le b_g\sqrt\varepsilon,\\
 b_g&=\frac{2\|u\|\|v\|}{|\langle u,Pv\rangle|}.
 \end{aligned}
$$
Rescaling the eigenvectors leaves $b_g$ unchanged. A very small matrix element makes the bound weak at a given error, even though it still rules out a perfect reading.

**Files** [ClockStorageLaw.lean](ClockStorageLaw.lean) · [ClockStorageProbability.lean](ClockStorageProbability.lean) · [ClockStoragePieces.lean](ClockStoragePieces.lean) · [ClockStorageCrossing.lean](ClockStorageCrossing.lean) · [ClockStorageEstimate.lean](ClockStorageEstimate.lean) · [ClockStorageDisplacement.lean](ClockStorageDisplacement.lean) · [ClockStorageVisible.lean](ClockStorageVisible.lean)

## 204. How independent gaps turn into a dimension bound

Suppose the same question sees gaps $g_1,\ldots,g_r$ with **no nonzero integer relation**. This is equivalent to rational independence by clearing denominators. With $n\ge0$, use all shifts
$$
 s_j=\sum_{i=1}^r j_i g_i,\qquad 0\le j_i\le n.
$$
There are [exactly](../../explainer/index.html#proof/ClockNetwork.Storage.no_ties) $(n+1)^r$ different shifts. They may be arbitrarily close.

Let $A$ be the finite set of reference energies, including any that have zero weight. Put $B=\sum_i b_{g_i}$. Repeated application of the previous inequality [keeps mass in this set](../../explainer/index.html#proof/ClockNetwork.Storage.box_error),
$$
 \mu_{s_j}(A)\ge 1-nB\sqrt\varepsilon .
$$
Conversely, start with a particular reference energy $e$. Each destination in $A$ can be hit by $e+s_j$ for at most one $j$. Average this count over $e$. The [sum of the masses](../../explainer/index.html#proof/ClockNetwork.Storage.Law.add_hits) is at most $|A|$. Hence
$$
 (n+1)^r(1-nB\sqrt\varepsilon)\le |A|\le D .
$$

### Two consequences of the same count

* At zero error even one nonzero gap would [require arbitrarily many reference energies](../../explainer/index.html#proof/ClockNetwork.Storage.exact_obstruction).
* For positive error take $n$ to be the floor of $1/(2(1+B)\sqrt\varepsilon)$. Every translate retains at least half its mass. The [lower bound](../../explainer/index.html#proof/ClockNetwork.Storage.support) is
$$
 D\,(\sqrt\varepsilon)^r\ \ge\
 \frac{1}{2[2(1+B)]^r}.
$$

The argument counts exactly distinct energy values. Spacing constraints have not been imposed. A detector that only approximately conserves energy has a different problem, since near coincidences could then matter. The [earlier tolerance test](../../explainer/index.html#emergence/153) concerns a different criterion again, a common detector across settings.

**Files** [ClockStorageMovement.lean](ClockStorageMovement.lean) · [ClockStoragePacking.lean](ClockStoragePacking.lean) · [ClockStorageGrid.lean](ClockStorageGrid.lean) · [ClockStorageSupport.lean](ClockStorageSupport.lean) · [ClockStoragePower.lean](ClockStoragePower.lean)

## 205. Try a one-gap detector

[Change the number of levels and the shape of the reference](../../explainer/index.html#time?lab=storage). A system with energies 0 and 1 faces the question
$$
 P=|+\rangle\langle+|,\quad
 |+\rangle=(|0\rangle+|1\rangle)/\sqrt2.
$$
Give the reference $n$ consecutive energies starting at zero and real nonnegative amplitudes $r_i$ of unit squared norm. Within each total energy, put $1/2$ in every entry of the joint effect. The two-dimensional sectors give projectors onto a plus state. Each end sector simply gives a fair coin.

The induced detector has the right diagonal. Its off-diagonal entry is attenuated by the adjacent amplitude overlap
$$
 \lambda=\sum_{i=0}^{n-2}r_i r_{i+1}.
$$
Its worst error is $(1-\lambda)/2$, attained on a plus or minus state. For flat amplitudes the error is $1/(2n)$. For amplitudes proportional to $(i+1)(n-i)$, the [overlap calculation](../../explainer/index.html#emergence/179) gives $5/(2((n+1)^2+1))$ for the error. The second shape attains the inverse-square order implied by one gap.

For each level count $n$, compare the two errors and the moved probability for the tapered reference.

| $n$ | Flat error | Tapered error | Moved |
|---:|---:|---:|---:|
| 1 | 50% | 50% | 100% |
| 4 | 12.5% | 9.615% | 34.615% |
| 8 | 6.25% | 3.049% | 20.325% |
| 32 | 1.5625% | 0.2294% | 5.671% |

Moved probability is the total variation distance between $r_i^2$ and its one-step translate. For either shape this is the peak probability, since the heights rise then fall. Here $b_g=4$. The bound $4\sqrt\varepsilon$ can exceed one.

The [matrix experiment](../../explainer/index.html#check/time/check_clock_storage) checks both shapes through 64 levels. It also tests a complex projector of rank two with degeneracies in both Hamiltonians. All 128 subsets of its seven total energies satisfy the filter identity.

**Files** [check_clock_storage.py](check_clock_storage.py)

## 206. Which gaps does the completion light see?

The full preparation operator $K$ has [28 distinct energies](../../explainer/index.html#emergence/184). Taking 27 differences from the first one could overcount. Some transitions never reach the light and some differences might obey exact relations. We have to check both issues.

### A common direction on the stored word

Use the five legal words in a block with source costs $p,q$ and initial device cost $r$. Let a mode have amplitudes $(x,y,z,u,v)$ in the order initial, first A, first B, both and stored. If $v=0$, the last two equations give $u=0$ and $y+z=0$. The two middle equations then give
$$
 (2t-4-p-q)y=0
$$
at preparation energy $t$. Away from $2t=4+p+q$ this forces the entire vector to vanish. Thus a [nonzero mode has nonzero stored amplitude](../../explainer/index.html#proof/ClockNetwork.Storage.bright) away from this special point.

In a given block the light projects these modes onto the same stored vector times their respective amplitudes. There is no contribution from illegal words on the chosen modes. The [matrix element](../../explainer/index.html#proof/ClockNetwork.Storage.visible) is the product of the two amplitudes, with one conjugated, times the positive squared norm of that vector.

### Eighteen transitions

For the [six nonlinear factors](../../explainer/index.html#emergence/188), substitution into each polynomial excludes the special point. Write $\lambda_i$ for the increasing list of 28 energies **indexed from zero**. Subtract the anchor on each line from each listed energy. The block codes are $pqr$.

| Block | Factor | Energy indices | Anchor |
|---|---|---|---|
| 000 | $f_0$ | 6, 15, 22 | 0 |
| 001 | $f_1$ | 1, 17 | 23 |
| 010 | $f_2$ | 2, 8, 13, 18 | 24 |
| 011 | $f_3$ | 3, 9, 14, 19 | 25 |
| 110 | $f_4$ | 4, 10, 20 | 26 |
| 111 | $f_5$ | 5, 11 | 27 |

The first block uses the zero mode as anchor. All other anchors are the largest root in their own factor. The [matrix check](../../explainer/index.html#check/time/check_clock_storage) evaluates the 18 magnitudes in normalized legal blocks. They range from about 0.00923 to 0.36290. Lean proves [visibility for every listed pair](../../explainer/index.html#proof/ClockNetwork.Storage.seen) without a numerical threshold.

### Restore the free Hamiltonian

Both the light and $K$ commute with $F$. Decompose each pair into common free-energy sectors. Its nonzero matrix element is a sum over equal sectors, so [at least one term survives](../../explainer/index.html#proof/ClockNetwork.Storage.active). Projecting the pair onto that sector preserves its two $K$ eigenvalues. The free contributions cancel in their difference. Thus the [physical gaps](../../explainer/index.html#proof/ClockNetwork.Storage.links) of $F+aK$ are all 18 listed differences multiplied by $a$. These witnesses exist for every normalized source pair and at least two ticks. A ground-state selection threshold is unnecessary for this statement.

**Files** [ClockStorageBright.lean](ClockStorageBright.lean) · [ClockStorageStored.lean](ClockStorageStored.lean) · [ClockStorageFactors.lean](ClockStorageFactors.lean) · [ClockStorageList.lean](ClockStorageList.lean) · [ClockStorageLift.lean](ClockStorageLift.lean) · [ClockStorageFree.lean](ClockStorageFree.lean)

## 207. The remaining test is arithmetic

Write $D_*(\varepsilon)$ for the smallest reference dimension allowed by the [all-input test](../../explainer/index.html#emergence/201) at one fixed clock setting. For $0<\varepsilon\le1/2$ a [finite choice exists](../../explainer/index.html#proof/ClockNetwork.Storage.can_read) and the [minimum is attained](../../explainer/index.html#proof/ClockNetwork.Storage.best). To see the scale of the upper bound, use the compressed reference with the two ideal effects $P,I-P$. A uniform guess disturbs a binary probability by at most one half. We can therefore [allow a fallback rate of $2\varepsilon$](../../explainer/index.html#proof/ClockNetwork.Storage.diluted). Taking
$$
 n=\lfloor \sqrt{10/\varepsilon}\rfloor
$$
in the [length estimate](../../explainer/index.html#emergence/200) gives the [upper bound](../../explainer/index.html#proof/ClockNetwork.Storage.upper)
$$
 D_*(\varepsilon)\varepsilon^9\le40230\cdot10^9 .
$$
This is a sufficient size. The large constant comes from a particular construction.

The light sees eighteen candidate gaps. If these have no integer relation, the [counting argument](../../explainer/index.html#emergence/204) with $r=18$ matches the power of nine. Common multiplication by a nonzero real number $a$ preserves independence. Lean has [reduced the question](../../explainer/index.html#proof/ClockNetwork.Storage.if_independent) to a statement about the [fixed list](../../explainer/index.html#source/studies/formal/ClockStorageList.lean) of real numbers alone.

A search over small integer coefficients could miss arbitrarily large coefficients. The [next step](../../explainer/index.html#emergence/208) settles this using exact polynomials and maps that preserve **every** integer relation.

**Files** [ClockStorageBinary.lean](ClockStorageBinary.lean) · [ClockStorageUpper.lean](ClockStorageUpper.lean) · [ClockStorageMinimum.lean](ClockStorageMinimum.lean)

## 208. Eighteen independent gaps give the ninth power

**Result for the completion light.** Take any fixed pair of normalized sources, at least two clock ticks and any nonzero coupling $a$. Minimize the input dimension of a finite reference over all Hamiltonians, pure reference states and binary measurements that conserve joint energy exactly. Test the same reader on every input to the clock. Write $D_*(\varepsilon)$ for the minimum at allowed probability error $\varepsilon$.

Lean proves that there are constants $0<c\le C$ such that
$$
 c\,\varepsilon^{-9}\le D_*(\varepsilon)
 \le C\,\varepsilon^{-9}
 \qquad(0<\varepsilon\le\tfrac12).
$$
The [minimum is attained](../../explainer/index.html#proof/ClockNetwork.Arithmetic.ninth) throughout that interval. At zero error there is [no finite solution](../../explainer/index.html#proof/ClockNetwork.Storage.no_perfect).

### Where nine comes from

1. A conserved detector calibrated on all inputs makes its reference nearly invariant under [every visible energy shift](../../explainer/index.html#emergence/203). The error in each invariance estimate is proportional to $\sqrt\varepsilon$.
2. The completion light sees [18 specific differences](../../explainer/index.html#emergence/206) of preparation energies. We prove [their independence](../../explainer/index.html#proof/ClockNetwork.Arithmetic.independent) below. Each difference contributes one coordinate to the count of distinct translates.
3. The [lower bound](../../explainer/index.html#emergence/204) now has power $18/2=9$. The [compressed construction](../../explainer/index.html#emergence/207) has the same power.

The statement holds even when the interacting law does not select the clock state as a ground state. It concerns calibration of the completion bit in the whole device. A reader tested only on prepared signals has fewer obligations.

[Try the modular calculations](../../explainer/index.html#time?lab=arithmetic) or [skip to the physical interpretation](../../explainer/index.html#emergence/215).

**Files** [ClockArithmeticClock.lean](ClockArithmeticClock.lean)

## 209. All the linear relations between the roots

Let $x_{ij}$ range over the roots of the six [nonlinear factors](../../explainer/index.html#emergence/188), with $i$ the factor and $j$ the position in its increasing list. Their degrees and traces (sums of roots) are
$$
 \begin{aligned}
 d&=(3,3,5,5,4,3),\\
 t&=(8,8,12,13,11,8).
 \end{aligned}
$$
With integer coefficients, consider
$$
 q+\sum_i\sum_j c_{ij}x_{ij}=0.
$$
The [complete answer](../../explainer/index.html#proof/ClockNetwork.Arithmetic.all_relations) is that every row of coefficients must be constant, $c_{ij}=m_i$, and then $q+\sum_i t_i m_i=0$. Conversely these conditions suffice. Integer relations cover rational ones by multiplication by a common denominator.

### First remove the traces

Multiply the relation by 60, which is divisible by every $d_i$. In each row replace $c_{ij}$ by
$$
 b_{ij}=60c_{ij}-
 \frac{60}{d_i}\sum_l c_{il}.
$$
These coefficients [sum to zero](../../explainer/index.html#proof/ClockNetwork.Arithmetic.balanced). The removed multiple of the trace contributes [an integer](../../explainer/index.html#proof/ClockNetwork.Arithmetic.shift), so our task is to show that all six zero-sum rows vanish even when an arbitrary integer remains. This gives [constancy](../../explainer/index.html#proof/ClockNetwork.Arithmetic.uniform) of the original rows. The last test on $q$ then uses just the six traces.

### Why prove more than the clock needs?

The same criterion decides whether two integer combinations of preparation energies coincide. A very small numerical difference can occur between unrelated combinations. These six trace rules give an exact equality test without a rounding convention.

**Files** [ClockArithmeticCenter.lean](ClockArithmeticCenter.lean) · [ClockArithmeticTraces.lean](ClockArithmeticTraces.lean) · [ClockArithmeticRelations.lean](ClockArithmeticRelations.lean)

## 210. Move all the roots with one map

An integer relation remains true after any field automorphism. The useful maps here move one family while leaving the families we still need to analyze fixed. To find them, do finite arithmetic at primes 7, 11 and 19.

### Set up the field

The real roots are [algebraic integers](../../explainer/index.html#proof/ClockNetwork.Arithmetic.integral) because each defining polynomial is monic with integer coefficients. Embed the [whole list](../../explainer/index.html#proof/ClockNetwork.Arithmetic.all_levels) into the ring of integers $S$ of one finite Galois extension of the rationals inside the complex numbers. The embedding back into the complex numbers is injective and agrees with the specified real roots. In particular the different factorizations do not get independent choices of labels.

For a prime $p$ choose a prime ideal above $p$ and write $\rho$ for reduction modulo it. The resulting ring has characteristic $p$ and no zero divisors. There is an [automorphism of the integers of this field](../../explainer/index.html#proof/ClockNetwork.Arithmetic.exists_frobenius) whose action satisfies
$$
 \rho(\sigma x)=\rho(x)^p
 \quad\text{for every }x\in S.
$$
This is the arithmetic Frobenius property. The proof uses [Mathlib's theorem on Frobenius lifts in the Lean implementation](../../explainer/index.html#source/studies/formal/ClockArithmeticFrobenius.lean). For background on the connection with permutations of roots, see Keith Conrad’s notes on Galois groups and factorization modulo primes. We need no identification of the full Galois group.

### When does a residue identify its root?

Within **one** family, distinct roots stay distinct after reduction. Indeed, if $x\ne y$ are roots of $f$, the polynomial difference quotient
$$
 Q(x,y)=(f(x)-f(y))/(x-y)
$$
vanishes. A collision modulo $p$ would give $f'(\rho x)=Q(\rho x,\rho x)=0$. The [integer identities](../../explainer/index.html#proof/ClockNetwork.Arithmetic.bezout) $Uf+Vf'=b$ have the following nonzero right sides, in family order.
$$
 (74,\ 202,\ 684617,\ 484581,\ 17428,\ 446).
$$
None is divisible by any of the three primes. This [excludes a collision](../../explainer/index.html#proof/ClockNetwork.Arithmetic.separated). Two different families may collide without affecting the proof.

After $k$ iterations, [reduction gives the power](../../explainer/index.html#proof/ClockNetwork.Arithmetic.reduce) $p^k$. Whenever $z^{p^k}=z$ for all roots of a factor in the residue field, [the original roots are fixed](../../explainer/index.html#proof/ClockNetwork.Arithmetic.stationary) by $\sigma^k$. The map sends roots of each integer polynomial to roots of that same polynomial.

**Files** [ClockArithmeticIntegral.lean](ClockArithmeticIntegral.lean) · [ClockArithmeticPlace.lean](ClockArithmeticPlace.lean) · [ClockArithmeticLevels.lean](ClockArithmeticLevels.lean) · [ClockArithmeticFrobenius.lean](ClockArithmeticFrobenius.lean) · [ClockArithmeticOrbit.lean](ClockArithmeticOrbit.lean) · [ClockArithmeticFamilies.lean](ClockArithmeticFamilies.lean) · [ClockArithmeticSeparate.lean](ClockArithmeticSeparate.lean)

## 211. The finite rank test proves a characteristic-zero statement

Take a row of $d$ distinct roots $x_j$ with coefficients $b_j$ summing to zero. Suppose $\sigma^k$ fixes the combination $\sum_j b_j x_j$. Subtracting its image from the original, and iterating $\sigma$, gives [homogeneous equations](../../explainer/index.html#proof/ClockNetwork.Arithmetic.equations). They have matrix
$$
 \begin{aligned}
 M_{0j}&=1,\\
 M_{i+1,j}&=\sigma^i(\sigma^k x_j-x_j),\\
 &\hspace{1em}0\le i\le d-2 .
 \end{aligned}
$$
We want $\det M\ne0$ **in the original number field**. That would force $b=0$ there and hence over the integers.

### How small computations certify the determinant

Reduce the rows modulo $p$. Writing $X$ for a reduced root, the row functions become 1 and
$$
 X^{p^{k+i}}-X^{p^i}\quad(0\le i\le d-2).
$$
Take remainders modulo the target polynomial. If the resulting coefficient matrix $A$ is invertible modulo $p$, the rows can reproduce $1,X,\ldots,X^{d-1}$. The Lean certificates give an explicit inverse on the left. Multiplying the reduced $M$ by this inverse gives a transposed Vandermonde matrix on the reduced roots. Its determinant is nonzero by [separation](../../explainer/index.html#emergence/210).

Consequently the reduced determinant is nonzero. A zero determinant could never have such a reduction, so [the original matrix is invertible over the field](../../explainer/index.html#proof/ClockNetwork.Arithmetic.determinant). The [only coefficient vector](../../explainer/index.html#proof/ClockNetwork.Arithmetic.unique) in its kernel is zero. This last step matters. Solving just the reduced equations would say only that all coefficients are multiples of $p$.

To avoid giant exponents, start with $g_0=X$ and reduce $X^p$ to $g_1$. The next polynomial is $g_i(g_1(X))$ reduced modulo $f$ and $p$. Applying the prime-power ring homomorphism [justifies the recursion](../../explainer/index.html#proof/ClockNetwork.Arithmetic.advance). Each reduction below carries an identity of the form $h-g=Af+Bp$ with integer polynomials.

**Files** [ClockArithmeticMatrix.lean](ClockArithmeticMatrix.lean) · [ClockArithmeticRank.lean](ClockArithmeticRank.lean) · [ClockArithmeticPower.lean](ClockArithmeticPower.lean) · [ClockArithmeticTest.lean](ClockArithmeticTest.lean)

## 212. First move at seven

Start with $f_0=X^3-8X^2+18X-10$. In characteristic seven the reduced powers for this factor are
$$
 \begin{aligned}
 g_0&=X,\\
 g_1&=-3X^2-2,\\
 g_2&=3X^2-X+3,\\
 g_3&=X.
 \end{aligned}
$$
The [first identity](../../explainer/index.html#proof/ClockNetwork.Arithmetic.power7_0_1) comes from polynomial division. The [second](../../explainer/index.html#proof/ClockNetwork.Arithmetic.power7_0_2) substitutes $g_1$ into itself. The [return](../../explainer/index.html#proof/ClockNetwork.Arithmetic.power7_0_3) occurs after three steps.

The other five rows return after 2, 4, 4, 4 and 2 steps, respectively. Thus four steps fix all five. On the target row four steps behave like one. In the order $1,X,X^2$ the rows $1,g_1-X,g_2-g_1$ give the matrix and its [inverse](../../explainer/index.html#proof/ClockNetwork.Arithmetic.inverseSevenA) modulo seven,
$$
 \begin{aligned}
 A&=\begin{pmatrix}1&0&0\\5&6&4\\5&6&6\end{pmatrix},\\
 W&=\begin{pmatrix}1&0&0\\-2&-3&2\\0&3&-3\end{pmatrix}.
 \end{aligned}
$$
The determinant of $A$ is 5 modulo seven. The rational remainder is fixed too. Thus the [first test](../../explainer/index.html#proof/ClockNetwork.Arithmetic.test0) kills the whole zero-sum row of $f_0$.

The last surviving row will also use seven. Then $f_4$ has no later rows to protect and one step suffices. Its [inverse certificate](../../explainer/index.html#proof/ClockNetwork.Arithmetic.inverseSevenE) recovers all four powers.

In the [interactive calculation](../../explainer/index.html#time?lab=arithmetic), try two steps for the first row. The target has full rank but some other rows move. At twelve steps every row is fixed, including the target, and its differences disappear.

**Files** [ClockArithmeticSevenA.lean](ClockArithmeticSevenA.lean) · [ClockArithmeticSevenB.lean](ClockArithmeticSevenB.lean) · [ClockArithmeticSevenC.lean](ClockArithmeticSevenC.lean) · [ClockArithmeticSevenD.lean](ClockArithmeticSevenD.lean) · [ClockArithmeticSevenE.lean](ClockArithmeticSevenE.lean) · [ClockArithmeticSevenF.lean](ClockArithmeticSevenF.lean) · [ClockArithmeticInverseSevenA.lean](ClockArithmeticInverseSevenA.lean) · [ClockArithmeticInverseSevenE.lean](ClockArithmeticInverseSevenE.lean)

## 213. Six tests isolate the six families

After removing a row, it no longer matters what happens to its roots. This lets the [schedule](../../explainer/index.html#proof/ClockNetwork.Arithmetic.test3) change primes along the way. The return times below concern the rows **still to come**, listed in increasing family index. The last column is the determinant of the coefficient matrix modulo $p$.

| Target | $p$ | $k$ | Later returns | Det |
|---|---:|---:|---|---:|
| $f_0$ | 7 | 4 | 2, 4, 4, 4, 2 | 5 |
| $f_3$ | 11 | 6 | 2, 2, 2, 3 | 7 |
| $f_5$ | 11 | 2 | 2, 2, 2 | 9 |
| $f_1$ | 19 | 10 | 5, 2 | 18 |
| $f_2$ | 19 | 2 | 2 | 13 |
| $f_4$ | 7 | 1 | none | 1 |

For example, at 11 the other cubic $f_5$ needs three steps to return and the remaining families need two. Six fixes all four while leaving a [full rank test on the quintic](../../explainer/index.html#proof/ClockNetwork.Arithmetic.inverseElevenD). Once this quintic has gone, [two steps](../../explainer/index.html#proof/ClockNetwork.Arithmetic.inverseElevenF) suffice to isolate $f_5$. At 19 the same pattern uses [ten steps](../../explainer/index.html#proof/ClockNetwork.Arithmetic.inverseNineteenB) and then [two](../../explainer/index.html#proof/ClockNetwork.Arithmetic.inverseNineteenC).

For every line the return times divide $k$. Lean [isolates the row](../../explainer/index.html#proof/ClockNetwork.Arithmetic.Test.isolate) by applying that map to the remaining relation. Repeating the argument gives [zero in every centered row](../../explainer/index.html#proof/ClockNetwork.Arithmetic.eliminate). Each test uses a common map on all roots for that line. The maps for different primes need not commute.

The [independent integer program](../../explainer/index.html#check/time/check_clock_arithmetic) multiplies polynomials in the finite quotient, tests invertibility of multiplication by the derivative, recovers the return times and computes each determinant by summing signed permutations. It checks that using one fewer step when $k>1$ fails, as does using a multiple that fixes the target as well. [Change the step count](../../explainer/index.html#time?lab=arithmetic) to see which test breaks.

**Files** [ClockArithmeticElevenB.lean](ClockArithmeticElevenB.lean) · [ClockArithmeticElevenC.lean](ClockArithmeticElevenC.lean) · [ClockArithmeticElevenD.lean](ClockArithmeticElevenD.lean) · [ClockArithmeticElevenE.lean](ClockArithmeticElevenE.lean) · [ClockArithmeticElevenF.lean](ClockArithmeticElevenF.lean) · [ClockArithmeticNineteenB.lean](ClockArithmeticNineteenB.lean) · [ClockArithmeticNineteenC.lean](ClockArithmeticNineteenC.lean) · [ClockArithmeticNineteenE.lean](ClockArithmeticNineteenE.lean) · [ClockArithmeticInverseElevenD.lean](ClockArithmeticInverseElevenD.lean) · [ClockArithmeticInverseElevenF.lean](ClockArithmeticInverseElevenF.lean) · [ClockArithmeticInverseNineteenB.lean](ClockArithmeticInverseNineteenB.lean) · [ClockArithmeticInverseNineteenC.lean](ClockArithmeticInverseNineteenC.lean) · [ClockArithmeticSchedule.lean](ClockArithmeticSchedule.lean) · [ClockArithmeticEliminate.lean](ClockArithmeticEliminate.lean) · [check_clock_arithmetic.py](check_clock_arithmetic.py)

## 214. Apply the trace test to the light

Return to the [physical list of differences](../../explainer/index.html#emergence/206). Suppose an integer combination of those 18 numbers is zero. Expand all differences, keeping the roots grouped by their polynomial.

* In families 1 to 5 each contribution is a difference from the last root. Its two coefficients cancel, so the row sum is zero. The trace test forces every coefficient in a row to be equal. Each of these five rows is therefore zero.
* In family 0 all three roots were measured against zero. The three remaining coefficients must equal a common integer $m$. Their contribution is $8m$ since the sum of the three roots is 8. There is no free integer remainder in this particular relation. Hence $m=0$.

This gives the [independence theorem](../../explainer/index.html#proof/ClockNetwork.Arithmetic.independent). The [expansion](../../explainer/index.html#proof/ClockNetwork.Arithmetic.expand) uses exactly the indices whose matrix elements were proved visible. Multiplication by $a\ne0$ in the [physical lift](../../explainer/index.html#proof/ClockNetwork.Storage.if_independent) preserves the conclusion, regardless of the energy degeneracies of the free clock.

### Check the dimension another way

The 23 roots and the rational unit give 24 candidates. Subtract the six independent trace relations to obtain 18. This dimension agrees with the number of coordinates in the [energy code](../../explainer/index.html#emergence/198). Merely counting the six known relations would give only an upper bound. The [transfer from the number field](../../explainer/index.html#proof/ClockNetwork.Arithmetic.over_real) is what rules out any others.

**Files** [ClockArithmeticBlocks.lean](ClockArithmeticBlocks.lean) · [ClockArithmeticTransfer.lean](ClockArithmeticTransfer.lean) · [ClockArithmeticCoefficients.lean](ClockArithmeticCoefficients.lean) · [ClockArithmeticIndependent.lean](ClockArithmeticIndependent.lean)

## 215. A cost for reading time and the scope of the result

The [two-sided dimension theorem](../../explainer/index.html#proof/ClockNetwork.Arithmetic.all_accuracies) fixes the exponent for a specific task. One bit of output can require a very large coherent reference because the detector must give the correct probability across many different energy transitions. The number of output values alone does not determine that cost.

* **Changing the precision.** On a logarithmic scale the leading term in the number of qubits is $9\log_2(1/\varepsilon)$, up to an additive constant. Halving the error multiplies the comparison function $\varepsilon^{-9}$ by 512. At precision $\varepsilon=2^{-m}$, Lean proves that [a fixed number $b$ exists](../../explainer/index.html#proof/ClockNetwork.Arithmetic.qubits) such that $9m+b$ qubits suffice and every sufficient capacity $q$ obeys $q+b\ge9m$. The finite optimal dimensions can have ratios different from 512.
* **Changing the clock.** Eighteen independent gaps survive at every size from two ticks onward. The proof allows the constants in the bounds to depend on the selected clock. It uses exact conservation and makes no demand on the smallest spacing between different reference energies.
* **Changing the question.** The [offset game](../../explainer/index.html#emergence/128) tests selected states and a decoding score. The [uniform detector](../../explainer/index.html#emergence/143) has to survive changes in the intervention. Here the law is fixed and the light is tested on the whole input space. The lower bound for that task does not transfer automatically to either game.

The [stationary comparison](../../explainer/index.html#emergence/85) already supports exact relative ticks internally. An observer who wants to read the completion of a specific write operation, using a separately prepared finite reference under exact energy conservation, faces a different requirement. The separation tells us which observation imports a timing resource. It supplies no preferred direction for the clock and no derivation of a universal external time.

**Files** [ClockArithmeticQubits.lean](ClockArithmeticQubits.lean)

## 216. An exact test for coincident reference energies

The [smaller reference](../../explainer/index.html#emergence/196) uses one vector per distinct energy in the array of 28 ladders. Its upper bound counted labels. Two possible sources of overcounting remain. Distinct labels might encode the same energy, or some labels might never occur.

Here is the first half of the equality proof. Let $y,z$ be two arrays of positions in $\{0,\ldots,n-1\}$. The difference $u=y-z$ gives
$$
 2(E_y-E_z)=a\sum_i (2\lambda_i-5)u_i.
$$
For nonzero $a$, a [collision](../../explainer/index.html#proof/ClockNetwork.Capacity.collision) is an integer relation of the type settled by the [trace test](../../explainer/index.html#emergence/209). Its constant term contains all five integer energies. Its other coefficients are $2u_i$. Thus $u_i$ is constant within each root family. Subtracting the minimum from each family [leaves the same tuple](../../explainer/index.html#proof/ClockNetwork.Capacity.agreement) for $y$ and $z$.

These normalized tuples fix the 17 differences in the [energy code](../../explainer/index.html#emergence/198). With identical energies the rational coordinate must also agree. Conversely, identical tuples and identical rational coordinates recover the same energy. We therefore have the [exact criterion](../../explainer/index.html#proof/ClockNetwork.Capacity.classification)
$$
 E_y=E_z\quad\Longleftrightarrow\quad
 \operatorname{record}(y)=\operatorname{record}(z).
$$
The record stores the six normalized tuples and the position of the rational coordinate in its allowed interval.

**Files** [ClockCapacityDifference.lean](ClockCapacityDifference.lean) · [ClockCapacityEquality.lean](ClockCapacityEquality.lean)

## 217. Every label in the count is attained

Fix the six normalized tuples. Set $t=n-1$. Start the rational coordinate at its least value. Raising it uses two kinds of freedom, the five positions at integer energies and the common shifts of the six tuples. For a negative weight, count down from the maximum.

A simple [interval rule](../../explainer/index.html#proof/ClockNetwork.Capacity.spend) fills the possible values without gaps. Suppose integers 0 through $c$ are available. Add a multiple of $k>0$, from zero to $kt$ in steps of $k$. The resulting intervals of length $c+1$ meet or touch when $k\le c+1$. Equivalently, to make a desired value $m$ use $\min(t,\lfloor m/k\rfloor)$ copies of $k$ and make up the rest from the original interval.

1. The five integer positions have absolute weights $1,1,3,3,5$. The two unit weights cover $0$ through $2t$. For $t\ge1$ this lets the two steps of three extend the interval through $8t$, then five extends it through $13t$. The case $t=0$ gives zero alone.
2. Each root family has remaining height $w_g$. The absolute weights $1,1,1,1,2,1$ extend the interval by precisely $\sum_g |c_g|w_g$. The step of two presents no gap because it either has zero room or $t\ge1$.
3. [Reinsert the shifts](../../explainer/index.html#proof/ClockNetwork.Capacity.Choice.form) into their tuples. Every label now has [an explicit preimage](../../explainer/index.html#proof/ClockNetwork.Capacity.all_labels) in the original array.

Combining this with the collision criterion proves [exact equality](../../explainer/index.html#proof/ClockNetwork.Capacity.cardinal) between the number of energies and $L_n$ from the [earlier count](../../explainer/index.html#emergence/199). Zero coupling is exceptional. It puts [every position at one energy](../../explainer/index.html#proof/ClockNetwork.Capacity.zero_price) when $n\ge1$.

The [integer experiment](../../explainer/index.html#check/time/check_clock_capacity) reconstructs both endpoints and interior labels from sampled tuples. It tests every intermediate integer for each sampled shape through length six and continues with sampled values up to length 1,000.

**Files** [ClockCapacityCoins.lean](ClockCapacityCoins.lean) · [ClockCapacityArray.lean](ClockCapacityArray.lean) · [ClockCapacityAmount.lean](ClockCapacityAmount.lean) · [ClockCapacityFill.lean](ClockCapacityFill.lean) · [ClockCapacityExact.lean](ClockCapacityExact.lean) · [check_clock_capacity.py](check_clock_capacity.py)

## 218. How tight is the leading coefficient?

For a family of degree $k$ the number $B_k=n^k-(n-1)^k$ lies between $k(n-1)^{k-1}$ and $k n^{k-1}$. This follows by factoring the difference of powers. Every one of its $k$ summands lies between the two endpoint powers.

Substitution into the [formula for $L_n$](../../explainer/index.html#emergence/199) gives the [two-sided estimate](../../explainer/index.html#proof/ClockNetwork.Capacity.sandwich)
$$
 40230(n-1)^{18}\le L_n\le40230n^{18}.
$$
For example the leading term of the first summand has coefficient $13\cdot3^3\cdot4\cdot5^2=35100$. The remaining three summands add $2700+1350+1080$. Dividing by $n^{18}$ and squeezing gives the [limit](../../explainer/index.html#proof/ClockNetwork.Capacity.leading)
$$
 \lim_{n\to\infty}L_n/n^{18}=40230 .
$$
At length 393 this ratio is about 39,259. At 1,000 it reaches 39,845. This constant is specific to these 28 ladders with the common energy origin $5a/2$. The [lower bound for arbitrary readers](../../explainer/index.html#emergence/208) establishes a power, leaving its optimal constant unresolved.

**Files** [ClockCapacityBounds.lean](ClockCapacityBounds.lean) · [ClockCapacityLimit.lean](ClockCapacityLimit.lean)

## 219. The smallest exact representation of this reference

Suppose a smaller reference has Hamiltonian $R'$ and unit vector $r'$. Ask for a linear isometry $V$ into the original reference preserving both the state and the law of time translation,
$$
 Vr'=r,\qquad VR'=RV.
$$
These are the conditions that let us [pull back arbitrary joint measurements](../../explainer/index.html#emergence/197).

For every original position $y$ the amplitude $r_y$ is nonzero. Expand $r'$ in an energy basis. Since the images sum with coefficients to $r$, [some input eigenvector](../../explainer/index.html#proof/ClockNetwork.Capacity.uses_energy) has an image with a nonzero component at $y$. The intertwining equation forces that input eigenvalue to [equal the energy at $y$](../../explainer/index.html#proof/ClockNetwork.Capacity.occupied). Every distinct energy therefore needs at least one input direction.

One coherent direction per energy [attains this minimum](../../explainer/index.html#proof/ClockNetwork.Capacity.optimal). At the [six-tick settings](../../explainer/index.html#time?lab=reservoir) this gives exact storage requirements for the two reference states.

| Task | Ladder length | Exact qubit capacity |
|---|---:|---:|
| Guess | 393 | [171](../../explainer/index.html#proof/ClockNetwork.Capacity.guess_capacity) |
| Contrast | 263 | [160](../../explainer/index.html#proof/ClockNetwork.Capacity.event_capacity) |

These statements rule out smaller exact representations of the stated inputs. Other reference states, approximate encodings, or detectors built for fewer questions might achieve the original scores at a smaller cost. No claim about the best such score protocol follows from this calculation.

**Files** [ClockCapacityWitness.lean](ClockCapacityWitness.lean) · [ClockCapacityOptimal.lean](ClockCapacityOptimal.lean)

## 220. Can a short exam force the full reference cost?

[The calibration problem](../../explainer/index.html#emergence/201) asks a reader to work on every input. Here the examiner chooses a fixed list **before** seeing the reader, its energy levels or its tolerance. The reader gets one state and must say whether the completion light is on. No information about which state was prepared accompanies it.

For **any** fixed clock with at least two ticks, normalized sources and nonzero coupling, [at most 72 preparations suffice](../../explainer/index.html#proof/ClockNetwork.Challenge.finite_test). One such exam forces the same inverse ninth power of the mean error as calibration on all inputs. A reader may use a finite lottery over different reference sizes, spectra and detectors. Its average dimension must obey
$$
 \mathbb E[D]\,(\Pr(\text{wrong}))^9\ge c>0.
$$
A single reader from [the construction](../../explainer/index.html#emergence/201) achieves error at most $\varepsilon$ at cost at most $C/\varepsilon^9$ for $0<\varepsilon\le 1/2$. The constants may depend on the chosen device and transitions. The next sections prove the statement and give the probabilities that define the exam.

### Which resources enter this statement?

The reader's reference is prepared independently of the state it has to test. Its yes effect commutes with the joint energy. We charge only that reference. The examiner supplies the states for free and can supply coherence between energies. This is a diagnostic for access to a specified bit. It does not give an autonomous procedure for creating the challenges, a cost for guessing the displayed tick, or a proof of a direction of time.

**Files** [ClockChallengeGame.lean](ClockChallengeGame.lean) · [ClockChallengeSingle.lean](ClockChallengeSingle.lean) · [ClockChallengeClock.lean](ClockChallengeClock.lean)

## 221. Exactly what goes into a trial?

Choose one of the [18 transitions](../../explainer/index.html#emergence/206) uniformly. Each has two eigenvectors $u,v$ of the full system Hamiltonian. Pick either with probability $1/2$. Write $z$ for the selected endpoint. The final hidden choice is the answer itself. Write $y=Pz$ and $w=z-y$.

| Answer | Chance | Input |
| --- | --- | --- |
| Yes | $\|y\|^2/\|z\|^2$ | $y/\|y\|$ |
| No | $\|w\|^2/\|z\|^2$ | $w/\|w\|$ |

Omit a zero part. The [weights sum to one](../../explainer/index.html#proof/ClockNetwork.Challenge.total), the inputs with positive probability [have unit norm](../../explainer/index.html#proof/ClockNetwork.Challenge.legal), and each is [certain to give the stated answer](../../explainer/index.html#proof/ClockNetwork.Challenge.label) under an ideal measurement. The 72 tickets can include repeated states. Minimality of this count is open here.

Let $V z=z\otimes r$ append the reader's reference. With yes effect $T$, write $Y(w)=\langle Vw,T Vw\rangle$ on unnormalized vectors. The [conditional error](../../explainer/index.html#proof/ClockNetwork.Challenge.Reader.parts) is
$$
 \ell(z)=\frac{\|Pz\|^2-Y(Pz)+Y(z-Pz)}{\|z\|^2}.
$$
For gap $j$ put $e_j=(\ell(u_j)+\ell(v_j))/2$. Summing the actual [probabilities of wrong answers](../../explainer/index.html#proof/ClockNetwork.Challenge.Reader.scored) gives $e=\sum_j e_j/18$. This is an average on the displayed distribution. The reader does not learn the selected transition or endpoint.

**Files** [ClockChallengeRound.lean](ClockChallengeRound.lean) · [ClockChallengePair.lean](ClockChallengePair.lean) · [ClockChallengeNormalize.lean](ClockChallengeNormalize.lean) · [ClockChallengeTickets.lean](ClockChallengeTickets.lean) · [ClockChallengeDraw.lean](ClockChallengeDraw.lean)

## 222. What each wrong answer costs in energy information

The [two mistakes](../../explainer/index.html#emergence/202) bound the squared action error on **that endpoint**,
$$
  \|TVz-VPz\|^2\le\|z\|^2\ell(z).
$$
In the [crossing identity](../../explainer/index.html#emergence/203) each filtered vector has norm at most its original norm. For $g_j=x_j-y_j$ and $b_j=2\|u_j\|\|v_j\|/|\langle u_j,Pv_j\rangle|$, this gives the [event bound](../../explainer/index.html#proof/ClockNetwork.Challenge.Reader.movement)
$$
 \operatorname{TV}(\mu,\mu_{g_j})\le b_j\sqrt{e_j}.
$$
The only averaging needed for this step is $\sqrt{\ell(u_j)}+\sqrt{\ell(v_j)}\le 2\sqrt{e_j}$. One reference must satisfy all these inequalities simultaneously.

If the examiner prefers to sample transitions with probabilities proportional to $b_j$, the corresponding weighted mean error $\bar e$ [controls the sum](../../explainer/index.html#proof/ClockNetwork.Challenge.Reader.weighted) of the variation bounds by $(\sum_j b_j)\sqrt{\bar e}$. We use the uniform distribution for the main result because it gives a simple product formula.

**Files** [ClockChallengeAction.lean](ClockChallengeAction.lean) · [ClockChallengeShift.lean](ClockChallengeShift.lean) · [ClockChallengeScore.lean](ClockChallengeScore.lean) · [ClockChallengeAverage.lean](ClockChallengeAverage.lean)

## 223. Count the occupied energies without losing the edges

Let $X$ have any finite distribution $\mu$ on real energies. Combine repeated levels. Put $p(x)=\Pr(X=x)$ and $D_+$ equal to the number of positive atoms. If $g_1,\ldots,g_n$ have no nontrivial integer relation and $\delta_j$ bounds the total variation under translation by $g_j$, then
$$
 \frac{1}{D_+}\ \le\
 \prod_{x:p(x)>0}p(x)^{p(x)}
 \ \le\ \prod_{j=1}^{n}\delta_j .
$$
The middle term is $\exp(-H(X))$ with natural logarithms. The [left inequality](../../explainer/index.html#proof/ClockNetwork.Challenge.size) follows from weighted arithmetic–geometric mean applied to $1/p(X)$, whose expectation is [exactly the number of occupied levels](../../explainer/index.html#proof/ClockNetwork.Challenge.count). Here is a proof of the [right inequality](../../explainer/index.html#proof/ClockNetwork.Challenge.entropy).

### Expose one coordinate at a time

Partition the real line into translates of the integer span of the shifts. Within each translate, integer independence gives [unique coordinates](../../explainer/index.html#proof/ClockNetwork.Challenge.unique) relative to any chosen origin. For an energy $x$, let $C_j(x)$ be the mass of its class after fixing the first $j$ coordinates to those of $x$. Then $C_0(x)\le1$ and $C_n(x)=p(x)$. For positive atoms the [ratios telescope](../../explainer/index.html#proof/ClockNetwork.Challenge.chain),
$$
 \begin{aligned}
 q_j(x)&=C_j(x)/C_{j-1}(x),\\
 \prod_j q_j(x)&\ge p(x).
 \end{aligned}
$$
Let $F_j(x)$ be the conditional probability in the parent class that coordinate $j$ is at least the coordinate of $x$. Take zero for an empty parent. Moving forward one step leaves the parent fixed and [removes exactly the child class](../../explainer/index.html#proof/ClockNetwork.Challenge.split_tail). Thus
$$
 F_j(x)-F_j(x+g_j)=q_j(x)
$$
on the support. Every $[0,1]$-valued function gives a [difference of expectations](../../explainer/index.html#proof/ClockNetwork.Challenge.test_bound) at most the total variation. This proves $\mathbb E[q_j(X)]\le\delta_j$. Apply [weighted arithmetic–geometric mean](../../explainer/index.html#proof/ClockNetwork.Challenge.geometric) separately to each $q_j$ and multiply.

The classical comparison is the discrete Loomis–Whitney projection inequality in Duchi’s Stats 311 lecture notes, exercise 6.1. The proof here works directly with nonuniform masses, including several disjoint translates and arbitrary real shifts.

**Files** [ClockChallengePoint.lean](ClockChallengePoint.lean) · [ClockChallengeTest.lean](ClockChallengeTest.lean) · [ClockChallengeTranslate.lean](ClockChallengeTranslate.lean) · [ClockChallengePartition.lean](ClockChallengePartition.lean) · [ClockChallengeMass.lean](ClockChallengeMass.lean) · [ClockChallengeConditional.lean](ClockChallengeConditional.lean) · [ClockChallengeChain.lean](ClockChallengeChain.lean) · [ClockChallengeWeights.lean](ClockChallengeWeights.lean) · [ClockChallengeSupport.lean](ClockChallengeSupport.lean) · [ClockChallengeProduct.lean](ClockChallengeProduct.lean)

## 224. Where equality holds and why independence matters

Put uniform weight on the box of energies $\sum_j k_jg_j$ with $0\le k_j<m_j$. Independence makes the $\prod_j m_j$ energies distinct. A shift by $g_j$ loses one face. Along a line parallel to that shift all the [interior terms cancel](../../explainer/index.html#proof/ClockNetwork.Challenge.Grid.endpoints). Every event therefore changes by at most $1/m_j$.

The [product bound is attained](../../explainer/index.html#proof/ClockNetwork.Challenge.Grid.attained). Holding the other bounds fixed, each [exact total variation](../../explainer/index.html#proof/ClockNetwork.Challenge.Grid.optimal) must be $1/m_j$. For sides 2, 3 and 5 we have 30 energies and the product is $1/30$. A repeated direction breaks the argument. Label the very same step twice on a seven-point line and the proposed lower bound would give 49 instead of seven.

This equality is about probability distributions. It does not make every factor in the earlier measurement inequality sharp. Explore the [finite test and the box](../../explainer/index.html#time?lab=challenge) or run the [independent checks](../../explainer/index.html#check/time/check_clock_challenge).

**Files** [ClockChallengeGrid.lean](ClockChallengeGrid.lean) · [ClockChallengeFace.lean](ClockChallengeFace.lean) · [ClockChallengeEquality.lean](ClockChallengeEquality.lean) · [check_clock_challenge.py](check_clock_challenge.py)

## 225. From products to the ninth power

Apply the [support inequality](../../explainer/index.html#proof/ClockNetwork.Challenge.sharp_product) with $\delta_j=b_j\sqrt{e_j}$. Even before averaging, each visible transition contributes,
$$
 1\le D_+\prod_j b_j\sqrt{e_j}.
$$
There can be at most $D$ occupied energies in dimension $D$. Ordinary arithmetic–geometric mean on the $e_j$ gives the [uniform exam price](../../explainer/index.html#proof/ClockNetwork.Challenge.Reader.uniform_price) for $n=2k$ independent gaps,
$$
 \underbrace{\prod_j b_j^{-1}}_{c}
 \le D\prod_j\sqrt{e_j}\le D e^k .
$$
For $n=18$, $k=9$. The [other prior](../../explainer/index.html#proof/ClockNetwork.Challenge.Reader.prior_price) also gives the ninth power, with $c=(18/\sum_j b_j)^{18}$. The link-dependent product in the uniform exam is at least as large by arithmetic–geometric mean.

### A concrete scale check

Building the six legal five-word blocks and using normalized eigenvectors in those blocks gives [a numerical example](../../explainer/index.html#check/time/check_clock_challenge) with $c\approx4.9044\times10^{-29}$. At dimension one this inequality alone forces only $e\ge c^{1/9}\approx0.0007153$. Directly measuring the block and energy and guessing the more likely label gives error about $0.139002$ in that example. The two numbers answer different questions. The small lower bound controls how error scales for large references. It is loose at small dimension.

In the direct calculation, the signed decision in each energy sector is determined by the two ticket weights landing there. Sum the smaller weights to obtain the error. This calculation uses the reduced block inputs. The abstract theorem chooses visible pairs without assuming a numerical value of $c$.

**Files** [ClockChallengeMean.lean](ClockChallengeMean.lean) · [ClockChallengeUniform.lean](ClockChallengeUniform.lean) · [ClockChallengeReader.lean](ClockChallengeReader.lean)

## 226. What if the reader sometimes uses an enormous reference?

Allow a finite classical label $i$ with probability $w_i$. Draw it independently of the ticket. Each branch can use a different reference space, state, energy law and conserved reader. The reader may keep the label. A finite ensemble of pure states on a fixed reference with the same effect on every branch is one special case.

Write $D_i,e_i$ for the dimension and exam error in branch $i$. Since $c\le D_i e_i^9$, [weighted arithmetic–geometric mean](../../explainer/index.html#proof/ClockNetwork.Challenge.mix) gives
$$
 c\le
 \left(\sum_i w_i D_i\right)
 \left(\sum_i w_i e_i\right)^9.
$$
The second mean is exactly the [probability of a wrong answer](../../explainer/index.html#proof/ClockNetwork.Challenge.Plan.scored) computed from the pooled yes probabilities. The first is the expected dimension. It is a different cost from the expected logarithm of the dimension.

The same bound holds when the user checks only [overall calibration](../../explainer/index.html#proof/ClockNetwork.Challenge.Plan.calibrated) and allows each branch to be inaccurate. On the two projected parts the desired probabilities are zero and one. Errors in different branches have the same sign there. The pooled calibration error therefore bounds the mean ticket loss. A [perfect score is impossible](../../explainer/index.html#proof/ClockNetwork.Challenge.impossible) in any such finite strategy.

The assumption about independence of the ticket is essential. Allowing correlations between the supplied state and the reference changes the measurement problem.

**Files** [ClockChallengeEnsemble.lean](ClockChallengeEnsemble.lean) · [ClockChallengeRandom.lean](ClockChallengeRandom.lean) · [ClockChallengePooling.lean](ClockChallengePooling.lean) · [ClockChallengeCalibration.lean](ClockChallengeCalibration.lean)

## 227. What if the inputs themselves are stationary?

A measurement cost depends on the states the reader can receive. The [72 preparations](../../explainer/index.html#emergence/220) can carry coherence between energies. Suppose instead that the Hamiltonian $H$ is fixed and each input is stationary. In finite dimensions every binary question has a [unique conserved replacement](../../explainer/index.html#proof/ClockNetwork.Stationary.reference_free) with the same probabilities on this entire class of inputs. No independent timing reference is needed for that task.

Let $Q_j$ project onto the **whole** eigenspace of energy $e_j$. Replace the original effect $0\le M\le I$ by
$$
 \mathcal D_H(M)=\sum_j Q_j M Q_j .
$$
Every term has nonnegative expectation. Bounding each by $Q_j$ proves the upper bound $I$. The replacement commutes with $H$. On an energy eigenvector only one summand contributes, even if the vector is a coherent superposition within a degenerate level. Arbitrary [finite mixtures](../../explainer/index.html#proof/ClockNetwork.Stationary.mixture) give the same identity by linearity. A stationary density matrix has such a decomposition by diagonalizing it inside each energy eigenspace.

For uniqueness, a commuting replacement has no entries between unequal energies. Within each energy the expectations on $u,v,u+v,u+iv$ determine every matrix element by [polarization](../../explainer/index.html#proof/ClockNetwork.Stationary.by_mean). Testing only the vectors of a chosen basis would miss the last two constraints. The formal statement quantifies over eigenvectors of every norm and extends to sums. The density-matrix description here explains that input class.

The operation is energy pinching, the finite spectral form of averaging away an unavailable time origin. For the broader reference-frame setting see Bartlett, Rudolph and Spekkens (quant-ph/0610030). The applications below distinguish the promised input from the correlated information available to the reader.

**Files** [ClockStationaryPinch.lean](ClockStationaryPinch.lean) · [ClockStationaryUnique.lean](ClockStationaryUnique.lean) · [ClockStationaryObservable.lean](ClockStationaryObservable.lean)

## 228. Can a stationary entangled partner expose the missing entries?

Let $U$ be a joint eigenvector of $H\otimes I+I\otimes R$ at energy $z$. The partner may be arbitrarily entangled with the system. Projecting it onto an eigenvector $v$ of $R$ at energy $x$ leaves the unnormalized vector
$$
 u_v=(I\otimes\langle v|)U,\qquad H u_v=(z-x)u_v .
$$
To [derive the equation](../../explainer/index.html#proof/ClockNetwork.Stationary.balance), contract the joint eigenvalue equation with $\langle v|$. The first term passes through the contraction. The second moves $R$ onto $v$ by Hermiticity. Keeping zero vectors avoids dividing by a probability that can vanish.

For this outcome the original effect and its pinching agree, including the outcome weight. Summing over an orthonormal partner energy basis by Parseval gives the [same marginal](../../explainer/index.html#proof/ClockNetwork.Stationary.marginal) even if the partner is ignored. Thus the local statistics of a stationary pair cannot by themselves reveal the discarded entries. The hypothesis on $v$ matters. A coherent superposition of different partner energies can select a superposition of different system energies. [Section 232](../../explainer/index.html#emergence/232) gives a concrete example.

**Files** [ClockStationaryCondition.lean](ClockStationaryCondition.lean) · [ClockStationaryEnergy.lean](ClockStationaryEnergy.lean) · [ClockStationaryMarginal.lean](ClockStationaryMarginal.lean)

## 229. How can a correlated marker carry the missing information?

Return to the clock law $H=F+aK$. The free energy $F$ commutes with the preparation penalty $K=\sum_i E_i B_i$. Here $B_i$ is the projector onto a whole energy band of **$K$**. Give a marker an orthonormal basis $|i\rangle$ and energies $R_i=-aE_i$. Encode the input together with this marker by
$$
 Vu=\sum_i B_i u\otimes |i\rangle,\qquad J=H\otimes I+I\otimes R.
$$
The new assumption is access to an **encoded** input. The independent reference in [the calibration problem](../../explainer/index.html#emergence/201) was in a fixed product state. Here the source must supply a correlation with the system.

Orthogonality gives [preservation of norm](../../explainer/index.html#proof/ClockNetwork.Stationary.isometry). On summand $i$ the $aE_i$ in $H$ cancels $-aE_i$ in $R$. Since $F$ preserves every band,
$$
 JV=VF .
$$
In particular, if $Fu=bu$, the entire entangled state $Vu$ is [stationary at energy $b$](../../explainer/index.html#proof/ClockNetwork.Stationary.stationary).

### Which questions can one read exactly?

For an effect $M$ on the original system, a joint effect $T$ commuting with $J$ reproduces $\langle u|M|u\rangle$ on every $Vu$ [if and only if](../../explainer/index.html#proof/ClockNetwork.Stationary.test_iff) $[F,M]=0$. In one direction take $T=VMV^\dagger$, extended by zero outside the image. In the other direction pull the effect back as $V^\dagger T V$. The intertwining equation makes this commute with $F$. Agreement on all vectors identifies it with $M$. The proof keeps the upper bound $T\le I$ on the **entire** physical space using the [adjoint contraction](../../explainer/index.html#proof/ClockNetwork.Stationary.contraction).

**Files** [ClockStationaryIsometry.lean](ClockStationaryIsometry.lean) · [ClockStationaryIntertwine.lean](ClockStationaryIntertwine.lean) · [ClockStationaryMark.lean](ClockStationaryMark.lean) · [ClockStationaryBalance.lean](ClockStationaryBalance.lean)

## 230. What is lost by discarding a register or a preparation label?

There are three different restrictions on the observer. Here $C_j$ denotes a full energy projection of $F$.

| What the reader receives | What the reader can recover on every input |
| --- | --- |
| The system alone, after losing the marker | Exactly the effects commuting with $K$, even allowing arbitrary local tests |
| The marker alone | Only statistics of the weights $\|B_i u\|^2$ |
| A joint stationary mixture of the vectors $VC_j u$, with $j$ forgotten | Exactly the effects commuting with $F$ using a conserved joint test |

The [first row](../../explainer/index.html#proof/ClockNetwork.Stationary.alone) follows from $\langle Vu|N\otimes I|Vu\rangle=\langle u|\mathcal D_K(N)|u\rangle$. The [second](../../explainer/index.html#proof/ClockNetwork.Stationary.diagonal) follows from orthogonality of $B_i u$ and $B_k u$ for $i\ne k$. For the [third](../../explainer/index.html#proof/ClockNetwork.Stationary.recover), summing over $j$ pinches the pulled-back effect in $F$. This fixes precisely the effects in the table. Each mixture component is a joint energy eigenvector and their squared norms sum to $\|u\|^2$.

For the physical clock the completion light $P$ asks whether the stored flag is set. It commutes with $F$. Therefore the [joint experiment](../../explainer/index.html#proof/ClockNetwork.Stationary.light) and its [stationary mixture](../../explainer/index.html#proof/ClockNetwork.Stationary.steady_light) reproduce its probability exactly, even on inputs that were initially coherent between free energies. This is a statement about the specified preparation and observable. The trace over the marker generally loses the very interference used in this readout.

**Files** [ClockStationaryLocal.lean](ClockStationaryLocal.lean) · [ClockStationaryPreparation.lean](ClockStationaryPreparation.lean) · [ClockStationaryClock.lean](ClockStationaryClock.lean)

## 231. Why exactly 28 marker levels?

With normalized sources, at least two ticks and $a\ne0$, the clock admits a [faithful marker of minimum dimension 28](../../explainer/index.html#proof/ClockNetwork.Stationary.twenty_eight). This is the number of distinct [preparation energies](../../explainer/index.html#emergence/184). A marker shared across all source and device sectors needs one level per distinct energy, regardless of its multiplicity.

### What must an encoding preserve?

Allow **any** finite Hermitian $R$ and any isometry $V$. Require $JV=VF$, and preserve the first two moments of system energy for every input. Write $L=H\otimes I$. The two moment identities give $V^\dagger L V=H$ and $V^\dagger L^2 V=H^2$ by polarization. Then
$$
 \|LVu-VHu\|^2
 =\langle u|H^2|u\rangle-\|Hu\|^2=0 .
$$
Thus [the two moments force](../../explainer/index.html#proof/ClockNetwork.Stationary.preserve) $LV=VH$. Subtracting this from the joint equation gives $(I\otimes R)V=-aVK$. Each occupied eigenvalue $t$ of $K$ therefore [forces a level](../../explainer/index.html#proof/ClockNetwork.Stationary.forced) $-at$ of $R$. They are distinct for nonzero $a$. The construction in [section 229](../../explainer/index.html#emergence/229) attains the count. At zero coupling [one marker value suffices](../../explainer/index.html#proof/ClockNetwork.Stationary.trivial_marker).

The result measures the size of an encoding preserving energy moments on all inputs. It gives no lower bound of 28 for a single binary experiment without those conditions. The [inverse ninth power](../../explainer/index.html#emergence/220) prices an independent reference, a different physical resource.

**Files** [ClockStationaryFaithful.lean](ClockStationaryFaithful.lean) · [ClockStationaryBudget.lean](ClockStationaryBudget.lean) · [ClockStationaryNecessary.lean](ClockStationaryNecessary.lean) · [ClockStationaryMinimum.lean](ClockStationaryMinimum.lean) · [ClockStationaryPhysical.lean](ClockStationaryPhysical.lean)

## 232. Where is the time parameter in a stationary vector?

Take $Fu=bu$ and $\|u\|=1$. For a marker with $N$ distinct values consider the normalized vector
$$
 |d_\tau\rangle=N^{-1/2}\sum_i e^{i(b+aE_i)\tau}|i\rangle .
$$
A yes answer to its rank-one test has [probability $1/N$](../../explainer/index.html#proof/ClockNetwork.Stationary.click) at **every** setting $\tau$. The [conditional vector](../../explainer/index.html#proof/ClockNetwork.Stationary.relative) before normalization is
$$
 \begin{aligned}
 (I\otimes\langle d_\tau|)Vu&=N^{-1/2}u_\tau,\\
 u_\tau&=\sum_i e^{-i(b+aE_i)\tau}B_i u.
 \end{aligned}
$$
The phase operators [compose by addition](../../explainer/index.html#proof/ClockNetwork.Stationary.combine) and preserve norm. Each $B_i u$ has system energy $b+aE_i$. Differentiating the finite sum gives the [Schrödinger equation](../../explainer/index.html#proof/ClockNetwork.Stationary.wave) and differentiating its rank-one density gives the [von Neumann equation](../../explainer/index.html#proof/ClockNetwork.Stationary.density) in units with $\hbar=1$.
$$
 i\,\partial_\tau u_\tau=H u_\tau,\qquad
 i\,\partial_\tau\rho_\tau=H\rho_\tau-\rho_\tau H .
$$

The joint state never leaves its energy eigenspace. This derivation compares distinct conditional preparations. It supplies the family of directions and its parameterization, and does not derive their order or a preferred future. In particular, arbitrary directions $d_\tau$ need not be orthogonal. So far each is a separate binary setting. Its projector generally requires coherence between marker energies. See *Measurement events relative to temporal quantum reference frames* (arXiv 2308.10967) for the broader distinction between conditioning and interventions.

**Files** [ClockStationaryFlow.lean](ClockStationaryFlow.lean) · [ClockStationaryDial.lean](ClockStationaryDial.lean) · [ClockStationaryEquation.lean](ClockStationaryEquation.lean)

## 233. Can an energy-conserving test see the conditional curve?

Yes, as a family of joint tests. Let $U_\tau$ denote the [phase operator](../../explainer/index.html#emergence/232). For each $\tau$ and every effect $M$ commuting with $F$, the effect $U_\tau^\dagger M U_\tau$ still commutes with $F$. Lifting it through $V$ gives a [conserved joint effect](../../explainer/index.html#proof/ClockNetwork.Stationary.setting) whose probability on $Vu$ is exactly the conditional prediction $\langle u_\tau|M|u_\tau\rangle$. The same statement holds [after forgetting the free-energy label](../../explainer/index.html#proof/ClockNetwork.Stationary.stationary_setting). This test returns the prediction directly. It avoids postselection on a rare marker click.

[Try the stationary clock](../../explainer/index.html#time?lab=stationary). Start on the stored word of one five-word block. If $w_i$ is the squared last coordinate of a normalized eigenvector of that block, the joint probability and the probability after losing the marker are
$$
 p(\tau)=\left|\sum_i w_i e^{-iaE_i\tau}\right|^2,\qquad
 p_{\mathrm{lost}}=\sum_i w_i^2 .
$$
The second formula groups equal energies first. The common phase $e^{-ib\tau}$ cancels. For the block with penalties $(0,1,0)$ and coupling $a=0.75$ the numerical check gives $p(0)=1$, $p(5)\simeq0.015662$, $p(8)\simeq0.634775$ and $p_{\mathrm{lost}}\simeq0.402650$. The marker alone clicks with probability $1/28$ at each setting. The program also checks all six inequivalent legal blocks, repeated energy labels, negative coupling, entangled partners and the loss of a coherence between distinct free energies.

These are predictions for calibrated settings. An internal observer still needs an account of how the setting is physically selected and how outcomes are recorded. The [intervention experiments](../../explainer/index.html#internal) ask a complementary question about changing a local rule and comparing the resulting physical records.

**Files** [ClockStationarySettings.lean](ClockStationarySettings.lean) · [check_clock_stationary.py](check_clock_stationary.py)

## 234. Can a bit be stored only in the correlations?

Take the completion light $P$ from [the reference problem](../../explainer/index.html#emergence/201). With normalized sources and at least two ticks, the physical clock has [two orthogonal inputs](../../explainer/index.html#proof/ClockNetwork.HiddenBit.clock) $u,v$ of the **same free energy**, with $Pu=u$ and $Pv=0$. They answer the ideal question oppositely. For every nonzero coupling $a$, any test commuting with the full system Hamiltonian $H=F+aK$ gives identical statistics on the two inputs.

Now use the [correlated encoding](../../explainer/index.html#emergence/229). The vectors $U=Vu$ and $W=Vv$ are stationary at the same joint energy. The following tasks concern this one pair with equal prior probabilities.

| Available information | Best success |
| --- | ---: |
| Either subsystem by itself, with arbitrary measurements | 50% |
| A joint test preserving either individual energy, $a\ne0$ | 50% |
| A joint test preserving total energy | 100% |

The [joint result](../../explainer/index.html#proof/ClockNetwork.HiddenBit.joint_bit) uses one fixed effect which also reproduces the ideal probability on every encoded input. A [stronger obstruction](../../explainer/index.html#proof/ClockNetwork.HiddenBit.exchange) explains exactly which extra conservation laws defeat it. Nothing in the statement rules out local protocols supplied with additional phase references.

[Move the phases](../../explainer/index.html#time?lab=conceal) to see how the same local energy distribution can carry both answers. The point specific to this clock is the exact construction for the physical completion projector, independent of the source directions. Data hiding under local superselection rules has an earlier precedent in Verstraete and Cirac (quant-ph/0302039).

**Files** [ClockHiddenBitResult.lean](ClockHiddenBitResult.lean) · [ClockHiddenBitExchange.lean](ClockHiddenBitExchange.lean)

## 235. Where do the two states live?

Choose the [penalty block](../../explainer/index.html#emergence/186) with first source aligned, second perpendicular to its prescribed state, and the device initialized correctly. A perpendicular direction exists as soon as the source has two coordinates. In order of the five legal stages, start, A only, B only, both and stored, the matrix of $K$ is
$$
 \begin{pmatrix}
 3&-1&-1&0&0\\
 -1&3&0&-1&0\\
 -1&0&2&-1&0\\
 0&-1&-1&3&-1\\
 0&0&0&-1&1
 \end{pmatrix}.
$$
Within this sector the lamp keeps just the last word $w$. Its characteristic polynomial $p$ and last diagonal cofactor $m$ for $tI-K$ are
$$
 \begin{aligned}
 p(t)&=t^5-12t^4+51t^3\\
     &\quad-92t^2+64t-11,\\
 m(t)&=t^4-11t^3+41t^2-59t+24.
 \end{aligned}
$$

The [physical embedding](../../explainer/index.html#proof/ClockNetwork.HiddenBit.physical_block) attaches the appropriate transported bank state to each flag and superposes the source choices. The last word remains nonzero and [the lamp picks out exactly that coordinate](../../explainer/index.html#proof/ClockNetwork.HiddenBit.at_lamp). All these vectors have [one common free energy](../../explainer/index.html#proof/ClockNetwork.HiddenBit.embed_free) $e=(d-1)\delta$. The embedding intertwines the small matrix with the actual preparation law. Extra directions, unused levels and invalid flag words remain in the full Hilbert space. Tests below are allowed to act on them.

**Files** [ClockHiddenBitEmbed.lean](ClockHiddenBitEmbed.lean) · [ClockHiddenBitFree.lean](ClockHiddenBitFree.lean) · [ClockHiddenBitClock.lean](ClockHiddenBitClock.lean)

## 236. How do we recognize a whole energy component?

A phase on a single eigenvector can be detected by interference with another vector of the **same** energy. To exclude this loophole, certify that $v$ is the entire part of $w$ at energy $t$ by exhibiting $z$ such that
$$
 Kv=tv,\qquad w-v=(K-tI)z .
$$
The remainder is orthogonal to the whole eigenspace. For any $M$ commuting with $K$, both cross terms between $v$ and $w-v$ vanish, even if $M$ is allowed to mix all the degenerate vectors. Consequently the change $w\mapsto w+(\alpha-1)v$, $|\alpha|=1$, [preserves every such expectation](../../explainer/index.html#proof/ClockNetwork.HiddenBit.unchanged). A [second phase](../../explainer/index.html#proof/ClockNetwork.HiddenBit.together) at another energy is allowed as well.

### An explicit certificate from a polynomial derivative

Take the last column $c(t)$ of the adjugate of $tI-K$ on the small block. Verify [the two identities](../../explainer/index.html#proof/ClockNetwork.HiddenBit.tangent_equation) there by polynomial arithmetic, then apply the embedding.
$$
 \begin{aligned}
 Kc(t)&=tc(t)-p(t)w,\\
 Kc'(t)&=tc'(t)+c(t)-p'(t)w.
 \end{aligned}
$$
At a simple root take $v=c(t)/p'(t)$ and $z=-c'(t)/p'(t)$. The lamp on this component returns [the multiple](../../explainer/index.html#proof/ClockNetwork.HiddenBit.Block.response_at) $m(t)/p'(t)$ of $w$.

All vectors in these identities have free energy $e$. For $H=F+aK$ the **same** $v$ has energy $e+at$ and the new witness is $z/a$. This [second certificate](../../explainer/index.html#proof/ClockNetwork.HiddenBit.Block.full) works for any $a\ne0$, including accidental equalities with levels from other free-energy sectors.

**Files** [ClockHiddenBitPart.lean](ClockHiddenBitPart.lean) · [ClockHiddenBitInvisible.lean](ClockHiddenBitInvisible.lean) · [ClockHiddenBitCofactor.lean](ClockHiddenBitCofactor.lean) · [ClockHiddenBitBlock.lean](ClockHiddenBitBlock.lean) · [ClockHiddenBitPhysicalPart.lean](ClockHiddenBitPhysicalPart.lean)

## 237. How can two phase changes switch the light off?

For the first two roots $t_1,t_2$ of the five-word block, let $x=m(t_1)/p'(t_1)$ and $y=m(t_2)/p'(t_2)$. The checked intervals give
$$
 \begin{aligned}
 0.43&<x<0.44,\\
 0.45&<y<0.46,\\
 0.10&<z=1-x-y<0.12 .
 \end{aligned}
$$
In particular no side exceeds half the perimeter. The three lengths can close a triangle. [An exact choice](../../explainer/index.html#proof/ClockNetwork.HiddenBit.closing) uses
$$
 \begin{aligned}
 l&=\frac{y^2-x^2-z^2}{2z},& h&=\sqrt{x^2-l^2},\\
 \alpha&=\frac{l+ih}{x},& \beta&=\frac{-z-l-ih}{y}.
 \end{aligned}
$$
The triangle inequalities make $h$ real. Both phases have unit modulus and $x\alpha+y\beta+z=0$. Apply them to the two [certified components](../../explainer/index.html#emergence/236) of the bright word. The remaining three components keep phase one. [The lamp projection vanishes](../../explainer/index.html#proof/ClockNetwork.HiddenBit.Block.off) exactly. The calculation only needs bounds on the first two residues, including the sign reversal in the [second denominator](../../explainer/index.html#proof/ClockNetwork.HiddenBit.second).

Both words have the same positive norm by invariance under the identity test. [Normalize them together](../../explainer/index.html#proof/ClockNetwork.HiddenBit.Block.pair). The resulting pair is orthogonal because $P$ is Hermitian and has eigenvalues one and zero on the respective states. This construction uses two independent phases. There is no assertion that an exact dark state occurs at a finite time under the one-parameter flow.

**Files** [ClockHiddenBitTriangle.lean](ClockHiddenBitTriangle.lean) · [ClockHiddenBitWeights.lean](ClockHiddenBitWeights.lean) · [ClockHiddenBitPhases.lean](ClockHiddenBitPhases.lean) · [ClockHiddenBitCancel.lean](ClockHiddenBitCancel.lean) · [ClockHiddenBitTwins.lean](ClockHiddenBitTwins.lean)

## 238. Can a sharp independent reference read the hidden bit?

Supply an independent apparatus in a normalized state of **zero energy variance**. Its energy eigenspace may have any finite degeneracy. A joint yes effect conserving system plus apparatus energy induces, on the system, an effect commuting with $H$. By [the two phase changes](../../explainer/index.html#emergence/236) it [reports the same probability](../../explainer/index.html#proof/ClockNetwork.HiddenBit.Same.sharp) $p$ on both inputs. Even a [finite lottery](../../explainer/index.html#proof/ClockNetwork.HiddenBit.Same.lottery) of such readers is blind.

The correct probabilities are one and zero. Thus
$$
 1=|(1-p)+p|\le |1-p|+|p|\le 2\varepsilon .
$$
[This lower bound](../../explainer/index.html#proof/ClockNetwork.HiddenBit.Twins.barrier) requires just two inputs. Conversely, the [fair effect](../../explainer/index.html#proof/ClockNetwork.HiddenBit.fair_reads) $I/2$ commutes with every Hamiltonian and makes error at most $1/2$ on **all** normalized inputs for any target effect. Consequently [the exact worst-case threshold](../../explainer/index.html#proof/ClockNetwork.HiddenBit.independent) for the physical lamp is $1/2$ for any nonzero coupling.

The zero in the premise is the energy variance of an independent reference. A stationary *correlated* state can already contain the needed phase differences.

**Files** [ClockHiddenBitReader.lean](ClockHiddenBitReader.lean) · [ClockHiddenBitHalf.lean](ClockHiddenBitHalf.lean)

## 239. Where is the bit if both marginals are identical?

Use the [stationary encoding](../../explainer/index.html#emergence/227) $V$ to attach the opposite energy label. On $U=Vu$ and $W=Vv$, [every single-side observable has the same expectation](../../explainer/index.html#proof/ClockNetwork.HiddenBit.Same.local_eq). On the marker, the energy populations agree. On the system, forgetting the marker removes cross terms, and each band vector differs by a phase alone. The encoded words still have total energy $e$ and are orthogonal.

There is a stronger restriction. Any **joint** effect commuting with the system energy alone pulls back through $V$ to a test commuting with $H$. Conserving the marker energy alone gives a test commuting with $-aK$, hence with $K$ when $a\ne0$. [Either condition makes the test blind](../../explainer/index.html#proof/ClockNetwork.HiddenBit.exchange), even with arbitrary joint access. Yet [a total-energy conserving effect](../../explainer/index.html#proof/ClockNetwork.HiddenBit.joint_bit) reads one and zero exactly. A perfect reader must allow energy exchange while preserving the sum. This is a restriction on the effect. A dynamical implementation has additional apparatus requirements.

[Move the phases in the lab](../../explainer/index.html#time?lab=conceal) and compare the two readings. Ignoring the label gives a lamp probability $\sum_j w_j^2\simeq0.402650$ for either word. The joint test can give one or zero. The independent simulation also checks full system dimensions 256 and 576 with complex amplitudes and a deliberate energy collision across two free sectors. The proofs use the range witnesses and work at every nonzero coupling.

**Files** [ClockHiddenBitMarginals.lean](ClockHiddenBitMarginals.lean) · [ClockHiddenBitSeparate.lean](ClockHiddenBitSeparate.lean) · [check_clock_conceal.py](check_clock_conceal.py)

## 240. Can one measurement return both a time and a reading?

The [conditional curve](../../explainer/index.html#emergence/233) uses a phase vector for each chosen time. Different choices can be different experimental settings. To put a **time label among the outcomes of one measurement**, we have to make the corresponding effects add to the identity.

Write $E_i$ for the 28 preparation energies, $b$ for the free energy and $a\ne0$ for the coupling. A finite rule is a list of real labels $\tau_k$ and positive weights $p_k$ with
$$
 \begin{aligned}
 \sum_k p_k&=1,\\
 \sum_k p_k e^{\mathrm i a(E_i-E_j)\tau_k}&=0\quad(i\ne j).
 \end{aligned}
$$
Use the unnormalized marker vectors $v_k(i)=e^{\mathrm i(b+aE_i)\tau_k}$. The off-diagonal equations say exactly that the effects $p_k|v_k\rangle\langle v_k|$ sum to the identity. The common $b$ cancels.

[One clock for the actual spectrum](../../explainer/index.html#proof/ClockNetwork.FiniteDial.clock) exists at any nonzero coupling. For **each fixed system measurement** $M$, there is a single measurement conserving total energy and returning a pair $(k,j)$. On the stationary encoding of a normalized free-energy eigenstate $u$ of energy $b$, its law is
$$
 \begin{aligned}
 \Pr(k,j\mid u)&=p_k\,\langle u(\tau_k),M_j u(\tau_k)\rangle,\\
 u(\tau)&=e^{-\mathrm i(F+aK)\tau}u .
 \end{aligned}
$$
The time label has probability $p_k$ whatever the input. The conditional answers carry the dynamics. This finite sampling construction is related to time observables for discrete spectra, including Hall's almost-periodic treatment. The result here concerns exact finite sets of labels for the specified spectrum. It assumes neither a uniform prior on the real line nor the ability to select which outcome will occur.

**Files** [ClockFiniteDialRule.lean](ClockFiniteDialRule.lean) · [ClockFiniteDialClock.lean](ClockFiniteDialClock.lean)

## 241. How can finitely many labels cancel incommensurate frequencies?

For a finite list of nonzero frequencies $\omega_g$, let
$$
 \begin{aligned}
 z(t)_g&=e^{\mathrm i\omega_g t},\\
 D(T)&=\operatorname{conv}\{z(t):0\le t\le T\}.
 \end{aligned}
$$
Treat each complex coordinate as two real ones. Start with $z(0)$. For a frequency $\omega_g$ still to cancel, take the current distribution and give its points equal chances to stay or to move by $\pi/|\omega_g|$. The translated points lie in [the enlarged interval](../../explainer/index.html#proof/ClockNetwork.FiniteDial.shift). The mean of each coordinate $h$ is multiplied by
$$
 \frac{1+e^{\mathrm i\omega_h\pi/|\omega_g|}}{2}.
$$
This [kills coordinate $g$](../../explainer/index.html#proof/ClockNetwork.FiniteDial.reversed) while preserving every previous zero. By [induction on the frequency set](../../explainer/index.html#proof/ClockNetwork.FiniteDial.cancel) we get
$$
 0\in D(T),\qquad T=\sum_g\frac{\pi}{|\omega_g|}.
$$
No simultaneous return time is needed. A literal list of all choices takes up to $2^{|G|}$ rows. The next step avoids storing that list.

**Files** [ClockFiniteDialArc.lean](ClockFiniteDialArc.lean) · [ClockFiniteDialCancel.lean](ClockFiniteDialCancel.lean)

## 242. Why are 745 time labels enough for 28 levels?

Carathéodory's theorem represents a point of a convex hull in $2|G|$ real dimensions by at most $2|G|+1$ points. Applied to [the origin](../../explainer/index.html#emergence/241), [the compressed rule](../../explainer/index.html#proof/ClockNetwork.FiniteDial.compress) has positive weights, distinct labels and stays in $[0,T]$. Affine independence excludes duplicate vectors and hence duplicate times.

There are $\binom{28}{2}=378$ unordered pairs. The integer levels $0,1,2,3,4$ contribute ten pairs with only four positive differences. [Remove six redundant pairs](../../explainer/index.html#proof/ClockNetwork.FiniteDial.count) and retain 372 coordinates. The proof [covers all ordered pairs](../../explainer/index.html#proof/ClockNetwork.FiniteDial.all_gaps), using complex conjugation for the opposite orientation. This yields $2\cdot372+1=745$. The argument for sufficiency would still work if further gaps coincided.

The same set of phase vectors can be used for every input in the stated sector, even if that input occupies very few levels. Using only the occupied levels can make the measurement much smaller, at the price of that additional promise.

**Files** [ClockFiniteDialCompress.lean](ClockFiniteDialCompress.lean) · [ClockFiniteDialLabels.lean](ClockFiniteDialLabels.lean)

## 243. Why can no single time label have probability above 1/28?

The matrix entries of $R_k=p_k|v_k\rangle\langle v_k|$ are the weighted phases in [the rule](../../explainer/index.html#emergence/240). Hence each $R_k$ is positive and [their sum is the identity](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.complete). In $N$ dimensions the vector $v_k$ has squared norm $N$. Along that vector the effect has eigenvalue $Np_k$, at most one. Thus
$$
 p_k\le 1/N,\qquad \#\{\text{labels}\}\ge N.
$$
[The atom bound](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.atom) and [the lower count](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.at_least) apply to these rank-one time effects. For the full rule $28\le\#\{\text{labels}\}\le745$ is an existence interval. Optimal cardinality is a different question.

For any joint vector $U$ let $s_k(U)$ denote contraction against the marker vector $v_k$. [The weighted Parseval identity](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.parseval) gives
$$
 \sum_k p_k\,\langle s_k(U),s_k(W)\rangle=\langle U,W\rangle .
$$
The weights in that formula matter. A single unnormalized phase vector taken as a unit-probability effect would fail the eigenvalue test.

**Files** [ClockFiniteDialFrame.lean](ClockFiniteDialFrame.lean) · [ClockFiniteDialMeasurement.lean](ClockFiniteDialMeasurement.lean) · [ClockFiniteDialParseval.lean](ClockFiniteDialParseval.lean)

## 244. Can every outcome be measured while conserving total energy?

First form [the product measurement](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.povm) with effects $M_j\otimes R_k$. The probability is $p_k\langle s_k(U),M_j s_k(U)\rangle$. These product effects can connect different total energies. To obtain a permitted reader, keep only the blocks within equal **total** energies, using all degeneracies in each block.

Deleting the other blocks preserves positivity and the identity sum. Every total-energy eigenvector gives precisely the original probabilities. In fact [the entire family is unique](../../explainer/index.html#proof/ClockNetwork.FiniteDial.conserved_measurement) among commuting effects agreeing on every energy eigenspace. Agreement on just two chosen states would be a weaker condition.

On the stationary encoding $U=Vu$, [the contraction equals the evolving state](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.at_time). Thus [the one conserved measurement](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.sample_joint) has the joint law of [section 240](../../explainer/index.html#emergence/240), and [summing over the answers](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.label_law) yields the time probabilities. The measurement may exchange the two local energies. The time label and system answer are recorded together, so observing them proves no order between two interventions.

**Files** [ClockFiniteDialProduct.lean](ClockFiniteDialProduct.lean) · [ClockFiniteDialJoint.lean](ClockFiniteDialJoint.lean) · [ClockFiniteDialReading.lean](ClockFiniteDialReading.lean)

## 245. How short could the full measurement window be?

Let $[L,H]$ contain every label. Centering at $m=(L+H)/2$ multiplies each zero moment by a phase. Its [real part](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.centered) gives
$$
 \sum_k p_k\cos(\omega\,|\tau_k-m|)=0
$$
for each absolute frequency. Two close spacings of the preparation spectrum give
$x=|a|(E_{20}-E_{19})$ and $y=|a|(E_{18}-E_{17})$, with $0<x<y$ and zero-based indices. For $0<u<2\pi/(x+y)$,
$$
 \begin{aligned}
 &\cos(xu)-\cos(yu)\\
 &\quad=2\sin\frac{(x+y)u}{2}\sin\frac{(y-x)u}{2}>0 .
 \end{aligned}
$$
If the span were less than $4\pi/(x+y)$, the difference would be positive at every off-center label and zero at the center. Both averages must vanish. Concentrating all mass at the center would give cosine average one. This [two-gap argument](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.span) therefore implies
$$
 \begin{aligned}
 |a|(H-L)&\ge\frac{4\pi}{E_{20}-E_{19}+E_{18}-E_{17}}\\
 &>788.6606865 .
 \end{aligned}
$$
[The numerical inequality](../../explainer/index.html#proof/ClockNetwork.FiniteDial.span_clock) uses rational root enclosures and a proved lower bound on $\pi$. The span is a distance between labels in the orbit parameter. It need not equal physical time spent making the measurement.

**Files** [ClockFiniteDialBeats.lean](ClockFiniteDialBeats.lean) · [ClockFiniteDialSpan.lean](ClockFiniteDialSpan.lean) · [ClockFiniteDialRange.lean](ClockFiniteDialRange.lean)

## 246. What span does the half-period construction guarantee?

The construction of [section 241](../../explainer/index.html#emergence/241) has a cost of one half-period per retained gap. To certify the sum, enclose each $E_i$ between $l_i/10^{15}$ and $(l_i+1)/10^{15}$, allowing equality at an endpoint. Use the lower width $w_{ij}=l_i-l_j-1$ for $i>j$. [All 372 retained widths are positive](../../explainer/index.html#proof/ClockNetwork.FiniteDial.widths).

For each pair round the cost **up** to billionths. An upper bound $\pi<3.141592653589794$ makes the integer
$$
 c_{ij}=\left\lfloor\frac{3141592653589794000000000}{w_{ij}}\right\rfloor+1
$$
sufficient. [The integer sum](../../explainer/index.html#proof/ClockNetwork.FiniteDial.bill) is 2,498,098,455,880. Thus [one full rule](../../explainer/index.html#proof/ClockNetwork.FiniteDial.window) has
$$
 0\le |a|\tau_k\le 2498.09845588
$$
for every label. The construction and the two-gap lower bound are both checked directly in Lean. Neither optimizes over all possible positive distributions.

**Files** [ClockFiniteDialTable.lean](ClockFiniteDialTable.lean) · [ClockFiniteDialEstimate.lean](ClockFiniteDialEstimate.lean) · [ClockFiniteDialWindow.lean](ClockFiniteDialWindow.lean)

## 247. How much does comparing the two answers reveal?

Take [the bright and dark words](../../explainer/index.html#emergence/237) with equal prior probabilities. The time marginal is independent of the word. [Discarding time](../../explainer/index.html#proof/ClockNetwork.FiniteDial.Rule.forget) gives the system-only lamp probability, also identical on the two words. Either record alone permits success exactly $1/2$.

Keep both records. [Translate a heaviest time label to zero](../../explainer/index.html#proof/ClockNetwork.FiniteDial.anchor). This costs no span and gives that label mass $p_0\ge1/745$. Other times can now be negative. At this label the lamp perfectly identifies the word. Guess by the lamp at zero and **reverse** the guess everywhere else. Always reversing would score $1/2$ because the lamp marginal is blind. Switching the rule at zero replaces zero correct answers there with all correct. [The success probability](../../explainer/index.html#proof/ClockNetwork.FiniteDial.decode) is therefore
$$
 \frac12+p_0\ge\frac12+\frac1{745}.
$$
[The physical theorem](../../explainer/index.html#proof/ClockNetwork.FiniteDial.one_test) gives a single total-energy conserving measurement realizing this law for any $d\ge2$ and any nonzero coupling. The earlier [perfect joint test](../../explainer/index.html#emergence/239) has no requirement to report a time sample. This guarantee concerns the specified comparison strategy, with no optimality claim.

[Explore a smaller example](../../explainer/index.html#time?lab=sampling) using only the five occupied energies of the legal block. Ten gaps give 1,024 binary choices, compressed to 21 time labels and 42 joint outcomes. In this example the simple comparison scores about 60.72% and choosing the more likely word separately at each outcome scores 74.10%. Its span 18.304274 uses the smaller spectrum. The lower bound in [section 245](../../explainer/index.html#emergence/245) applies to the full 28-level rule.

**Files** [ClockFiniteDialForget.lean](ClockFiniteDialForget.lean) · [ClockFiniteDialOrigin.lean](ClockFiniteDialOrigin.lean) · [ClockFiniteDialDecode.lean](ClockFiniteDialDecode.lean) · [ClockFiniteDialStatistics.lean](ClockFiniteDialStatistics.lean) · [ClockFiniteDialRecord.lean](ClockFiniteDialRecord.lean) · [ClockFiniteDialResult.lean](ClockFiniteDialResult.lean) · [check_clock_sampling.py](check_clock_sampling.py)

## 248. What is the shortest span of the 28-level clock?

For the full phase measurement of [section 240](../../explainer/index.html#emergence/240), let $T_*$ be the smallest value of $|a|(\max_k\tau_k-\min_k\tau_k)$ over all finite positive rules. The coupling $a$ is nonzero. The number of outcomes is unrestricted. The answer, in the units of the preparation Hamiltonian, satisfies
$$
 \boxed{1078.66688<T_*\le1078.66689}.
$$
**Evidence.** Lean proves attainment and the broader bounds $788.6606865<T_*\le2498.09845588$. Lean also proves the soundness of the two certificate criteria for the narrow interval. An independent integer checker verifies the numerical data for those criteria. [Inspect the interval and weights](../../explainer/index.html#time?lab=window) or [follow the verification](../../explainer/index.html#emergence/256).

### Why a cosine problem suffices

Let $m$ be the midpoint of a containing interval. Write $t_k=|a|\,|\tau_k-m|$ and take the 372 positive spacings $\omega_g$ at unit coupling. Define the real vector
$$
 C(t)_g=\cos(\omega_g t).
$$
The complex moment equations [force the weighted average](../../explainer/index.html#proof/ClockNetwork.WindowCert.average) $\sum_k p_k C(t_k)=0$. Consequently any rule of scaled span at most $T$ [puts zero in the convex hull](../../explainer/index.html#proof/ClockNetwork.WindowCert.necessary) of $C([0,T/2])$. This step accommodates asymmetric weights and irregular times.

To rule out such a span it suffices to give coefficients $c_g$ such that
$$
 \begin{aligned}
 P(t)&=\sum_g c_g\cos(\omega_g t)>0\\
 &\quad (0\le t\le T/2).
 \end{aligned}
$$
A positive average of positive values cannot be zero. [The separating polynomial argument](../../explainer/index.html#proof/ClockNetwork.WindowCert.lower) covers any finite number of readings. Both endpoints matter.

**Files** [ClockWindowCertCenter.lean](ClockWindowCertCenter.lean) · [ClockWindowCertLower.lean](ClockWindowCertLower.lean)

## 249. How do real moments produce a complete measurement?

Conversely, suppose a positive distribution on $[0,T/2]$ has zero cosine moments. [Reflect it](../../explainer/index.html#proof/ClockNetwork.WindowCert.symmetric), giving opposite signs of each time equal shares of its weight. The sine terms cancel, and the cosine terms stay fixed. Count a time at zero only once.

Apply convex compression to the complex vectors on $[-T/2,T/2]$. [At most 745 distinct points suffice](../../explainer/index.html#proof/ClockNetwork.WindowCert.sufficient). Divide each signed time by $a$ to restore the original phase equations. A negative coupling simply reverses which signs are used. The covered spacings include either orientation of every pair of levels.

For the 28 actual levels [this gives an equivalence](../../explainer/index.html#proof/ClockNetwork.WindowCert.criterion) for $T\ge0$,
$$
 \begin{aligned}
 &\exists\text{ full rule of scaled span at most }T\\
 &\hspace{8mm}\Longleftrightarrow
 0\in\operatorname{conv}\{C(t):0\le t\le T/2\}.
 \end{aligned}
$$
This solves the measurement feasibility question in terms of a convex hull. It says nothing about the cost of building a device or the duration of a readout interaction.

**Files** [ClockWindowCertReflect.lean](ClockWindowCertReflect.lean) · [ClockWindowCertScale.lean](ClockWindowCertScale.lean) · [ClockWindowCertPhysical.lean](ClockWindowCertPhysical.lean)

## 250. Could optimal spans converge to an unattainable limit?

Fix any finite feasible upper bound and work in the folded interval. The real moment curve has 372 coordinates, so Carathéodory's theorem gives a representation with at most 373 points. For each count, put the proposed radius, weights and locations in a closed bounded product. Allow zero weights and coincident locations in this auxiliary space. Requiring the weights to sum to one, all points to lie within the radius and all moments to vanish gives a closed subset. Projecting it onto the radius gives [a compact set](../../explainer/index.html#proof/ClockNetwork.WindowCert.compact).

Taking [the finite union](../../explainer/index.html#proof/ClockNetwork.WindowCert.compact_radii) for counts up to 373 keeps compactness. Feasibility at the [constructive bound](../../explainer/index.html#emergence/246) makes it nonempty. Therefore [a least feasible radius exists](../../explainer/index.html#proof/ClockNetwork.WindowCert.attainment). The reflection and compression of [section 249](../../explainer/index.html#emergence/249) recover distinct times with strictly positive weights, even if an intermediate limiting distribution had zeros.

[One scaled minimum applies to every nonzero coupling](../../explainer/index.html#proof/ClockNetwork.WindowCert.least). Both [endpoints are actual readings](../../explainer/index.html#proof/ClockNetwork.WindowCert.endpoints) of any optimal rule, since an unused edge could be trimmed. For strength $|a|$, the smallest label span is exactly $T_*/|a|$. At $a=0$ all phases coincide and even one off-diagonal equation contradicts normalization.

**Files** [ClockWindowCertClosed.lean](ClockWindowCertClosed.lean) · [ClockWindowCertCompact.lean](ClockWindowCertCompact.lean) · [ClockWindowCertMinimum.lean](ClockWindowCertMinimum.lean)

## 251. How can a finite computation check positivity between samples?

Divide the candidate half-window into 1,024 equal cells. In each cell use $v\in[0,1]$. The next sections construct a degree-36 polynomial below the true cosine sum. To test a polynomial $A(v)=\sum_{k=0}^n a_k v^k$, use
$$
 \begin{aligned}
 B_{i,n}(v)&=\binom ni v^i(1-v)^{n-i},\\
 n! A(v)&=\sum_{i=0}^n b_i B_{i,n}(v),
 \end{aligned}
$$
$$
 b_i=\sum_{k=0}^n\binom ik k!(n-k)!\,a_k .
$$
[The conversion](../../explainer/index.html#proof/ClockNetwork.WindowCert.convert_exact) follows by collecting powers using the binomial theorem. This matrix has integer entries. The basis terms are nonnegative and sum to one. If every $b_i>0$ then $A(v)>0$ on the closed cell.

### What if one coefficient fails the test?

Subdivision can expose a better bound. Repeatedly replace neighbors by their sums. At step $i$ take the first and last elements, scaled by $2^{n-i}$. Reading the first list forwards and the last backwards produces coefficients for [the left half](../../explainer/index.html#proof/ClockNetwork.WindowCert.first_value) and [the right half](../../explainer/index.html#proof/ClockNetwork.WindowCert.second_value), both scaled by the same positive factor $2^n$. This is midpoint de Casteljau subdivision with integer arithmetic.

[Induction over the subdivision tree](../../explainer/index.html#proof/ClockNetwork.WindowCert.Verified.sound) proves that successful leaves cover every point of their parent. A depth limit stops the checker with a failure if a leaf is inconclusive. Strict positivity was verified on 1,759 leaves.

**Files** [ClockWindowCertBinomial.lean](ClockWindowCertBinomial.lean) · [ClockWindowCertConvert.lean](ClockWindowCertConvert.lean) · [ClockWindowCertMidpoint.lean](ClockWindowCertMidpoint.lean) · [ClockWindowCertRestriction.lean](ClockWindowCertRestriction.lean) · [ClockWindowCertTree.lean](ClockWindowCertTree.lean)

## 252. How accurate are the complex phases?

Use fixed-point units $\varepsilon=10^{-35}$. For each of the eleven characteristic factors, start at the isolated intervals in [section 246](../../explainer/index.html#emergence/246) and bisect using integer polynomial signs. Disjoint sign brackets use up each factor's degree. This leaves all 28 real roots in intervals of one unit or less. Subtracting the endpoints gives frequency errors at most $2\varepsilon$. After combining the integer-level repeats, the 372 distinct positive gaps are separated even after inflating both errors.

For a step $h\le2$, rounding the product of frequency and step gives angular error at most $5\varepsilon$. [The chord distance is no larger than the angular error](../../explainer/index.html#proof/ClockNetwork.WindowCert.phase_error). Evaluate $e^{\mathrm i x}$ at the rounded angle by an exact degree-76 Taylor sum. At $|x|\le7$ the [tail](../../explainer/index.html#proof/ClockNetwork.WindowCert.tail) is at most $2\cdot 7^{77}/77!<\varepsilon$. Rounding both coordinates costs at most $1.5\varepsilon$ in complex norm. Thus the [base phase error](../../explainer/index.html#proof/ClockNetwork.WindowCert.initial_error) fits within $8\varepsilon$.

- **Neighboring cells.** Repeated multiplication by the base costs at most $18\varepsilon$ per step as long as the accumulated error is at most one. [Induction](../../explainer/index.html#proof/ClockNetwork.WindowCert.successive) gives the bound for all cell origins.
- **Widely spaced readings.** To reach a large grid index $j$ by binary powering, [any multiplication tree](../../explainer/index.html#proof/ClockNetwork.WindowCert.Power.error) on positive exponents costs at most $(10j-2)\varepsilon$. For indices below $N$, the check $4(10N\varepsilon)^2\le\varepsilon$ controls the product of two earlier errors. The zero index uses the exact phase one.

The checker uses the looser uniform allowance $18N\varepsilon$ for the final cosine entries. This includes the slight uncertainty in the energy spectrum.

**Files** [ClockWindowCertPhase.lean](ClockWindowCertPhase.lean) · [ClockWindowCertRound.lean](ClockWindowCertRound.lean) · [ClockWindowCertMultiply.lean](ClockWindowCertMultiply.lean) · [ClockWindowCertPowers.lean](ClockWindowCertPowers.lean)

## 253. What makes a Taylor polynomial a safe lower bound?

Write a cell as $t=t_0+hv$ with $0\le v\le1$. For one positive gap let $x=\omega h$ and $z=e^{\mathrm i\omega t_0}$. Then
$$
 \begin{aligned}
 \cos(\omega t)&=\sum_{k=0}^{36}
   \operatorname{Re}(z\,\mathrm i^k)\,\frac{(xv)^k}{k!}+R,\\
 |R|&\le\frac{2\cdot4^{37}}{37!}.
 \end{aligned}
$$
[This estimate](../../explainer/index.html#proof/ClockNetwork.WindowCert.taylor) takes $|x|\le4$. The real parts cycle through the two coordinates and their negatives. The checker rounds $x$ and $z$, then rounds each power divided by its factorial. Keep track of their errors before summing.

On $[-4,4]$ the absolute value of $x^k/k!$ and the absolute derivative are at most 81 for these powers. The [finite table](../../explainer/index.html#proof/ClockNetwork.WindowCert.small_table) bounds both since the derivative at degree $k>0$ uses degree $k-1$. With $u$ bounding the error in the cell's starting phase, $u\le1$, the approximate phase has modulus at most two. Each coefficient therefore has [error at most](../../explainer/index.html#proof/ClockNetwork.WindowCert.signed_error)
$$
 81u+2(5\cdot81+1)\varepsilon .
$$
All powers of $v$ have magnitude at most one. [A single loss allowance](../../explainer/index.html#proof/ClockNetwork.WindowCert.enclosure) for each frequency is
$$
 e=37[81u+2(5\cdot81+1)\varepsilon]+\frac{2\cdot4^{37}}{37!}.
$$
This is an absolute bound uniform in $v$. Round it up at the final fixed-point scale.

**Files** [ClockWindowCertFactorial.lean](ClockWindowCertFactorial.lean) · [ClockWindowCertCoefficient.lean](ClockWindowCertCoefficient.lean) · [ClockWindowCertTaylor.lean](ClockWindowCertTaylor.lean) · [ClockWindowCertEnclosure.lean](ClockWindowCertEnclosure.lean)

## 254. How does the checker exclude 1,078.66688?

Take the integer coefficients in the checker in order of increasing positive gap. On each cell form the signed sum of the rounded polynomials of [section 253](../../explainer/index.html#emergence/253). Each coefficient can have either sign. [Subtract $e\sum_g|c_g|$ from the constant term](../../explainer/index.html#proof/ClockNetwork.WindowCert.aggregate), using $u=18\cdot1024\varepsilon$ in $e$. The result is everywhere at most the exact sum $P(t)$.

The products of two fixed-point numbers use integer scale $10^{70}$. The [cell proof](../../explainer/index.html#proof/ClockNetwork.WindowCert.Cell.sound) combines this positive scaling, the analytic error allowance and the verified Bernstein tree. Every successful cell implies strict positivity of $P$ on that cell. [The grid proof](../../explainer/index.html#proof/ClockNetwork.WindowCert.Negative.sound) covers all of $[0,1078.66688/2]$, including the far endpoint.

This excludes a scaled span **equal to** 1,078.66688 and every shorter one. The separating sum is highly oscillatory. A search grid can find a candidate but would not by itself certify the claim.

**Files** [ClockWindowCertCombine.lean](ClockWindowCertCombine.lean) · [ClockWindowCertCell.lean](ClockWindowCertCell.lean) · [ClockWindowCertGrid.lean](ClockWindowCertGrid.lean)

## 255. How can tiny positive weights be trusted?

For the proposed upper span 1,078.66689, use 373 nonnegative locations in units of $10^{-8}$, from zero to 539.333445. The desired **exact** weights solve $Cw=e_0$, with $C_{0j}=1$ and $C_{gj}=\cos(\omega_g t_j)$ in the other 372 rows. [A positive solution](../../explainer/index.html#proof/ClockNetwork.WindowCert.solve) suffices.

Let $M$ be the rounded matrix, with entry error at most $\eta$. Let $B$ be a proposed inverse, rounded to integer multiples of $10^{-14}$. Its source can be any solver. Use the maximum absolute row sum for matrices and the maximum absolute entry for vectors. Define
$$
 \begin{aligned}
 Q&=I-BM,\\
 \Delta&=\|B\|_\infty\,373\eta,\\
 r&=\|Q\|_\infty+\Delta .
 \end{aligned}
$$
By [the row bound](../../explainer/index.html#proof/ClockNetwork.WindowCert.rounded), $\|I-BC\|_\infty\le r$. The integer check gives $r<0.01$. A vector in the kernel of $C$ would then have norm at most $r$ times itself. Thus $C$ is injective, hence [onto](../../explainer/index.html#proof/ClockNetwork.WindowCert.onto) because it is square. An exact solution exists.

For a proposed vector $v$, [the residual argument](../../explainer/index.html#proof/ClockNetwork.WindowCert.robust) yields
$$
 \|w-v\|_\infty\le
 \frac{\|Be_0+Qv-v\|_\infty+\Delta\|v\|_\infty}{1-r}.
$$
Indeed $w=Be_0+(I-BC)w$. Subtract $v$, bound the term containing $w-v$ by $r\|w-v\|_\infty$ and rearrange.

Starting at $Be_0$, the checker applies $v\mapsto Be_0+Qv$ four times with exact fractions. The resulting bound is below $10^{-11}$. Even after the deduction, each grouped weight exceeds $1.8\times10^{-9}$. [The positive certificate](../../explainer/index.html#proof/ClockNetwork.WindowCert.Positive.sound) therefore works for the true spectrum. The weight at zero stays whole and each of the other 372 weights is split in half.

**Files** [ClockWindowCertRow.lean](ClockWindowCertRow.lean) · [ClockWindowCertInverse.lean](ClockWindowCertInverse.lean) · [ClockWindowCertRobust.lean](ClockWindowCertRobust.lean) · [ClockWindowCertSystem.lean](ClockWindowCertSystem.lean) · [ClockWindowCertMass.lean](ClockWindowCertMass.lean)

## 256. Which parts of the window result can be reproduced?

[The Lean result](../../explainer/index.html#proof/ClockNetwork.WindowCert.result) states the unconditional bounds, the attained optimum for every nonzero coupling, and an implication from a negative certificate at 1,078.66688 and a positive certificate at 1,078.66689. The implication takes both data certificates as hypotheses. Lean does not evaluate the two large arrays.

[The standalone checker](../../explainer/index.html#check/time/check_clock_window) stores a vector of 372 integer coefficients and 373 integer locations. Run `python -B check_clock_window.py` in `studies/formal/`. Python integers and fractions check all the inequalities. NumPy proposes an inverse and multiplies arrays of Python integers. The inverse is rounded and tested afresh. A failed bound stops the run. Assertions must be enabled.

### How the candidates were found

For discovery, sample the cosine curve on a trial half-window. Let $\mu$ be the grid mean and ask how far from $\mu$ toward the origin a convex combination can reach. A linear program maximizes $\lambda$ with mean $(1-\lambda)\mu$. Values reaching one suggest a positive rule. A separating linear functional on a failed trial suggests a lower certificate. Adding grid points near missed minima and refining the proposed support produced the two saved lists. The verification uses neither the search tolerances nor the optimizer's decision about feasibility.

### What the number means

The [interval](../../explainer/index.html#time?lab=window) measures how wide a calibrated set of **labels** must be for the 28-level phase effects. It does not measure how long a laboratory needs to wait, how much time an observer experiences, or the cost of accessing the marker. A sparse rule can give some labels exceptionally small probability. It still has the exact conditional evolution at those labels. Requiring a minimum probability or fewer labels poses a different optimization problem.

**Files** [ClockWindowCertResult.lean](ClockWindowCertResult.lean) · [check_clock_window.py](check_clock_window.py)

## 257. One stationary state can display either trend

A lamp that grows steadily brighter might look like a record building up over time. How much would that observation alone establish? Try [three selections from the same 315 readings](../../explainer/index.html#time?lab=recurrence). The upward and downward trends are both real conditional probabilities. The underlying state and the detector are identical.

**Exact result.** Fix normalized sources, a physical pair of modes of a symmetric generator, $d\ge2$ ticks and coupling $a\ne0$. There is **one** normalized input $u$ whose [marked state](../../explainer/index.html#emergence/229) is stationary. Its light probability $p(t)$ conditioned on the phase label $t$ is one at zero. For any $0<\eta<1/2$ a length $L$ exists such that every interval of that length contains **every** probability in $[\eta,1-\eta]$. This is a statement about a single curve, including intervals arbitrarily far from zero.

* Choose any finite list of $n\ge1$ interior probabilities, including repeats and reversals. Choose an earliest allowed time and a minimum spacing. A [single conserved measurement](../../explainer/index.html#proof/ClockNetwork.Density.pattern) with at most $745n$ distinct labels contains the list in order. Each designated label occurs with probability at least $1/(745n)$.
* The input is fixed **before** the list is chosen. The labels and the measurement may depend on that list. Multiple lists can be interleaved in a single longer list. The full rule includes all the unselected outcomes.
* Each trial gives one time and one answer. The result concerns conditional frequencies over repeated preparations. It supplies neither an intervention nor a memory of consecutive outcomes in an individual trial.

### How to test for more

A test for an arrow should fix the observation schedule independently of the trend under study. Ask which interventions preserve earlier records, which later records change, and what the device has to contain to achieve that asymmetry. The [internal controls](../../explainer/index.html#emergence/60) give a starting point.

**Files** [ClockDensityResult.lean](ClockDensityResult.lean)

## 258. An exact finite average isolates a frequency

Write a finite sum with distinct real frequencies $\nu_j$ as
$$
 F(t)=\sum_j c_j e^{\mathrm i\nu_j t}.
$$
For a chosen index $i$ we can guarantee $|F(t)|\ge |c_i|$ somewhere in **every** closed interval of length
$$
 L_i=\sum_{j\ne i}\frac{\pi}{|\nu_j-\nu_i|}.
$$
To see this, start at the left endpoint $T$. Independently include each summand of $L_i$ with probability one half as an additional delay. The mean of $e^{\mathrm i(\nu_j-\nu_i)t}$ vanishes for each $j\ne i$. Its own half period supplies the factor $(1-1)/2$. The constant term survives.

Thus [averaging the shifted wave](../../explainer/index.html#proof/ClockNetwork.Density.extract) $e^{-\mathrm i\nu_i t}F(t)$ gives $c_i$ exactly. If all the sampled magnitudes were below $|c_i|$, their weighted mean could never reach it. The [peak bound](../../explainer/index.html#proof/ClockNetwork.Density.peak) uses the equivalent compressed finite distribution of [section 241](../../explainer/index.html#emergence/241). Close frequencies can make this length very large.

**Files** [ClockDensityCharacters.lean](ClockDensityCharacters.lean) · [ClockDensityExtract.lean](ClockDensityExtract.lean) · [ClockDensityPeak.lean](ClockDensityPeak.lean)

## 259. Why every group of target phases is approached

Suppose $q$ frequencies $\omega_j$ have no nonzero integer relation. Given unit complex numbers $z_j$ and accuracy $0<\delta\le1$, we want a single parameter $t$ that brings every $e^{\mathrm i\omega_j t}$ within $\delta$ of its target. An interval length independent of both the targets and the starting point is enough.

### Make a narrow peak

Use the polynomial
$$
 F(t)=\prod_j\left(\frac{e^{\mathrm i\omega_j t}+z_j}{2}\right)^{2n}.
$$
[Expand the factors](../../explainer/index.html#proof/ClockNetwork.Density.expansion). Each frequency is $\sum_j k_j\omega_j$ with $0\le k_j\le2n$. Independence makes the frequencies distinct. Changing the targets leaves [every coefficient magnitude](../../explainer/index.html#proof/ClockNetwork.Density.magnitude) unchanged. When all targets are one, $F(0)=1$. The sum of the coefficient magnitudes is at least one, so some fixed coefficient has magnitude at least $(2n+1)^{-q}$ for **every** choice of the targets.

### How close must a high point be?

Two unit complex numbers satisfy
$$
 \left|\frac{w+z}{2}\right|^2=1-\frac{|w-z|^2}{4}.
$$
If even one phase misses by $\delta$ or more then $|F(t)|\le(1-\delta^2/4)^n$. [Choose a finite order](../../explainer/index.html#proof/ClockNetwork.Density.order) with
$$
 (2n+1)^q(1-\delta^2/4)^n<1.
$$
The [peak guarantee](../../explainer/index.html#emergence/258) for that fixed coefficient now forces all coordinates close at once. This proves a [uniform form of continuous Kronecker approximation](../../explainer/index.html#proof/ClockNetwork.Density.uniform). The application uses four frequencies. The general density principle is classical. This proof makes no claim to a competitive bound on how quickly the target is reached.

**Files** [ClockDensityKernel.lean](ClockDensityKernel.lean) · [ClockDensityWeight.lean](ClockDensityWeight.lean) · [ClockDensityDistance.lean](ClockDensityDistance.lean) · [ClockDensityRate.lean](ClockDensityRate.lean) · [ClockDensityDense.lean](ClockDensityDense.lean)

## 260. Four independent phases on a real preparation block

Use the five legal words of the [010 block](../../explainer/index.html#emergence/235). Start with the normalized completed word $u$. Denote the full preparation energy projections by $B_i$ and their eigenvalues by $E_i$, indexed from zero. Applying $B_i$ to the polynomial column identity of [section 236](../../explainer/index.html#emergence/236) gives
$$
 p_2(E_i)B_i u=0.
$$
The quintic has roots at indices $2,8,13,18,24$. This [excludes every other level](../../explainer/index.html#proof/ClockNetwork.Density.support), including all other degenerate eigenspaces. At the two lowest of these roots, [the components are exactly the projections](../../explainer/index.html#proof/ClockNetwork.Density.component) used to make a [dark state](../../explainer/index.html#emergence/237) by rotating two phases.

Divide out the common phase of level 24. The other four phases now have frequencies
$$
 \omega_i=-a(E_i-E_{24}),\quad i\in\{2,8,13,18\}.
$$
These four differences occur in positions 5 through 8 of the eighteen independent gaps in [the arithmetic proof](../../explainer/index.html#emergence/208). Selecting those coordinates and scaling by $-a\ne0$ [preserves independence](../../explainer/index.html#proof/ClockNetwork.Density.four_independent). This is where the physical spectrum enters. Five equally spaced energies would fail this test.

For any two unit phases $\alpha,\beta$ the desired word has multipliers $(\alpha,\beta,1,1,1)$ on the five projections. The [band identity](../../explainer/index.html#proof/ClockNetwork.Density.other) holds before choosing a basis inside a degenerate eigenspace. Consequently four simultaneous phase approximations suffice even in a large bank.

**Files** [ClockDensityFour.lean](ClockDensityFour.lean) · [ClockDensitySupport.lean](ClockDensitySupport.lean) · [ClockDensityPair.lean](ClockDensityPair.lean) · [ClockDensityGap.lean](ClockDensityGap.lean)

## 261. From near extinction to exact intermediate probabilities

Let $P$ be the sharp completion light and $u(t)$ the normalized [conditional evolution](../../explainer/index.html#emergence/232) of the bright word. In the encoded experiment the total energy stays fixed. Only the phase label changes. Write $p(t)=\|P u(t)\|^2$.

For an accuracy $\epsilon>0$, choose a length for the four phases as in [section 259](../../explainer/index.html#emergence/259). Every interval of this length contains a time that [approaches the desired word](../../explainer/index.html#proof/ClockNetwork.Density.approach) up to the phase of level 24. The squared distance is at most $\epsilon^2$. In fact it is the sum of squared phase errors weighted by $\|B_i u\|^2$. There is no factor growing with the bank size.

Take the dark phases once and the original phases once. As projections can only decrease norm, the [two times in the interval](../../explainer/index.html#proof/ClockNetwork.Density.contrast) satisfy
$$
 p(t_{\text{dim}})\le\epsilon^2,\qquad
 p(t_{\text{lit}})\ge1-\epsilon^2.
$$
Set $\epsilon=\sqrt{\eta}$. The [continuity of the light](../../explainer/index.html#proof/ClockNetwork.Density.continuous_light) and the intermediate value theorem give [every value in between](../../explainer/index.html#proof/ClockNetwork.Density.recurrent), in either order of the two times. The [physical theorem](../../explainer/index.html#proof/ClockNetwork.Density.clock) also supplies the normalized word, its free energy and the stationarity of the encoding.

**Endpoint caution.** Exact brightness at $t=0$ is built in. The proof gives arbitrarily good extinction. It leaves open whether an exactly dark time occurs on this orbit.

**Files** [ClockDensityNormalize.lean](ClockDensityNormalize.lean) · [ClockDensityApproach.lean](ClockDensityApproach.lean) · [ClockDensityLamp.lean](ClockDensityLamp.lean) · [ClockDensityContinuous.lean](ClockDensityContinuous.lean) · [ClockDensityRange.lean](ClockDensityRange.lean) · [ClockDensityClock.lean](ClockDensityClock.lean)

## 262. The order of selected probabilities is unrestricted

Take any prescribed list $r_0,r_1,\ldots$ with $0<r_i<1$. Given $T$ and a desired minimum gap $m\ge0$, [hit the first value](../../explainer/index.html#proof/ClockNetwork.Density.Repeats.hit) strictly after $T$. Each time a value is hit, start looking for the next one after the required delay. This gives
$$
 \begin{aligned}
 T&<\tau_0,\\
 \tau_i+m&<\tau_{i+1},\\
 p(\tau_i)&=r_i.
 \end{aligned}
$$
[The sequence theorem](../../explainer/index.html#proof/ClockNetwork.Density.Repeats.sequence) even allows an infinite list approaching the endpoints irregularly. Each new hit is at a finite parameter. No common waiting bound over such lists is asserted. The theorem concerns evaluation of a continuous function at chosen points. Turning a finite selection into one physical joint measurement requires additional work.

**Files** [ClockDensityOrder.lean](ClockDensityOrder.lean)

## 263. Include all selected labels in one conserved measurement

For the full 28-level marker take an anchored rule $R$ with at most 745 distinct labels from [section 247](../../explainer/index.html#emergence/247). It contains time zero with mass at least $1/745$. All its labels lie within a known bounded interval containing zero. Choose the $n$ target times with an extra gap of
$$
 W=\frac{2498.09845588}{|a|}
$$
beyond the requested spacing. The bound from [section 246](../../explainer/index.html#emergence/246) is sufficient. The tighter minimum in [section 248](../../explainer/index.html#emergence/248) is unnecessary.

For each designated time $\tau_i$ translate every label of the rule by $\tau_i$ and divide every mass by $n$. For a gap $\omega\ne0$, translation multiplies its zero moment by a unit phase. Consequently the [mixture](../../explainer/index.html#proof/ClockNetwork.Density.zero_mix) is still a valid rule. The [extra spacing](../../explainer/index.html#proof/ClockNetwork.Density.distinct) keeps the translated copies disjoint. The old zero in copy $i$ now samples exactly $\tau_i$. Its mass is at least $1/(745n)$.

Use the [product measurement projected onto equal total energies](../../explainer/index.html#emergence/244). For **every** normalized input $v$ in the specified free energy sector, every label $k$ has the [same calibration](../../explainer/index.html#proof/ClockNetwork.Density.law)
$$
 \begin{aligned}
 \Pr_v(k)&=q_k,\\
 \Pr_v(k,\text{lit})&=q_k\,p_v(t_k).
 \end{aligned}
$$
Here $q_k$ is its assigned mass and $p_v$ is the original lamp curve for $v$. There is no freedom to relabel a dark result as bright after seeing the output. Summing over the designated labels gives at least $1/745$ probability of seeing one of them.

**Files** [ClockDensityMixture.lean](ClockDensityMixture.lean) · [ClockDensitySeparated.lean](ClockDensitySeparated.lean) · [ClockDensityInclude.lean](ClockDensityInclude.lean) · [ClockDensityLaw.lean](ClockDensityLaw.lean)

## 264. Fifteen choices embedded in 315 readings

The [numerical experiment](../../explainer/index.html#check/time/check_clock_recurrence) uses the five occupied energies at unit coupling. For the weights $w_j$ of [section 237](../../explainer/index.html#emergence/237), the conditional light probability is
$$
 p(t)=\left|\sum_{j=1}^5 w_j e^{-\mathrm i E_j t}\right|^2 .
$$
Choose three lists, visiting their first entries in turn, then their second entries, and so on. A root search specifies all fifteen times before the measurement is formed.

| Which five labels? | Light probabilities in increasing time order |
| --- | --- |
| Rising | 10%, 30%, 50%, 70%, 90% |
| Falling | 90%, 70%, 50%, 30%, 10% |
| Mixed | 50%, 90%, 10%, 70%, 30% |

Each translate of the 21-label rule spans less than 20 units. The chosen times are over 20 units apart. The resulting 315 readings have 630 joint effects. The program checks positivity, completeness and conservation on the full 25-dimensional product, as well as the compressed operator at each outcome. The times are numerical witnesses. The Lean proof in [section 257](../../explainer/index.html#emergence/257) establishes exact existence independently.

[Switch the highlighted group](../../explainer/index.html#time?lab=recurrence). Each designated time occurs on about 0.7144% of trials, so the five highlighted times account for about 3.57%. The light probability averaged over **every complete copy** is $\sum_j w_j^2\approx40.265\%$. Selecting five labels changes the apparent direction even though every complete copy gives the same average. These five points are conditional probabilities, with no joint claim that one trial visited them in order.

**Files** [check_clock_recurrence.py](check_clock_recurrence.py)

## 265. What determines the reference cost of a sharp measurement?

A clock can have many energies while the question being asked couples only a few of them. The dimension cost of an accurate answer depends on which energy differences are visible **to that question**. This holds for every finite system.

Let $H=\sum_x x\Pi_x$ be Hermitian and let $P=P^2=P^\dagger$ specify the yes outcome. Let $r=\dim_{\mathbb Q}V$ be the rational dimension of
$$
 V=\operatorname{span}_{\mathbb Q}\{x-y:\Pi_xP\Pi_y\ne0\}.
$$
A visible difference can be witnessed by one nonzero matrix element between two energy eigenvectors. The [block criterion](../../explainer/index.html#proof/ClockNetwork.RankCost.criterion) proves the converse too. A basis change within a repeated energy leaves the answer unchanged. For example, steps $g$ and $2g$ count once, while $1$ and $\sqrt2$ count twice.

### The experiment

Supply an independent normalized reference on a finite space of dimension $D$ with arbitrary Hermitian energy $G$. Choose a joint yes effect $0\le T\le I$ commuting **exactly** with $H\otimes I+I\otimes G$. On every normalized input $u$ require
$$
 \left|\langle u,a|T|u,a\rangle-\langle u|P|u\rangle\right|\le\varepsilon .
$$
Here $a$ is the same reference vector on every input. The bound extends to density matrices by linearity. There is no restriction on spacings or energy range. Charge the size of the supplied reference, including degeneracies.

### The result

Write $D_*(\varepsilon)$ for the least allowed dimension. There are constants $c,C>0$ depending only on $H,P$ such that for $0<\varepsilon\le1/2$ the minimum is attained and
$$
 c\le D_*(\varepsilon)(\sqrt{\varepsilon})^r\le C .
$$
This is the [Lean theorem](../../explainer/index.html#proof/ClockNetwork.RankCost.half), also in [power-law form](../../explainer/index.html#proof/ClockNetwork.RankCost.as_power). It includes odd rank, so three independent directions cost order $\varepsilon^{-3/2}$. The formula determines the exponent. It leaves the best leading constant and finite ratios open. [Try different ranks](../../explainer/index.html#time?lab=rank) or jump to the [clock](../../explainer/index.html#emergence/271).

**Files** [ClockRankCostVisible.lean](ClockRankCostVisible.lean) · [ClockRankCostBlocks.lean](ClockRankCostBlocks.lean) · [ClockRankCostOrder.lean](ClockRankCostOrder.lean)

## 266. Why every independent direction costs a factor

[Choose a basis](../../explainer/index.html#proof/ClockNetwork.RankCost.links) of $V$ from actual transitions. For the $j$th one, choose energy eigenvectors $u_j,v_j$, with gap $g_j$ and define
$$
 b_j=\frac{2\|u_j\|\|v_j\|}{|\langle u_j|P|v_j\rangle|},\quad B=\sum_j b_j .
$$
An accurate sharp test almost preserves its certain outcomes. Applying that fact to the components of each eigenvector in the yes and no spaces and using conservation gives the [displacement bound](../../explainer/index.html#emergence/203). For every set $A$ the reference energy distribution $\mu$ satisfies
$$
 |\mu(A+g_j)-\mu(A)|\le b_j\sqrt\varepsilon .
$$
Use the reference spectrum itself for $A$. If each basis shift is repeated between zero and $m$ times, every translated set has at least $1-mB\sqrt\varepsilon$ mass. All $(m+1)^r$ shifts are distinct. Even if two are very close, a given starting energy can hit each destination at most once. Summing their masses [costs at most $D$](../../explainer/index.html#emergence/204).

With $m=\lfloor1/(2(1+B)\sqrt\varepsilon)\rfloor$, at least half the mass remains on each translate. Thus every reader obeys the [lower bound](../../explainer/index.html#proof/ClockNetwork.RankCost.lower)
$$
 D(\sqrt\varepsilon)^r\ge \frac{1}{2[2(1+B)]^r} .
$$
No lattice structure of the reader has been assumed.

**Files** [ClockRankCostBasis.lean](ClockRankCostBasis.lean)

## 267. Remove the energy changes that the question cannot see

Using all the energies of $H$ to design a reference could introduce arbitrary extra directions. The following reduction avoids that expense.

Pick a [rational-linear projection](../../explainer/index.html#proof/ClockNetwork.RankCost.projection) $\pi:\mathbb R\to V$ fixing $V$. Define
$$
 K=\sum_x\pi(x)\Pi_x,\qquad F=H-K .
$$
This only assigns new numbers to a finite list of levels. One can do the same finite calculation by extending a basis of $V$ to a rational basis of the span of the energies. There is no continuity requirement on $\pi$.

The operators $F,K$ are Hermitian and commute. On each nonzero block of $P$ the projection fixes $x-y$. By linearity,
$$
 x-\pi(x)=y-\pi(y).
$$
Thus $[F,P]=0$. On the zero blocks there is nothing to check. The [splitting theorem](../../explainer/index.html#proof/ClockNetwork.RankCost.split) produces full spectral bands for $K$, including any levels merged by the projection. All their energies now lie in $V$.

We still require conservation of **the original $H$**. The reader below respects $F$ separately and compensates changes in $K$ with the reference.

**Files** [ClockRankCostDiagonal.lean](ClockRankCostDiagonal.lean) · [ClockRankCostCommutant.lean](ClockRankCostCommutant.lean) · [ClockRankCostSplit.lean](ClockRankCostSplit.lean)

## 268. Count energies after the split

Write the distinct energies of $K$ as $E_i$. Choose a rational basis of $V$. On each axis divide the basis vector by a common denominator of that column. There are [integers](../../explainer/index.html#proof/ClockNetwork.RankCost.integral) $a_{ij}$ and real steps $u_j$ with
$$
 E_i=\sum_{j=1}^r a_{ij}u_j,\qquad w=\sum_{i,j}|a_{ij}| .
$$

Start with a length $n$ ladder for each distinct level of $K$. Label the resulting product basis by tuples $k$ with $0\le k_i<n$. Its energy, up to a [common centering constant](../../explainer/index.html#proof/ClockNetwork.RankCost.decode), is
$$
 \sum_i E_i k_i=\sum_j u_j z_j,\qquad z_j=\sum_i a_{ij}k_i .
$$
Each integer $z_j$ lies between $-wn$ and $wn$. So there are [at most](../../explainer/index.html#proof/ClockNetwork.RankCost.number) $(2wn+1)^r$ distinct energies, even if many more tuples. We only use that equal coordinate vectors give equal energy. The count needs no assumption that every point of the box occurs.

### What compression keeps

At each occupied energy take the component of the product reference vector there. Associate **one** basis vector of the smaller reference to its normalized direction. Assign it the same energy and the norm of that component as amplitude. The resulting [isometry](../../explainer/index.html#proof/ClockNetwork.Compressed.isometry) maps the smaller state to the original state and [intertwines the two reference Hamiltonians](../../explainer/index.html#proof/ClockNetwork.Compressed.transfer). Pulling back the joint effect through this isometry preserves positivity, the upper bound by identity, conservation and every input probability. See the [compression argument](../../explainer/index.html#emergence/197). The large product is used to define the smaller device.

**Files** [ClockRankCostIntegral.lean](ClockRankCostIntegral.lean) · [ClockRankCostBox.lean](ClockRankCostBox.lean) · [ClockRankCostCount.lean](ClockRankCostCount.lean)

## 269. Build a conserving test at the claimed dimension

On each ladder use normalized amplitudes proportional to $(k+1)(n-k)$ for $0\le k<n$ and zero beyond the ends. A [one-step shift](../../explainer/index.html#emergence/179) has overlap $1-5/((n+1)^2+1)$. Conditional on band $i$, advance that coordinate by one in the auxiliary space used to define the test. Distinct bands shift two different factors in their overlap, giving
$$
 R=\left(1-\frac{5}{(n+1)^2+1}\right)^2 .
$$
Equal bands retain overlap one, including coherences within degenerate bands.

Write $\Delta_K(P)=\sum_i B_i P B_i$ for pinching in the $K$ bands. Use the [corrected effect](../../explainer/index.html#emergence/193)
$$
 M=\frac{P+(1-R)(I-\Delta_K(P))}{2-R}.
$$
This convex combination respects $F$. The shifted overlap selects pairs of equal combined energy, so the pulled-back joint effect commutes with total energy. The diagonal blocks of $M$ stay fixed and its off-diagonal blocks shrink by $R$. The [effective system effect](../../explainer/index.html#proof/ClockNetwork.RankCost.implementation) is therefore
$$
 E=\frac{R P+(1-R) I}{2-R} .
$$
Its error is at most $(1-R)/(2-R)\le 10/(n+1)^2$. The same guarantee holds [after compression](../../explainer/index.html#proof/ClockNetwork.RankCost.build).

Choose $n=\lfloor\sqrt{10/\varepsilon}\rfloor$. The endpoint $n+1$ ensures the tolerance is met. Using $n\sqrt{\varepsilon}\le\sqrt{10}$ gives the [upper bound](../../explainer/index.html#proof/ClockNetwork.RankCost.upper)
$$
 D(\sqrt{\varepsilon})^r\le [(2w+1)\sqrt{10}]^r .
$$
The product ladder avoids estimating the overlap for a long multistep translation. The price is a potentially loose constant.

**Files** [ClockRankCostApparatus.lean](ClockRankCostApparatus.lean) · [ClockRankCostUpper.lean](ClockRankCostUpper.lean)

## 270. When one dimension suffices

The [zero-rank test](../../explainer/index.html#proof/ClockNetwork.RankCost.commuting) is
$$
 r=0\quad\Longleftrightarrow\quad [H,P]=0 .
$$
Indeed the $x,y$ block of the commutator is $(x-y)\Pi_xP\Pi_y$. Within one energy level every projection is allowed. A complicated measurement inside a degenerate eigenspace can therefore have zero visible rank.

With commuting $H,P$, measure $P$ directly with a [one-dimensional reference](../../explainer/index.html#proof/ClockNetwork.RankCost.unit_cost), even at zero error. Normalization rules out dimension zero. Conversely, a single nonzero visible gap would force exact invariance of a finite energy distribution under a nonzero translation. This proves [the exact criterion](../../explainer/index.html#proof/ClockNetwork.RankCost.perfect_iff) for a finite perfect reader.

### Why the inputs matter

If the system input $\rho$ is promised to commute with $H$, then $\operatorname{tr}(\rho P)=\operatorname{tr}(\rho\Delta_H(P))$. This follows by expanding $\rho$ into its full spectral blocks. The pinched effect commutes with $H$. It can reproduce those probabilities with no extra timing resource. Universal calibration allows coherent inputs too. The distinction is essential for clocks prepared in stationary states.

**Files** [ClockRankCostZero.lean](ClockRankCostZero.lean) · [ClockRankCostTrivial.lean](ClockRankCostTrivial.lean)

## 271. The completion light has exactly eighteen visible directions

The earlier [arithmetic proof](../../explainer/index.html#emergence/208) supplied 18 independent transitions and a matching upper construction for the completion light. The [general result](../../explainer/index.html#emergence/265) now identifies the rational dimension of **all** its visible gaps, even those never used as witnesses.

For the finite clock model assume two normalized sources, at least two ticks, the stipulated pair of energy eigenvectors of the Hermitian generator, and a nonzero coupling $a$. For smaller and smaller $\varepsilon$ the same least dimension obeys both
$$
 D_*(\varepsilon)=\Theta(\varepsilon^{-9}),\qquad
 D_*(\varepsilon)=\Theta(\varepsilon^{-r/2}) .
$$
The exponent is [unique](../../explainer/index.html#proof/ClockNetwork.RankCost.unique). Otherwise the quotient of the two powers tends to zero or infinity, contradicting their positive two-sided bounds. Lean proves [$r=18$](../../explainer/index.html#proof/ClockNetwork.RankCost.eighteen) and [retains the explicit transitions](../../explainer/index.html#proof/ClockNetwork.RankCost.complete). No assumption that these are the only visible transitions enters the comparison.

In units of qubits, rounding up $\log_2 D_*$ changes it by less than one. The leading cost is $9\log_2(1/\varepsilon)+O(1)$. This counts storage when one may choose the reference spectrum. It does not determine energy, duration, preparation cost or hardware geometry. It also does not show that a clock produces time.

**Files** [ClockRankCostUnique.lean](ClockRankCostUnique.lean) · [ClockRankCostClock.lean](ClockRankCostClock.lean)

## 272. An explicit reader with invisible and repeated energies

The [working example](../../explainer/index.html#time?lab=rank) uses the first $r$ steps from $1,\sqrt2,\sqrt3$ and another, $\sqrt5$, that the measurement never couples across. In one sector take zero twice, the $r$ single steps and twice the first step. In the second sector repeat zero and the first step with $\sqrt5$ added. Project onto one complex vector with all coordinates nonzero in each sector. Thus the full gap rank is $r+1$ and the visible rank is $r$. Integer coordinates use the rational independence of these square roots.

The first coordinate of the reference is $k_1+2k_{r+1}$. Its possible values fill $0,\ldots,3(n-1)$ when $n\ge2$. The other $r-1$ coordinates range independently over $n$ values. The zero ladder changes amplitudes but adds no energy. Hence this construction uses
$$
 D=(3n-2)n^{r-1}
$$
dimensions after compression, starting from $n^{r+2}$ product tuples. For $r=n=3$ that is 63 instead of 243.

The script constructs the joint matrix for $n=2,3$ and $r=1,2,3$. It tests exact equality of energy coordinates on each nonzero entry. It numerically checks the isometry, positivity of both outcomes, the induced effect and its worst error. It also checks a degenerate commuting example. These are finite examples of the upper construction. Optimality of their finite dimensions is open.

**Files** [check_clock_rank.py](check_clock_rank.py)

## 273. Can just two inputs demand the full reference?

Yes. Take a Hermitian $H$ and a sharp binary question $P$ with [positive visible rank](../../explainer/index.html#emergence/265) $r$. There are **two fixed orthogonal density matrices** $\rho_0,\rho_1$ for which the following discrimination game has the same exponent as measuring $P$ on every input.

1. Draw a bit $b$ from known, fixed positive probabilities $q_0,q_1$. Supply only $\rho_b$ to the reader.
2. A reader may use any finite independent reference, any energy spectrum and a joint binary effect conserving total energy. It may choose the whole apparatus by a finite independent lottery. Each branch may have a different reference size.
3. Record every guess. Charge the expected reference dimension $\mathbb E[D]$. Write $e$ for the unconditional chance of guessing wrong.

For every such strategy,
$$
 e>0,\qquad \mathbb E[D](\sqrt e)^r\ge c_q>0.
$$
Conversely, for $0<\varepsilon\le1/2$ one finite reader achieves $e\le\varepsilon$ and $D(\sqrt\varepsilon)^r\le C$ simultaneously for all priors. The two matrices are chosen **before** the accuracy, lottery and priors. Both claims are in [the general theorem](../../explainer/index.html#proof/ClockNetwork.BinaryStates.every_rank). The unrestricted question $P$ [itself distinguishes them perfectly](../../explainer/index.html#proof/ClockNetwork.BinaryStates.ideal).

This turns a many-input calibration requirement into a particular binary discrimination task. It is an existence result. Other orthogonal pairs can be easy to read. A density matrix may be pure in a small system. The [clock example](../../explainer/index.html#time?lab=states) uses two mixtures. The [physical construction](../../explainer/index.html#emergence/282) proves strict mixedness for both.

**Files** [ClockBinaryStatesPair.lean](ClockBinaryStatesPair.lean)

## 274. Hide the preparation ticket

Choose $r$ independent visible transitions, then draw a transition and one of its two endpoint eigenvectors $u$ uniformly. With $P_1=P$ and $P_0=I-P$ form one [ticket](../../explainer/index.html#emergence/221) for each label $b$. Its weight and input are
$$
 w_t=\frac{\|P_bu\|^2}{2r\|u\|^2},\qquad
 \psi_t=\frac{P_bu}{\|P_bu\|}.
$$
Skip a zero-weight ticket. There are at most $4r$ possible preparations. The list need not be minimal.

Let $p_b=\sum_{t:b_t=b}w_t$. These [priors sum to one](../../explainer/index.html#proof/ClockNetwork.BinaryStates.priors). Both are [strictly positive](../../explainer/index.html#proof/ClockNetwork.BinaryStates.prior_pos). For a nonzero gap, the endpoints $u,v$ are orthogonal while $\langle u|P|v\rangle\ne0$. If either $Pv=0$ or $Pv=v$, that matrix element would vanish. Both projected pieces of $v$ therefore occur.

Forget the transition and endpoint. Conditional on $b$, send
$$
 \rho_b=\sum_{t:b_t=b}\frac{w_t}{p_b}|\psi_t\rangle\langle\psi_t| .
$$
Lean checks [positive semidefiniteness and trace one](../../explainer/index.html#proof/ClockNetwork.BinaryStates.density) for the complex matrices, including the zero-weight convention. Only the system goes to the reader. No extra register reveals how it was prepared.

**Files** [ClockBinaryStatesMatrix.lean](ClockBinaryStatesMatrix.lean) · [ClockBinaryStatesPriors.lean](ClockBinaryStatesPriors.lean) · [ClockBinaryStatesPool.lean](ClockBinaryStatesPool.lean)

## 275. Orthogonal states and exactly the same score

Every active ticket for bit $b$ is in the corresponding eigenspace of $P$. Consequently
$$
 P\rho_0=0,\quad P\rho_1=\rho_1,\quad \rho_0\rho_1=0.
$$
The [support equations](../../explainer/index.html#proof/ClockNetwork.BinaryStates.supported) and [zero product](../../explainer/index.html#proof/ClockNetwork.BinaryStates.disjoint) concern the entire matrices.

Given reference vector $a$ and joint yes effect $T$, the system effect is $E=V_a^\dagger T V_a$, with $V_a u=u\otimes a$. Lean checks this is a [valid effect](../../explainer/index.html#proof/ClockNetwork.BinaryStates.valid) and [recovers the reader's probability](../../explainer/index.html#proof/ClockNetwork.BinaryStates.recover). Let $f(\rho)=\operatorname{tr}(E\rho)$, or its average over an independent lottery. The Bayes error with the ticket priors is
$$
 e_p=p_0 f(\rho_0)+p_1(1-f(\rho_1)).
$$
Insert the two mixtures and distribute the trace. Each ticket reappears with weight $p_b(w_t/p_b)=w_t$. Thus $e_p$ is exactly the sum of the weighted wrong answers. This is an equality for [each reader](../../explainer/index.html#proof/ClockNetwork.BinaryStates.single) and [each lottery](../../explainer/index.html#proof/ClockNetwork.BinaryStates.identical), before optimizing anything.

It matters that the lottery and the supplied reference are independent of the hidden preparation. A side channel carrying the label could answer for free.

**Files** [ClockBinaryStatesSupport.lean](ClockBinaryStatesSupport.lean) · [ClockBinaryStatesBorn.lean](ClockBinaryStatesBorn.lean) · [ClockBinaryStatesLottery.lean](ClockBinaryStatesLottery.lean) · [ClockBinaryStatesEquality.lean](ClockBinaryStatesEquality.lean)

## 276. Why an occasional large reference cannot change the exponent

For one reader let $e_j$ be the mean loss conditional on transition $j$. From [the energy displacement](../../explainer/index.html#emergence/222) and the [product bound](../../explainer/index.html#emergence/223), with $b_j$ from [the rank proof](../../explainer/index.html#emergence/266), we have
$$
 c=\prod_j b_j^{-1}\le D\prod_j\sqrt{e_j}.
$$
The squared product is at most the $r$th power of the arithmetic mean of the $e_j$. Taking the [nonnegative root](../../explainer/index.html#proof/ClockNetwork.BinaryStates.flat) yields $c\le D(\sqrt{e_p})^r$, with no parity restriction.

For a lottery write $D_i,e_i$ for branch dimension and branch error. Apply [the product averaging argument](../../explainer/index.html#emergence/226) to $D_i$ and $r$ copies of $\sqrt{e_i}$. Then use [Cauchy–Schwarz](../../explainer/index.html#proof/ClockNetwork.BinaryStates.root_average).
$$
 \begin{aligned}
 c&\le \mathbb E[D]\big(\mathbb E[\sqrt{e_i}]\big)^r\\
  &\le \mathbb E[D](\sqrt{e_p})^r .
 \end{aligned}
$$
This [expected cost theorem](../../explainer/index.html#proof/ClockNetwork.BinaryStates.expected) charges only the probability-weighted mean dimension. It also [rules out zero error](../../explainer/index.html#proof/ClockNetwork.BinaryStates.no_perfect) for a finite lottery. The proof does not assume that all branches have the same error or that their dimensions and errors are uncorrelated.

**Files** [ClockBinaryStatesRoots.lean](ClockBinaryStatesRoots.lean) · [ClockBinaryStatesExpected.lean](ClockBinaryStatesExpected.lean)

## 277. Equal priors and every other fixed positive choice

Keep the matrices fixed. Write $m_0=f(\rho_0)$ for the false positive probability and $m_1=1-f(\rho_1)$ for the false negative probability. Both are [nonnegative](../../explainer/index.html#proof/ClockNetwork.BinaryStates.miss_nn). Changing the priors to $q_0,q_1>0$ gives $e_q=q_0m_0+q_1m_1$.

With $s=\min(q_0,q_1)$ the [comparison](../../explainer/index.html#proof/ClockNetwork.BinaryStates.compare) is
$$
 e_q\ge s(m_0+m_1)\ge s e_p .
$$
Thus the same lower bound holds with [constant](../../explainer/index.html#proof/ClockNetwork.BinaryStates.necessary) $c_q=c(\sqrt s)^r$. An [unbiased coin](../../explainer/index.html#proof/ClockNetwork.BinaryStates.fair) costs at most a factor $2^{r/2}$ in this bound. If a prior can tend to zero with the tolerance there need be no uniform positive constant. With a sufficiently rare class, always guessing the other one suffices.

For the upper bound take the [calibrated reader](../../explainer/index.html#emergence/269). Every positive-weight ticket has a definite label under $P$. Its error is at most $\varepsilon$. Taking the [conditional average](../../explainer/index.html#proof/ClockNetwork.BinaryStates.miss_le) shows that each $m_b\le\varepsilon$ and hence $e_q\le\varepsilon$ for **every** prior. This proves [matching upper and lower orders](../../explainer/index.html#proof/ClockNetwork.BinaryStates.rate) for one pair of inputs.

**Files** [ClockBinaryStatesConditional.lean](ClockBinaryStatesConditional.lean) · [ClockBinaryStatesPriorsChange.lean](ClockBinaryStatesPriorsChange.lean) · [ClockBinaryStatesRate.lean](ClockBinaryStatesRate.lean)

## 278. The clock gives a two-state ninth-power test

Under the [same physical hypotheses](../../explainer/index.html#emergence/271), use the [18 explicit gaps](../../explainer/index.html#emergence/206) multiplied by the coupling. The choices of transition, endpoint and label give $18\times2\times2=72$ ticket slots. Pool by label once. There are only two possible system density matrices, held fixed as the reader changes.

For every fixed positive prior, including equal probabilities, the [clock theorem](../../explainer/index.html#proof/ClockNetwork.BinaryStates.clock) gives
$$
 \mathbb E[D]\Pr(\mathrm{wrong})^9\ge c_q>0 .
$$
The [even-power step](../../explainer/index.html#proof/ClockNetwork.BinaryStates.even_power) uses $(\sqrt x)^{18}=x^9$ for nonnegative errors. The matching upper construction uses a single apparatus for each tolerance. In particular, the leading nine in the logarithmic dimension cost already appears when the reader only has to tell this pair apart.

### Which resources are given?

The experiment supplies the two inputs, including their energy coherence. The proof charges the independent reference at readout. It makes no claim about what it costs to prepare these states or that 72 is a smallest decomposition. If **both** orthogonal states commuted with $H$, their support projectors would commute with it too and distinguish them perfectly. The lower bound therefore requires access to inputs beyond the [stationary promise](../../explainer/index.html#emergence/227).

A stringent readout requirement can reveal a cost hidden by stationary data. Whether a clock within a closed system supplies all resources for such interventions is a separate physical question.

**Files** [ClockBinaryStatesClock.lean](ClockBinaryStatesClock.lean)

## 279. See the difference between dimension and a good reference

The [interactive comparison](../../explainer/index.html#time?lab=states) builds on [the six-block calculation](../../explainer/index.html#emergence/225). In a direct sum of the six five-word blocks the two density matrices have numerical ranks 20 and 6, and priors about 0.83595 and 0.16405. Their product vanishes. Neither input commutes with the system energy. This is a numerical realization of the reduced blocks. The Lean theorem above addresses the full physical system.

Fix the reference spectrum and vector. Write $\sigma_b$ for the joint input including that reference. A conserving effect can only use the blocks at equal total energy. In each such block project onto the positive eigenvectors of
$$
 q_1\sigma_1-q_0\sigma_0 .
$$
Diagonalizing this difference makes the optimization immediate. Each diagonal entry of a yes effect lies between zero and one, so take one on positive eigenvalues and zero on negative ones. The script checks the resulting error against the eigenvalue formula. It retains coherences inside repeated energies.

Three devices use a single energy, a coherent pair separated by the first selected gap, or a uniform-amplitude superposition on zero and all 18 reversed gaps. The latter two use phases $\exp(i j^2)$ at index $j$. With ticket priors their errors are about 13.90%, 12.88% and 13.24%. Spreading weight over more energies need not improve a **chosen** reference. A larger space can always embed a smaller reader.

The script also uses equal priors. It checks the two conditional losses against the 72 individual preparations in 202 finite lotteries, including those mixing all three sizes. Diagonalization and grouping of numerical energies use tolerances. Only the analytic proofs establish the asymptotic rates.

**Files** [check_clock_states.py](check_clock_states.py)

## 280. Are both clock states genuinely mixed?

Yes. Being given a random preparation does not itself imply that a state is mixed. Every ticket in a class could represent the same ray. We can strengthen the [two-state clock theorem](../../explainer/index.html#emergence/278) to exclude this possibility in both classes at once.

For a fixed label write $s_i$ for the normalized conditional weights. Expanding the trace gives [the purity formula](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.expansion)
$$
 \operatorname{tr}(\rho^2)
 =\sum_{i,j}s_i s_j|\langle\psi_i|\psi_j\rangle|^2 .
$$
Each active overlap has square at most one. If any two positive-weight tickets have orthogonal inputs, at least one inequality is strict and the [purity is below one](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.strict). In particular, $\rho$ [cannot be a pure state](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.not_ray).

It suffices to find two visible transitions whose second endpoints $v,w$ obey
$$
 \langle v|w\rangle=0,\qquad \langle Pv|Pw\rangle=0.
$$
Then their complementary pieces are also orthogonal. Visibility at nonzero gaps gives positive conditional weight for **each** label at both endpoints. The [same two indices](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.both) therefore certify strict mixedness twice.

**Files** [ClockBinaryPurityTrace.lean](ClockBinaryPurityTrace.lean) · [ClockBinaryPurityStrict.lean](ClockBinaryPurityStrict.lean) · [ClockBinaryPurityTickets.lean](ClockBinaryPurityTickets.lean)

## 281. Choose orthogonal pointers without changing the gaps

The clock already contains a pointer. Use the initialized reading zero and the shifted reading one. These vectors exist for $d\ge2$, are orthogonal, and have the same free energy. The initialization test has value zero on the first and one on the second.

In each row of the lifted clock, the two pointers undergo the same controlled isometry. The scalar factor multiplying that row may differ. The [inner product stays zero](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.mode_dot) even for different flag profiles. Selecting just the completed rows [preserves that zero](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.lit_dot). Since the row transports commute with the free generator, each mode [keeps the same free energy](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.definite).

The first transition uses the zero initialization penalty and the fourth uses the unit penalty in the [ordered list](../../explainer/index.html#emergence/206). [Build their endpoint vectors](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.two) with these pointers. Both modes use the same two normalized sources. The free term cancels in each energy difference, leaving the prescribed scaled gap.

**Files** [ClockBinaryPurityModes.lean](ClockBinaryPurityModes.lean) · [ClockBinaryPurityEnergy.lean](ClockBinaryPurityEnergy.lean) · [ClockBinaryPurityChosen.lean](ClockBinaryPurityChosen.lean)

## 282. Two genuinely mixed states with the ninth-power cost

Replace the first and fourth witnesses in the [clock construction](../../explainer/index.html#emergence/278) by the two just selected. Their [gaps are unchanged](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.chosen_links), so the full list remains rationally independent. The ticket law uses the same 72 slots and no extra system.

The [strengthened Lean theorem](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.clock) gives the following conclusions for one and the same choice of witnesses.

* Both states are positive semidefinite, have trace one and satisfy $\operatorname{tr}(\rho_b^2)<1$.
* Their supports are orthogonal. The original ticket score equals the Bayes error at the ticket priors for every allowed reader and independent lottery.
* For every fixed positive prior the expected reference dimension costs order $\varepsilon^{-9}$. One reader at each tolerance gives the matching upper bound for every prior.

This proves strict mixedness for the full clock family. The ranks 20 and 6 in [the numerical example](../../explainer/index.html#emergence/279) describe that particular direct sum. The proof needs no claim that those exact ranks persist for every choice of witnesses.

**Files** [ClockBinaryPurityClock.lean](ClockBinaryPurityClock.lean)

## 283. How many messages fit in one program?

Suppose a sender chooses one of $N$ equally likely messages and supplies a single quantum register of dimension $D$. The decoder knows the codebook. It can use an arbitrary fixed apparatus. How much does it have to learn to force $D$ to grow linearly in $N$?

**Half the guesses suffice.** Let $\sigma_i$ be density matrices for the messages and let $F_j$ be the positive effects of one decoder, with $\sum_j F_j\le I$. For each message $i$ specify a set $B_i$ of successful outcomes. The sets must be disjoint. Failure to guess is allowed and counts as a miss.

[Write](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.rays) both positive matrices as sums of unnormalized rays. The trace of a product of two rays is the squared modulus of an overlap. Applying Cauchy–Schwarz and summing gives
$$
0\le\operatorname{tr}(F_j\sigma_i)
\le\operatorname{tr}(F_j)\operatorname{tr}(\sigma_i)
=\operatorname{tr}(F_j).
$$
This [step](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.distinguish) works even if the program states are mixed and the effects fail to commute with them. Sum over the success regions. Each $F_j$ is used at most once, so the [sum of the success probabilities](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.Test.bound) is at most $\operatorname{tr} I = D$. A uniform success probability of at least $a$ therefore [forces](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.Test.count) $Na\le D$.

The receiver may absorb a fixed ancillary system and any processing into the decoder. A second register correlated with the message, or pre-shared entanglement, would require a different model. We will apply this test to [an approximation problem](../../explainer/index.html#literature/4) for a continuous set of gates.

**Files** [ClockProgramTrace.lean](ClockProgramTrace.lean) · [ClockProgramSuccess.lean](ClockProgramSuccess.lean)

## 284. Turn mean squared error into a finite decoding test

Rescale a fixed coordinate box of a $\nu$-parameter family to the unit cube. This changes the constants. Suppose an ideal estimator using $m$ queries has mean squared Euclidean error at most $C/m^2$ at every point. Take $K>0$ with $K^2\ge16C$. Put
$$
\delta=K/m,\qquad n=\lfloor m/K\rfloor .
$$
Use all grid points $x_i=\delta i$ with each index between zero and $n$ inclusive. They [fit](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.inside) in the cube and there are $(n+1)^\nu$ messages. Declare success when every coordinate of the estimate differs from the true coordinate by strictly less than $\delta/2$. The [open boxes](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.separate) are disjoint. Ties on a boundary can be discarded.

A [miss](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.missed) costs at least $(\delta/2)^2$ in squared Euclidean distance. The [finite Markov bound](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.markov) gives
$$
\Pr(\mathrm{miss})\le \frac{4C}{K^2}\le\frac14.
$$
Now suppose one common decoder on the program has success probability for each box bounded below by the ideal success probability minus $4\sqrt{2}\,m\sqrt\eta$. Choose the query count to make that loss at most $1/4$. The [actual probability](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.Estimates.success) of decoding each message is at least one half. The [message count](../../explainer/index.html#emergence/283) gives
$$
D\ge \tfrac12(n+1)^\nu \ge \tfrac12(m/K)^\nu.
$$
Only the ideal estimator needed the small mean squared error. The simulated one can make large errors on a constant fraction of trials. This is why a fixed simulation error at the chosen query count is enough.

**Files** [ClockProgramGrid.lean](ClockProgramGrid.lean) · [ClockProgramMarkov.lean](ClockProgramMarkov.lean) · [ClockProgramEstimates.lean](ClockProgramEstimates.lean)

## 285. A sharp dimension bound conditional on two estimates

Fix a parameter count $\nu$, a first valid query count $t$ and a mean squared error constant $C$. The Lean hypothesis `Available` requires a finite estimator and one common decoder as in the [grid test](../../explainer/index.html#emergence/284) for every positive integer $m\ge t$. Their outcomes, probabilities and effects can depend on $m$. The constants must work uniformly across the processors being compared.

**Finite theorem.** [There exist](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.sharp) positive $c,\eta_0$ such that for every such program in dimension $D$ with $0<\eta\le\eta_0$,
$$
D(\sqrt\eta)^\nu\ge c .
$$
For positive $\nu$ a [finite perfect program](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.no_exact) is impossible under the same hypotheses. Setting $\eta=0$ would let arbitrarily many queries pass the same success test.

Here is one choice of constants. Use $K=4\sqrt C+1$ for nonnegative $C$, take $\sqrt\eta\le 1/(32(t+2))$ and [round down](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.queries) to $m=\lfloor 1/(32\sqrt\eta)\rfloor$. Then
$$
1/64\le m\sqrt\eta\le1/32 .
$$
The upper inequality makes the error in an event at most $1/4$. The lower one preserves enough grid points to give [the constant](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.Estimates.dimension) $c=(64K)^{-\nu}/2$. This works for odd as well as even dimensions of the parameter space.

**What is external.** [Lemmas S16 and S17](../../explainer/index.html#literature/4) supply a finite estimate on a fixed patch and a parameter-independent simulator for the stated smooth families. The simulator, query input, measurement and fixed work space compose to a measurement on the program. A full diamond bound controls each of its event probabilities. These channel facts and the published lemmas are steps in the mathematical application. The formal proof begins with `Estimates` and checks the entire counting and limiting argument. In particular, the logarithmic correction in the published lower bound is unnecessary **given these two estimates**. Independent review of the comparison is pending.

The [conserving-reader proof](../../explainer/index.html#emergence/269) uses direct energy displacements and no programming result. Its [fixed two-state version](../../explainer/index.html#emergence/278) requires a reader to perform well only on that pair, which does not by itself give a good approximation to a full reflection.

**Files** [ClockProgramSize.lean](ClockProgramSize.lean) · [ClockProgramSharp.lean](ClockProgramSharp.lean)

## 286. Can mixing the reference save space?

**No.** Keep the system and the reference independent. A reader may use a density matrix $\sigma$ of any finite rank with an arbitrary Hermitian energy operator $K$. On input $\rho$ its yes probability is
$$
\operatorname{tr}\!\left[T(\rho\otimes\sigma)\right],
\quad 0\le T\le I ,
$$
where $T$ commutes with $H\otimes I+I\otimes K$. The readout keeps only the classical outcome. No condition is imposed on the final state of the apparatus.

The [canonical reader](../../explainer/index.html#proof/ClockNetwork.MixedReference.canonical) uses **one pure amplitude for each distinct occupied energy**. With $\Pi_e$ the full energy projector, put
$$
p_e=\operatorname{tr}(\Pi_e\sigma),\qquad
|q\rangle=\sum_{e:p_e>0}\sqrt{p_e}\,|e\rangle .
$$
Its new Hamiltonian is diagonal in this basis with energies $e$. For every allowed joint effect there is an adjusted conserving effect on the smaller space. All input probabilities agree, including on mixed inputs. This is a **one-way simulation**. A mixed reference with the same probabilities can have less coherence than $q$. See the [two-level example](../../explainer/index.html#emergence/290).

This reduction has a close precedent in the [battery calculation around Eq. (54)](../../explainer/index.html#literature/2). Here it is formalized for arbitrary finite system spectra and any degeneracies. It makes the cost convention in the [rank theorem](../../explainer/index.html#emergence/265) explicit.

**Files** [ClockMixedReferenceProduct.lean](ClockMixedReferenceProduct.lean) · [ClockMixedReferenceDevice.lean](ClockMixedReferenceDevice.lean)

## 287. Why purification charges no extra dimension

[Factor](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.rays) $\sigma=\sum_j |v_j\rangle\langle v_j|$, allowing nonorthogonal and unnormalized columns. Use the auxiliary vector $|r\rangle=\sum_j |j\rangle|v_j\rangle$. Give the first register zero Hamiltonian and let the effect ignore it. The [lifted test](../../explainer/index.html#proof/ClockNetwork.MixedReference.enlarged_yes) gives the original probabilities because cross terms between distinct labels vanish. This intermediate register may be large.

For each energy define $r_e=(I\otimes\Pi_e)r$. Its [squared norm](../../explainer/index.html#proof/ClockNetwork.MixedReference.mass) is exactly $p_e$. The nonzero $r_e$ are orthogonal, even if several system energies coincide and even if the reference has internal degeneracies. Let $V$ send $|e\rangle$ to $r_e/\sqrt{p_e}$. Then
$$
V^\dagger V=I,\quad Vq=r,\quad
VK_q=(I\otimes K)V .
$$
The [first identity](../../explainer/index.html#proof/ClockNetwork.MixedReference.norm) preserves positivity and the upper effect bound when the enlarged test is pulled back by $I\otimes V$. The [second](../../explainer/index.html#proof/ClockNetwork.MixedReference.recover) preserves the measured probabilities. The third, bundled with the other two in the isometry used by [the proof](../../explainer/index.html#proof/ClockNetwork.MixedReference.canonical), preserves commutation with total energy on the whole smaller space.

Only the resulting joint effect and $q$ are needed. We never charge the larger space as a physical implementation. This step uses the permission to choose an arbitrary conserving effect. It would need a new argument under gate restrictions or a repeatability condition.

**Files** [ClockMixedReferenceOccupied.lean](ClockMixedReferenceOccupied.lean) · [ClockMixedReferenceIsometry.lean](ClockMixedReferenceIsometry.lean) · [ClockMixedReferenceIdle.lean](ClockMixedReferenceIdle.lean) · [ClockMixedReferencePurify.lean](ClockMixedReferencePurify.lean) · [ClockMixedReferenceCanonical.lean](ClockMixedReferenceCanonical.lean)

## 288. Three equal minima at every feasible tolerance

Fix $H,P$. Write $D_{\mathrm p}$ for the least pure reference dimension at a given all-input tolerance. Write $D_{\mathrm m}$ for the least dimension allowing any mixed reference, and $L_{\mathrm m}$ for the least number of occupied energies allowing any mixed reference. Occupation refers to the total probability in a complete eigenspace. Every positive probability counts.

A pure reference is a density matrix. Each occupied energy uses at least one dimension. The [compression](../../explainer/index.html#emergence/287) constructs a pure reference of dimension exactly the occupied count from every admissible device. Hence
$$
D_{\mathrm p}\le L_{\mathrm m}\le D_{\mathrm m}\le D_{\mathrm p}.
$$
The proof of [equality](../../explainer/index.html#proof/ClockNetwork.MixedReference.minimum) needs only feasibility and Hermiticity of the system Hamiltonian. In particular this argument works at finite accuracy without optimizing over a closure. The pure formulation bounds the absolute probability error by $\varepsilon\|x\|^2$ for all vectors $x$. The mixed formulation bounds it by $\varepsilon$ on all trace-one positive matrices. [Normalizing vectors](../../explainer/index.html#proof/ClockNetwork.MixedReference.to_vectors) and [summing rays](../../explainer/index.html#proof/ClockNetwork.MixedReference.from_vectors) connect the two.

For a sharp binary effect the same [two bounds](../../explainer/index.html#proof/ClockNetwork.MixedReference.half) on $D_{\mathrm p}(\sqrt\varepsilon)^r$ now apply to all three costs. A [finite exact reader](../../explainer/index.html#proof/ClockNetwork.MixedReference.exact_iff) exists precisely in rank zero. In that case [all three minima are one](../../explainer/index.html#proof/ClockNetwork.MixedReference.one). The dimension here counts the reference only. A highly complex joint measurement is allowed.

**Files** [ClockMixedReferenceCount.lean](ClockMixedReferenceCount.lean) · [ClockMixedReferenceCalibration.lean](ClockMixedReferenceCalibration.lean) · [ClockMixedReferenceMinimum.lean](ClockMixedReferenceMinimum.lean)

## 289. Charge a lottery only for the energies it occupies

Allow a fixed finite lottery of mixed reference states, Hamiltonians and conserving tests. The draw is independent of the input and its hidden label. The device can know its own draw. Let $D$ be the dimension on that branch and $L$ the occupied energy count. Compress each branch, preserving its output probability on **every** density matrix. The resulting [pure lottery](../../explainer/index.html#proof/ClockNetwork.MixedReference.Lottery.reduce) has average dimension $\mathbb E[L]\le\mathbb E[D]$.

For the fixed states of [the binary exam](../../explainer/index.html#emergence/273), write $p$ for the unconditional probability of a wrong bit. Under the original priors the [Bayes error equals the ticket loss](../../explainer/index.html#proof/ClockNetwork.MixedReference.tickets) exactly. For **every fixed positive prior** and every positive visible rank $r$ the [stronger lower bound](../../explainer/index.html#proof/ClockNetwork.MixedReference.every_rank) reads
$$
0<c\le \mathbb E[L](\sqrt p)^r
\le \mathbb E[D](\sqrt p)^r .
$$
This is the product of two averages. There is no requirement that the branches have comparable error. A single calibrated reader per tolerance gives the matching upper bound even when paying for its whole dimension. The same exponent for [uniform calibration by lottery](../../explainer/index.html#proof/ClockNetwork.MixedReference.half_lottery) includes rank zero.

The [clock result](../../explainer/index.html#proof/ClockNetwork.MixedReference.clock) fixes both input matrices, each of purity less than one. Its 18 independent transitions force $\mathbb E[L]p^9\ge c$. The underlying assumptions remain at least two ticks, normalized sources, the prescribed pair of energy eigenvectors and nonzero coupling. The states carry coherence supplied by the preparation. Restrictions on preparing them would define another problem.

**Files** [ClockMixedReferenceLottery.lean](ClockMixedReferenceLottery.lean) · [ClockMixedReferenceStatistics.lean](ClockMixedReferenceStatistics.lean) · [ClockMixedReferenceRate.lean](ClockMixedReferenceRate.lean) · [ClockMixedReferenceAccuracy.lean](ClockMixedReferenceAccuracy.lean) · [ClockMixedReferenceClock.lean](ClockMixedReferenceClock.lean)

## 290. Change coherence without changing the cost

In [the two-state experiment](../../explainer/index.html#time?lab=states), choose a reference and slide **Coherence retained**. Its system Hamiltonian, input states, priors, reference spectrum and energy probabilities stay fixed. For the supplied equal-weight vector $a$ on $D$ distinct levels, the actual reference is
$$
\sigma_c=c|a\rangle\langle a|+(1-c)I/D .
$$
Here $c$ ranges from zero to one. The reader knows $c$. At each of five values the [numerical check](../../explainer/index.html#check/time/check_clock_mixed_reference) diagonalizes the weighted input difference tensored with $\sigma_c$ inside each conserved total-energy sector. It chooses the positive eigenspace for the yes decision. With the original priors and two levels, the optimal error falls from 13.90% through 13.59% at half coherence to 12.88% at full coherence. The other slider changes how often this reader is chosen. That changes the mean dimension.

### Why the simulation has a direction

Consider a smaller example. A qubit in either $|+\rangle$ or $|-\rangle$ arrives with equal probabilities. The reference and qubit have the same two energies, zero and one. Use $a=|+\rangle$. After keeping only equal total energies the state difference vanishes at energies zero and two. On the basis $|01\rangle,|10\rangle$ of the middle sector the surviving block is
$$
\begin{pmatrix}0&c/2\\ c/2&0\end{pmatrix}.
$$
The sum of its positive eigenvalues is $c/2$. The equal-prior success probability is $1/2+c/4$. At $c=0$ a stationary reference gives no advantage. At $c=1$ the pure reference succeeds on three trials out of four. Both occupy the same energies with equal probabilities. This calculation is a direct two-level instance of the [battery discrimination problem](../../explainer/index.html#literature/2).

The program also tests [compression](../../explainer/index.html#emergence/287) on a seven-dimensional mixed reference with four distinct energies and three occupied. It compares the entire induced effect for 25 complex conserving measurements and repeats after rotating the auxiliary basis. These finite tests check the implementation. The general equality of costs comes from [the proof](../../explainer/index.html#emergence/288).

**Files** [check_clock_mixed_reference.py](check_clock_mixed_reference.py)

## 291. What must a probabilistic phase cloner discard?

There are two ways to get the [same fidelity curve](../../explainer/index.html#literature/6). In the [stationary clock experiment](../../explainer/index.html#emergence/105) **all** trials count. A probabilistic cloner instead flags some attempts as successful. Its fidelities are ratios of phase averages on that branch. Matching the two scores leaves a third question open. **At the best joint fidelity, how often can cloning succeed?**

Use one copy of $|\theta\rangle=d^{-1/2}\sum_j e^{ij\theta}|j\rangle$, with uniform phase, and two requested output copies. Denote first-output fidelity by $S$, joint fidelity by $T$ and average probability of success by $p$. Fix the minimum $S$, maximize $T$, then maximize $p$ among the optimizers. Equivalently one may ask for a guaranteed success probability over phases here, since the achieving operation has phase-independent success.

For six levels at $S\ge0.99$, the joint optimum lies between $0.30946712$ and $0.30946713$. Achieving it requires discarding at least about **1.18% of the attempts**. The optimal success rate is in $[0.9881923858,0.9881923859]$. Without a constraint on $S$ the best joint fidelity is $3/4$ and attaining it allows success on only $9/11$ of the attempts at most.

Lean checks the [finite optimization](../../explainer/index.html#proof/ClockNetwork.Cloning.Ensemble.best), the [reduction from arbitrary successful operations](../../explainer/index.html#emergence/296) and the [shared optimum for every threshold](../../explainer/index.html#emergence/299). A [numerical comparison](../../explainer/index.html#emergence/295) provides an independent check. The earlier [stationary theorem](../../explainer/index.html#proof/ClockNetwork.Witness.best_exists) stands independently. None of the cloning failure probabilities is a loss rate for the stationary clocks.

**Files** [ClockCloningRows.lean](ClockCloningRows.lean)

## 292. Rows of amplitudes and the sharp supporting line

Let $i$ be the input energy index and $j,k$ the two output indices, from zero to $d-1$. Successful Kraus amplitudes with different shifts $\ell=j+k-i$ contribute incoherently to the uniform phase averages. Separate each shift and each Kraus label. Use a residue $q=i-j\bmod d$ for a row. Then $k=q+\ell\bmod d$. For a fixed row, only one ordinary difference is possible. The allowed inputs either wrap around $i<q$ or stay in $i\ge q$, so there are at most $m_q=\max(q,d-q)$ of them.

For one such array $z_{qi}$ put $R_q=\sum_i z_{qi}$. Its squared norm is $N=\sum_{qi}|z_{qi}|^2$. Its two score numerators are
$$
 A=\sum_q |R_q|^2,\qquad B=\left|\sum_q R_q\right|^2.
$$
Sum these three quantities across all arrays to get $N_*,A_*,B_*$. The probability of success is $p=N_*/d$. The two conditional fidelities are
$$
S=\frac{A_*}{dN_*},\qquad T=\frac{B_*}{d^2N_*}.
$$
We require $N_*>0$. Each input level $i$ has a load $\sum_q|z_{qi}|^2$ per array. Its total load cannot exceed one because the successful operation is trace-nonincreasing.

Use the same parameter $a\ge0$ as the [clock frontier](../../explainer/index.html#emergence/105). Write $b_q=(1+a)d/m_q-a>0$ and $P=\sum_q1/b_q$. Padding a shorter row with zeros gives
$$
\sum_i|z_{qi}|^2\ge |R_q|^2/m_q .
$$
The [exact remainder](../../explainer/index.html#proof/ClockNetwork.Cloning.Piece.squares) is the sum of squared deviations from $R_q/m_q$, including the padding. Consequently $\sum_q b_q|R_q|^2\le d(1+a)N-aA$. Completing another [sum of squares](../../explainer/index.html#proof/ClockNetwork.Cloning.Piece.gap) about $R_q=(\sum_j R_j)/(P b_q)$ gives
$$
 B\le P\,[d(1+a)N-aA] .
$$
Sum and normalize. This is [the same supporting line](../../explainer/index.html#proof/ClockNetwork.Cloning.Ensemble.frontier) $T\le(P/d)[1+a(1-S)]$. To attain the joint optimum at $S\ge S(a)$, each nonzero array must attain equality. Every row has [maximal length](../../explainer/index.html#proof/ClockNetwork.Cloning.Piece.maximal) and its nonzero entries have the [same prescribed shape](../../explainer/index.html#proof/ClockNetwork.Cloning.Piece.rigid) $z_{qi}=c\,w_q$ with one complex scalar per array and
$$
w_q=1/(m_q b_q)=1/[d+a(d-m_q)] .
$$

**Files** [ClockCloningSquares.lean](ClockCloningSquares.lean) · [ClockCloningSupport.lean](ClockCloningSupport.lean) · [ClockCloningRigidity.lean](ClockCloningRigidity.lean)

## 293. The two central inputs set the acceptance budget

To reach the bound each nonzero array has a [fixed shape](../../explainer/index.html#emergence/292). Its total squared amplitude is $|c|^2 V$. Compare this with the sum of its loads on the two middle inputs $h=\lfloor(d-1)/2\rfloor$ and $g=\lfloor d/2\rfloor$. When they coincide, count that input twice.

Every maximal group contains both middle indices except when $2q=d$, where it contains exactly one. Thus the two loads [sum to](../../explainer/index.html#proof/ClockNetwork.Cloning.Piece.central_load) $|c|^2 W$, with
$$
 V=\sum_q m_q w_q^2,\qquad W=\sum_q n_q w_q^2 ,
$$
where $n_q=1$ on a tie and $n_q=2$ otherwise. The two central levels can carry at most two units of load across all arrays. Their [fixed ratio](../../explainer/index.html#proof/ClockNetwork.Cloning.Piece.ratio) therefore gives the exact upper bound
$$
 p_{\max}(a)=\frac{2V}{d W}.
$$

### Attaining the bound

Use two successful Kraus operators. In the first, fill the larger side of every row, choosing the nonwrapping side on a tie. In the second, take the wrapping side on a tie. In both cases use the amplitude $w_q/\sqrt W$. The ordinary shift is $h$ for the first and $g$ for the second. At odd $d$ these are identical operators, so their contributions can be combined.

Each input belongs to at most $n_q$ of the two sets in row $q$, giving [load at most one](../../explainer/index.html#proof/ClockNetwork.Cloning.valid). Within each shift, different inputs have distinct output energies. Their output vectors are orthogonal, so the diagonal load condition suffices for a valid successful operation. The filters reach both [the first-output score](../../explainer/index.html#proof/ClockNetwork.Cloning.pair_score) and [the joint score](../../explainer/index.html#proof/ClockNetwork.Cloning.both_score) with exactly the stated acceptance.

For $d\ge3$, the row $q=1$ has $2m_q<dn_q$ and positive weight at every finite $a$. Hence [success is strictly less than one](../../explainer/index.html#proof/ClockNetwork.Cloning.probabilistic). For one or two levels it [equals one](../../explainer/index.html#proof/ClockNetwork.Cloning.certain). The perfect-first-output endpoint $S=1$ outside the finite parameter range is easy to realize deterministically. Pass the input through and append an energy eigenstate for joint fidelity $1/d$.

**Files** [ClockCloningCenters.lean](ClockCloningCenters.lean) · [ClockCloningLoads.lean](ClockCloningLoads.lean) · [ClockCloningEnsemble.lean](ClockCloningEnsemble.lean) · [ClockCloningFilters.lean](ClockCloningFilters.lean) · [ClockCloningScores.lean](ClockCloningScores.lean) · [ClockCloningDeterminism.lean](ClockCloningDeterminism.lean)

## 294. Certify the 99 percent point without rounding a root

At $d=6$ take $a_-=32.95089070$ and $a_+=32.95089071$ as exact rationals. Substitution into the formula for first-output fidelity gives [opposite bounds](../../explainer/index.html#proof/ClockNetwork.Cloning.bracket) on $0.99$. Continuity [supplies](../../explainer/index.html#proof/ClockNetwork.Cloning.crosses) a parameter in this interval with exactly that score. At that parameter the stationary and cloning models use the same optimum, so the [joint score enclosure](../../explainer/index.html#proof/ClockNetwork.Witness.ninety_nine) applies.

Each summand of $V,W$ is nonincreasing. The [success ratio](../../explainer/index.html#proof/ClockNetwork.Cloning.interval) is trapped between $2V(a_+)/(6W(a_-))$ and $2V(a_-)/(6W(a_+))$. This argument needs neither monotonicity of the ratio nor uniqueness of the parameter. [Exact arithmetic](../../explainer/index.html#proof/ClockNetwork.Cloning.rational) now gives
$$
0.9881923858\le p_{\max}\le0.9881923859 .
$$
The [reduced theorem](../../explainer/index.html#proof/ClockNetwork.Cloning.Ensemble.at_six) includes a pair of attaining arrays and an upper bound against every finite ensemble. At the other extreme, setting $a=0$ gives the [unrestricted acceptance](../../explainer/index.html#proof/ClockNetwork.Cloning.six_unrestricted) $9/11$ among joint-optimal devices.

**Files** [ClockCloningInterval.lean](ClockCloningInterval.lean) · [ClockCloningSix.lean](ClockCloningSix.lean) · [ClockCloningReduced.lean](ClockCloningReduced.lean)

## 295. Compare with a direct phase-cloning optimization

The [independent check](../../explainer/index.html#check/time/check_clock_cloning) builds both Choi score operators directly from $3d-2$ equally spaced phases. The largest possible absolute Fourier frequency is $3(d-1)$. The chosen grid therefore integrates every entry exactly before floating-point roundoff. Using only $d$ samples on an arbitrary input could retain unwanted frequencies.

Diagonalize the weighted sum of the two operators in every total-energy block. The calculation finds one leading vector in each winning block. Phase averaging removes coherences between blocks while preserving success and both scores. The input partial trace of each remaining projector is diagonal. A linear program now maximizes the sum of the nonnegative weights subject to every input load being at most one. It can choose unequal weights in the two winning blocks.

For dimensions two through eight, seven parameter choices each give **49 comparisons**. All agree with the formula for $p_{\max}$. Applying the two proposed successful operations to the original phase states at 17 extra phases per case reproduces all three quantities in **833 direct checks**. This is numerical evidence for the reduction and an independent check on normalization. It does not establish priority over [prior cloning theory](../../explainer/index.html#literature/6).

**Files** [check_clock_cloning.py](check_clock_cloning.py)

## 296. Start from an arbitrary successful operation

A six-level phase cloner that reaches the [joint optimum at 99%](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.at_six) must sometimes fail. Does a device that selectively accepts favorable phases evade that conclusion? The proof allows that strategy.

Let $K_r$ be any finite family of linear maps from one input to two outputs. Label input energy by $i$, output energies by $j,k$ and the successful branch by $r$. [Trace nonincrease](../../explainer/index.html#proof/ClockNetwork.Cloning.columns) means
$$
 \sum_r\|K_r u\|^2\le \|u\|^2 \qquad\text{for every }u.
$$
For each input column the sum of squared entries is at most one. That necessary test alone would be too weak to certify a construction, since different columns could interfere on a superposition. [Section 298](../../explainer/index.html#emergence/298) will check the whole condition.

Split the entries according to the **ordinary integer** $\ell=j+k-i$. For now this is bookkeeping. The operation may coherently combine shifts. At fixed $\ell$ put $q=i-j\bmod d$. Then $j=i-q$ and $k=q+\ell$ modulo $d$. The integer equality allows only one side of the wrap in $i-q$. This gives exactly the [row support](../../explainer/index.html#emergence/292) used in the finite proof, with zeros allowed. [Summing the load](../../explainer/index.html#proof/ClockNetwork.Cloning.partition) across shifts recovers each original column norm squared and gives a [feasible ensemble](../../explainer/index.html#proof/ClockNetwork.Cloning.fit).

**Files** [ClockCloningKraus.lean](ClockCloningKraus.lean) · [ClockCloningSplit.lean](ClockCloningSplit.lean) · [ClockCloningColumns.lean](ClockCloningColumns.lean)

## 297. Why a continuous phase average keeps the right interference

Use $z=e^{-i\theta}$ uniform on the circle, with $u_i=z^{-i}/\sqrt d$. Define $v_r=K_r u$ and let $Y_r=(\langle u|\otimes I)v_r$. The three measured probabilities before conditioning are
$$
\begin{aligned}
 p &=\mathbb E\sum_r\|v_r\|^2,\\
 pS &=\mathbb E\sum_r\|Y_r\|^2,\\
 pT &=\mathbb E\sum_r|\langle u|Y_r\rangle|^2.
\end{aligned}
$$
The expectation is over phase. Divide the last two quantities by the **same** $p>0$. An average of per-phase conditional scores would weight successful trials differently.

For each integer $n\ne0$, [rotation invariance](../../explainer/index.html#proof/ClockNetwork.Cloning.integral_mode) forces the average of $z^n$ to vanish. The squared norm of a polynomial with distinct integer frequencies thus [averages to](../../explainer/index.html#proof/ClockNetwork.Cloning.parseval) the sum of squared coefficient norms. A grid of only $d$ points would identify frequencies separated by $d$.

For fixed $j,k$ the raw frequencies are $-i$. Projecting the first output gives frequencies $j-i=\ell-k$, one per shift at fixed $k$. The coefficient is the [row sum](../../explainer/index.html#proof/ClockNetwork.Cloning.first_poly). Projecting the other output restores $k$ in the exponent, leaving $\ell$. Now the coefficient is the [sum of all row sums](../../explainer/index.html#proof/ClockNetwork.Cloning.both_poly) within the shift. The cross terms inside each coefficient survive.

Using the [row totals](../../explainer/index.html#emergence/292) summed over branches and shifts, the three averages are $N_*/d$, $A_*/d^2$ and $B_*/d^3$. This proves the [acceptance](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.acceptance_eq), [first fidelity](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.local_eq) and [joint fidelity](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.joint_eq) formulas, and hence the [physical upper bound](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.bound). No covariance assumption on the device is required.

**Files** [ClockCloningHarmonic.lean](ClockCloningHarmonic.lean) · [ClockCloningIntegral.lean](ClockCloningIntegral.lean) · [ClockCloningWave.lean](ClockCloningWave.lean) · [ClockCloningFirst.lean](ClockCloningFirst.lean) · [ClockCloningJoint.lean](ClockCloningJoint.lean) · [ClockCloningIntegrals.lean](ClockCloningIntegrals.lean) · [ClockCloningPhysical.lean](ClockCloningPhysical.lean)

## 298. Two physical filters attain the bound

For each of the [two arrays](../../explainer/index.html#emergence/293), set $h=\lfloor(d-1)/2\rfloor$ for the first or $h=\lfloor d/2\rfloor$ for the second. Send its entry $z_{qi}$ to output $j=i-q,\ k=q+h$, reducing both indices modulo $d$. The tie rule is essential at even $d$. Every nonzero entry then has [integer shift exactly $h$](../../explainer/index.html#proof/ClockNetwork.Cloning.placed_shift). At odd $d$ the two arrays coincide.

Within either operator, each output pair determines at most one input $i=j+k-h\bmod d$. Thus the [output norm squared](../../explainer/index.html#proof/ClockNetwork.Cloning.output_load) on an arbitrary vector is a sum of squared input amplitudes weighted by the column loads. The two operators together are [trace-nonincreasing](../../explainer/index.html#proof/ClockNetwork.Cloning.contract). Splitting them by shifts [returns the original arrays](../../explainer/index.html#proof/ClockNetwork.Cloning.recover) and zeros elsewhere.

Every phase state has uniform input probabilities. Consequently the [acceptance is constant](../../explainer/index.html#proof/ClockNetwork.Cloning.constant_success), at $2V/(dW)$. These successful branches attain both target fidelities. Together with the converse this [solves the three optimizations in order](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.best) at every finite $a\ge0$. A lower bound on success for every phase cannot exceed the average. The same construction therefore attains the best guaranteed success with the two averaged fidelity conditions.

**Files** [ClockCloningEmbedding.lean](ClockCloningEmbedding.lean) · [ClockCloningRecover.lean](ClockCloningRecover.lean) · [ClockCloningContract.lean](ClockCloningContract.lean) · [ClockCloningOptimum.lean](ClockCloningOptimum.lean)

## 299. The same optimal score in two different experiments

The [common frontier theorem](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.common) holds at every first-score threshold $b\le1$ and every positive dimension $d$. It compares the specified banks with nonzero spacing, a stationary joint state and arbitrary finite observer memory against a cloner with one phase-state input and two outputs. In the stationary model $S,T$ are unconditional agreement probabilities. In cloning they are fidelities conditional on success.

* Below the first score at $a=0$, the [horizontal bound](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.plateau) requires no first-output promise. At six levels this gives [$T=3/4$ with maximum $p=9/11$](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.no_threshold_six).
* Between that point and one, use the same parameter $a$ as in [the clock solution](../../explainer/index.html#emergence/105). At six levels and $b=0.99$, [a single theorem](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.at_six) certifies both problems' optimal $T\in[0.30946712,0.30946713]$ and the cloner's optimal $p\in[0.9881923858,0.9881923859]$. Each interval encloses a specific optimum.
* At $b=1$ the [support lines in the limit](../../explainer/index.html#proof/ClockNetwork.Cloning.Ensemble.identity_bound) give $T\le1/d$. Keep the input and append a fixed energy eigenstate. This [attains $1/d$ with certainty](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.endpoint).

The [literature comparison](../../explainer/index.html#literature/6) explains how the shared score arises in the Choi representation. The proof above compares optima directly. It provides no protocol for turning stationary clock readings into a cloning device.

**Files** [ClockCloningTangent.lean](ClockCloningTangent.lean) · [ClockCloningAppend.lean](ClockCloningAppend.lean) · [ClockCloningComparison.lean](ClockCloningComparison.lean)

## 300. Why only the middle shifts can reach the optimum

Fix $a\ge0$ finite on the [cloning frontier](../../explainer/index.html#emergence/299). Among successful operations with $S\ge S(a)$ and $T\ge T(a)$, take one with the largest possible acceptance. At $a=0$ drop the first condition entirely. **All such devices have the same successful map.** This says more than fixing the three numbers. It fixes the unnormalized output density matrix even on inputs outside the clock family.

First take equality in the [supporting inequality](../../explainer/index.html#emergence/292). The nonnegative remainders vanish separately for every successful Kraus label $r$ and integer shift $\ell$. The entries have the [forced shape](../../explainer/index.html#proof/ClockNetwork.Cloning.Unique.specified)
$$
 (K_r)_{jk,i}=c_{r,\ell}\,w_{i-j},\qquad
 \ell=j+k-i .
$$
The subscript of $w$ is taken modulo $d$. Unless $c_{r,\ell}=0$ each residue needs its entire larger side, either side on a tie.

The row $q=0$ forces $0\le\ell<d$. The last row preferring to stay is $q=\lfloor(d-1)/2\rfloor$. It requires $q+\ell<d$. If this $q$ is positive the opposite residue $d-q$ must wrap and requires $\ell\ge q$. Hence the [only shifts](../../explainer/index.html#proof/ClockNetwork.Cloning.centered) are
$$
 L=\lfloor(d-1)/2\rfloor,\qquad U=\lfloor d/2\rfloor .
$$
These coincide when $d$ is odd. At even $d$ both shifts survive this argument and may still interfere.

**Files** [ClockCloningCenterShift.lean](ClockCloningCenterShift.lean) · [ClockCloningExposed.lean](ClockCloningExposed.lean)

## 301. Two columns pin down the weights and phases

Let $C_{\ell m}=\sum_r c_{r,\ell}\overline{c_{r,m}}$. The [Choi entries](../../explainer/index.html#proof/ClockNetwork.Cloning.Unique.factorization) are $C_{\ell m}$ times known real row weights. Fixing $C$ therefore fixes the operation.

**Weights.** At maximum acceptance the sum of the loads on inputs $L,U$ must be two. Neither can exceed one, so [both equal one](../../explainer/index.html#proof/ClockNetwork.Cloning.Unique.saturated). When $L\ne U$, all rows give equal loads on these inputs except $q=d/2$. That tied row favors $U$ in the lower shift and $L$ in the upper shift. Subtract the two load equations. Since $w_{d/2}>0$, [the weights agree](../../explainer/index.html#proof/ClockNetwork.Cloning.Unique.balanced). Each is $1/W$ with $W$ as in [the acceptance formula](../../explainer/index.html#emergence/293). At odd $d$ the single weight is $2/W$.

**Coherence.** For distinct middle inputs, the two saturated columns in the stacked Kraus matrix must be [orthogonal](../../explainer/index.html#proof/ClockNetwork.Cloning.Unique.orthogonal). If their inner product were nonzero, a suitable superposition would give probability greater than one. In that inner product both amplitudes must lead to the same output $j,k$. This requires $j+k=L+U$, and leaves only
$$
 0=C_{LU}\!\!\sum_{j+k=L+U} w_{U-j}w_{L-j}.
$$
The factor is [strictly positive](../../explainer/index.html#proof/ClockNetwork.Cloning.Unique.overlap_pos). Every term is positive and the pair $j=L,k=U$ is present. Thus [$C_{LU}=0$](../../explainer/index.html#proof/ClockNetwork.Cloning.Unique.independent), including its imaginary part. Twirling alone would have obscured this constraint on the original map.

**Files** [ClockCloningFullColumns.lean](ClockCloningFullColumns.lean) · [ClockCloningTie.lean](ClockCloningTie.lean) · [ClockCloningPowers.lean](ClockCloningPowers.lean) · [ClockCloningOrthogonal.lean](ClockCloningOrthogonal.lean) · [ClockCloningChoi.lean](ClockCloningChoi.lean) · [ClockCloningInterference.lean](ClockCloningInterference.lean)

## 302. One successful operator in odd dimension, two in even

The [coefficient table](../../explainer/index.html#proof/ClockNetwork.Cloning.Unique.table) is now fixed. Inserting it in the [output formula](../../explainer/index.html#proof/ClockNetwork.Cloning.Unique.unique_map) gives the same map
$$
 \rho\longmapsto\sum_r K_r \rho K_r^\dagger
$$
for every optimum. This includes the success probability as the trace of the output. Different Kraus lists can implement the same map.

At odd $d$ the two [attaining operators](../../explainer/index.html#emergence/298) coincide. Multiply one of them by $\sqrt2$ to replace the pair. At even $d$ consider the two output entries $(0,L)$ and $(0,U)$ for input $|0\rangle$. Both populations are positive and their mutual coherence vanishes. A single successful operator on a pure input cannot do this. Thus the [minimum Kraus count](../../explainer/index.html#proof/ClockNetwork.Cloning.Unique.complexity) is one for odd $d$ and two for even $d$.

This counts only the successful map. A physical failure output and any record of success are separate. The uniqueness proof assumes a finite parameter $a$ and maximum success among the fidelity optimizers. At the endpoint $S=1$, a device can append different fixed eigenstates while attaining the same scores when $d>1$.

### Try to break uniqueness

A [numerical check](../../explainer/index.html#check/time/check_clock_choi) examines 96 maps at dimensions 1 to 16. It finds 48 of each rank. In even dimensions it perturbs the coefficient matrix in three independent Hermitian directions and a combination of them. All 768 perturbed matrices stay positive semidefinite and preserve *mean* acceptance. Every one exceeds unit success on some superposition of the two middle inputs. Testing mean acceptance alone would have missed the violation.

**Files** [ClockCloningUnique.lean](ClockCloningUnique.lean) · [ClockCloningEntries.lean](ClockCloningEntries.lean) · [ClockCloningParity.lean](ClockCloningParity.lean) · [check_clock_choi.py](check_clock_choi.py)

## 303. The price of using one successful operator

Keep the two optimal fidelities fixed but restrict the success event to one Kraus operator. How many more trials must be discarded? Put $B=\sum_q w_q^2$ in the [row notation](../../explainer/index.html#emergence/292). The [one-operator theorem](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.best) gives the exact maximum
$$
 p_1(a)=\frac{V}{d B}.
$$
At odd dimension the [two rates agree](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.same). At even dimension write $\tau=w_{d/2}^2$. The [tied row](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.even_width) contributes only once to $W=2B-\tau$, so
$$
 \frac{p_1}{p_{\max}}=1-\frac{\tau}{2B}<1 .
$$

### Six levels

| First fidelity | Any | ≥99% |
| --- | --- | --- |
| Best joint score | 75% | ≈30.95% |
| Success with one | 75% | ≈98.67% |
| Success with two | 9/11 | ≈98.82% |

The last two rows compare devices with one and two successful operators, each attaining the best joint score. At the 99% threshold Lean [certifies](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.six) $p_1\in[0.9866727313,0.9866727315]$ and a gap of **0.15196543 to 0.15196546 percentage points**. At perfect first fidelity a single operator can [accept every input](../../explainer/index.html#emergence/299).

**Files** [ClockCloningLoss.lean](ClockCloningLoss.lean) · [ClockCloningSingleResult.lean](ClockCloningSingleResult.lean) · [ClockCloningSingleSix.lean](ClockCloningSingleSix.lean)

## 304. Why adding the amplitudes cannot replace two filters

At even $d$ an operation achieving the fidelity optimum has only the two [central shifts](../../explainer/index.html#emergence/300). For one successful operator call their complex amplitudes $\alpha,\beta$ and put $x=|\alpha|^2,\ y=|\beta|^2,\ R=x+y$. Its average acceptance is $RV/d$. On inputs $U,L$ the [column loads](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.middle) are $RB-y\tau$ and $RB-x\tau$. Their overlap contains the positive sum
$$
 H=\sum_{j+k=L+U} w_{U-j}w_{L-j}>\tau .
$$
Indeed the tied weight is [smallest](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.smallest) and at least two pairs occur. Test the operator on $\overline{\alpha}|U\rangle+\overline{\beta}|L\rangle$. The phase factors cancel. [Trace nonincrease](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.inequality) requires
$$
 R^2B+2xy(H-\tau)\le R .
$$
It follows that $RB\le1$. At equality [one of the amplitudes vanishes](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.pure). A coherent superposition cannot substitute for mixing the two optimal shifts.

### Construction and check

Keep either shift, assigning the amplitude $w_q/\sqrt B$ to each allowed entry of row $q$. The load on any input is at most $\sum_q w_q^2/B=1$. Distinct inputs lead to disjoint outputs, so this bound [holds on superpositions](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.contract). The rate is [constant across phases](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.flat). The [first](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.first) and [joint](../../explainer/index.html#proof/ClockNetwork.Cloning.Single.joint) scores are unchanged.

The [numerical test](../../explainer/index.html#check/time/check_clock_single) normalizes by the largest eigenvalue of the **full** input effect for each of 1,376 choices. It checks the success-weighted fidelities by exact phase quadrature evaluated in floating point. Even a combination that changes success from phase to phase keeps the two conditional scores. Its success budget is smaller whenever the two different shifts are both present.

**Files** [ClockCloningPositiveOverlap.lean](ClockCloningPositiveOverlap.lean) · [ClockCloningDoubleProbe.lean](ClockCloningDoubleProbe.lean) · [ClockCloningColumnPair.lean](ClockCloningColumnPair.lean) · [ClockCloningSingleBound.lean](ClockCloningSingleBound.lean) · [ClockCloningRescale.lean](ClockCloningRescale.lean) · [ClockCloningOneFidelity.lean](ClockCloningOneFidelity.lean) · [check_clock_single.py](check_clock_single.py)

## 305. Can a finite clock show a sharp beginning?

One stationary input can yield [almost any selected trend](../../explainer/index.html#emergence/257). Here is a stricter question. Compare two settings using a fixed record test. Can the record statistics agree on **every time in an earlier interval**, then differ later?

For a finite clock whose conditioned system follows one of the [finite spectral orbits](../../explainer/index.html#emergence/232), the answer is **no**. Equality on any interval of positive length forces equality everywhere. A finite list of silent ticks alone does not give this conclusion. We can, however, design [a single complete readout](../../explainer/index.html#emergence/308) that includes enough such ticks.

### What counts as a response?

Let $u(t)=\sum_i e^{i\nu_i t}u_i$ and let $M$ be a fixed Hermitian effect. The [record probability](../../explainer/index.html#proof/ClockNetwork.Onset.expansion) is
$$
 \sum_{i,j}\langle u_i,M u_j\rangle e^{i(\nu_j-\nu_i)t}.
$$
All degeneracy can stay in the vectors $u_i$. Finite mixtures, sums of outcomes and differences of two such probabilities are still finite sums of rotations. The two settings need not share the same frequencies. For the [28-level preparation](../../explainer/index.html#emergence/189) at fixed coupling, [745 signed frequencies suffice](../../explainer/index.html#proof/ClockNetwork.Onset.clock_count), counting zero. This is an upper bound.

The comparison fixes the preparation under each setting and an observable before scanning the time labels. A separate effect chosen freely for each label falls outside this theorem. So can a clock with a genuine time-dependent interaction specified independently of these finite orbits. A difference between conditional preparations alone does not establish that one intervention caused a later event.

**Files** [ClockOnsetModes.lean](ClockOnsetModes.lean) · [ClockOnsetQuadratic.lean](ClockOnsetQuadratic.lean) · [ClockOnsetFrequencies.lean](ClockOnsetFrequencies.lean)

## 306. Eliminate one rotation at a time

Take $f(t)=\sum_{\omega\in\Lambda}c_\omega e^{i\omega t}$ with $K=|\Lambda|$. Sample on a grid $t_m=T+mh$. For a chosen $\nu\in\Lambda$, the [shifted difference](../../explainer/index.html#proof/ClockNetwork.Onset.difference)
$$
 g_m=f(t_{m+1})-e^{i\nu h} f(t_m)
$$
eliminates that term. If the first $K$ samples are bounded in magnitude by $\epsilon$, then the first $K-1$ differences are bounded by $2\epsilon$. Iterating gives [a bound for every subsequent grid point](../../explainer/index.html#proof/ClockNetwork.Onset.samples). For the very next reading it gives
$$
 |f(t_K)|\le (2^K-1)\epsilon .
$$
This follows from [the recurrence](../../explainer/index.html#proof/ClockNetwork.Onset.next) $G_K(K)=1+2G_{K-1}(K-1)$ with $G_0(0)=0$. There is no spacing hypothesis. Two distinct frequencies can even agree at the sampling step. The price is that this particular bound only controls the same grid.

To reach an arbitrary target, choose the step so that the first $K$ points lie in the observed interval and the target is a later grid index, reversing the step if necessary. At $\epsilon=0$ the [prediction is exact](../../explainer/index.html#proof/ClockNetwork.Onset.vanish). This proves [equality of entire curves](../../explainer/index.html#proof/ClockNetwork.Onset.Limited.equal). At positive error the factor can be enormous. [Sharper classical inequalities](../../explainer/index.html#literature/8) exist.

**Files** [ClockOnsetDifference.lean](ClockOnsetDifference.lean) · [ClockOnsetGain.lean](ClockOnsetGain.lean) · [ClockOnsetSamples.lean](ClockOnsetSamples.lean) · [ClockOnsetInterval.lean](ClockOnsetInterval.lean) · [ClockOnsetPrediction.lean](ClockOnsetPrediction.lean)

## 307. One earlier grid for every later question

A different test uses the known frequency list. Choose $h>0$ with $|\omega|h<\pi$ for every frequency and short enough to fit $K$ samples inside the desired interval. Distinct frequencies then have [distinct phases](../../explainer/index.html#proof/ClockNetwork.Onset.no_alias) $z_\omega=e^{i\omega h}$. More generally any step with distinct phases works.

To recover a particular coefficient, [eliminate all the others](../../explainer/index.html#proof/ClockNetwork.Onset.isolate). On the last remaining term, each elimination multiplies its amplitude by $z_\omega-z_\nu$. This gives
$$
 |c_\omega|\prod_{\nu\ne\omega}|z_\omega-z_\nu|
 \le 2^{K-1}\epsilon .
$$
Since the product is positive, summing the coefficient bounds gives a [uniform error bound](../../explainer/index.html#proof/ClockNetwork.Onset.stable) over every real time, even between samples. In particular **one fixed earlier grid** [determines every later answer](../../explainer/index.html#proof/ClockNetwork.Onset.determining) in exact arithmetic.

A close pair of sampled phases makes this estimate weak. No useful laboratory precision follows from the sample count alone. [The numerical check](../../explainer/index.html#emergence/313) compares two choices of spacing.

**Files** [ClockOnsetIsolate.lean](ClockOnsetIsolate.lean) · [ClockOnsetControl.lean](ClockOnsetControl.lean) · [ClockOnsetSpacing.lean](ClockOnsetSpacing.lean)

## 308. Fit the earlier grid into a complete clock measurement

To make the test operational we need actual time labels in one measurement. Let $n>0$ times be prescribed in advance, with no spacing requirement. For each one translate the [28-level clock rule](../../explainer/index.html#emergence/242) to put its heavy label there. Mix the $n$ rules with equal weight. Each desired label now has probability at least $1/(745n)$.

The original [moment compression](../../explainer/index.html#emergence/241) could discard a desired label. Instead append $n$ indicator coordinates to the 372 complex gap coordinates. For each prescribed time its indicator records how much mass is assigned there. [Compress this longer vector](../../explainer/index.html#proof/ClockNetwork.Onset.compress) by the finite-dimensional convex hull theorem. The point needs at most $744+n+1$ distinct times. Keeping these same averages [retains each promised mass](../../explainer/index.html#proof/ClockNetwork.Onset.protect) and preserves the zero moments that make the readout complete.

Hence [any $n$ times](../../explainer/index.html#proof/ClockNetwork.Onset.arbitrary) fit in $745+n$ labels. Put at most 745 determining readings in the earlier interval and add one chosen target time. The [resulting schedule](../../explainer/index.html#proof/ClockNetwork.Onset.schedule) has at most **1,491 distinct labels** and each designated label has probability at least **1/555,770**. Auxiliary labels need not be in the earlier interval. This is a sufficient construction, with no assertion of minimum size or minimum span.

**Files** [ClockOnsetAugment.lean](ClockOnsetAugment.lean) · [ClockOnsetPreserve.lean](ClockOnsetPreserve.lean) · [ClockOnsetRule.lean](ClockOnsetRule.lean) · [ClockOnsetArbitrary.lean](ClockOnsetArbitrary.lean) · [ClockOnsetSchedule.lean](ClockOnsetSchedule.lean)

## 309. What can a conserved detector see before zero?

Fix the nonzero coupling, the time interval and a target time. Build [the clock schedule](../../explainer/index.html#emergence/308). For any fixed system measurement, a [joint measurement commuting with the total energy](../../explainer/index.html#proof/ClockNetwork.Onset.probe) returns the time label and one record outcome. Its joint probabilities on the marked preparations have the form
$$
 \Pr(k,j\mid u)=p_k\langle u(t_k),M_j u(t_k)\rangle .
$$
The clock mass $p_k$ depends on the schedule. For unit inputs it has the same value in both preparations. If a given outcome has different probabilities at the target, at least one of the designated earlier labels gives **different joint probabilities** for that outcome. A bound on joint errors transfers to conditional errors at a cost [at most 555,770](../../explainer/index.html#proof/ClockNetwork.Onset.Reports.control) before extrapolating. The earlier outcomes test the model over repeated trials.

For a concrete instance use the [hidden bit](../../explainer/index.html#emergence/234). The two stationary inputs have identical marginals and opposite completion answers at time zero. In any specified interval strictly before zero, [one complete readout](../../explainer/index.html#proof/ClockNetwork.Onset.hidden) includes both the zero label and an earlier label that distinguishes them statistically. Neither marginal of the whole output table distinguishes the inputs.

The labels refer to different possible outcomes of one measurement. An earlier label does not mean that a physical instrument has already been operated in a prior trial. This rules out an exact start of the **difference of these curves**. It does not prove a signal from the future.

**Files** [ClockOnsetReadings.lean](ClockOnsetReadings.lean) · [ClockOnsetWitness.lean](ClockOnsetWitness.lean) · [ClockOnsetClock.lean](ClockOnsetClock.lean)

## 310. Can a sharp start emerge in a limit?

Consider a sequence of experiments. Keep an earlier interval $[x,y]$ with $x<y$ and a query $t$ fixed. Suppose the difference $f_n(s)$ tends to zero for every $s$ in that interval. Frequencies, coefficients and Hilbert spaces can change with $n$.

If the number of frequencies stays below a common bound $K$, [the difference tends to zero at $t$](../../explainer/index.html#proof/ClockNetwork.Onset.Quiet.bounded). Choose the grid of [section 306](../../explainer/index.html#emergence/306) using only the interval, $K$ and the query. The same finite set of samples works for every experiment, including a sequence with diverging frequencies. At each fixed sample, the errors go to zero. There are only finitely many samples, so their maximum also goes to zero. The extrapolation factor is fixed.

Consequently a later difference bounded below by a fixed $\delta>0$ forces the [number of frequencies to tend to infinity](../../explainer/index.html#proof/ClockNetwork.Onset.Quiet.growth). This is stronger than merely requiring arbitrarily large examples somewhere in the sequence. A fixed finite clock with larger energy gaps alone cannot achieve this limiting transition. The argument does not require a uniform rate of convergence across the earlier interval.

**Files** [ClockOnsetStability.lean](ClockOnsetStability.lean) · [ClockOnsetLimits.lean](ClockOnsetLimits.lean)

## 311. What if the record is visible only after selection?

Suppose two settings have joint yes probabilities $p,q$ and selection probabilities $r,s$. Compare $p/r$ and $q/s$ only where both denominators are positive. If each pair of probabilities has a common finite frequency list, the [cross product](../../explainer/index.html#proof/ClockNetwork.Onset.cross) $p s-r q$ has frequencies from the sums of one frequency in each list. Its mode count is at most the product of their sizes.

If the conditional probabilities agree throughout a nonempty interval, they [agree everywhere both are defined](../../explainer/index.html#proof/ClockNetwork.Onset.ratio). A zero of either denominator outside the comparison need not be excluded. At positive error a [prediction bound](../../explainer/index.html#proof/ClockNetwork.Onset.conditional_prediction) must allow for division by the two selection probabilities at the target.

For a sequence with conditional differences tending to zero pointwise over the earlier interval, the cross products tend to zero there too. This uses only that selection probabilities are eventually in $(0,1]$ at each earlier time. If the conditional difference stays bounded away from zero at the target, then

* When both target selection rates stay bounded away from zero, [the mode budget diverges](../../explainer/index.html#proof/ClockNetwork.Onset.conditional_growth).
* For a bounded mode budget, [the smaller target selection rate tends to zero](../../explainer/index.html#proof/ClockNetwork.Onset.vanishing_selection). Which setting is rarer may change from one experiment to the next.

This is why tests for a delayed signal must count the discarded trials. [Try withholding them](../../explainer/index.html#time?lab=onset).

**Files** [ClockOnsetProducts.lean](ClockOnsetProducts.lean) · [ClockOnsetRatio.lean](ClockOnsetRatio.lean) · [ClockOnsetWeight.lean](ClockOnsetWeight.lean) · [ClockOnsetPostselection.lean](ClockOnsetPostselection.lean) · [ClockOnsetRare.lean](ClockOnsetRare.lean)

## 312. A three-frequency counterexample with one qubit

[Move the retention slider](../../explainer/index.html#time?lab=onset). Prepare $(|0\rangle+e^{it}|1\rangle)/\sqrt2$ and put $\alpha=1/[2(n+1)]$. In both settings, the effect for keeping the trial is
$$
 \begin{aligned}
 E&=\alpha I+\tfrac12|-\rangle\langle-|,\\
 |-\rangle&=(|0\rangle-|1\rangle)/\sqrt2 .
 \end{aligned}
$$
Its largest eigenvalue is $\alpha+1/2\le1$. Give the yes outcome effect zero in the first setting and $\alpha I$ in the second. A kept no uses the remainder of $E$. Reject with $I-E$.

The [selection probability](../../explainer/index.html#proof/ClockNetwork.Onset.Example.small_spectrum) is $r_n(t)=\alpha+(1-\cos t)/4$. Only frequencies $0,\pm1$ occur. The difference in yes probabilities over **all trials** is the constant $\alpha$. Among kept trials the difference is $\alpha/r_n(t)$.

* On $[-\pi,-\pi/2]$ the denominator is at least $1/4$. The [conditional difference vanishes in the limit](../../explainer/index.html#proof/ClockNetwork.Onset.Example.earlier).
* At zero the [conditional difference is always one](../../explainer/index.html#proof/ClockNetwork.Onset.Example.now). But only a fraction $\alpha$ of the trials [survive](../../explainer/index.html#proof/ClockNetwork.Onset.Example.rare).

Thus a vanishing denominator really can produce the apparent onset. Lean checks the scalar laws, their range, spectral support and limits. The [matrix experiment](../../explainer/index.html#check/time/check_clock_onset) checks the three effects for both settings at the slider values.

**Files** [ClockOnsetSelection.lean](ClockOnsetSelection.lean)

## 313. Reconstruct a hidden-bit response from 21 earlier readings

The [numerical experiment](../../explainer/index.html#check/time/check_clock_onset) restricts to the five occupied levels of the hidden-bit construction. There are ten positive gaps, ten negative ones and zero. Use 21 sample times starting at $-300$ with step $10.46$, all before $-90$. Include zero as the target. Mixing 22 translates of the existing 21-label rule gives 462 distinct labels without compression.

The program constructs all 924 time-and-answer effects on the 25-dimensional product. It checks positivity, completeness, commutation, identical reduced states and identical marginal output laws. Conditional on zero, the answers disagree perfectly. The largest earlier grid contrast is about **88.38%**.

Solving for the 21 Fourier coefficients from just the earlier grid recovers the contrast at all 462 labels and 4,097 further query points within the numerical tolerance. These are computed probabilities, without shot noise. The grid matrix has condition number about 4.6. With the same number of samples at step $0.5$ the condition number is about **3.5 million**. Irregular energy gaps can make reconstruction difficult even when exact identification is guaranteed.

**Files** [check_clock_onset.py](check_clock_onset.py)

## 314. How much can a remote set of readings reveal?

Imagine marking time zero on the dial, then drawing a line at $-1{,}000$. Could every usable clue to a setting be confined to the right of that line? A single clock measurement can put a known share of the clue on its left. The position of the line is arbitrary.

Fix a nonzero coupling, a target $t$ and any cutoff $z\le t$. Use the same finite 28-level clock and a chosen record measurement. One [conserved joint measurement](../../explainer/index.html#proof/ClockNetwork.Onset.Past.remote) returns a time and a record. At most 1,491 distinct time labels suffice. Exactly one label is at $t$. Every other one lies strictly below $z$.

Pick a record outcome. Write $p(t)$ for its probability on the target orbit. The following test accepts only earlier outcomes. Its [unconditional probability](../../explainer/index.html#proof/ClockNetwork.Onset.Past.Arrangement.calibrated) on **each** normalized encoded input is
$$
 \Pr(\mathrm{accept})=\frac{744+p(t)}{1490}.
$$
Compare two preparations with this same test. The known constant cancels. A target difference of one means an earlier difference of about $0.0671$ percentage points. No trial is excluded. The target label itself has mass $1/1490$.

The cost of this uniform bound is freedom to spread the earlier readings. The [short-window theorem](../../explainer/index.html#emergence/309) lets you name *both* endpoints of an earlier interval, but its error amplification can be large. Here you choose just the upper cutoff. The earlier times depend on the schedule. The construction compares stationary preparations and their record distributions. A setting chosen by an outside observer at the target, or a physical signal sent backwards, would be a different experiment.

**Files** [ClockOnsetRemote.lean](ClockOnsetRemote.lean) · [ClockOnsetNoise.lean](ClockOnsetNoise.lean)

## 315. Reproducing phases from earlier times

Let $\Lambda$ list the distinct signed gaps of the 28 clock energies after multiplying by the coupling. Include zero. There are [at most 745](../../explainer/index.html#proof/ClockNetwork.Onset.clock_count). To put the evidence far in the past we can take a long but finite window. First apply the [finite cancellation construction](../../explainer/index.html#emergence/241) to the differences between elements of $\Lambda$ itself. Shift the whole schedule far enough to the left. The shift preserves all zero moments.

If $s_i$ and $q_i$ are these [early times and weights](../../explainer/index.html#proof/ClockNetwork.Onset.Past.ancient), write $\chi_x(s)=e^{ixs}$. Then
$$
 \sum_i q_i\chi_x(s_i)\overline{\chi_y(s_i)}
 =\mathbf 1_{x=y}
 \quad (x,y\in\Lambda).
$$
Use the real part of the finite Fourier kernel
$$
 k_t(s)=\operatorname{Re}
 \sum_{x\in\Lambda}\chi_x(t)\overline{\chi_x(s)}.
$$
Each term has modulus one, giving $k_t(s)\le745$. [Orthogonality](../../explainer/index.html#proof/ClockNetwork.Onset.Past.integral) gives
$$
 \sum_i q_i k_t(s_i)\chi_x(s_i)=\chi_x(t).
$$
Indeed the complex sum before taking its real part selects the term at $x$. Its conjugate gives the same contribution by selecting $-x$. [Averaging the two](../../explainer/index.html#proof/ClockNetwork.Onset.Past.real_reproduce) proves the real formula. At frequency zero, the weighted mean of the kernel is one. This is an interpolation identity. A separate step turns it into probabilities.

**Files** [ClockOnsetAncient.lean](ClockOnsetAncient.lean) · [ClockOnsetKernel.lean](ClockOnsetKernel.lean)

## 316. Adding a target label with nonnegative weights

The kernel can be negative. For a physical measurement form [new weights](../../explainer/index.html#proof/ClockNetwork.Onset.Past.nonnegative)
$$
 u_i=q_i\,\frac{745-k_t(s_i)}{744}.
$$
They sum to one. At every nonzero gap $x$, their [phase average](../../explainer/index.html#proof/ClockNetwork.Onset.Past.opposite) is $-\chi_x(t)/744$. The negative sign describes a complex phase moment. Each individual probability is nonnegative.

Preserve these 372 complex moments by [convex compression](../../explainer/index.html#proof/ClockNetwork.Onset.Past.echo). Dropping zero weights leaves at most 745 **distinct** earlier times, all still below the cutoff. Multiply the early probabilities by $744/745$ and add a target label with mass $1/745$. The contributions now [cancel exactly](../../explainer/index.html#proof/ClockNetwork.Onset.Past.Echo.cancel) at all nonzero gaps. A positive finite time measurement is complete precisely because of this cancellation.

This part needs at most 746 labels. The construction makes the target the latest one, with an arbitrarily long gap between it and the preceding reading. It gives a guaranteed mass. The [upper bound](../../explainer/index.html#emergence/243) on any one label remains $1/28$.

**Files** [ClockOnsetTilt.lean](ClockOnsetTilt.lean) · [ClockOnsetEcho.lean](ClockOnsetEcho.lean) · [ClockOnsetAnchor.lean](ClockOnsetAnchor.lean)

## 317. A decision from two earlier groups

Mix the last construction with a second complete time measurement in equal proportions. Place all 745 or fewer labels of the second measurement between the first group and the cutoff. The [combined measurement](../../explainer/index.html#proof/ClockNetwork.Onset.Past.Arrangement.unique) has distinct times. Its labels reveal the group without a separate flag. Choose a dividing time $s$.

| Returned time $r$ | Accept when | Total mass |
| --- | --- | --- |
| $r<s$ | The chosen record is absent | $744/1490$ |
| $s\le r<z$ | The chosen record is present | $745/1490$ |
| $r=t$ | Never | $1/1490$ |

Both complete measurements [average the same function to the same value](../../explainer/index.html#proof/ClockNetwork.Onset.Past.common), since all nonconstant frequencies vanish in a complete average. In particular the probability of the chosen record in the middle group equals its probability in the first group **plus** its probability at the target. Each group here uses the actual joint probabilities, including the factor of one half.

Let $E$ and $M$ be the joint probabilities of the record in the first and middle groups. Thus $M-E=p(t)/1490$. [Accepting the complement](../../explainer/index.html#proof/ClockNetwork.Onset.Past.row) in the first group gives
$$
 (744/1490-E)+M=(744+p(t))/1490.
$$
The measurement and the two thresholds work for every normalized input of any one free-energy sector. Choose the record to count after the measurement. The same proof handles any finite number of possible record outcomes.

**Files** [ClockOnsetUniform.lean](ClockOnsetUniform.lean) · [ClockOnsetOrdering.lean](ClockOnsetOrdering.lean) · [ClockOnsetMiddle.lean](ClockOnsetMiddle.lean) · [ClockOnsetContrast.lean](ClockOnsetContrast.lean) · [ClockOnsetDecision.lean](ClockOnsetDecision.lean) · [ClockOnsetAccept.lean](ClockOnsetAccept.lean)

## 318. A larger signal when both marginals agree

For the [stationary hidden bit](../../explainer/index.html#emergence/239), keep the schedule of [section 316](../../explainer/index.html#emergence/316) alone and put $t=0$. This uses normalized sources, the energy-matched pair, at least two ticks and nonzero coupling. Both states have identical clock and system marginals. At the target, one always lights the lamp and the other never does.

Since their overall lamp probabilities agree, their earlier lit probabilities must differ by [exactly $1/745$ in the opposite direction](../../explainer/index.html#proof/ClockNetwork.Onset.Past.witnesses). This is the total probability of the event “time below $z$ and lit” among all trials. Comparing lamp and time by reversing the answer off the target gives success $1/2+1/745$ with equal priors. The extra ordering property is that all the other times can precede **any** chosen cutoff $z\le0$.

**Matrix check.** Restrict to the occupied five-energy block. Select 21 earlier and 21 middle times, and one target. Solve the ten complex moment equations and normalization independently in each earlier group. Check all 86 effects for positivity, completeness and energy conservation on the 25-dimensional product. With the cutoff at $-1{,}000$, use targets $0,3,123$ and $9{,}123$. The 36 tests of the [two-group calculation](../../explainer/index.html#emergence/317) compare the entire induced matrix to $(744I+M_t)/1490$, where $M_t$ is the target effect. The smaller hidden-bit schedule doubles the first group and the target and drops the middle group. This numerical illustration uses only the occupied block. The existence proofs cover the full marker.

**Files** [ClockOnsetTwins.lean](ClockOnsetTwins.lean) · [check_clock_past.py](check_clock_past.py)

## 319. How much probability can one time have?

A complete phase rule on the 28-level marker has [at most $1/28$ probability at any one time](../../explainer/index.html#emergence/243). This follows because the positive measurement element at the label has one nonzero eigenvalue, $28p$, and must be bounded by the identity. Now fix a target time $t$ and an arbitrary cutoff $z\le t$. Require **all** other labels to lie strictly below $z$. Even then the bound is [sharp as a supremum](../../explainer/index.html#proof/ClockNetwork.PhaseCode.sharp_cutoff).

| Requirement | Result for the actual 28 energies |
| --- | --- |
| Probability $p$ at the final reading | Every $0<p<1/28$ works, with at most 746 distinct labels |
| Probability $p$ at each of 28 chosen readings in the construction | At most 773 labels, total additional mass $1-28p$ |
| Shannon entropy of the time label | Infimum $\log_2 28$, about 4.807 bits |
| Exactly $1/28$ on one label | Attainment remains open here |

These statements assume a nonzero coupling. The 28 readings in the second row are *constructed* times. Only the final one is fixed in advance. The proofs do not bound how far apart the other labels must be. The [shortest-span question](../../explainer/index.html#emergence/248) optimizes a different quantity.

The [stationary hidden bit](../../explainer/index.html#proof/ClockNetwork.PhaseCode.bit) gives this probability an operational meaning. Set the final reading to zero. The simple rule “read the lamp at zero, reverse it elsewhere” succeeds with probability $1/2+p$ on a fair bit. Its supremum is therefore $15/28$ or about $53.57\%$. The earlier lit event alone has probability difference $p$. This improves the ordered guarantee in [section 318](../../explainer/index.html#emergence/318). A decoder that treats different earlier labels differently is outside this bound.

**Files** [ClockPhaseCodeSupremum.lean](ClockPhaseCodeSupremum.lean) · [ClockPhaseCodeBit.lean](ClockPhaseCodeBit.lean)

## 320. Approximating a spectrum that has repeated frequencies

The 28 physical energies obey exact integer relations. Assigning them arbitrary phases would generally fail. We use the following version of simultaneous approximation. For finite real lists $\omega,\nu$ of equal length assume that for every integer list $(n_j)$
$$
 \sum_j n_j\omega_j=0
 \quad\Longrightarrow\quad
 \sum_j n_j\nu_j=0.
$$
For any $s$ and $\varepsilon>0$, [some finite length](../../explainer/index.html#proof/ClockNetwork.PhaseCode.approach) suffices in every translated interval to find a single $u$ with
$$
 |e^{i\omega_j u}-e^{i\nu_j s}|<\varepsilon
 \quad\text{for all }j.
$$

**Why repeated frequencies are safe.** Raise the product of phase midpoints in the [finite density proof](../../explainer/index.html#emergence/259) to a high even power. In its expansion, group all terms with the same physical frequency. A tie between two integer combinations of $\omega$ is [also a tie](../../explainer/index.html#proof/ClockNetwork.PhaseCode.collisions) for $\nu$. Thus the *same grouped coefficients* evaluate both polynomials, with different frequency arguments.

At the desired phases the surrogate polynomial has modulus one. By the triangle inequality [at least one grouped coefficient](../../explainer/index.html#proof/ClockNetwork.PhaseCode.substantial) has magnitude at least the reciprocal of the original number of terms. That number grows polynomially with the power. If even one physical phase missed by a fixed tolerance, the product would instead become exponentially small. Apply the finite coefficient-extraction rule to the distinct physical frequencies to rule out such a miss everywhere on a long enough interval. This is a proof of a case of classical Kronecker approximation with integer relations.

**Files** [ClockPhaseCodeBuckets.lean](ClockPhaseCodeBuckets.lean) · [ClockPhaseCodeTies.lean](ClockPhaseCodeTies.lean) · [ClockPhaseCodeAlign.lean](ClockPhaseCodeAlign.lean)

## 321. An integer code for the 28 clock energies

For each level in increasing energy order, assign an integer $c_i$. The five ordinary levels keep the integers $0,1,2,3,4$. Use the following table for the other 23 levels. The indices start at zero.

| Level indices | Integers assigned in order | Sum |
| --- | --- | --- |
| 6, 15, 22 | −11, 5, 14 | 8 |
| 1, 17, 23 | −10, 6, 12 | 8 |
| 2, 8, 13, 18, 24 | −6, −5, −2, 9, 16 | 12 |
| 3, 9, 14, 19, 25 | −4, −3, −1, 8, 13 | 13 |
| 4, 10, 20, 26 | −8, −7, 11, 15 | 11 |
| 5, 11, 27 | −9, 7, 10 | 8 |

These sums match the exact traces of the six algebraic families. The [arithmetic result](../../explainer/index.html#emergence/209) says that the traces and ordinary integers generate every integer relation. This [verifies compatibility](../../explainer/index.html#proof/ClockNetwork.PhaseCode.match_levels), which persists when the physical energies are multiplied by a nonzero coupling $a$.

The integers run from $-11$ through $16$ without repetition. They therefore use every residue modulo 28 once. The target phases at $s_k=2\pi k/28$ form the rows of a Fourier matrix with reordered columns. For $i\ne j$ a [geometric sum](../../explainer/index.html#proof/ClockNetwork.PhaseCode.fourier) gives
$$
 \sum_{k=0}^{27}e^{i(c_i-c_j)s_k}=0.
$$
The integers are a mathematical aid. The actual energy levels in the experiment stay fixed.

**Files** [ClockPhaseCodeColour.lean](ClockPhaseCodeColour.lean) · [ClockPhaseCodeMatch.lean](ClockPhaseCodeMatch.lean) · [ClockPhaseCodeFourier.lean](ClockPhaseCodeFourier.lean)

## 322. Making approximate clock visits exact as a measurement

Translate the target to zero. Set $r_0=0$. Put each of the other 27 times in its own interval below the cutoff. By [simultaneous approximation](../../explainer/index.html#emergence/320), we can make the error in every energy phase less than $\varepsilon$. For any nonzero signed physical gap $x$ this leaves the [residual](../../explainer/index.html#proof/ClockNetwork.PhaseCode.error)
$$
 \left|\sum_k e^{ixr_k}\right|\le56\varepsilon .
$$
There are two phase errors per gap and 28 rows. This is not yet a complete measurement.

Give every selected row probability $p<1/28$. Put the auxiliary orthogonality rule from [section 315](../../explainer/index.html#emergence/315) earlier still. With auxiliary times $s_i$, weights $q_i$ and real kernels $k_{r_j}$, assign it new probabilities
$$
 w_i=q_i\left(1-p\sum_{j=0}^{27}k_{r_j}(s_i)\right).
$$
The zero frequency contributes 28 to the kernel sum. Every other frequency contributes at most $56\varepsilon$ in absolute value. Choose $\varepsilon$ so small that
$$
 p(28+745\cdot56\varepsilon)<1.
$$
Then every $w_i$ is **strictly positive**. The kernel identity gives [total mass](../../explainer/index.html#proof/ClockNetwork.PhaseCode.total) $1-28p$ and [exact cancellation](../../explainer/index.html#proof/ClockNetwork.PhaseCode.balance) of the remaining complex moments. The order of the argument matters. Choose the slack, visit the approximate phases, and solve the residual moment equations *before* claiming completeness. The frequency scale and conservation law are exact throughout.

**Files** [ClockPhaseCodeVisits.lean](ClockPhaseCodeVisits.lean) · [ClockPhaseCodeDefect.lean](ClockPhaseCodeDefect.lean) · [ClockPhaseCodeEnvelope.lean](ClockPhaseCodeEnvelope.lean) · [ClockPhaseCodeRemainder.lean](ClockPhaseCodeRemainder.lean)

## 323. How few outcomes can carry almost all the mass?

Normalize the extra weights by $1-28p$, preserve 372 complex moments by convex compression, then restore the scale. At most 745 auxiliary probabilities remain. Their times all precede the 28 selected ones. The resulting [773-label bound](../../explainer/index.html#proof/ClockNetwork.PhaseCode.heavy) is independent of $p$. As $p$ approaches $1/28$, the 28 selected times carry arbitrarily close to all of the probability.

If only the last reading matters, [compress the whole list](../../explainer/index.html#proof/ClockNetwork.PhaseCode.one) with one extra coordinate indicating the target. Now at most 746 labels remain. Distinct time stamps on both lists make the total probability at the target equal to its unique label probability. This keeps $p$ exact.

An exact endpoint would impose a separate condition. Write $v_t$ for the marker vector of phases at $t$, of squared norm 28. Completeness gives
$$
 \sum_i q_i|\langle v_t,v_i\rangle|^2=28.
$$
A single label with mass $1/28$ would exhaust this sum. **Every other phase vector would have to be exactly orthogonal to it.** The approximation proof does not supply those exact zeros. Nor does it rule them out.

**Files** [ClockPhaseCodeResidual.lean](ClockPhaseCodeResidual.lean) · [ClockPhaseCodePatch.lean](ClockPhaseCodePatch.lean) · [ClockPhaseCodeCombine.lean](ClockPhaseCodeCombine.lean) · [ClockPhaseCodeHeavy.lean](ClockPhaseCodeHeavy.lean) · [ClockPhaseCodeOne.lean](ClockPhaseCodeOne.lean)

## 324. An entropy infimum without a fixed outcome count

Use natural logarithms for the proof. From $q_i\le1/28$ we obtain
$$
 H=\sum_i -q_i\log q_i \ge \log 28.
$$
[Equality](../../explainer/index.html#proof/ClockNetwork.PhaseCode.equality) would require 28 probabilities all equal to $1/28$. A complete 28-label rule would in turn force equality by the probability cap.

What do the many small correction weights cost? Use a tangent bound at any $y>0$,
$$
 -x\log x\le -x\log y+y-x .
$$
Apply it at $1/28$ on the selected group and at $y$ on the residual group. Using the total weights $28p$ and $1-28p$ gives the [upper estimate](../../explainer/index.html#proof/ClockNetwork.PhaseCode.overhead)
$$
 H\le\log 28+773y-(1-28p)\log y .
$$
First take $y$ small. With that $y$ fixed, take $p$ close enough to $1/28$. Thus the [infimum](../../explainer/index.html#proof/ClockNetwork.PhaseCode.shannon) is $\log 28$ nats. Divide by $\log 2$ for bits. This is Shannon entropy of the time label alone, with the time values and measurement design known. It excludes how many digits one needs to specify a long time coordinate, and it says nothing about the physical duration of a test.

**Files** [ClockPhaseCodeEntropy.lean](ClockPhaseCodeEntropy.lean) · [ClockPhaseCodeEntropyBound.lean](ClockPhaseCodeEntropyBound.lean) · [ClockPhaseCodeShannon.lean](ClockPhaseCodeShannon.lean)

## 325. Two schedules with certified positive weights

At unit coupling put the target at zero and every earlier label below $-1{,}000$. Both examples use 745 earlier labels, each specified in millionths of a clock unit.

**Shorter schedule.** The distances range from 1,006.324069 to 6,726.236798 units. The target mass is $9/280$, or 90% of the ceiling.

**Longer schedule.** The distances range from 8,804.975468 to 1,823,113.800240 units. The target mass is $142857/4000000$, or 99.9999% of the ceiling.

These are feasible examples. The large separation in their spans gives no lower bound on the time range needed for a particular mass. Clock labels also need not represent the runtime of an apparatus.

**How to find candidates.** A label at the probability cap would force exact orthogonality. We searched for small local minima of the squared phase overlap $|\sum_j e^{i E_j u}|^2$, jittered nearby times to sample both sides, and used a linear program to propose a positive support. The stored supports are all the verifier needs from that search.

**What is certified.** At the positive distances $r_i$ the unknown weights obey
$$
 \begin{aligned}
 \sum_i w_i&=1-p,\\
 \sum_i w_i\cos(xr_i)&=-p,\\
 \sum_i w_i\sin(xr_i)&=0 .
 \end{aligned}
$$
There is one row for normalization and two per gap. Conjugation gives the same constraints at the desired negative times. The [real system](../../explainer/index.html#proof/ClockNetwork.PhaseCode.Certificate.solve) thus [suffices for an exact rule](../../explainer/index.html#proof/ClockNetwork.PhaseCode.Certificate.realization).

The [integer checker](../../explainer/index.html#check/time/check_clock_phase_code) isolates the roots and uses the [binary phase bounds](../../explainer/index.html#emergence/252) for both trigonometric rows. As in the [short-span certificate](../../explainer/index.html#emergence/255), a floating inverse is only a proposal. The computer bounds its defect using exact products of small integer pieces. On both lists, the contraction factor is below $0.1$, the solution error per entry is below $10^{-11}$ and each exact earlier weight exceeds $10^{-8}$. Lean verifies the [implication from the bounds](../../explainer/index.html#proof/ClockNetwork.PhaseCode.Certificate.contraction). The specific integer calculations for these two matrices run in Python. The separate [sharp supremum theorem](../../explainer/index.html#emergence/319) is entirely in Lean.

**Files** [ClockPhaseCodeSystem.lean](ClockPhaseCodeSystem.lean) · [ClockPhaseCodeCertified.lean](ClockPhaseCodeCertified.lean) · [ClockPhaseCodeContraction.lean](ClockPhaseCodeContraction.lean) · [check_clock_phase_code.py](check_clock_phase_code.py)

## 326. What is the best way to read a time stamp and a lamp?

The two stationary preparations are equally likely. Let $p_i$ and $n_i$ be the joint probabilities of time label $i$ and a lit lamp, one under each preparation. Write $q_i$ for the time probability shared by both. Set $\delta_i=p_i-n_i$.

For a lit lamp, choose the first preparation if $p_i\ge n_i$, otherwise the second. For an unlit lamp, the difference is $(q_i-p_i)-(q_i-n_i)=-\delta_i$. Reverse the choice. A [randomized decision](../../explainer/index.html#proof/ClockNetwork.LampDecision.bayes) only averages the two choices at each outcome. Thus [the best accuracy](../../explainer/index.html#proof/ClockNetwork.LampDecision.lamp) for these fixed records is
$$
 S_{\mathrm{full}}=\frac12+\frac12\sum_i|\delta_i|.
$$
The lamp by itself carries no information because the hidden-bit construction makes $\sum_i\delta_i=0$. The time by itself has the same law under either choice. The absolute values show how the two can work together.

If you remember only “zero or earlier”, $\delta_0=p$ for target mass $p$ and the sum over earlier labels is $-p$. The [optimal two-group score](../../explainer/index.html#proof/ClockNetwork.LampDecision.reversal) is exactly $1/2+p$. That explains the scope of the [53.57% ceiling](../../explainer/index.html#emergence/319).

**Files** [ClockLampDecisionBayes.lean](ClockLampDecisionBayes.lean) · [ClockLampDecisionLamp.lean](ClockLampDecisionLamp.lean) · [ClockLampDecisionTarget.lean](ClockLampDecisionTarget.lean)

## 327. How much does grouping the earlier times cost?

[Change the time resolution](../../explainer/index.html#time?lab=resolution). Leave the target flag separate. Order the 745 earlier labels from closest to farthest. Use $b$ bits of that order to group them. For labels $j=0,\ldots,744$ the earlier group number is
$$
 g_b(j)=\left\lfloor 2^b j/745\right\rfloor .
$$
At $b=0$ every earlier time joins one group. At $b=10$ each has its own. The grouping uses order in the list, so the resulting time intervals can have different widths.

For any grouping $g$ including the separate target group the [exact score](../../explainer/index.html#proof/ClockNetwork.LampDecision.grouped) is
$$
 S_g=\frac12+\frac12
 \sum_b\left|\sum_{g(i)=b}\delta_i\right|.
$$
Each additional bit subdivides the previous groups. Splitting a group can uncover differences of opposite signs which were cancelling. The triangle inequality proves [monotonicity](../../explainer/index.html#proof/ClockNetwork.LampDecision.refine_time), for any nested grouping. If even the target flag is lost, the two opposite total differences cancel and the [score is one half](../../explainer/index.html#proof/ClockNetwork.LampDecision.blind).

The bit count describes this specific display. An instrument designed solely to guess the preparation could save a decision directly, and would not need to transmit the whole time label.

**Files** [ClockLampDecisionPool.lean](ClockLampDecisionPool.lean) · [ClockLampDecisionLevels.lean](ClockLampDecisionLevels.lean)

## 328. The ranking reverses when the decoder can read the times

Keep the same stationary bit and the [same two schedules](../../explainer/index.html#emergence/325). Only change how much of the earlier record reaches the decoder.

| Earlier groups | Shorter schedule | Longer schedule |
| --- | --- | --- |
| 1 | 53.214% | 53.571% |
| 2 | 53.553% | 53.571% |
| 4 | 56.856% | 54.167% |
| 64 | 61.074% | 59.464% |
| 745 | 75.872% | 75.322% |

The longer schedule puts more weight at the target. The shorter one yields better full-record discrimination by **more than half a percentage point**. The ranking changes even though neither measurement nor preparation is adjusted as the records are coarsened. These scores optimize the decoder for each of two fixed measurements.

**Checking the numbers.** For the five occupied energies let $w_j$ be the lamp spectral weights. Under the bright preparation the lamp amplitude at $-r$ is $\sum_j w_j e^{i E_jr}$. The dark preparation multiplies the first two terms by the [triangle phases](../../explainer/index.html#emergence/237). Subtract the two squared moduli, then multiply by the probability of this time label.

The [integer interval calculation](../../explainer/index.html#check/time/check_clock_resolution) bounds each weight using the polynomial minor and derivative, encloses the square root in the triangle and bounds the phase rotations by binary powering. It carries those bounds and the [schedule weight errors](../../explainer/index.html#emergence/325) through the signed sums and absolute values. All 22 probabilities in the output have absolute errors below $10^{-7}$ before rounding for display. Lean proves the decision and grouping formulas. The numerical enclosures use Python.

**Files** [check_clock_resolution.py](check_clock_resolution.py)

## 329. An overlap bound for reading the time and lamp together

The [two observed scores](../../explainer/index.html#emergence/328) optimize guessing after a particular schedule has been chosen. How well could **any** complete phase schedule do with the same lamp and the same equally likely preparations?

Write $u,v$ for the lamp amplitude vectors in the two cases. At label $k$ let $U_k=\sum_j u_j e^{-iaE_j t_k}$ and define $V_k$ the same way. The chance of that label is $q_k$ under either preparation. With the lamp included, [the best fair score](../../explainer/index.html#proof/ClockNetwork.LampLimit.decoder) is
$$
 S=\frac12+\frac12\sum_k q_k
 \left|\,|U_k|^2-|V_k|^2\,\right|.
$$

Completeness kills all cross frequencies. Thus [the overlap](../../explainer/index.html#proof/ClockNetwork.LampLimit.gram) is preserved,
$$
 \sum_k q_k U_k\overline{V_k}=
 \sum_j u_j\overline{v_j}=L.
$$
Both weighted squared norms equal $W=\sum_j|u_j|^2=\sum_j|v_j|^2$. Adjust one global phase to make $L$ real and nonnegative. Each absolute difference is at most $|U_k+V_k|\,|U_k-V_k|$. Weighted Cauchy–Schwarz gives the [universal bound](../../explainer/index.html#proof/ClockNetwork.LampLimit.limit)
$$
 S\le\frac12+\mu,\qquad
 \mu=\sqrt{W^2-|L|^2}.
$$

The proof works with arbitrary finite amplitude vectors of equal squared norm. Requiring all the phases to arise from one real time per row is a further constraint on sharpness.

**Files** [ClockLampLimitModulus.lean](ClockLampLimitModulus.lean) · [ClockLampLimitComparison.lean](ClockLampLimitComparison.lean) · [ClockLampLimitBound.lean](ClockLampLimitBound.lean) · [ClockLampLimitWave.lean](ClockLampLimitWave.lean) · [ClockLampLimitReadout.lean](ClockLampLimitReadout.lean)

## 330. Five bands determine a physical lamp signal

The clock has 28 distinct interaction energies. For the [two preparations](../../explainer/index.html#emergence/237) in the five-word block, only indices 2, 8, 13, 18 and 24 contribute. At each occupied energy, applying the completion projector after the band projector returns a scalar times the starting word. [Every other band](../../explainer/index.html#proof/ClockNetwork.LampLimit.vanish) annihilates the starting word.

Let $w_j$ be the ratio of the lamp cofactor to the derivative of the block characteristic polynomial at the corresponding root. These are the **amplitude coefficients**, already squared spectral overlaps. For a nonzero coupling $a$ and a clock reading $t$ the [exact yes probability](../../explainer/index.html#proof/ClockNetwork.LampLimit.probability) is
$$
 \left|\sum_j \gamma_j w_j e^{-ia E_j t}\right|^2.
$$
The free energy contributes one common phase, which disappears. The bright input has all $\gamma_j=1$. The other input has $\gamma=(\alpha,\beta,1,1,1)$ with the [two cancelling phases](../../explainer/index.html#emergence/237). This derivation keeps all the degeneracies of the physical clock.

Multiply each listed weight by $10^{-11}$.

| Index | Lower | Upper |
| --- | --- | --- |
| 2 | 43396528776 | 43396528777 |
| 8 | 45420392519 | 45420392520 |
| 13 | 412241247 | 412241248 |
| 18 | 8706059398 | 8706059399 |
| 24 | 2064778057 | 2064778058 |

Lean [encloses the polynomials](../../explainer/index.html#proof/ClockNetwork.LampLimit.bounds) using monotonicity of powers at the certified positive root intervals. Each division uses the sign of the derivative at that root.

**Files** [ClockLampLimitWeights.lean](ClockLampLimitWeights.lean) · [ClockLampLimitResidues.lean](ClockLampLimitResidues.lean) · [ClockLampLimitFive.lean](ClockLampLimitFive.lean) · [ClockLampLimitSignal.lean](ClockLampLimitSignal.lean)

## 331. The cancellation triangle fixes the probability ceiling

Write $x,y$ for the first two weights, $z=1-x-y$ for the remaining weight and $T$ for the sum of the last three **squared** weights. Let $u=(x,y,w_3,w_4,w_5)$ and $v=(x\alpha,y\beta,w_3,w_4,w_5)$. The dark lamp at zero requires $x\alpha+y\beta+z=0$. The three sides fix the real cross terms by the cosine rule. In particular
$$
 2xy\,\mathrm{Re}(\alpha\bar\beta)=z^2-x^2-y^2.
$$
Substituting all three cross terms into the [overlap bound](../../explainer/index.html#emergence/329) removes the choice of orientation. Lean [derives](../../explainer/index.html#proof/ClockNetwork.LampLimit.formula)
$$
 \begin{aligned}
 W&=x^2+y^2+T,\\
 \mu^2&=xy(1-2z)+\frac{T(x+y-4xy)}{z}.
 \end{aligned}
$$
The [rational enclosure](../../explainer/index.html#proof/ClockNetwork.LampLimit.bracket) gives
$$
 0.900222613 < \tfrac12+\mu < 0.900222614.
$$

This is an upper bound on the best score from a complete time record and lamp. It applies even when there is no designated target label. A score that high would require a suitable schedule as well as a suitable decoder.

**Files** [ClockLampLimitTriangle.lean](ClockLampLimitTriangle.lean) · [ClockLampLimitFormula.lean](ClockLampLimitFormula.lean) · [ClockLampLimitValue.lean](ClockLampLimitValue.lean) · [ClockLampLimitInterval.lean](ClockLampLimitInterval.lean) · [ClockLampLimitBracket.lean](ClockLampLimitBracket.lean)

## 332. Perfect conditional information has a price

Suppose the instrument assigns total probability $p$ to time zero. On these rows the lamp perfectly identifies the preparation. Their contribution to the overlap is zero. Remove the rows without renormalizing. The remaining squared lengths are $W-p$ and $W$. Their overlap is still $L$, so the [residual bound](../../explainer/index.html#proof/ClockNetwork.LampLimit.residual) gives
$$
 (2S-1-p)^2\le (2W-p)^2-4|L|^2.
$$
Combining this with $2S-1\le 2\mu$ yields the simpler [linear penalty](../../explainer/index.html#proof/ClockNetwork.LampLimit.payment)
$$
 S+p\,\frac{W-\mu}{2\mu}\le \frac12+\mu .
$$

The [coefficient](../../explainer/index.html#proof/ClockNetwork.LampLimit.price_bounds) lies strictly between 0.00303 and 0.00304. The loss relative to the ceiling is therefore positive even if the decoder keeps the entire record. In any sequence tending to the ceiling, the total probability of the perfect reading must tend to zero. The bound allows additional loss.

[The physical theorem](../../explainer/index.html#proof/ClockNetwork.LampLimit.clock) fixes one pair of marked states before the schedule is selected. They are stationary eigenstates at the same energy, with identical states on either subsystem alone. Every complete finite phase schedule admits a conserved joint measurement. Every implementation with the specified reporting law gives [the same set of scores](../../explainer/index.html#proof/ClockNetwork.LampLimit.exact_scores) after arbitrary randomized decoding.

The model requires normalized sources, at least two ticks and the stated source energy pair. A nonzero coupling permits complete schedules. This result constrains one family of time and lamp records for a fixed hidden bit. A different joint measurement on the entire marked system has more freedom.

**Files** [ClockLampLimitPair.lean](ClockLampLimitPair.lean) · [ClockLampLimitDecoder.lean](ClockLampLimitDecoder.lean) · [ClockLampLimitRecords.lean](ClockLampLimitRecords.lean) · [ClockLampLimitResidual.lean](ClockLampLimitResidual.lean) · [ClockLampLimitPeak.lean](ClockLampLimitPeak.lean) · [ClockLampLimitClock.lean](ClockLampLimitClock.lean)

## 333. What if the phases could be chosen freely?

Can the [overlap bound](../../explainer/index.html#emergence/329) be attained? First separate the restriction of a real clock orbit from the restriction of a phase measurement. Suppose each outcome $k$ carries an arbitrary row $z(k)$ of unit complex numbers. Its weight $q_k$ is positive, the weights sum to one and the rows must satisfy
$$
 \mathbb E[z_i\overline{z_j}]=\delta_{ij}.
$$
Here $\mathbb E$ is the weighted average over rows. For amplitude vectors $u,v$ of matching magnitudes in every coordinate, let
$$
 \begin{aligned}
 M_{ij}&=u_i\overline{u_j}-v_i\overline{v_j},\\
 D(z)&=|u^T z|^2-|v^T z|^2.
 \end{aligned}
$$
We seek the largest $\mathbb E|D|/2$. For a physical lamp this is the gain over chance. For unrestricted amplitudes it is a homogeneous mathematical objective.

**A certificate for equality.** The diagonal of $M$ vanishes and [the squared entries sum](../../explainer/index.html#proof/ClockNetwork.LampFrame.trace) to $2\mu^2$. For positive $\mu$, try building two phase distributions with second moments
$$
 C_{\pm}=I\pm\overline M/\mu.
$$
Their equal mixture is complete. The [mean signed contrasts](../../explainer/index.html#proof/ClockNetwork.LampFrame.exact_mean) are $\pm 2\mu$, so averaging their absolute values gives at least $2\mu$. The [upper bound](../../explainer/index.html#proof/ClockNetwork.LampFrame.Pattern.limit) forces equality. This argument only needs the means. It avoids assuming signs for the individual rows.

**Files** [ClockLampFrameDraw.lean](ClockLampFrameDraw.lean) · [ClockLampFramePhase.lean](ClockLampFramePhase.lean) · [ClockLampFrameGain.lean](ClockLampFrameGain.lean) · [ClockLampFrameDifference.lean](ClockLampFrameDifference.lean) · [ClockLampFrameTarget.lean](ClockLampFrameTarget.lean)

## 334. Four outcomes solve the three-coordinate problem

For three coordinates, the determinant of $M$ vanishes because it is a difference of two rank-one matrices. The diagonal vanishes too. In either target matrix $C_\pm$ write $a=C_{23}, b=C_{31}, c=C_{12}$. Then [the three entries satisfy](../../explainer/index.html#proof/ClockNetwork.LampFrame.cyclic)
$$
 |a|^2+|b|^2+|c|^2=1,\qquad
 \mathrm{Re}(abc)=0 .
$$
The [known toroidal rank theorem](../../explainer/index.html#literature/9) already implies that two rows suffice for either sign. Here is a constructive derivation.

Fix the first phase at one. The others should have means $x=\bar c$ and $y=b$. [Factor the residual covariance](../../explainer/index.html#proof/ClockNetwork.LampFrame.deviation) using complex $l,k$ with
$$
 \begin{aligned}
 |l|^2&=1-|x|^2,\\
 |k|^2&=1-|y|^2,\\
 l\bar k&=a-x\bar y .
 \end{aligned}
$$
Seek two rows of the form $(1,x+s\lambda l,y+s\lambda k)$. Choose a unit direction $\lambda$ so the real projections of $x/l$ and $y/k$ on it coincide, say at $b_0$. A fixed coordinate imposes no constraint. The other [unit-modulus equations](../../explainer/index.html#proof/ClockNetwork.LampFrame.on_circle) now reduce to a single quadratic
$$
 s^2+2b_0s=1.
$$
Its roots have opposite signs. Assign the unique positive probabilities giving mean zero. The quadratic then forces the second moment of $s$ to equal one. The resulting phases [have exactly the required moments](../../explainer/index.html#proof/ClockNetwork.LampFrame.realize).

Using both signs [gives four rows](../../explainer/index.html#proof/ClockNetwork.LampFrame.core). When $\mu=0$ any complete pattern attains zero gain. Four is a sufficient outcome count.

**Files** [ClockLampFrameRoots.lean](ClockLampFrameRoots.lean) · [ClockLampFrameDirection.lean](ClockLampFrameDirection.lean) · [ClockLampFrameMoments.lean](ClockLampFrameMoments.lean) · [ClockLampFrameFactor.lean](ClockLampFrameFactor.lean) · [ClockLampFrameThree.lean](ClockLampFrameThree.lean) · [ClockLampFrameSigns.lean](ClockLampFrameSigns.lean) · [ClockLampFrameBlend.lean](ClockLampFrameBlend.lean) · [ClockLampFrameCore.lean](ClockLampFrameCore.lean)

## 335. Three phase changes suffice in any finite dimension

Suppose $v_i=u_i\gamma_{g(i)}$, where $g$ assigns each coordinate to one of three groups and the three $\gamma_j$ have modulus one. The groups can be empty. The [finite theorem](../../explainer/index.html#proof/ClockNetwork.LampFrame.maximum) says that the maximum gain among complete phase patterns is exactly $\mu$. There is no bound on the number of coordinates.

**Compress one group.** For any two coefficients $x,y$ choose a unit $d$ with $\mathrm{Re}(x\overline{yd})=0$. Then $x+yd$ and $x-yd$ have equal modulus. Toss a fair sign. Rotate both terms by the same phase so the sum is real and nonnegative. This produces [two random phases](../../explainer/index.html#proof/ClockNetwork.LampFrame.split) $a,b$ such that
$$
 \begin{aligned}
 xa+yb&=\sqrt{|x|^2+|y|^2},\\
 \mathbb E[a\bar b]&=0.
 \end{aligned}
$$
The first equality holds separately on every outcome. The second follows because the common rotation cancels, leaving opposite cross terms.

Repeat with a new coordinate and the accumulated sum of its group. All old phases in that group receive the same factor. Their zero cross terms survive. The result is [one coefficient per group](../../explainer/index.html#proof/ClockNetwork.LampFrame.groups), with exactly the same sum for both preparations after restoring the three relative phases.

**Restore the full pattern.** Draw the four-outcome solution on the three groups independently. Multiply each original phase by its group's phase. Pairs in the same group have zero correlation from the internal choices. Pairs from different groups have zero correlation from the last draw. Both the [overlap and the gain](../../explainer/index.html#proof/ClockNetwork.LampFrame.equality) are preserved.

The constructive bound of $4\cdot 2^n$ rows for $n$ coordinates counts even redundant binary choices. Whether more than three phase classes can obstruct equality remains a separate question.

**Files** [ClockLampFrameSplit.lean](ClockLampFrameSplit.lean) · [ClockLampFrameInsert.lean](ClockLampFrameInsert.lean) · [ClockLampFrameCollect.lean](ClockLampFrameCollect.lean) · [ClockLampFrameGroups.lean](ClockLampFrameGroups.lean) · [ClockLampFrameExpand.lean](ClockLampFrameExpand.lean) · [ClockLampFramePreserve.lean](ClockLampFramePreserve.lean) · [ClockLampFrameResult.lean](ClockLampFrameResult.lean)

## 336. Sixteen rows for the ideal lamp experiment

The two leading lamp components change phase separately. The last three keep phase one. This gives [exactly the required grouping](../../explainer/index.html#proof/ClockNetwork.LampFrame.ideal). Lean proves existence of an ideal complete pattern with at most 128 rows. We can use fewer.

The [independent interval experiment](../../explainer/index.html#check/time/check_clock_frame) groups the last three weights. It takes the four rows of the reduced problem and splits the tail twice with fair signs. This makes 16 rows. For positive coefficients $x,y$ the two phases multiplying the parent phase are
$$
 \frac{x\pm i y}{\sqrt{x^2+y^2}},\qquad
 \frac{y\mp i x}{\sqrt{x^2+y^2}}.
$$
The signs are paired. These factors preserve the parent amplitude and have mean cross product zero.

The calculation encloses all 80 phases, checks all 25 moments of the complete pattern and resolves the sign of the lamp difference on each row. Integer interval arithmetic gives a fair success in
$$
 (0.900222613186,\ 0.900222613187).
$$

**Physical limitation.** These are phases on five coordinates. The physical measurement requires a real time for each row and exact completeness on all 28 energy levels, including the 23 unoccupied levels. Neither requirement follows just from attaining the five-coordinate bound.

**Files** [ClockLampFrameFive.lean](ClockLampFrameFive.lean) · [check_clock_frame.py](check_clock_frame.py)

## 337. Putting the other 23 bands back

We want to realize a complete five-band phase pattern on the [actual spectrum](../../explainer/index.html#emergence/330). There are two obstacles. The extra coordinates must be uncorrelated with everything else, and each row must respect all integer relations of the 28 energies to be approachable by a real clock reading.

**First keep the five relative phases.** For a row $z$, take its five arguments, subtract their mean and pad the other coordinates with zeros. In every integer relation on the spectrum, [the five coefficients agree](../../explainer/index.html#proof/ClockNetwork.LampOrbit.uniform). The centered angles therefore contribute zero to every relation. Subtracting the mean multiplies the row by a common phase, invisible to the lamp.

**Then decorrelate the remaining bands.** Start with the [integer assignment](../../explainer/index.html#emergence/321) and replace the five occupied entries by their mean $12/5$. Their sum stays fixed. The remaining 23 entries are distinct integers, all different from $12/5$. Call this [modified assignment](../../explainer/index.html#proof/ClockNetwork.LampOrbit.fits) $c$. Add $t c_i$ to each angle, drawing $t$ independently from a complete finite phase schedule for the distinct values of $c$.

All cross terms between different assigned values now average to zero. Within the group at $12/5$, the original pattern already supplied zero cross terms. This gives [exact completeness](../../explainer/index.html#proof/ClockNetwork.LampOrbit.all) on all 28 bands. Each original row keeps [exactly its lamp score](../../explainer/index.html#proof/ClockNetwork.LampOrbit.unchanged).

This construction still uses an auxiliary angle. Its role is to specify a finite collection of compatible rows that can be approached by real clock readings.

**Files** [ClockLampOrbitPatch.lean](ClockLampOrbitPatch.lean) · [ClockLampOrbitTag.lean](ClockLampOrbitTag.lean) · [ClockLampOrbitAngles.lean](ClockLampOrbitAngles.lean) · [ClockLampOrbitFill.lean](ClockLampOrbitFill.lean) · [ClockLampOrbitExposure.lean](ClockLampOrbitExposure.lean)

## 338. Replacing ideal phases by real readings without losing completeness

Fix a nonzero coupling $a$, a phase tolerance $\varepsilon>0$ and any real cutoff $z$. For each compatible ideal row, [choose a time](../../explainer/index.html#proof/ClockNetwork.LampOrbit.visits) $r_k<z$ whose 28 phases are within $\varepsilon$ of their targets. There is no condition on the order or separation of the times. The estimate does not bound how far into the past the search may have to go.

Each pair product changes by at most $2\varepsilon$. With row probabilities $q_k$ summing to one, the same bound holds for every [unwanted frequency moment](../../explainer/index.html#proof/ClockNetwork.LampOrbit.defect).

**An exact correction.** Write $\Lambda$ for the at most 745 signed clock frequencies including zero. Take a second complete finite rule for $\Lambda$, also before the cutoff, with probabilities $b_j$ at times $s_j$. Define
$$
 \begin{aligned}
 K(t,s)&=\sum_{\omega\in\Lambda}e^{i\omega(t-s)},\\
 H(s)&=\sum_k q_k\,\mathrm{Re}\,K(r_k,s),\\
 \lambda&=\frac{1}{1+1491\varepsilon}.
 \end{aligned}
$$

Give the visited rows weights $\lambda q_k$. Add the auxiliary rows with weights $b_j(1-\lambda H(s_j))$. The [envelope](../../explainer/index.html#proof/ClockNetwork.LampOrbit.envelope) $H\le 1+1490\varepsilon$ makes each weight strictly positive. The [reproducing identity](../../explainer/index.html#proof/ClockNetwork.LampOrbit.reproduces) says the $b_jH(s_j)$ have exactly the same moments on $\Lambda$ as the unscaled visits. Thus the adjusted rule has [unit total weight](../../explainer/index.html#proof/ClockNetwork.LampOrbit.remainder) and [exact cancellation](../../explainer/index.html#proof/ClockNetwork.LampOrbit.exact_gap) of every nonzero clock gap.

Only the desired score is approximated. Each finite measurement satisfies all its normalization and conservation conditions exactly.

**Files** [ClockLampOrbitVisit.lean](ClockLampOrbitVisit.lean) · [ClockLampOrbitDefect.lean](ClockLampOrbitDefect.lean) · [ClockLampOrbitBudget.lean](ClockLampOrbitBudget.lean) · [ClockLampOrbitRepair.lean](ClockLampOrbitRepair.lean) · [ClockLampOrbitCombine.lean](ClockLampOrbitCombine.lean)

## 339. Why 745 distinct readings suffice

The many auxiliary rows in the [exact correction](../../explainer/index.html#emergence/338) can be discarded or reweighted without reducing the score. This step applies to **any real reward assigned to each time**.

Place each time's 372 complex gap phases in a column and append a real 1. The real dimension is $2\cdot372+1=745$. A dependence among columns gives a signed change of weights that preserves every moment, including normalization. Choose its sign so the expected reward cannot fall. [Move along that direction](../../explainer/index.html#proof/ClockNetwork.LampOrbit.descend) until the first weight reaches zero, then remove all zero weights.

The [remaining columns](../../explainer/index.html#proof/ClockNetwork.LampOrbit.sparse) are eventually linearly independent. Hence the reduced rule has [at most 745 distinct times](../../explainer/index.html#proof/ClockNetwork.LampOrbit.sparse_rule), chosen from the original times. This is a sufficient count, with no claim of minimality.

For this problem the reward at a time is half the absolute difference of the two lamp probabilities. Denote the ideal gain by $G$, the final gain by $G'$ and $C_u=\sum_j|u_j|$, with the analogous $C_v$. Each amplitude changes by at most $\varepsilon$ times its respective $C$. The [score estimate](../../explainer/index.html#proof/ClockNetwork.LampOrbit.quantitative) is
$$
 G-G'\le\varepsilon\left(C_u^2+C_v^2+1491\mu\right).
$$
The first two terms account for the visits. The last term bounds the loss from their reduced weight. The correction contributes nonnegative reward. The number of readings stays bounded even as the tolerated error tends to zero.

**Files** [ClockLampOrbitStability.lean](ClockLampOrbitStability.lean) · [ClockLampOrbitScore.lean](ClockLampOrbitScore.lean) · [ClockLampOrbitDescent.lean](ClockLampOrbitDescent.lean) · [ClockLampOrbitSparse.lean](ClockLampOrbitSparse.lean) · [ClockLampOrbitSelect.lean](ClockLampOrbitSelect.lean) · [ClockLampOrbitRate.lean](ClockLampOrbitRate.lean)

## 340. A sharp success limit for a stationary hidden bit

**The result.** There is a fixed pair of equally likely stationary preparations for which each subsystem separately reveals nothing about the bit. With the specified joint time and lamp record, the supremum of the probability of guessing correctly is
$$
 S_*=\frac12+\mu\simeq 0.900222613186.
$$
The [formula for $\mu$](../../explainer/index.html#emergence/331) uses just the five lamp weights. Lean [proves the physical statement](../../explainer/index.html#proof/ClockNetwork.LampOrbit.stationary) for normalized sources, at least two ticks, the given source energy pair and every nonzero coupling of either sign. The pair is chosen once, before the coupling, schedule and decoder.

The same supremum holds in both cases.

- Allow every finite complete phase schedule and any randomized decoder using its time and lamp record.
- Require at most 745 distinct real times and put **all of them strictly before any chosen cutoff**.

The free-phase solution gives the upper bound. The [transfer theorem](../../explainer/index.html#proof/ClockNetwork.LampOrbit.equivalent) identifies the upper bounds for both problems on these five bands. The visited and corrected rules have [the required conserved realizations](../../explainer/index.html#proof/ClockNetwork.LampOrbit.sharp), and their scores can approach the free-phase value arbitrarily closely.

**Endpoint question.** The theorem establishes a supremum. A schedule assigning positive probability to the perfectly informative time zero falls strictly short by the [target penalty](../../explainer/index.html#emergence/332). Exact attainment without that time is a separate question.

**Meaning for time.** A time label can reveal a stationary correlation even when the whole schedule lies on one side of a putative event. This is a comparison of measurements on alternative preparations. It supplies neither a sequence of interventions on one system nor a signal from the future. See the [literature comparison](../../explainer/index.html#literature/9).

**Files** [ClockLampOrbitTransfer.lean](ClockLampOrbitTransfer.lean) · [ClockLampOrbitPhysical.lean](ClockLampOrbitPhysical.lean) · [ClockLampOrbitClock.lean](ClockLampOrbitClock.lean)

## 341. An exact loss for each clock reading

What would it take to reach the [supremum](../../explainer/index.html#emergence/340) exactly? Let $U,V$ denote the two lamp amplitudes at a single time, and use $W,L,\mu$ from [the overlap calculation](../../explainer/index.html#emergence/329). Write $b=W+\mu$. At that time, form the residual
$$
 R=\begin{cases}
 bU-LV & |U|\le |V|,\\
 bV-\bar L U & |V|<|U| .
 \end{cases}
$$
The row penalty is $P(t)=|R|^2/(2\mu b)$. It is nonnegative. For a fixed complete schedule with weights $q_k$ and optimal decoding, Lean proves the [identity](../../explainer/index.html#proof/ClockNetwork.LampDeficit.deficit)
$$
 S_*-S=\sum_k q_k P(t_k).
$$
To see why, put
$$
 H=W(|U|^2+|V|^2)
     -2\,\mathrm{Re}(\bar L U\bar V).
$$
Expansion gives $P+\left|\,|U|^2-|V|^2\,\right|/2=H/(2\mu)$. By completeness the mean of $H$ is $2\mu^2$. The remaining absolute differences give the gain over chance.

**Equality criterion.** Every label has positive probability. A finite schedule [attains the ceiling](../../explainer/index.html#proof/ClockNetwork.LampDeficit.attain) exactly if every row has zero residual. This reduces the endpoint problem to finding a complete schedule supported entirely on such times. The formula is also useful for numerical work. Tiny deficits can be bounded directly from nonnegative quantities.

**Files** [ClockLampDeficitIdentity.lean](ClockLampDeficitIdentity.lean) · [ClockLampDeficitLocal.lean](ClockLampDeficitLocal.lean) · [ClockLampDeficitAverage.lean](ClockLampDeficitAverage.lean) · [ClockLampDeficitClock.lean](ClockLampDeficitClock.lean)

## 342. A whole neighborhood of the perfect reading is suppressed

Moving a perfectly informative label by a tiny amount cannot evade the [loss at time zero](../../explainer/index.html#emergence/332). For nonzero coupling $a$ let $p$ be the total probability assigned to $|at|\le 0.01$. For the fixed hidden bit and any decoder using the reported clock and lamp, the [neighborhood bound](../../explainer/index.html#proof/ClockNetwork.LampDeficit.budget) gives
$$
 p\le 600(S_*-S).
$$
In particular, a sequence converging to the optimum must assign **vanishing probability to this fixed interval**. The interval is expressed in scaled time, so it has physical coordinate width $0.02/|a|$ in the model.

**Proof.** The [first frequency moment](../../explainer/index.html#proof/ClockNetwork.LampDeficit.speed) $\sum_j w_j E_j$ of the five positive lamp weights is at most 1.02. Using the linear and quadratic terms of the complex exponential bound, [both amplitudes move](../../explainer/index.html#proof/ClockNetwork.LampDeficit.window) by at most 0.012. The bright modulus is at least 0.988 and the dark modulus is at most 0.012. The overlap exceeds 0.044 in modulus. These bounds force [each row penalty](../../explainer/index.html#proof/ClockNetwork.LampDeficit.separated) above $1/600$. Summing gives the claim.

The constants here are conservative. The necessary loss describes a particular readout and pair of stationary preparations. It does not rule out good conditional predictions near zero.

**Files** [ClockLampDeficitSeparation.lean](ClockLampDeficitSeparation.lean) · [ClockLampDeficitSpeed.lean](ClockLampDeficitSpeed.lean) · [ClockLampDeficitWindow.lean](ClockLampDeficitWindow.lean) · [ClockLampDeficitNeighborhood.lean](ClockLampDeficitNeighborhood.lean) · [ClockLampDeficitResult.lean](ClockLampDeficitResult.lean)

## 343. Two explicit schedules above 90 percent

At unit coupling, both time lists have **745 distinct real readings, all before −1000**. The same paired inputs and the same lamp are used. Neither list contains zero. These examples optimize the decoder given the complete label. They do not minimize the time range.

- The **shorter** schedule ranges from 1,049 to 23,825 units before zero and gives **90.00349%** success.
- The **longer** schedule ranges from 200,326 to 1,067,170,474 units before zero and gives **90.02226%** success.

The distances and percentages above are rounded. The [integer certificate](../../explainer/index.html#check/time/check_clock_deficit) encloses the shorter success between 0.900034918717 and 0.900034918719. For the longer schedule the [loss](../../explainer/index.html#emergence/341) satisfies
$$
 2.43670 \,10^{-13} < S_* - S <
 2.43671 \,10^{-13}.
$$
Every individual penalty in the longer schedule is below $10^{-12}$. The large difference in distances illustrates the cost hidden by a bound that only counts outcomes. This pair of examples gives no necessary relation between duration and accuracy.

**Finding times.** We searched near cancellations of each of the two residual amplitudes. The two largest terms suggest candidate times. A local adjustment uses all five terms. We then sought positive weights for the 745 real conditions, dropping candidate times until a square system remained. This search proposes the lists. The certificate can check them without repeating it.

**Certifying them.** The supplied integers specify negative times in units of $10^{-8}$. The code splits each distance into its integer and fractional parts and bounds both rotations by binary powering on an integer grid. It encloses the full moment matrix, checks a proposed inverse by an integer contraction test, and verifies that the exact solution for every listed probability exceeds $10^{-8}$. It then bounds the residual at each exact time and sums using the weight intervals.

Lean proves the score identity and the analytic existence theorem. Python supplies the interval enclosures for these particular lists. This is a statement about mathematical clock readings with exact weights, without a timing precision or implementation budget.

**Files** [check_clock_deficit.py](check_clock_deficit.py)

## 344. Can the joint statistics fix the order?

A clock with 28 energy levels gives a named outcome, say red, blue or green, along with a result from the system. Can an observer infer the order of those names from a precise estimate of the joint distribution? Leave the calibration of names to numerical readings unspecified.

**Result for this model.** Fix a complete finite time rule with nonzero coupling. For any positive error tolerance, choose any order of its labels, minimum spacing between those labels and latest allowed time. A second complete rule can meet all three requirements. Its joint probabilities on the named outcomes and system can be made uniformly close to the original ones, even allowing arbitrary tests on the system and counting the new outcomes. The replacement can require up to 745 extra readings, all earlier than the retained ones.

For instance one could keep the name red attached to almost the same system state while moving red from first to last. One replacement works for every input. In particular, choosing the order does not require knowing which hidden state was prepared.

**Where the freedom comes from.** Each row specifies a list of phases
$$
 z_i(t)=\exp(-\mathrm i a E_i t).
$$
For an existing time $t$, the phases respect every integer relation on the frequencies. The [recurrence argument](../../explainer/index.html#emergence/338) gives a finite length such that **every** interval of this length contains a visit within $\varepsilon$ of that row, in each complex coordinate. Take a common length for the finitely many rows. Lay out disjoint intervals in the desired order, leaving the requested gaps, and pick a visit in each.

This [ordered visit theorem](../../explainer/index.html#proof/ClockNetwork.LampOrder.revisit) works for every compatible phase pattern, even an ideal one specified without times. Visits alone give only approximate moment equations. The next step restores all equations exactly.

**Files** [ClockLampOrderRevisit.lean](ClockLampOrderRevisit.lean) · [ClockLampOrderPattern.lean](ClockLampOrderPattern.lean)

## 345. An exact rule with the labels rearranged

Let the old label weights be $q_k$. Keep each name on its new visit and assign it the weight $s q_k$, where
$$
 s=\frac{1}{1+1491\varepsilon}.
$$
The value $\varepsilon>0$ here measures the maximum phase discrepancy. The [positive correction](../../explainer/index.html#emergence/338) has total probability $1-s$ and can use times earlier than every visit by any requested margin.

**Keep the names.** A reduction of the whole schedule could drop a label that we wish to compare. Instead [reduce just the correction](../../explainer/index.html#proof/ClockNetwork.LampOrder.reduce). Normalize those probabilities, preserve all 372 complex moments by finite convex compression, then restore the mass. This costs at most $2\cdot372+1=745$ distinct extra times. Their presence is visible. They need no counterpart in the original schedule.

The [replay theorem](../../explainer/index.html#proof/ClockNetwork.LampOrder.replay) uses an injective numerical ranking of the names, with larger ranks assigned earlier times. For $m$ original names there are at most $m+745$ distinct readings in the new rule, including one for each name. There is no lower bound on spacings **among** the corrective readings. The theorem puts no upper bound on how far back the clock must reach.

**Files** [ClockLampOrderReduce.lean](ClockLampOrderReduce.lean) · [ClockLampOrderSchedule.lean](ClockLampOrderSchedule.lean) · [ClockLampOrderReplay.lean](ClockLampOrderReplay.lean)

## 346. One error bound for every system test

Pick a normalized input and a retained name. Let $u,v$ be the system states associated with that name under the two rules. Remove the unobservable phase from the common energy offset. The squared norm of their difference is a weighted average of the squared phase changes. The weights are the probabilities of the 28 orthogonal energy bands. Hence
$$
 \|u-v\|\le\varepsilon.
$$
The bound includes degenerate bands.

For any effect $0\le M\le I$ use $C=M-I/2$. The scalar shift cancels in the difference of probabilities. Since $M^2\le M$, both $Cu$ and $Cv$ have norm at most one half. The triangle and Cauchy inequalities give
$$
 |\langle M\rangle_u-\langle M\rangle_v|
 \le\|u-v\|.
$$
This [conditional bound](../../explainer/index.html#proof/ClockNetwork.LampOrder.conditional) allows a different test for every label.

**Keep every trial.** Let $P$ denote the old event probability and $Q$ the new one. The retained contribution is between $s(P-\varepsilon)$ and $s(P+\varepsilon)$. The correction contributes anywhere from zero to $1-s$. Thus
$$
 |Q-P|\le s\varepsilon+1-s
$$
and the right side is at most $1492\varepsilon$. Setting $\varepsilon=\delta/1493$ makes the error strictly below any specified $\delta>0$. The constants are sufficient bounds.

**Files** [ClockLampOrderEffect.lean](ClockLampOrderEffect.lean) · [ClockLampOrderFlow.lean](ClockLampOrderFlow.lean) · [ClockLampOrderFraction.lean](ClockLampOrderFraction.lean)

## 347. What an observer can and cannot infer

The [physical comparison](../../explainer/index.html#proof/ClockNetwork.LampOrder.physical) uses two actual joint measurements. In both, the effects commute with the joint energy. Both report the same chosen finite system measurement along with the time label. The system may have any finite degeneracies compatible with the 28 bands. The observer may mark any subset of system results at each label and count any subset of the extra outcomes too.

Extend the old distribution by zero on the new names. The bound in the [previous section](../../explainer/index.html#emergence/346) holds for every event, which bounds total variation distance. It holds simultaneously for all normalized inputs in the encoded stationary sectors. The order and the replacement rule are chosen before choosing the input or the system measurement.

**Consequence for relational time.** Without knowing the calibration, arbitrarily precise finite accuracy on these one-reading probabilities need not determine even whether red precedes blue. Calibration or restrictions on the duration of the clock can supply information that this comparison omits.

Three distinctions matter.

- The rules are different measurements. If numerical timestamps are reported, their values can distinguish the schedules directly.
- The theorem gives any positive tolerance. It does not assert equality at zero tolerance.
- These are statistics of one reading and its system output. They do not equate experiments that intervene at one event and check a later record.

**Files** [ClockLampOrderUniform.lean](ClockLampOrderUniform.lean) · [ClockLampOrderPhysical.lean](ClockLampOrderPhysical.lean)

## 348. Reading the lamp with one time bit

Can an observer recover the full advantage of the [stationary pair](../../explainer/index.html#emergence/340) while forgetting almost all the information on the dial? Keep one binary answer. Did the time fall before a cutoff $\theta$? Also keep the lamp. Every trial has one of four outcomes.

**Theorem.** For the same pair and every nonzero coupling, the [sharp success limit](../../explainer/index.html#proof/ClockNetwork.LampCut.stationary) is again about **90.02226%**. Choose in advance which side of the cutoff uses the lamp directly. On the other side reverse the decision. Either choice has the same supremum, with at most 745 distinct underlying clock readings.

The cutoff can be chosen with the schedule. All readings can precede any specified date. An arbitrarily large margin on both sides of the cut can be left empty. This protects the classification against a change of threshold within that gap. It does not control the effect of moving the actual clock times or changing the Hamiltonian.

**What the observer needs.** The four effects sum to the identity. Each commutes with the joint energy. They are sums of effects of the complete time and lamp readout and can be specified directly. A full timestamp need never appear in the observer's output. The theorem is about the information delivered. It does not turn the underlying clock into a two-level system.

The [construction](../../explainer/index.html#emergence/350) can depend on the two candidate states. It never depends on which is actually supplied.

**Files** [ClockLampCutClock.lean](ClockLampCutClock.lean) · [ClockLampCutPool.lean](ClockLampCutPool.lean) · [ClockLampCutReader.lean](ClockLampCutReader.lean) · [ClockLampCutParity.lean](ClockLampCutParity.lean)

## 349. The signal on either side of a cut

Write $\Delta_i$ for the difference between the two **joint** probabilities for label $i$ and lamp on, taking the first input minus the second. Each already includes the label weight. Both inputs have the same distribution of labels. They also have the same lamp statistics after forgetting the label, so $\sum_i\Delta_i=0$.

Define the accumulated difference
$$
 B(\theta)=\sum_{t_i<\theta}\Delta_i.
$$
For a fair input bit, direct decoding guesses the first input on an early lit lamp or a late dark one. Its success is $1/2+B(\theta)$. Reversing both decisions gives $1/2-B(\theta)$. The two scores add to one. At that fixed cut the [best possible score](../../explainer/index.html#proof/ClockNetwork.LampCut.best_cut), including randomized decisions on all four outcomes, is
$$
 S_{\mathrm{cut}}=\tfrac12+|B(\theta)|.
$$
This is the balanced binary decision calculation from the [full decoder](../../explainer/index.html#emergence/326) with two pooled rows. The full score is
$$
 S_{\mathrm{full}}=\tfrac12+\tfrac12\sum_i|\Delta_i|.
$$
If all positive differences are on one side and all negative differences on the other, then the cut loses nothing. Having the same lamp marginal on the two inputs makes the signal a correlation. Either bit alone still gives exactly chance.

**Files** [ClockLampCutDecision.lean](ClockLampCutDecision.lean) · [ClockLampCutAccuracy.lean](ClockLampCutAccuracy.lean) · [ClockLampCutBias.lean](ClockLampCutBias.lean) · [ClockLampCutValue.lean](ClockLampCutValue.lean)

## 350. Designing the clock for the cutoff

The proof works for any pair satisfying the hidden-bit hypotheses on this 28-band spectrum. Its [upper bounds coincide](../../explainer/index.html#proof/ClockNetwork.LampCut.same) with those for full time and lamp observations.

1. Start with any full rule. Mark each name with the lamp action that is optimal for that label. This uses the difference of the two *candidate* distributions.
2. Use the [reordering construction](../../explainer/index.html#emergence/344) with just two ranks. Leave a gap wider than twice the requested margin between the two groups. Place all corrective readings before them. Put the cutoff inside the gap. The proof covers an empty group too.
3. The [uniform estimate](../../explainer/index.html#emergence/346) controls the probability of guessing the first input on either preparation. The new parity score can therefore be made arbitrarily close to the old full optimum. This includes the corrective trials.
4. Freeze the cut and the meaning of both bits. Now every time has a fixed contribution per unit weight. Use the [linear elimination argument](../../explainer/index.html#emergence/339) on all the weights together. The reduced rule stays complete and the chosen score cannot decrease. At most 745 distinct times survive. Deleting times preserves the margin.

The [least upper bound](../../explainer/index.html#proof/ClockNetwork.LampCut.limit) follows by applying the argument to rules arbitrarily close to the full supremum. Conversely any one-cut rule can be decoded with the full label. This proves equality of suprema. Whether the actual orbit attains the endpoint at finite times is a separate [residual question](../../explainer/index.html#emergence/341).

**Files** [ClockLampCutThreshold.lean](ClockLampCutThreshold.lean) · [ClockLampCutAssign.lean](ClockLampCutAssign.lean) · [ClockLampCutApproximation.lean](ClockLampCutApproximation.lean) · [ClockLampCutCompress.lean](ClockLampCutCompress.lean) · [ClockLampCutSupremum.lean](ClockLampCutSupremum.lean)

## 351. Four schedules, one lamp and 2,984 cuts

[Move the cutoff](../../explainer/index.html#time?lab=order) across four schedules or switch which side uses the lamp directly.

**Same numerical cutoff, opposite interpretations.** At unit coupling take $\theta=-550{,}000{,}000$. Two schedules put no reading within 50,000,000 units of the cutoff. The input pair and lamp are identical. Only the schedules differ.

- In the **direct** schedule the earliest 372 readings all favor the first state when the lamp is on. The other 373 favor the second. The loss from the sharp ceiling lies between $2.73181$ and $2.73183$ times $10^{-12}$.
- In the **reverse** schedule the earliest 373 readings all favor the second state on a lit lamp. The other 372 favor the first. The loss lies between $2.99027$ and $2.99029$ times $10^{-12}$.

In both cases the [integer check](../../explainer/index.html#check/time/check_clock_cut) proves strict row signs. This means **no loss at all from replacing the full label by the cut** on these two particular rules. The small loss quoted above is from the clock rule itself. Both scores lie between 0.900222613183 and 0.900222613184.

**Why the arrangement matters.** The two [previous schedules](../../explainer/index.html#emergence/343) give over 90% with the full label. Yet the best chronological cut gives only **53.54358%** after the oldest 290 readings on the shorter schedule and **52.68523%** after 188 on the longer one. The signs are interleaved.

**Reproduction.** We searched for small [residuals](../../explainer/index.html#emergence/341) separately for each sign in two disjoint time ranges and reduced the positive supports. The tab-separated data in `studies/formal/clock_cuts.tsv` store times as signed integers in units of $10^{-8}$, oldest first. The remaining two columns give cumulative clock probability and accumulated lamp difference after that row, in billionths. The checker reconstructs positive weights and all contrasts with integer intervals. It bounds every cumulative entry to within $5\cdot10^{-9}$ and checks all 746 possible split positions per schedule, including empty groups. Lean verifies the general formulas. The schedule-specific enclosures are Python certificates.

**Files** [check_clock_cut.py](check_clock_cut.py)

## 352. Which signals can appear in time order?

The [cutoff lab](../../explainer/index.html#time?lab=order) shows four different curves. How much freedom is there to shape the whole curve? Read the same stationary hidden pair, with the same lamp. Partition a finite set of clock readings into successive groups. In each group $j$ take the difference
$$
 x_j=\Pr_1(j,\text{lit})-\Pr_2(j,\text{lit}).
$$
These are **joint** probabilities. The subscripts name the two candidate inputs. No trial is discarded. Call the vector of differences a profile. The graph for a moving cutoff is its running sum, shifted up by one half for direct decoding.

**Theorem for the 28-band clock.** Write $\mu$ for the full optimal advantage, about 0.40022261318626. For each finite number of groups the [closure of the achievable profiles](../../explainer/index.html#proof/ClockNetwork.LampProfile.stationary) consists exactly of
$$
 \sum_j x_j=0,
 \qquad V(x)\le\mu,
$$
where $V(x)=\frac12\sum_j|x_j|$. Every zero-sum profile with **strict** inequality is realized exactly. This includes zero components and the identically zero profile.

For $n+1$ groups these conclusions still hold with at most $745+n$ distinct times. The groups can be separated by any prescribed finite gap and placed before any deadline. The coupling must be nonzero. The times and group boundaries are chosen as part of the measurement. A group with no surviving times is allowed.

**A stronger feature of the construction.** While fixing the profile exactly in the interior, the full record can still give success arbitrarily close to $1/2+\mu$. Even a completely flat curve at the chosen boundaries is consistent with a very informative clock and lamp record at higher resolution.

This freedom concerns the chosen one-reading measurement. It makes no assertion about repeatedly acting on the same system.

**Files** [ClockLampProfileClock.lean](ClockLampProfileClock.lean) · [ClockLampProfileClosure.lean](ClockLampProfileClosure.lean) · [ClockLampProfileInterior.lean](ClockLampProfileInterior.lean)

## 353. The budget for a rise or a fall

Let $\Delta_i$ be the lit-lamp difference at an individual time. The lamp alone gives no information, hence the sum of all differences is zero. Their positive total equals the absolute value of their negative total. Both equal $V(\Delta)$.

The [full decoder](../../explainer/index.html#emergence/349) succeeds with probability $1/2+V(\Delta)$. Pooling by group adds the corresponding differences. The triangle inequality gives
$$
 V(x)\le V(\Delta)\le\mu.
$$
The first inequality holds even if the groups are scattered in time. Chronological order enters the converse.

**Operational check.** The [measurement theorem](../../explainer/index.html#proof/ClockNetwork.LampProfile.readout) constructs a joint POVM commuting with the energy. Starting from its probabilities, optimal decoding after grouping the labels gives exactly $1/2+V(x)$, including all randomized decoders. Keeping all labels gives the larger or equal score above.

For example, take three successive differences $(0.14,-0.27,0.13)$. The running sum goes from zero to 0.14, down to −0.13, then back to zero. The three-group score is 77%. A cut after group one gives 64% with the earlier-direct interpretation. Moving it past group two gives 63% with the opposite interpretation. The full record can come arbitrarily close to 90.02226%.

**Files** [ClockLampProfileVariation.lean](ClockLampProfileVariation.lean) · [ClockLampProfileAllowed.lean](ClockLampProfileAllowed.lean) · [ClockLampProfileReadout.lean](ClockLampProfileReadout.lean)

## 354. Visit first, choose probabilities afterwards

Here is why approximate recurrence can lead to **exact** signed differences. Start with a complete rule whose advantage $P$ exceeds both the required $V(x)$ and the desired lower bound on full performance. This is possible by the [sharp supremum](../../explainer/index.html#emergence/340). Keep the positive and negative rows in separate lists. Put ties on the positive list.

**Prepare a table of actual times.** Make a copy of every old label in every desired group. Before changing times, any split into positive fractions summing to one for each original label leaves its contribution to the moment equations unchanged. Use the [ordered visits](../../explainer/index.html#emergence/344) to find one time near each requested phase vector. The choice of visits is independent of the fractions.

Moving the phase vector by less than $\varepsilon$ in each coordinate changes each input's lamp probability by at most $\varepsilon$. Their difference changes by at most $2\varepsilon$. Weight this by the original label probability and sum within each list.

After reserving the [correction mass](../../explainer/index.html#emergence/345), write $u_j$ for what the positive list would contribute if entirely sent to group $j$. Write $-w_j$ for the analogous negative contribution. Both $u_j$ and $w_j$ are at least
$$
 p=\frac{P-2\varepsilon}{1+1491\varepsilon}.
$$
Choose $\varepsilon$ small enough to keep $p$ above both required bounds. The next step uses these **actual** contributions. Individual rows need not keep their old signs.

**Files** [ClockLampProfileDuplicate.lean](ClockLampProfileDuplicate.lean) · [ClockLampProfilePlace.lean](ClockLampProfilePlace.lean) · [ClockLampProfileSignal.lean](ClockLampProfileSignal.lean) · [ClockLampProfileCapacity.lean](ClockLampProfileCapacity.lean)

## 355. Balancing the groups exactly

Let $x_j^+=\max(x_j,0)$ and $x_j^-=\max(-x_j,0)$. Each list sums to $V(x)$. Choose $\eta>0$ so that
$$
 V(x)+(n+1)\eta<p.
$$
For each group the initial fractions of the positive and negative lists are respectively
$$
 l_j=\frac{x_j^++\eta}{u_j},
 \quad m_j=\frac{x_j^-+\eta}{w_j}.
$$
They are strictly positive even when the requested signal is zero. The fractions in each list sum to less than one. Put each leftover fraction into the **first** group.

For every later group the net signal is exactly
$$
 l_j u_j-m_j w_j=x_j.
$$
All remaining correction times go earlier than the visits, into the first group. They restore the clock's Fourier equations. Since the resulting differences sum to zero, the first group must also have the requested value.

**Why the full information survives.** Taking absolute values before grouping contributes at least $l_j u_j+m_j w_j$ for the visits in group $j$, with the adjusted fractions in the first group. Across all groups that is at least $2p$. Corrective rows cannot decrease the absolute sum. The [exact construction](../../explainer/index.html#proof/ClockNetwork.LampProfile.deliver) therefore retains at least $p$ full advantage.

**Files** [ClockLampProfileReserve.lean](ClockLampProfileReserve.lean) · [ClockLampProfileAllocate.lean](ClockLampProfileAllocate.lean) · [ClockLampProfileDivide.lean](ClockLampProfileDivide.lean) · [ClockLampProfileBin.lean](ClockLampProfileBin.lean) · [ClockLampProfileCalendar.lean](ClockLampProfileCalendar.lean) · [ClockLampProfileRealize.lean](ClockLampProfileRealize.lean)

## 356. Only one extra constraint per boundary

The visit table may be huge. There is a smaller measurement with the **same** profile.

Preserve the 745 original real moment coordinates, including the total probability. For each group after the first add one coordinate, the lamp probability difference at that time if the time belongs to the group and zero otherwise. The resulting weighted sums pin down those $n$ group differences. The earliest group follows from the zero total.

Apply [positive elimination](../../explainer/index.html#emergence/339) to this augmented vector. Choose the direction that does not decrease the weighted absolute lamp response. Surviving columns are independent, so there are at most $745+n$. Equal times have equal group labels by the strict separation, and hence equal columns. The surviving times are distinct. The argument gives a sufficient count without a minimality claim.

For a boundary sequence, multiply the whole vector by a factor just below one. The scaled profile is in the strict region and admits the same count. Taking the factor to one proves the [closure statement](../../explainer/index.html#proof/ClockNetwork.LampProfile.region). Neither the times nor the measurement weights have to converge. If a boundary profile itself is attained, its full-label score must attain the [limiting ceiling](../../explainer/index.html#emergence/341) too.

**Files** [ClockLampProfileMoments.lean](ClockLampProfileMoments.lean) · [ClockLampProfileThin.lean](ClockLampProfileThin.lean)

## 357. Which cutoff curves are possible?

Imagine sliding a divider along **one** ordered clock record. Before the divider, a lit lamp predicts the first input. At and after it, a dark lamp predicts the first input. The two stationary inputs are equally likely. At the two ends of the record this rule is just a lamp test and succeeds half the time.

Choose any finite number of increasing cuts. Write $y_j$ for the success rate at the $j$th cut minus one half. Append a zero at each end. Call the successive differences of this extended list $\Delta y$. The [exact region in closure](../../explainer/index.html#proof/ClockNetwork.LampPath.stationary) is
$$
 \frac12\sum_i |(\Delta y)_i|\le\mu,
$$
where $\mu$ is the [full-label advantage](../../explainer/index.html#emergence/340), about 0.40022261318626. Every list satisfying the strict inequality is exactly achievable. One can keep the full-label success as close to $1/2+\mu$ as desired at the same time.

**Example.** A rise to 80% and a fall to 35% would require $0.30+0.15=0.45$ of advantage. It is impossible on one schedule. A rise to 80% and a fall to 40% requires 0.40 and is possible. Both calculations include the final return to 50%.

The theorem allows the schedule and the locations of the cuts to be designed together, for normalized sources, at least two ticks and nonzero coupling. It characterizes samples of the curve. It does not prescribe the behavior between sampled cuts or assume a fixed grid of dates.

**Files** [ClockLampPathSum.lean](ClockLampPathSum.lean) · [ClockLampPathInverse.lean](ClockLampPathInverse.lean) · [ClockLampPathTrace.lean](ClockLampPathTrace.lean) · [ClockLampPathClock.lean](ClockLampPathClock.lean)

## 358. Putting actual cutoffs between the readings

**From times to differences.** Assign each reading to the first cutoff strictly after it, or to the last group if none remains. For each cutoff the accumulated lamp difference is exactly the [direct rule's advantage](../../explainer/index.html#emergence/349). Subtracting successive sums recovers the [group profile](../../explainer/index.html#emergence/352). This proves necessity, even for tied cutoffs.

**From differences to times.** First realize the wanted profile with large gaps between its groups. We need increasing cutoffs even when several successive groups are empty. For each cut use the earliest reading still to come as an upper bound, or the deadline when there is none. These bounds are nondecreasing. Subtract progressively smaller offsets from them. The [construction](../../explainer/index.html#proof/ClockNetwork.LampPath.place) leaves a margin of more than $d$ on each side of every cut. For $n$ cuts it suffices to reserve gaps of
$$
 2d+n(2d+1)
$$
and to finish by that much before the requested deadline. Here $d\ge 0$ is arbitrary. The cutoffs differ by more than $2d$.

The [interior proof](../../explainer/index.html#proof/ClockNetwork.LampPath.interior) uses at most $745+n$ distinct times. The [closure proof](../../explainer/index.html#proof/ClockNetwork.LampPath.region) shrinks a boundary list towards zero and uses continuity of the difference and partial-sum maps. It makes no assertion that a rule attains the boundary.

**Files** [ClockLampPathThresholds.lean](ClockLampPathThresholds.lean) · [ClockLampPathBoundary.lean](ClockLampPathBoundary.lean) · [ClockLampPathPlace.lean](ClockLampPathPlace.lean) · [ClockLampPathInterior.lean](ClockLampPathInterior.lean) · [ClockLampPathClosure.lean](ClockLampPathClosure.lean)

## 359. How well can both interpretations work on the same clock?

Keep the joint measurement fixed. Use the [direct convention](../../explainer/index.html#emergence/349) at one cutoff and its reverse at another. What can be guaranteed whichever convention is required? If the cutoff had to stay fixed too, the two scores would sum to one. If each convention had its own clock, [each could approach 90.02226%](../../explainer/index.html#emergence/348).

**With one clock and two cutoffs**, write $D$ and $R$ for the two scores. Their sum is bounded by
$$
 D+R\le 1+\mu.
$$
Indeed, its excess over one is the difference between two values of the cutoff curve. The path starts and ends at zero. Half its total variation must cover any one such jump. The inequality holds for either order of the cuts.

Conversely choose any two nonnegative advantages $l,r$ with $l+r<\mu$. Request the two values $l,-r$. They use exactly $l+r$ of variation after division by two. By [exact realization](../../explainer/index.html#proof/ClockNetwork.LampPath.split), 747 distinct times suffice to hit both scores exactly while retaining nearly optimal full-label performance.

**The best guaranteed score** is therefore
$$
 \sup\min(D,R)=\frac12+\frac{\mu}{2},
$$
about **70.01113%**. The [proof with physical readout](../../explainer/index.html#proof/ClockNetwork.LampPath.common) uses one energy-conserving joint measurement. Either four-outcome readout can be obtained by grouping its outcomes. To choose which cutoff to use after the measurement one must keep enough information to distinguish the three time ranges.

**Why 746 times suffice for the supremum.** Ask for equal advantages just below $\mu/2$. Preserve only the difference of the two scores as a 746th linear constraint along with the clock moments. [Remove dependent columns](../../explainer/index.html#proof/ClockNetwork.LampPath.improve) without decreasing the direct score. The reverse score then cannot decrease either. For the constructed order of cutoffs the two scores also satisfy
$$
 D+R\le \tfrac12+S_{\mathrm{full}}.
$$
Hence the full record still approaches its own ceiling. The proof gives an upper bound on support size. Minimality is open.

**Files** [ClockLampPathTwo.lean](ClockLampPathTwo.lean) · [ClockLampPathTradeoff.lean](ClockLampPathTradeoff.lean) · [ClockLampPathPhysical.lean](ClockLampPathPhysical.lean) · [ClockLampPathReduce.lean](ClockLampPathReduce.lean) · [ClockLampPathPair.lean](ClockLampPathPair.lean) · [ClockLampPathBalanced.lean](ClockLampPathBalanced.lean)

## 360. A balanced 746-reading example

At unit coupling, take cutoffs **−830 million** and **−225 million**. Every reading is more than 20 million units from both cutoffs. For the first input minus the second, the joint lamp-on differences have three consecutive blocks.

| Block | Count | Sign | Sum |
|---|---:|---|---:|
| Early | 182 | + | $b$ |
| Middle | 374 | − | $-2b$ |
| Late | 190 | + | $b$ |

The direct rule at the first cut and the reverse rule at the second have [exactly equal advantages](../../explainer/index.html#proof/ClockNetwork.LampPath.balanced) of $b$. Full labels give $2b$. Both cutoff scores lie strictly between **0.70011130659155246282** and **0.70011130659155246283**. Each falls short of its common guarantee limit by less than $1.58\cdot 10^{-12}$.

**How to check the example.** We searched for low [single-row loss](../../explainer/index.html#emergence/341) with the desired signs. The [certificate](../../explainer/index.html#check/time/check_clock_balanced) takes only the proposed time coordinates from `studies/formal/clock_balanced.tsv`. It encloses all 745 clock coefficients per time and adds one row for the difference of the two end sums. The [inverse test](../../explainer/index.html#proof/ClockNetwork.PhaseCode.Certificate.contraction) shows that the exact linear system has a positive solution. Each weight exceeds 0.00005. Exact balance comes from solving this augmented system. Two numerically overlapping intervals alone would be insufficient.

The Python certificate bounds the score using the shortfall formula, checks both cumulative sums independently and verifies the rounded display data to within five parts per billion. Lean proves the general sign calculation and the limiting optimization.

**Files** [ClockLampPathEqual.lean](ClockLampPathEqual.lean) · [check_clock_balanced.py](check_clock_balanced.py)

## 361. A unique clock reading that keeps almost returning

Can a finite stationary clock identify a date without ever quite repeating? In this example the answer depends on whether one knows an exact probability or has to estimate it from trials.

Take the [bright and dark words](../../explainer/index.html#emergence/237) with their common marker. Hold the inputs fixed. At setting $t$ let $p(t)$ and $q(t)$ be the probabilities of a lit lamp for the bright and dark inputs respectively. Each setting is a [binary effect commuting with total energy](../../explainer/index.html#proof/ClockNetwork.LampReturn.stationary). It returns the probability on the whole sample, without needing a rare marker click.

Write $C(t)=p(t)-q(t)$. For normalized sources, at least two ticks and any nonzero coupling, the checked result is
$$
 \begin{aligned}
 p(t)=1&\iff t=0,\\
 q(t)&<1,\\
 |C(t)|=1&\iff t=0.
 \end{aligned}
$$
Thus the [whole translated curve](../../explainer/index.html#proof/ClockNetwork.LampReturn.Calibrated.distinguish) identifies its offset uniquely. If $C(x+r)=C(y+r)$ for every probe offset $r$, put $r=-y$. Only the origin gives contrast one, so $x=y$. A single intermediate lamp probability need not identify its date.

**What zero means.** Zero is the calibrated alignment of the prepared word and the test. A change of convention moves the peak. There is no claim of an absolute beginning. Even on the same state and with the same readout family, a finite observer faces a [different problem](../../explainer/index.html#emergence/364).

**Files** [ClockLampReturnDifference.lean](ClockLampReturnDifference.lean) · [ClockLampReturnClock.lean](ClockLampReturnClock.lean)

## 362. Why the peak cannot repeat

On the five occupied levels let $w_i$ be the lamp residues and $z_i$ the unit phases, including any phase applied at preparation. The detected probability is $|c|^2$, where $c=\sum_i w_i z_i$. The [residues](../../explainer/index.html#emergence/236) are positive and sum to one. Expanding a square gives
$$
 1-|c|^2=\sum_i w_i|z_i-c|^2.
$$
At a peak of height one [all five phases coincide](../../explainer/index.html#proof/ClockNetwork.LampReturn.aligned), however small some of the weights are.

The dark preparation changes only the first two phases. For either input, alignment of the untouched three requires both gaps from levels 13 and 18 to level 24 to complete integer turns. Call their angular frequencies $u,v$. If $ut=2\pi k$ and $vt=2\pi l$, then
$$
 (lu-kv)t=0.
$$
At nonzero $t$, [independence of the two gaps](../../explainer/index.html#emergence/260) would force both integers to vanish, contradicting the nonzero frequencies. Hence $t=0$. The [stronger peak criterion](../../explainer/index.html#proof/ClockNetwork.LampReturn.peak) also forces both phase changes to be trivial. The dark input has zero probability there.

On any compact set excluding zero, [continuity gives a positive gap](../../explainer/index.html#proof/ClockNetwork.LampReturn.Calibrated.gap) below one for $|C|$. A finite date range and a minimum tolerated error in date therefore change the problem substantially.

**Files** [ClockLampReturnPeriod.lean](ClockLampReturnPeriod.lean) · [ClockLampReturnVariance.lean](ClockLampReturnVariance.lean) · [ClockLampReturnMass.lean](ClockLampReturnMass.lean) · [ClockLampReturnPeak.lean](ClockLampReturnPeak.lean) · [ClockLampReturnWindow.lean](ClockLampReturnWindow.lean)

## 363. The same remote shift fools every setting

Fix the 28 energies and the coupling $a$. Approach the all-ones phase vector using [simultaneous recurrence](../../explainer/index.html#emergence/320). For any $\eta>0$ the [common near periods](../../explainer/index.html#proof/ClockNetwork.LampReturn.common) occur in every sufficiently long interval of either sign. For one such shift $\tau$ and each energy $E_i$,
$$
 |e^{-ia E_i\tau}-1|<\eta.
$$
Multiplying by the phase at any $t$ preserves this distance. The shift therefore works **at every starting time simultaneously**.

On a normalized input the squared distance of the two evolved vectors, ignoring a global phase, is the sum of the squared phase errors weighted by band probabilities. It is at most $\eta^2$. By the [effect bound](../../explainer/index.html#proof/ClockNetwork.LampOrder.conditional) **every** binary measurement on the conditional system changes its probability by at most $\eta$. The choice of preparation, the detector and any extra delay can depend on the candidate dates. No dimension factor appears.

For the [stationary lamp pair](../../explainer/index.html#proof/ClockNetwork.LampReturn.physical) the difference between the two contrasts is at most $2\eta$. Thus the whole translated curve can approach itself uniformly for unbounded shifts even though no nonzero shift preserves it exactly. This compares conditional responses at settings of the same family. [Replaying a sequence by changing the measurement](../../explainer/index.html#emergence/347) is a separate result.

**Files** [ClockLampReturnRecur.lean](ClockLampReturnRecur.lean) · [ClockLampReturnProtocol.lean](ClockLampReturnProtocol.lean)

## 364. Can adaptive tests identify a date?

Here is an operational limitation with exact quantifiers. Pick $m\ge1$ and a budget of $N$ trials. The unknown date is uniform on
$$
 t,\ t+\tau,\ \ldots,\ t+(m-1)\tau .
$$
The observer knows the whole list. Each trial allows a fresh normalized preparation, any additive delay and a binary system effect, using the fixed clock spectrum and coupling. Earlier answers can determine all three choices. A final guess can be randomized. Abstaining counts as a miss.

**The [best uniform guarantee](../../explainer/index.html#proof/ClockNetwork.LampReturn.chance) is precisely $1/m$.** This holds with any prescribed positive lower bound on the spacing, however large, even when the best strategy is chosen separately for each list. It does not mean that any particular list is hard.

**Proof.** Choose a [common near period](../../explainer/index.html#emergence/363) as the spacing. Moving $j$ steps from the first date changes any one yes probability by at most $j\eta$. At a branch of the decision tree the change in the probability of one final report is bounded by the largest change in the two subtrees plus this one-step cost. This uses that a continuation has probability between zero and one. [Induction on the tree](../../explainer/index.html#proof/ClockNetwork.LampReturn.Plan.adaptive) thus gives at most $Nj\eta$.

At the first date all $m$ report probabilities sum to at most one. Compare every correct report to its probability there and average. The success rate is bounded by
$$
 \frac{1}{m}+Nm\eta .
$$
We may take $\eta$ as small as needed before choosing the spacing. The resulting [hard spacings](../../explainer/index.html#proof/ClockNetwork.LampReturn.ambiguous) occur in every sufficiently long interval and work for every starting date. Uniform guessing proves the matching lower bound.

**Scope.** The theorem applies to fresh trials with classical feedback and a fixed trial bound. It allows any other binary question with the same response bound. It does not model coherent memory across queries, changes in the spectrum or a second source of date information. It concerns inference of the unknown offset. The question of direction is separate.

**Files** [ClockLampReturnQuery.lean](ClockLampReturnQuery.lean) · [ClockLampReturnAdaptive.lean](ClockLampReturnAdaptive.lean) · [ClockLampReturnGuess.lean](ClockLampReturnGuess.lean) · [ClockLampReturnHorizon.lean](ClockLampReturnHorizon.lean)

## 365. Can this stationary clock distinguish the two directions?

**Yes, relative to two calibrated inputs.** Use the [stationary bright and dark pair](../../explainer/index.html#emergence/361). At each setting, measure the same completion light on both preparations. Write $C=p-q$ for the difference of the two probabilities.

An instrument presents 14 settings numbered $k=0,\ldots,13$. It has an unknown origin $t$ and one of two orientations. At setting $k$ the contrast is
$$
 C(t+kh)\quad\text{or}\quad C(t-kh).
$$
The choice of sign and the origin are the same throughout the experiment. Set the signed step by $ah=6.912$, where $a$ is the known nonzero coupling. Each setting is a conserved binary test on the same stationary pair. Use fresh copies to estimate each probability.

**Lean result.** The [14 exact contrasts](../../explainer/index.html#proof/ClockNetwork.LampDirection.stationary) determine both $t$ and the sign. A single decoder recovers the sign with **a positive error margin uniform over all origins**. The [proof for the stored filters](../../explainer/index.html#emergence/383) gives a concrete tolerance of **0.045 per contrast** in Lean. There is also an [independent numerical check](../../explainer/index.html#emergence/370). The [date limitation](../../explainer/index.html#emergence/364) still applies to finite trials.

[Change the origin or mirror the inputs in the experiment](../../explainer/index.html#time?lab=direction). The [literature comparison](../../explainer/index.html#literature/10) explains why this question differs from reversing the measurement history of a single system.

**Where the direction comes from.** The phase of the second input, the identity of each preparation and a common scale are calibrated. Conjugating the preparation phases and reversing the parameter together leave the probability data invariant. The experiment tests which way a proposed sequence runs relative to that calibration. It does not establish an absolute future, causal influence between the trials or a thermodynamic arrow.

**Files** [ClockLampDirectionClock.lean](ClockLampDirectionClock.lean) · [ClockLampDirectionDecision.lean](ClockLampDirectionDecision.lean)

## 366. The 14 frequencies in a lamp difference

Number the five occupied bands from 0 to 4 within the [010 block](../../explainer/index.html#emergence/260). Write $w_i$ for their positive weights and $d=(\alpha,\beta,1,1,1)$ for the multipliers of the dark word. Expanding the two squared amplitudes yields
$$
 C(t)=\sum_{i,j} c_{ij}e^{i\omega_{ij}t},
$$
with
$$
 \begin{aligned}
 \omega_{ij}&=a(E_j-E_i),\\
 c_{ij}&=w_iw_j(1-d_i\bar d_j).
 \end{aligned}
$$
There is no constant term. All contributions involving only the three untouched bands also vanish. Since $\alpha,\beta,1$ close a [strict triangle](../../explainer/index.html#emergence/237) with the three positive weights, they are pairwise different. The [remaining ordered pairs](../../explainer/index.html#proof/ClockNetwork.LampDirection.spectrum) consist of 01, the six pairs joining one changed and one unchanged band, and their reverses.

At unknown origin $t$, define the forward coefficients by
$$
 b_{ij}=c_{ij}e^{i\omega_{ij}t}.
$$
Reversing the sign of the offsets replaces all these coefficients by their conjugates because the observed contrast is real. The origin can be different in the two hypotheses.

**Files** [ClockLampDirectionDistinct.lean](ClockLampDirectionDistinct.lean) · [ClockLampDirectionLine.lean](ClockLampDirectionLine.lean) · [ClockLampDirectionSupport.lean](ClockLampDirectionSupport.lean)

## 367. A sign that survives an unknown origin

Take the path $0\to1\to3\to0$ through three occupied bands. The three angular frequencies sum to zero. Their phases from any shift of origin multiply to one. So for the forward readings
$$
 J=b_{01} b_{13} b_{30}
$$
is independent of the origin. This is a bispectrum calculation, a standard way to cancel translation phases.

**Why this triangle works.** For every surviving coefficient,
$$
 \bar c_{ij}=-c_{ij}\bar d_i d_j .
$$
In the triple product the $d$ factors cancel, leaving three minus signs. Hence $\bar J=-J$. Every factor is nonzero. [Reversal](../../explainer/index.html#proof/ClockNetwork.LampDirection.oriented) negates this purely imaginary number.

We can also say [exactly what fixes its sign](../../explainer/index.html#proof/ClockNetwork.LampDirection.sign). Write $x=w_0$, $y=w_1$, $z=1-x-y$. Use $x\alpha+y\beta+z=0$ and unit modulus to obtain
$$
 \begin{aligned}
 J&=x^2 y w_3^2(\alpha-\bar\alpha),\\
 \operatorname{Im}J&=2x^2 y w_3^2\operatorname{Im}\alpha .
 \end{aligned}
$$
For the [positive square root](../../explainer/index.html#emergence/237) the forward imaginary part is about **0.001294624**. To classify an observation compare the sign of the recovered imaginary part with the calibrated sign. Swapping the identities of the two inputs negates the contrast and also negates its cubic statistic.

**Files** [ClockLampDirectionLoop.lean](ClockLampDirectionLoop.lean) · [ClockLampDirectionSign.lean](ClockLampDirectionSign.lean) · [ClockLampDirectionOffsets.lean](ClockLampDirectionOffsets.lean)

## 368. Why the step of 6.912 works

Sampling an oscillation in equal steps can hide differences between frequencies. Two advance factors coincide if their angles differ by a whole number of turns. We chose the scaled step $864/125$ by checking the sensitivity of the three desired coefficients.

**Separation in Lean.** Start from the [rational brackets](../../explainer/index.html#emergence/236) for the five energies, each of width $10^{-15}$. Multiply the angles by $125\cdot10^{15}$ and approximate a full turn in these units by
$$
 125\cdot 6283185307179586.
$$
The error is less than 126. The [integer calculation](../../explainer/index.html#proof/ClockNetwork.LampDirection.margins) assigns a whole-turn count and a tenth-of-a-radian bin to each of the 14 angles. No count has magnitude above six. The scaled error, including the energy brackets, is less than 2,000. Each residual lies farther than that from both bin edges.

The resulting bins all lie between zero and six radians and no two are equal. The [actual advances](../../explainer/index.html#proof/ClockNetwork.LampDirection.resolved) are therefore distinct. The proof only needs this one workable step. No optimality of the spacing or the number of settings is claimed.

**Files** [ClockLampDirectionBins.lean](ClockLampDirectionBins.lean) · [ClockLampDirectionRadians.lean](ClockLampDirectionRadians.lean) · [ClockLampDirectionSampling.lean](ClockLampDirectionSampling.lean)

## 369. Recovering the sign and the offset

Label each surviving frequency by $j$ and put $z_j=e^{i\omega_j h}$. The sampled contrast $s_k$ is a sum of 14 terms $b_j z_j^k$. To keep line $i$ and eliminate any other line $j$ use
$$
 s'_k=s_{k+1}-z_j s_k.
$$
This transformation kills the unwanted term. It multiplies the wanted coefficient by the nonzero number $z_i-z_j$. It doubles the maximum error at worst. Apply it 13 times and divide by the product of the 13 factors. The [proof](../../explainer/index.html#proof/ClockNetwork.LampDirection.recover) gives a finite error multiplier and uses only the first 14 entries, even on noisy data.

This is also polynomial interpolation. The filter for line $i$ consists of the coefficients, starting with the constant term, of
$$
 L_i(z)=\prod_{j\ne i}\frac{z-z_j}{z_i-z_j}.
$$
Its value is one at $z_i$ and zero at every other node. The same filter works for either direction.

**With exact data**, matching the 14 contrasts gives identical coefficients, hence equal products and equal orientation. Equal coefficients also reconstruct identical curves at every real offset. The [unique perfect contrast](../../explainer/index.html#emergence/361) then forces the origins to agree. This [identification theorem](../../explainer/index.html#proof/ClockNetwork.LampDirection.identify) supplies no stable algorithm for locating a date over an unbounded range.

**Files** [ClockLampDirectionFilter.lean](ClockLampDirectionFilter.lean) · [ClockLampDirectionRecover.lean](ClockLampDirectionRecover.lean) · [ClockLampDirectionIdentify.lean](ClockLampDirectionIdentify.lean)

## 370. A direction decision with a 0.045 error allowance

**Lean criterion.** Divide each recovered coefficient by its true value. If the three relative errors are at most 16%, 55% and 70%, the ratios all have positive real parts. Their absolute imaginary parts are bounded by their real parts times $1/6,2/3,1$ respectively.

For the geometry, a disk about one of radius $r$ lies in the sector $|\operatorname{Im}z|\le k\operatorname{Re}z$ if
$$
 (1+k^2)r^2\le k^2.
$$
Expanding the real part of the product, the three possible negative terms cost at most
$$
 \tfrac19+\tfrac16+\tfrac23=\tfrac{17}{18}
$$
of the product of the real parts. The real part stays positive. Multiplying by the true, purely imaginary product therefore [preserves its sign](../../explainer/index.html#proof/ClockNetwork.LampDirection.robust). The fixed line magnitudes give a [uniform tolerance](../../explainer/index.html#proof/ClockNetwork.LampDirection.one_line) across all offsets.

**Independent integer certificate for these filters.** A [second derivation in Lean](../../explainer/index.html#emergence/383) checks the stored rows directly. With the choice in [section 368](../../explainer/index.html#emergence/368) the [checker](../../explainer/index.html#check/time/check_clock_direction) bounds the gain from absolute contrast error to relative line error.

| Line | Gain below | Allowed error |
|---|---:|---:|
| 01 | 3.23 | 16% |
| 13 | 11.85 | 55% |
| 30 | 15.40 | 70% |

It constructs the three interpolation polynomials with outward-rounded complex intervals. For real errors of size at most one, the largest possible modulus of a linear combination occurs at a corner of the cube by convexity. Negating every error preserves the modulus, leaving 8,192 corners per filter. Multiplying the gains by 0.045 stays inside the three tolerances.

**Using the table.** In `studies/formal/clock_direction.tsv` each pair of columns stores the real and imaginary filter coefficients in trillionths. Multiply each row by the contrast at that index and sum down each column. Multiply the three complex results and use the [sign rule](../../explainer/index.html#emergence/367). Each stored component differs from its exact value by less than $10^{-12}$. The check allows $56\cdot10^{-12}$ additional absolute error per line for this rounding. The smallest line magnitude exceeds 0.05.

The 0.045 allowance is **per difference**, for example 0.0225 on each of the two probabilities. It covers errors in those numbers from any source. The theorem assumes the intended energies, preparations and delays for the ideal curve. Parameter errors must be translated into contrast errors before applying it.

**Files** [ClockLampDirectionSector.lean](ClockLampDirectionSector.lean) · [ClockLampDirectionRobust.lean](ClockLampDirectionRobust.lean) · [ClockLampDirectionTolerance.lean](ClockLampDirectionTolerance.lean) · [check_clock_direction.py](check_clock_direction.py)

## 371. How much orientation is present without a convention?

**One bit with a uniform error allowance.** Imagine two columns of lamp probabilities. The columns are numbered consistently, but their identities have been lost. A second uncertainty is which of the two allowed phase triangles was prepared. The origin can be any real number. The step size and energies are known as in [the direction test](../../explainer/index.html#emergence/365).

Choose a reference triangle. Give each of these three choices a sign.

| Choice | + | − |
|---|---|---|
| Direction | Forward | Reversed |
| First column | Bright input | Dark input |
| Preparation | Reference triangle | Its conjugate |

The sign of the **product of all three** is readable with a positive error allowance independent of origin. Changing any two signs preserves the product. Fixing two conventions makes the third sign readable. Try [mirroring the date, direction and phase](../../explainer/index.html#time?lab=direction).

**Lean result.** Consider any question that requires an exact answer about these choices and the origin. It can have any set of possible answers. Under a positive uniform bound on additive error, the following are [equivalent](../../explainer/index.html#proof/ClockNetwork.LampMirror.complete).

1. Both probability columns over the **entire real line** suffice.
2. The first 14 differences at the [specified spacing](../../explainer/index.html#emergence/368) suffice.
3. The correct answer is a function of the product sign alone.

The two data formats may have different tolerances. Both values of the product occur. A question asking for the sign itself has a [decoder](../../explainer/index.html#proof/ClockNetwork.LampMirror.invariant_bit), so the classification is sharp.

**Realization.** A [common conserved detector family](../../explainer/index.html#proof/ClockNetwork.LampMirror.stationary) works for both triangles, with the same bright preparation. The dark alternatives are stationary under the same law. Each has the same separate local states as the bright input. The result concerns this lamp family. Other measurements of a phase reference, or measurements that resolve other observables, are outside this classification.

**Files** [ClockLampMirrorResult.lean](ClockLampMirrorResult.lean) · [ClockLampMirrorClock.lean](ClockLampMirrorClock.lean)

## 372. Exactly two dark preparations

Fix the five weights in [the hidden bit](../../explainer/index.html#emergence/366). The three untouched bands have the same phase, fixed to one by convention. For the two modified bands, let $x=w_0$, $y=w_1$ and $z=1-x-y$. The allowed multipliers satisfy
$$
 x\alpha+y\beta+z=0,\qquad |\alpha|=|\beta|=1.
$$
Taking the squared modulus of $x\alpha+z=-y\beta$ gives
$$
 xz(\alpha+\bar\alpha)=y^2-x^2-z^2.
$$
This fixes the real part of $\alpha$. Its modulus fixes the magnitude of its imaginary part. The [surviving triangle product](../../explainer/index.html#emergence/367) rules out zero imaginary part, and the equation determines $\beta$ once $\alpha$ is known. The [only other choice](../../explainer/index.html#proof/ClockNetwork.LampMirror.options) is $(\bar\alpha,\bar\beta)$. The statement concerns the specified two modified bands with the other three held fixed.

**Exact mirror.** Conjugating the two multipliers and negating the time conjugates the entire complex amplitude. The squared modulus is unchanged. For every real delay $s$, each of the [two separate probabilities](../../explainer/index.html#proof/ClockNetwork.LampMirror.both) is unchanged by
$$
 (\alpha,\beta,t,f)\longmapsto
 (\bar\alpha,\bar\beta,-t,-f).
$$
Here $f=\pm1$ gives the sign in $t+fs$. No number of these lamp readings can select between the two descriptions without extra information.

**Files** [ClockLampMirrorPhases.lean](ClockLampMirrorPhases.lean) · [ClockLampMirrorReflection.lean](ClockLampMirrorReflection.lean)

## 373. Exact data identify which input is bright

The dark and bright names refer to the [calibrated origin](../../explainer/index.html#emergence/361). Either column can have a larger lamp probability at some other setting.

Suppose two explanations assign opposite labels to the columns. Then the bright-minus-dark differences in the first explanation equal the negatives of those in the second, at each of the 14 settings. Both curves use the same 14 frequencies. By [interpolation](../../explainer/index.html#emergence/369), the two lists determine all their coefficients. The sign relation [extends to every delay](../../explainer/index.html#proof/ClockNetwork.LampMirror.extend_neg).

Now go to the delay at which the first explanation gives contrast $+1$. The other explanation would have to give $-1$. Its dark input can never light perfectly, by [the peak theorem](../../explainer/index.html#proof/ClockNetwork.LampReturn.Calibrated.unlit). This rules out the exchange of labels.

With the labels fixed, either the two triangles agree, or a [mirror](../../explainer/index.html#emergence/372) makes them agree. The earlier exact identification theorem then applies. Thus two explanations give identical 14 contrasts [if and only if](../../explainer/index.html#proof/ClockNetwork.LampMirror.classification) the labels agree and either all the parameters agree or the explanations are mirror images. In particular $|t|$ is identifiable with exact data, even when the phase convention is unknown.

The next argument explains why the label and the absolute distance to the origin cannot be recovered this way with a uniform error allowance.

**Files** [ClockLampMirrorLabels.lean](ClockLampMirrorLabels.lean) · [ClockLampMirrorClassify.lean](ClockLampMirrorClassify.lean)

## 374. How to nearly exchange both columns

Keep the preparation fixed. Write $d=(\alpha,\beta,1,1,1)$ and $z_i(t)=e^{-iaE_it}$. The bright amplitude is the weighted sum of $z_i(t)$, and the dark one uses $d_i z_i(t)$. Seek a translate $v$ with
$$
 \left|z_i(v)-z_4(v)\bar d_i\right|<\delta
 \quad (0\le i<5).
$$
At band 4 the error is zero. For the other four it suffices to approximate $\bar d_i$ with the phases of the four differences from band 4. Their [integer independence](../../explainer/index.html#proof/ClockNetwork.Density.four_independent) ensures [suitable translates](../../explainer/index.html#proof/ClockNetwork.LampMirror.translations) in every sufficiently long interval, even arbitrarily far to either side of zero.

For any real $r$ multiply by $\bar z_i(r)$. For the second line also multiply by $d_i$. With $c=z_4(v)$ the results, each accurate to within $\delta$, are
$$
 \begin{aligned}
 z_i(v-r)&\simeq c\,\overline{d_i z_i(r)},\\
 d_i z_i(v-r)&\simeq c\,\overline{z_i(r)}.
 \end{aligned}
$$
The same $v$ works **simultaneously for all $r$**. Positive weights summing to one preserve the amplitude error. Squared moduli differ by [at most $2\delta$](../../explainer/index.html#proof/ClockNetwork.LampMirror.perturb), since the two amplitudes each have modulus at most one. The common factor and conjugation disappear.

Taking $r=t+fs$ changes the origin to $v-t$ and the direction to $-f$. Exchange the input labels, and now [both curves match](../../explainer/index.html#proof/ClockNetwork.LampMirror.uniform) within $2\delta$ at every real delay $s$. This can be done for any positive tolerance. The [exact obstruction](../../explainer/index.html#emergence/373) shows why the limiting distinction matters.

**Files** [ClockLampMirrorTarget.lean](ClockLampMirrorTarget.lean) · [ClockLampMirrorIntensities.lean](ClockLampMirrorIntensities.lean) · [ClockLampMirrorExchange.lean](ClockLampMirrorExchange.lean) · [ClockLampMirrorUniform.lean](ClockLampMirrorUniform.lean)

## 375. Why no other exact answer is stable

A task assigns a correct answer to every allowed combination of origin, direction, label assignment and preparation. A decoder receives a table of approximate probabilities. It has a **uniform margin** if there is some fixed positive radius for which every table accurate to within that radius returns the exact answer. There are no assumptions on how the decoder works.

**Close curves must give the same answer.** If two ideal tables differ by at most this radius everywhere, the first table is a possible observation for either explanation. A [necessary separation condition](../../explainer/index.html#proof/ClockNetwork.LampMirror.Whole.apart) follows.

**The answer cannot depend on the date.** Moving the origin from $t$ to $u$ changes the phase at each band by an amount independent of the subsequent delay. This gives [continuity uniform over all delays](../../explainer/index.html#proof/ClockNetwork.LampMirror.close_columns), since there are finitely many bands. An exact answer with a margin would be locally constant in $t$. The real line is connected, so [the answer is constant in $t$](../../explainer/index.html#proof/ClockNetwork.LampMirror.Apart.no_date) at fixed choices of the signs. This argument concerns exact recovery. It does not preclude approximate dating on a specified bounded interval.

**Which choices remain?** The exact mirror changes the preparation and direction signs. The near exchange changes the label and direction signs. The accompanying change of origin in either case no longer matters. Together these two operations generate every even number of sign flips. There are only two classes, distinguished by the [product of the three signs](../../explainer/index.html#proof/ClockNetwork.LampMirror.factor).

**Files** [ClockLampMirrorContinuity.lean](ClockLampMirrorContinuity.lean) · [ClockLampMirrorTask.lean](ClockLampMirrorTask.lean) · [ClockLampMirrorNecessary.lean](ClockLampMirrorNecessary.lean) · [ClockLampMirrorParity.lean](ClockLampMirrorParity.lean)

## 376. How fourteen contrasts retain the last bit

Fix the reference triangle and use the same decoder as in [the calibrated experiment](../../explainer/index.html#emergence/365). Its input is always **column one minus column two**.

* Conjugating the preparation has exactly the same effect as reversing the direction and negating the origin.
* Exchanging the columns negates each contrast. By the [near exchange](../../explainer/index.html#emergence/374) these values are arbitrarily close to a curve with the original labels, a different origin and the opposite direction.

For a decoder with guaranteed tolerance $\eta>0$ on the reference family, allow $\eta/2$ of measurement error. Use the remaining $\eta/2$ for the approximation in the second step. The [transferred decoder](../../explainer/index.html#proof/ClockNetwork.LampMirror.project) must output the sign in [the table](../../explainer/index.html#emergence/371). The proof never asks the observer to find the imitating origin.

For the [specific numerical filter](../../explainer/index.html#emergence/370) there is a simpler deduction. All three filters are linear, so negating the 14 supplied differences negates their cubic product. The same **0.045** allowance therefore holds for the product sign, including an unknown column assignment. The [specific proof in Lean](../../explainer/index.html#proof/ClockNetwork.LampFilter.margin) retains the entire radius. The general transfer needs only the existence of a positive tolerance.

This completes the [classification](../../explainer/index.html#proof/ClockNetwork.LampMirror.complete). Uniform worst-case error is essential here. It is a different question from estimating a date to a stated precision, or inferring which event caused another.

**Files** [ClockLampMirrorDecode.lean](ClockLampMirrorDecode.lean)

## 377. Which questions can actual trials answer?

Each trial returns a single bit, lamp on or off. The observer can choose a column and any real delay, use a fresh copy, then choose the next question based on the answer. The [stationary realization](../../explainer/index.html#emergence/371) and the [two unnamed columns](../../explainer/index.html#emergence/374) stay the same throughout.

Suppose a task asks for one exact answer for each possible origin, direction, phase convention and assignment of the two columns. Call a performance **better than half** if, for each allowed input separately, the probability of having reported its correct answer exceeds $1/2$ by some finite stage. There is no common deadline and no promised advantage bounded away from zero. An unfinished trial sequence contributes no success.

**Lean theorem.** The following requirements on a task are [equivalent](../../explainer/index.html#proof/ClockNetwork.LampTrials.complete).

1. Some adaptive strategy does better than half.
2. The answer depends only on [the product of the three signs](../../explainer/index.html#emergence/371).
3. Using independent samples on the fixed 14-setting grid, a single rule for converting empirical contrasts to answers achieves any requested success probability below one, **uniformly** over all the inputs, with sufficiently many copies.

This compares exact answers. It does not say that feedback never saves trials or that all approximate estimation problems reduce to a bit.

**Even with the triangle known**, losing the column labels is enough. For every strategy trying to identify direction, [some input](../../explainer/index.html#proof/ClockNetwork.LampTrials.hidden_label) keeps the probability of a correct report at or below half at **every** stage. Guessing by a fair coin achieves half.

**Files** [ClockLampTrialsResult.lean](ClockLampTrialsResult.lean) · [ClockLampTrialsMajority.lean](ClockLampTrialsMajority.lean)

## 378. What feedback and stopping mean here

Fix a table of lamp probabilities $x(j,s)$, where $j$ is the visible column and $s$ the requested delay. A [finite decision tree](../../explainer/index.html#proof/ClockNetwork.LampTrials.Trial.bounds) can report an answer, leave the branch unfinished, use an internal coin with a specified bias, or ask for a fresh lamp result. An internal coin costs no lamp readings. A query with probability $p=x(j,s)$ combines the chances $u,v$ of a specified report in its two subtrees as $pu+(1-p)v$.

**One tree.** If two tables differ everywhere by at most $\delta$, the probability of a given report differs by at most [$N\delta$](../../explainer/index.html#proof/ClockNetwork.LampTrials.Trial.variation), where $N$ is the maximum number of queries on a branch. A change to the first query contributes at most $\delta$ because the two continuation probabilities differ by at most one. The remaining error is a weighted average of the subtree errors.

**Many horizons.** At each finite stage take a finite tree. Require that, for each table and answer, the probability of already having reported it cannot decrease as the stage increases. Truncating an ordinary binary decision tree at successive depths satisfies this condition. The proof allows even sequences of trees with just this monotonicity property. It requires no uniform bound on eventual depth, expected number of samples or probability of stopping.

If two different answers were each reported with probability greater than half at some stage, both would exceed half at the later of those stages. This [is impossible](../../explainer/index.html#proof/ClockNetwork.LampTrials.Process.unique). A strict majority is therefore conclusive for a strategy that is correct with such a majority on each input.

**Files** [ClockLampTrialsProtocol.lean](ClockLampTrialsProtocol.lean) · [ClockLampTrialsVariation.lean](ClockLampTrialsVariation.lean) · [ClockLampTrialsStopping.lean](ClockLampTrialsStopping.lean)

## 379. Why sampling until convinced cannot recover a lost sign

Take one allowed explanation. Suppose the strategy has reported its correct answer with probability $p>1/2$ by a particular finite stage. The tree at that stage has some finite depth $N$. On any other table within
$$
 \delta=\frac{p-1/2}{N+1}
$$
at every column and delay, the same answer still has probability greater than half. It must be correct there too, or the strategy could never give the other answer a majority. This [local radius](../../explainer/index.html#proof/ClockNetwork.LampTrials.Better.local_answer) can vary with the original explanation.

**The origin.** A small shift of the date gives uniformly close curves by [continuity](../../explainer/index.html#emergence/375). The exact answer must be locally constant in the date, hence constant on the whole real line at fixed signs.

**The labels.** For the chosen explanation and its own $\delta$, use a [near exchange](../../explainer/index.html#emergence/374) to find another explanation with both direction and labels reversed, but in the same neighborhood. Waiting longer on that second case cannot undo the majority that the first finite tree has already delivered. The change of date is irrelevant by the preceding step.

**The phase.** The other pair of sign flips is the [exact mirror](../../explainer/index.html#emergence/372). No sampling rule can distinguish identical tables. Combining the two changes proves the [necessity of parity](../../explainer/index.html#proof/ClockNetwork.LampTrials.Better.factors).

This argument assumes an irrevocable report. An observer who indefinitely revises a guess without ever issuing a final answer is solving a different problem.

**Files** [ClockLampTrialsLocal.lean](ClockLampTrialsLocal.lean)

## 380. A fixed schedule for the statistical test

Use $n$ independent copies of each preparation at each setting $k$. Within each pair, record $+1$ for a light in the first column and $-1$ for a light in the second. Both on or both off give zero. If $Z_k$ is the sum of the $n$ signed results, give the decoder $Z_k/n$.

The [sampling implementation](../../explainer/index.html#proof/ClockNetwork.LampTrials.expected) expands each independent pair into two binary branches. The [whole schedule](../../explainer/index.html#proof/ClockNetwork.LampTrials.cost) asks both questions even when the first light is off. It makes $28n$ lamp queries. No run is discarded.

Let $\delta>0$ be a guaranteed tolerance of the decoder for every contrast. For one setting the [two-sided bound](../../explainer/index.html#emergence/382) on exceeding it is $2e^{-n\delta^2}$. Adding the allowances over the 14 settings gives
$$
 \Pr(\text{wrong})\le 28e^{-n\delta^2}.
$$
The [proof](../../explainer/index.html#proof/ClockNetwork.LampTrials.confidence) applies the one-setting result successively to the probability of a correct final answer, allowing any earlier outcomes whose estimates are within tolerance. A failure of the bound to drop below one gives no positive guarantee from this estimate.

Every function of the stable sign has a decoder with some positive margin, by [the uniform classification](../../explainer/index.html#emergence/371). For any requested failure probability $r$ strictly between zero and one, choose
$$
 n\ge \frac{\log(28/r)}{\delta^2}.
$$
Such a [finite count exists](../../explainer/index.html#proof/ClockNetwork.LampTrials.many). This proves the converse even when the original strategy had no common stopping deadline.

**Files** [ClockLampTrialsSampling.lean](ClockLampTrialsSampling.lean) · [ClockLampTrialsSchedule.lean](ClockLampTrialsSchedule.lean) · [ClockLampTrialsReadout.lean](ClockLampTrialsReadout.lean)

## 381. How many trials give a 99% guarantee?

At the [certified tolerance](../../explainer/index.html#emergence/370) $\delta=0.045$, the [first integer](../../explainer/index.html#proof/ClockNetwork.LampTrials.threshold) making the displayed bound at most 1% is **3,920**. That means **109,760 independent lamp readings**, since there are two columns at 14 settings. The [trial calculator](../../explainer/index.html#time?lab=direction) includes the boundary at 3,919.

| Per column and setting | Total | Success guaranteed by this bound |
|---:|---:|---:|
| 2,000 | 56,000 | 51.217% |
| 3,919 | 109,732 | 98.998% |
| 3,920 | 109,760 | 99.000% |
| 6,000 | 168,000 | 99.985% |

These lower bounds are rounded down to three decimal places in percent. The Lean threshold proof bounds the exponential on either side of the cutoff using a polynomial of degree seven on one eighth of the argument, then raises the result to the eighth power.

**Proof boundary.** The [trial count theorem](../../explainer/index.html#proof/ClockNetwork.LampTrials.stated_count) takes a decoder with the stated margin as a hypothesis. The [physical theorem](../../explainer/index.html#proof/ClockNetwork.LampFilter.stationary) now discharges this hypothesis in Lean for the three stored filter rows. The [separate integer interval check](../../explainer/index.html#check/time/check_clock_direction) offers a second way to verify the numerical margin. The count is sufficient. No optimality of the decoder, the number of settings or the number of trials is implied.

These counts assume ideal preparation and setting control. For additive systematic error at most $b<0.045$ per contrast, the triangle inequality leaves $0.045-b$ for sampling, provided the shots remain independent with fixed probabilities. With unknown phase and column conventions, success means recovery of the combined sign.

**Files** [ClockLampTrialsClock.lean](ClockLampTrialsClock.lean) · [ClockLampTrialsThreshold.lean](ClockLampTrialsThreshold.lean)

## 382. Why the two-column tail has this exponent

This is the independent Bernoulli case of [Hoeffding's inequality](../../explainer/index.html#literature/10) for two sample means. For a draw $X$ with success probability $p$, put $m_p(r)=1-p+pe^r$. The [second derivative](../../explainer/index.html#proof/ClockNetwork.LampTrials.dt) of $\log m_p(r)$ is $q(1-q)$, with $q=pe^r/m_p(r)$. It is at most $1/4$. Subtract the linear term $pr$, so that both value and slope are zero at the origin. The [centered moment](../../explainer/index.html#proof/ClockNetwork.LampTrials.hoeffding) obeys
$$
 \mathbb E e^{r(X-p)}\le e^{r^2/8}.
$$
For an independent draw $Y$ from the other column, with probability $q_0$, use the same bound with $-r$. The centered difference has moment at most $e^{r^2/4}$. Repeating this pair $n$ times [multiplies the moments](../../explainer/index.html#proof/ClockNetwork.LampTrials.exponential).

Let $Z$ count the total difference and $c=p-q_0$. At least one of the two nonnegative quantities
$$
 \exp\!\left(\pm 2\delta(Z-nc)-2n\delta^2\right)
$$
exceeds one whenever $|Z/n-c|>\delta$. Each has [expectation at most $e^{-n\delta^2}$](../../explainer/index.html#proof/ClockNetwork.LampTrials.envelope_bound). Their sum therefore bounds the two-sided failure probability. The [continuation form](../../explainer/index.html#proof/ClockNetwork.LampTrials.concentration) lets the next batch use the estimate without conditioning away any failures.

**Files** [ClockLampTrialsTilt.lean](ClockLampTrialsTilt.lean) · [ClockLampTrialsHoeffding.lean](ClockLampTrialsHoeffding.lean) · [ClockLampTrialsPairs.lean](ClockLampTrialsPairs.lean) · [ClockLampTrialsEnvelope.lean](ClockLampTrialsEnvelope.lean) · [ClockLampTrialsConcentration.lean](ClockLampTrialsConcentration.lean)

## 383. From the three filter rows to a physical trial guarantee

The [clock experiment](../../explainer/index.html#time?lab=direction) uses 42 complex coefficients. Each real and imaginary part is an integer divided by $10^{12}$. The [physical theorem](../../explainer/index.html#proof/ClockNetwork.LampFilter.stationary) puts the full 99% guarantee on the probabilities of the conserved effects, with **no supplied numerical accuracy assumption** on these coefficients. The step obeys $ah=864/125$. Use 3,920 fresh independent copies per input and setting. The [guarantee at other sample counts](../../explainer/index.html#proof/ClockNetwork.LampFilter.every_count) uses the same filter.

The input to the decoder is a list of 14 empirical differences. Apply the three filters and multiply the three complex outputs. Report the positive class if the imaginary part is positive. With unknown conventions this class is [the product sign](../../explainer/index.html#emergence/371), taking the reference triangle to have $\operatorname{Im}\alpha>0$. For that triangle with the bright preparation first, the report is [the direction itself](../../explainer/index.html#proof/ClockNetwork.LampFilter.direction).

The proof accounts for two effects.

1. **Imperfect selection.** Each filter sees a small contribution from the wrong frequencies and a small error on its own line. With exact inputs the complex error is [at most 0.000028](../../explainer/index.html#emergence/385).
2. **Measurement error.** For arbitrary contrast errors of at most 0.045, a [weighted sum of squares](../../explainer/index.html#emergence/386) bounds the additional error. Comparing the sum of both bounds with the [physical line magnitudes](../../explainer/index.html#emergence/387) proves the sign cannot flip.

This verifies the discrete trial model and the arithmetic decoder with real operations. The browser illustrates the probability curves using floating point. The builder checks that the integers loaded into the browser agree with the Lean rows. The proof makes no claim about a particular physical implementation or floating-point runtime.

**Files** [ClockLampFilterClock.lean](ClockLampFilterClock.lean) · [ClockLampFilterResult.lean](ClockLampFilterResult.lean)

## 384. Checking the phase advances with integers

For each of the 14 ordered pairs let $\theta$ be the [angle after removing whole turns](../../explainer/index.html#emergence/368). With $M=125\cdot10^{15}$ and the integer residue $R$ from the same proof,
$$
 |\theta-R/M|<2000/M,\qquad 0\le R/M\le6 .
$$

Use the first 32 terms of the exponential series at $iR/M$. The complex tail is at most
$$
 2\cdot 6^{32}/32!<7\cdot10^{-11}.
$$
For the polynomial use coefficients $32!/k!$, then divide by $32!$. [Horner evaluation](../../explainer/index.html#proof/ClockNetwork.LampFilter.evaluate) keeps integer real and imaginary parts with the known common denominator $32!\,M^{32}$. The [integer comparison](../../explainer/index.html#proof/ClockNetwork.LampFilter.table) checks that every candidate node lies inside the unit disk and within $10^{-10}$ of this polynomial. Squared distances are checked by cross multiplication.

A real angle error moves the unit complex phase by at most that error. Combining the three estimates gives the [node guarantee](../../explainer/index.html#proof/ClockNetwork.LampFilter.accurate)
$$
 |e^{i\theta}-\hat z|\le10^{-9}.
$$
The rounded node $\hat z$ is used only in proving a bound. The device still uses the actual physical frequencies.

**Files** [ClockLampFilterInteger.lean](ClockLampFilterInteger.lean) · [ClockLampFilterRadius.lean](ClockLampFilterRadius.lean) · [ClockLampFilterHorner.lean](ClockLampFilterHorner.lean) · [ClockLampFilterTaylor.lean](ClockLampFilterTaylor.lean) · [ClockLampFilterNodes.lean](ClockLampFilterNodes.lean) · [ClockLampFilterAccuracy.lean](ClockLampFilterAccuracy.lean)

## 385. How much of a wrong frequency leaks through?

For a stored row $w$ define $F(z)=\sum_{k=0}^{13} w_k z^k$. Ideally this polynomial would be one at its own advance and zero at every other advance. Let $b$ denote the desired value.

The [integer check](../../explainer/index.html#proof/ClockNetwork.LampFilter.residual) covers all three rows at all 14 candidate nodes. In each case
$$
 |F(\hat z)-b|\le10^{-8}.
$$
Both the true advance $z$ and the [candidate](../../explainer/index.html#emergence/384) are in the unit disk. The difference of their $k$th powers is at most $k|z-\hat z|$, by telescoping. Each stored coefficient has modulus at most one. Using $k\le14$ in every term gives
$$
 |F(z)-b|\le 10^{-8}+14^2\cdot10^{-9}<10^{-6}.
$$

The [noiseless output](../../explainer/index.html#proof/ClockNetwork.LampFilter.read_trace) is the sum of the 14 true complex coefficients of the signal, each multiplied by its own $F(z)$. Every signal coefficient has modulus at most two, even after an arbitrary change of origin or direction. Thus [the entire error](../../explainer/index.html#proof/ClockNetwork.LampFilter.leakage) from using the stored filter with perfect observations is at most $28\cdot10^{-6}$ per selected line.

**Files** [ClockLampFilterTable.lean](ClockLampFilterTable.lean) · [ClockLampFilterPolynomial.lean](ClockLampFilterPolynomial.lean) · [ClockLampFilterTransfer.lean](ClockLampFilterTransfer.lean) · [ClockLampFilterSignal.lean](ClockLampFilterSignal.lean)

## 386. A sum of squares controls every error pattern

For one filter write $w_k=u_k+i v_k$. If the real errors are $e_k$, the output error has components $X=\sum u_ke_k$ and $Y=\sum v_ke_k$. Each filter has its own 14 positive auxiliary weights $d_k$. Form
$$
 \begin{aligned}
 A&=\sum_k u_k^2/d_k,\\
 B&=\sum_k u_k v_k/d_k,\\
 C&=\sum_k v_k^2/d_k .
 \end{aligned}
$$
The [rational checks](../../explainer/index.html#proof/ClockNetwork.LampFilter.certificates) verify $A+|B|\le1$ and $C+|B|\le1$. Using $2|XY|\le X^2+Y^2$ gives
$$
 \sum_k (Xu_k+Yv_k)^2/d_k\le X^2+Y^2.
$$
Also, with $r_k=Xu_k+Yv_k$,
$$
 2r_ke_k\le r_k^2/d_k+d_k e_k^2.
$$
Sum this inequality over the 14 entries. Its left side is $2(X^2+Y^2)$. Subtracting the first bound yields
$$
 X^2+Y^2\le\sum_k d_k e_k^2.
$$
The [gain bound](../../explainer/index.html#proof/ClockNetwork.LampFilter.noise) is therefore $\sqrt{\sum_k d_k}$ times the largest input error. It avoids enumerating all error signs. The weights are auxiliary rational witnesses, with no physical interpretation required.

| Row | Upper bound on gain | Maximum added error at 0.045 |
|---|---:|---:|
| 01 | 1.270 | 0.057150 |
| 13 | 0.760 | 0.034200 |
| 30 | 0.803 | 0.036135 |

These gains are absolute. The [corner calculation](../../explainer/index.html#emergence/370) divides by line magnitude and thus quotes relative gains.

**Files** [ClockLampFilterDual.lean](ClockLampFilterDual.lean) · [ClockLampFilterGain.lean](ClockLampFilterGain.lean) · [ClockLampFilterDiagonal.lean](ClockLampFilterDiagonal.lean) · [ClockLampFilterNoise.lean](ClockLampFilterNoise.lean)

## 387. Enough signal remains on all three lines

Write $x=w_0$, $y=w_1$, $z=1-x-y$ and $v=w_3$ for the **physical weights**, separate from the filter coefficients. The [phase triangle](../../explainer/index.html#emergence/372) removes the unknown phase angles from the squared magnitudes. For instance, $|x\alpha+y\beta|^2=z^2$ fixes $\operatorname{Re}(\alpha\bar\beta)$. Expanding the other two sides gives
$$
 \begin{aligned}
 |c_{01}|^2&=xy(1-2z),\\
 z|c_{13}|^2&=yv^2(1-2x),\\
 z|c_{30}|^2&=xv^2(1-2y).
 \end{aligned}
$$
Here $z>0$. The physical brackets give [lower bounds](../../explainer/index.html#proof/ClockNetwork.LampFilter.magnitude_lower) on the line moduli. The total error adds the [leakage allowance](../../explainer/index.html#emergence/385) of 0.000028 to the [measurement contribution](../../explainer/index.html#emergence/386).

| Row | Magnitude at least | Total error at most | Allowed fraction |
|---|---:|---:|---:|
| 01 | 0.3900 | 0.057178 | 16% |
| 13 | 0.0630 | 0.034228 | 55% |
| 30 | 0.0518 | 0.036163 | 70% |

Each total fits inside its allowed fraction of the lower bound. The [three-sector test](../../explainer/index.html#emergence/370) now applies. Since the resulting product lies strictly on one side of the real axis, [negating the data](../../explainer/index.html#proof/ClockNetwork.LampFilter.opposite) always exchanges the decisions. This proves the [full 0.045 margin](../../explainer/index.html#proof/ClockNetwork.LampFilter.margin) for the parity of phase, direction and column assignment, which supplies the input to the [sampling theorem](../../explainer/index.html#emergence/381).

**Files** [ClockLampFilterChords.lean](ClockLampFilterChords.lean) · [ClockLampFilterLengths.lean](ClockLampFilterLengths.lean) · [ClockLampFilterFloor.lean](ClockLampFilterFloor.lean) · [ClockLampFilterKnown.lean](ClockLampFilterKnown.lean) · [ClockLampFilterOpposite.lean](ClockLampFilterOpposite.lean) · [ClockLampFilterParity.lean](ClockLampFilterParity.lean)

## 388. Which clocks reveal a direction?

A clock supplies several real curves, one for each named detector or preparation. You know the curves but lose the origin and direction of the dial. You can ask for a reading at offset $s$. It gives $p_j(t+s)$ or $p_j(t-s)$ with the same unknown $t\in\mathbb R$ and sign for every channel $j$. Can one infer the sign, with a fixed positive tolerance for errors, at **every** origin?

**Yes exactly when some product of coefficients has zero net frequency and a nonzero imaginary part.** Here is the [Lean classification](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.classification) for any finite Fourier expansion. It includes repeated gaps, rational resonances, constant signals and the [calibrated lamp](../../explainer/index.html#time?lab=direction).

1. Write each curve as $p_j(s)=\sum_{i\in I_j}c_i e^{i\omega_i s}$. First sum coefficients at identical frequencies **within each channel** and discard zeros. The groups $I_j$ are disjoint, even for channels sharing a frequency.
2. Form two lists of lines, allowing repeats and the empty list. The sum of the frequencies must be the same on both lists.
3. Multiply the coefficients on the first list and the **conjugated** coefficients on the second. One nonreal answer suffices.

For example, the two lists can be single lines at the same frequency from different channels. The [three-line lamp product](../../explainer/index.html#emergence/367) uses a loop of frequencies summing to zero and an empty second list. Higher orders are allowed.

The [sampling guarantee](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.short) needs only $N$ equally spaced offsets in any window $[0,W)$ with $W>0$, where $N$ bounds the number of surviving lines in **each** channel. Read all channels at each offset. The tolerance can depend on the spacing and the curves. A shorter window can severely amplify noise. No claim of an efficient search over products, an optimal number of samples or a common tolerance over different clocks is needed.

**Files** [ClockSpectralDirectionResult.lean](ClockSpectralDirectionResult.lean) · [ClockSpectralDirectionChannels.lean](ClockSpectralDirectionChannels.lean) · [ClockSpectralDirectionMoments.lean](ClockSpectralDirectionMoments.lean)

## 389. How the direction signal survives errors

Let $m_i,n_i$ count occurrences of each line on the two [lists](../../explainer/index.html#emergence/388). Suppose
$$
 \sum_i m_i\omega_i=\sum_i n_i\omega_i,\quad
 M=\prod_i c_i^{m_i}\,\overline{c_i}^{\,n_i}.
$$
A shift through $t$ multiplies line $i$ by $e^{i\omega_i t}$. Since the output is real, reversing the argument after a shift conjugates those translated coefficients when expressed at the original signed frequencies. The product is [always](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.invariant) $M$ forward and [always](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.reverse_invariant) $\overline M$ backward.

When $M$ is nonreal this is a separation of $2|\operatorname{Im} M|$. The coefficients live in a compact product of disks. The polynomial defining $M$ is uniformly continuous there, so [at least one coefficient](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.apart) differs by a fixed positive amount between **every pair** of oppositely oriented curves.

Choose $h>0$ so distinct frequencies in each channel still give distinct advances $e^{i\omega_i h}$, and use $s=0,h,\ldots,(N-1)h$. A sufficiently small $h$ does both this and fits the window. [Eliminating all other lines](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.coefficient_bound) with successive differences bounds the change in each coefficient by a finite multiple of the change in the samples. Thus a **single** positive noise radius makes the two sets of possible data disjoint. A [decision rule](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.sufficient) accepts forward precisely if the data fit some forward shift within that radius. This is an existence proof. The [stored filter](../../explainer/index.html#emergence/383) gives a computable instance for the five-band lamp.

**Files** [ClockSpectralDirectionInvariant.lean](ClockSpectralDirectionInvariant.lean) · [ClockSpectralDirectionSamples.lean](ClockSpectralDirectionSamples.lean) · [ClockSpectralDirectionDecision.lean](ClockSpectralDirectionDecision.lean)

## 390. Why no other test can rescue a missing sign

To reverse the signal by a change of origin alone, seek a real $v$ with
$$
 e^{i\omega_i v}=z_i,\qquad
 z_i=\overline{c_i}/c_i.
$$
The target has unit modulus. When **all** equal-rate products are real, [cross multiplication](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.criterion) shows that the corresponding products of the $z_i$ agree. These are exactly the phase constraints from integer relations among the frequencies. An integer relation splits into two lists by taking positive and negative parts.

The [finite Kronecker argument](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.approximate) produces simultaneous approximations to $z$ in every sufficiently long interval. To see why rational resonances do no harm, expand
$$
 A(v)=\prod_i \left(\frac{e^{i\omega_i v}+z_i}{2}\right)^{2n}.
$$
Combine terms with equal total frequency. At the target phases, all monomials from a single group have the same phase multiplier. The [grouped expansion](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.collect) there has modulus one. Among at most $(2n+1)^d$ groups, where $d$ counts lines, [one coefficient](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.substantial) has modulus at least $(2n+1)^{-d}$. A [finite weighted average](../../explainer/index.html#proof/ClockNetwork.Density.peak) isolates it on every sufficiently long interval, so $|A|$ must reach at least that value somewhere in the interval.

If even one phase misses by $\delta\in(0,1]$ or more, the modulus is at most $(1-\delta^2/4)^n$. For large $n$ this is too small. Thus all phases come close together. The required interval length can depend strongly on the frequencies and accuracy.

Each error is multiplied only by $|c_i|$, regardless of the offset. Consequently one choice of $v$ gives [simultaneous near reflections](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.mirrors) for all channels and **all real arguments**. For any $\varepsilon>0$,
$$
 |p_j(v-s)-p_j(s)|\le\varepsilon\quad\text{for all }j,s.
$$
Such a pair defeats any proposed positive uniform tolerance, even with the entire traces. See [Kronecker approximation and torus invariants](../../explainer/index.html#literature/11) for the mathematical precedents.

**Files** [ClockSpectralDirectionRatios.lean](ClockSpectralDirectionRatios.lean) · [ClockSpectralDirectionBuckets.lean](ClockSpectralDirectionBuckets.lean) · [ClockSpectralDirectionApproximation.lean](ClockSpectralDirectionApproximation.lean) · [ClockSpectralDirectionMirrors.lean](ClockSpectralDirectionMirrors.lean)

## 391. Exact orientation asks a different question

A perfectly symmetric collection has a common center $v/2$, meaning $p_j(v-s)=p_j(s)$ for every $j,s$. Shifting the origin can then make the two directions **identical**.

Could two orientations coincide just at the [sampled settings](../../explainer/index.html#emergence/389)? If steps separate the advances and the grid contains enough points, [a collision](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.collision) forces
$$
 c_i e^{i\omega_i t}=\overline{c_i e^{i\omega_i u}}
$$
for each line. Thus $v=t+u$ hits the target phases of the [previous argument](../../explainer/index.html#emergence/390) exactly. This gives a center for the whole family. Conversely, an exact hit gives the symmetry of every curve.

| Desired guarantee | Obstruction |
|---|---|
| Correct from exact samples at every origin | The target is reached at a real shift. |
| Correct despite some uniform positive noise | The target can be approached arbitrarily closely. |

The first [criterion](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.exact_test) is about exact solutions of equations in real numbers. A single binary reading does not supply an exact probability. The original [14-setting experiment](../../explainer/index.html#time?lab=direction) has a certified error margin and can therefore be run with finitely many shots.

**Files** [ClockSpectralDirectionExact.lean](ClockSpectralDirectionExact.lean)

## 392. Can waiting for more trials reveal the sign?

Each call now gives just **yes or no** on a fresh independent trial. The observer chooses one of finitely many channels and any real offset. All the calls share the same unknown origin $t$ and direction $f$. The observer knows the response functions. Each is a real finite Fourier sum that lies in $[0,1]$.

Suppose an observer wants to report the exact value of a function $P(t,f)$. The weakest performance test we impose is that for **each** input, at some finite stage, the probability of having reported the correct answer is strictly above $1/2$. There is no common deadline, common excess above half or required performance for a particular prior. Unfinished trials count against success.

The [complete answer](../../explainer/index.html#proof/ClockNetwork.ClockTrials.classify) is as follows.

| Spectrum of the curves | Which exact answers pass? |
|---|---|
| Some [balanced product](../../explainer/index.html#emergence/388) is nonreal | Every function of direction alone |
| All balanced products are real | Only constants |

The same list is achievable with **any prescribed confidence** below one on a fixed nonadaptive grid. Its offsets fit into any given positive window. Counts may grow with the requested accuracy and with how poorly the grid separates the signals.

As a date varies with direction fixed, even reporting which side of a specified date the origin lies on cannot pass everywhere. The requirement includes the boundary point, with one answer assigned to it. Promised gaps, approximate dates and success averaged over a prior are different tasks.

**Files** [ClockTrialsDecision.lean](ClockTrialsDecision.lean) · [ClockTrialsResult.lean](ClockTrialsResult.lean)

## 393. A strict majority survives small changes

A finite strategy is a binary tree. A question chooses a channel $j$ and offset $s$ and combines its two continuation probabilities with weights $x_j(s)$ and $1-x_j(s)$. A private coin uses fixed weights. Leaves can announce an answer or remain silent. A process supplies such a tree at each stage and keeps every answer's reported probability nondecreasing on valid input tables. This includes irreversible reporting and even allows some sequences of trees with no common implementation.

For a given answer, each finite probability is [continuous](../../explainer/index.html#proof/ClockNetwork.ClockTrials.Tree.continuous) in the readings, since it is a polynomial of finitely many of them. The set of tables at which that answer **ever** wins a strict majority is [open](../../explainer/index.html#proof/ClockNetwork.ClockTrials.open_majority), a union over stages. Two different answers cannot both win at the same table. Their masses would still exceed half at the later of the two stages.

1. Move along a [continuous path](../../explainer/index.html#proof/ClockNetwork.ClockTrials.Better.path) of allowed inputs. The correct answer must be locally constant if it always wins. Since the real line is connected, it is constant along the entire path. Apply this with direction fixed and vary the date.
2. If all balanced products are real, a [reversed curve](../../explainer/index.html#emergence/390) can approach a forward one arbitrarily well. Any winning answer at the forward curve wins on sufficiently close reversed curves too. The [limit argument](../../explainer/index.html#proof/ClockNetwork.ClockTrials.Better.limit) forces the two constant answers to agree.

This last step needs only a neighborhood around **one** forward input. Thus a failure of uniform separation rules out even a pointwise advantage here. That conclusion uses the special relationship between the two families of curves.

**Files** [ClockTrialsProtocol.lean](ClockTrialsProtocol.lean) · [ClockTrialsOpen.lean](ClockTrialsOpen.lean) · [ClockTrialsLimit.lean](ClockTrialsLimit.lean) · [ClockTrialsUnknown.lean](ClockTrialsUnknown.lean)

## 394. How many fresh samples are sufficient?

Choose a [stable decoder](../../explainer/index.html#emergence/389) with tolerance $\delta>0$. If there are $J$ channels and $N$ offsets, take $n$ fresh trials at each of the $R=JN$ entries and feed the $R$ observed fractions to the decoder. Only $Rn$ calls are required by this [explicit schedule](../../explainer/index.html#proof/ClockNetwork.ClockTrials.budget). They can all be chosen before seeing any results.

The [confidence guarantee](../../explainer/index.html#proof/ClockNetwork.ClockTrials.guarantee) is
$$
 \Pr(\text{wrong})\le 2R\,e^{-2n\delta^2}.
$$
For $R>0$ and desired error $0<r<1$, one sufficient positive integer is any $n$ satisfying
$$
 n\ge\frac{\log(2R/r)}{2\delta^2}.
$$

The [tail proof](../../explainer/index.html#proof/ClockNetwork.ClockTrials.concentration) uses the [same Bernoulli moment bound](../../explainer/index.html#emergence/382) as the lamp experiment. Each fraction now estimates one probability directly. For a count $z$ with mean $np$, the two exponential bounds use slopes $\pm4\delta$ and offset $-4n\delta^2$ relative to the mean. Beyond the tolerance one exponential exceeds one. Its expectation is bounded by $e^{-2n\delta^2}$. The [induction over settings](../../explainer/index.html#proof/ClockNetwork.ClockTrials.success) adds the two tails for each entry, even when some entries have zero or unit probability.

The [14-contrast implementation](../../explainer/index.html#time?lab=direction) instead estimates a **difference** with two independent samples at each offset. Its distinct error formula and actual numerical margin remain applicable. The general criterion supplies existence of a margin and can give very conservative sample bounds.

**Files** [ClockTrialsTail.lean](ClockTrialsTail.lean) · [ClockTrialsCounts.lean](ClockTrialsCounts.lean) · [ClockTrialsConfidence.lean](ClockTrialsConfidence.lean)

## 395. Compute the sign directly from a stationary clock

Take a finite generator $K=\sum_i E_i\Pi_i$ and a free Hamiltonian $F$ commuting with it. For each channel $j$ prepare a normalized free-energy eigenvector $u_j$ and choose a binary effect $M_j$ commuting with $F$. The input energy may vary by channel. Write $a$ for the coupling.

The [joint construction](../../explainer/index.html#proof/ClockNetwork.ClockTrials.physical) attaches orthogonal markers to the spectral components, with marker energy $-aE_i$. The marked state is an eigenstate of the joint Hamiltonian, with the original free energy. A family of **conserved** binary effects gives the same probabilities as measuring $M_j$ on a conditional evolution with generator $aK$ up to a common phase. No time outcome is selected or discarded.

Compute the [coefficient](../../explainer/index.html#proof/ClockNetwork.ClockTrials.series) for channel $j$ at signed frequency $x$ by
$$
 c_j(x)=
 \sum_{i,k:\ a(E_i-E_k)=x}
 \langle\Pi_i u_j,M_j\Pi_k u_j\rangle .
$$
A degenerate band contributes its whole component. Different transitions with the same frequency can cancel. [Remove zero sums](../../explainer/index.html#proof/ClockNetwork.ClockTrials.expansion), then apply the [balanced product test](../../explainer/index.html#emergence/388) to the surviving channel and frequency pairs. With zero coupling every curve is constant and there is no direction to recover.

In the [28-band specialization](../../explainer/index.html#proof/ClockNetwork.ClockTrials.clock) a common bound is **745 distinct offsets**, including the offset zero. This counts the frequency support before removing zeros. A particular menu may need far fewer settings. The [calibrated contrast](../../explainer/index.html#emergence/383) already has a certified 14-setting solution.

**Physical scope.** This is a test of which way the settings of a specified detector family are indexed. The experiment assumes known relative offsets and channel labels, repeatable independent preparations and the chosen measurement family. An observer with other measurements can have a different answer. Nothing in the proof makes the apparatus turn the dial, preserve memories or acquire an intrinsic future.

**Files** [ClockTrialsLines.lean](ClockTrialsLines.lean) · [ClockTrialsTransitions.lean](ClockTrialsTransitions.lean) · [ClockTrialsStationary.lean](ClockTrialsStationary.lean) · [ClockTrialsClock.lean](ClockTrialsClock.lean)

## 396. Two rhythms, one test for direction

Consider two named binary detectors on a common dial. Their probabilities of lighting are
$$
 \begin{aligned}
 P_0(s)&=\frac{1+\cos s}{2},\\
 P_1(s)&=\frac{1+\cos(rs+\beta)}{2}.
 \end{aligned}
$$
The frequency ratio $r>0$ and phase $\beta$ are known. At offset $s$, the device actually uses $t+s$ or $t-s$ for an unknown real $t$. All trials have the same hidden origin and direction. How small a change can reverse the interpretation of the readings?

For $r=p/q$ in **lowest terms**, put
$$
 \delta=\frac{\operatorname{dist}(q\beta,\pi\mathbb Z)}{p+q}.
$$
Here distance is to the nearest integer multiple of $\pi$. Three [sharp distinctions](../../explainer/index.html#proof/ClockNetwork.DualTone.fraction) follow.

* The closest forward and backward probability curves have maximum pointwise difference $\sin\delta$. Even with both entire curves, the [allowable absolute error](../../explainer/index.html#emergence/398) per probability must be **strictly below** $\sin(\delta)/2$.
* If $\delta=0$, some opposite readings are identical. If $\delta>0$, four fixed settings achieve [arbitrarily high confidence](../../explainer/index.html#emergence/400) on fresh trials.
* At failure probability $0<\varepsilon\le1/8$, the least worst-case number of calls is of order $\delta^{-2}\log(1/\varepsilon)$ for $\delta>0$. The [lower bound](../../explainer/index.html#emergence/401) allows feedback. The [upper bound](../../explainer/index.html#emergence/402) uses independent repetitions.

Set $\beta=\pi/2$, a quarter cycle. **Even denominators erase direction. Odd denominators preserve it.** An [irrational ratio](../../explainer/index.html#emergence/399) gives a third outcome. Exact samples suffice but no positive noise budget or pointwise advantage from fresh trials survives over the full line of origins.

This is a two-channel example with exact calibration. The [qualitative retracing rule](../../explainer/index.html#literature/12) has a classical precedent in the geometry of Lissajous curves.

**Files** [ClockDualToneResult.lean](ClockDualToneResult.lean) · [ClockDualTonePair.lean](ClockDualTonePair.lean)

## 397. How close can a reflected dial come?

Let $A(x)=\operatorname{dist}(x,\pi\mathbb Z)$. Then $0\le A(x)\le\pi/2$ and $|\sin x|=\sin A(x)$. Compare a forward origin $t$ with a reverse origin $u$. Put $x=(t+u)/2$ and $y=(t-u)/2+s$. The absolute differences at the two detectors are
$$
 \begin{aligned}
 |\sin x|\,|\sin y|,\\
 |\sin(rx+\beta)|\,|\sin(ry)|.
 \end{aligned}
$$
For each detector some offset makes its second factor one. Thus the [largest discrepancy](../../explainer/index.html#proof/ClockNetwork.DualTone.peak) over both channels and all offsets is $\sin D(x)$ where
$$
 D(x)=\max\{A(x),A(rx+\beta)\}.
$$

**Why the denominator matters.** Suppose $r=p/q$. Subtract nearest multiples $k\pi,\ell\pi$ from $x,rx+\beta$ respectively, leaving signed errors $e_0,e_1$. Then
$$
 q e_1-p e_0 = q\beta-(q\ell-pk)\pi.
$$
The right side has magnitude at least $A(q\beta)$. The left has magnitude at most $(p+q)D(x)$. This proves the [lower bound](../../explainer/index.html#proof/ClockNetwork.DualTone.lower) of $\delta$ for every $x$.

**Why the bound is exact.** Pick $m\pi$ nearest $q\beta$. Since $p,q$ are coprime, Bézout's identity gives integers $k,\ell$ with $q\ell-pk=m$. Set
$$
 z=\frac{q\beta-m\pi}{p+q},\qquad x=k\pi-z .
$$
The residuals are $-z$ and $z$. This [attains the minimum](../../explainer/index.html#proof/ClockNetwork.DualTone.attain), for example with $t=u=x$. At $\beta=\pi/2$ the numerator in $\delta$ is zero for even $q$ and $\pi/2$ for odd $q$. Reducing the fraction before the parity test is essential.

**Files** [ClockDualToneAngles.lean](ClockDualToneAngles.lean) · [ClockDualToneRational.lean](ClockDualToneRational.lean) · [ClockDualToneParity.lean](ClockDualToneParity.lean)

## 398. The exact threshold for noisy probability tables

Give an observer two complete tables indexed by all real offsets, with absolute errors bounded by $\eta\ge0$ at each entry. The observer must handle *every* allowed pattern of errors and every origin. Tables stay in $[0,1]$. This is a deterministic accuracy question, separate from the error probability of a statistical test.

The [closest opposite pair](../../explainer/index.html#proof/ClockNetwork.DualTone.Minimum.separation) for a reduced rational ratio has distance $\sin\delta$ in maximum absolute probability difference. Thus
$$
 \text{uniform recovery}\iff 2\eta<\sin\delta .
$$
If two orientations fit the same reported table, the difference between predictions is at most $2\eta$ everywhere. Conversely, for $2\eta\ge\sin\delta$, the entrywise [midpoint](../../explainer/index.html#proof/ClockNetwork.DualTone.halfway) of the closest opposite pair is an allowed table fitting both. This explains the strict inequality, including at zero.

For $\beta=\pi/2$ and $p/q=2/3$ one has $\delta=\pi/10$. The [sharp threshold](../../explainer/index.html#proof/ClockNetwork.DualTone.optimum) is approximately 0.1545085 in probability, or 15.45 percentage points. An observer using just four specified readings has a separate [sufficient margin](../../explainer/index.html#emergence/400).

**Files** [ClockDualToneSeparation.lean](ClockDualToneSeparation.lean) · [ClockDualToneRadius.lean](ClockDualToneRadius.lean)

## 399. Irrational ratios can hide an exact answer

Suppose $r$ is irrational. By simultaneous [phase approximation](../../explainer/index.html#proof/ClockNetwork.DualTone.near), the two angles $x$ and $rx+\beta$ can both come arbitrarily close to multiples of $2\pi$. The first target phase is one and the second is $e^{-i\beta}$. The only integer relation between frequencies $1,r$ is the trivial one. Thus the infimum of $D(x)$ is zero for **every** fixed $\beta$.

At $\beta=\pi/2$ this infimum [cannot be reached](../../explainer/index.html#proof/ClockNetwork.DualTone.misses). A zero would require integers $k,\ell$ with
$$
 x=k\pi,\qquad rk=\ell-\tfrac12 .
$$
Zero $k$ is impossible and nonzero $k$ makes $r$ rational. Every forward curve differs from every reversed one, although there is no uniform margin. Four exact probabilities [already determine the sign](../../explainer/index.html#proof/ClockNetwork.DualTone.elusive).

The statistical obstruction is even stronger. Keep the forward origin fixed at zero. A sequence of reversed origins $u=2x$ makes the complete probability tables converge to those forward readings. Any strict majority for forward at zero persists nearby, preventing an opposite majority there. So [even a variable stopping time](../../explainer/index.html#proof/ClockNetwork.DualTone.irrational) cannot give an advantage on every input.

This is why a robust sign at an exact rational ratio does not automatically survive a frequency calibration interval. The argument uses unrestricted dates. A bounded origin range could exclude the very distant reflections.

**Files** [ClockDualToneNear.lean](ClockDualToneNear.lean) · [ClockDualToneIrrational.lean](ClockDualToneIrrational.lean)

## 400. Four settings for the entire experiment

Ask detector 0 at offsets $0,\pi/2$ and detector 1 at $0,\pi/(2r)$. The second question in each channel is a quarter cycle after the first in the detector coordinate. The laboratory can visit the settings in any order on fresh preparations.

In each channel the two [squared probability differences](../../explainer/index.html#proof/ClockNetwork.DualTone.energy) add to the square of that channel's maximum discrepancy. This follows from $\sin^2 y+\cos^2 y=1$. If both orientations fit all four reported probabilities to error $\eta$, every individual difference is at most $2\eta$, hence
$$
 \sin^2 D(x)\le 8\eta^2.
$$
At zero error this gives the [same decision](../../explainer/index.html#proof/ClockNetwork.DualTone.exact_four) as both complete curves. At positive $\delta$, choosing $\eta=\sin(\delta)/3$ makes the inequality impossible.

Repeat each setting $n$ times and accept forward if some forward origin fits all four observed fractions within that tolerance. Under the model, the [failure probability](../../explainer/index.html#proof/ClockNetwork.DualTone.upper) is at most
$$
 8\exp\left(-2n\left(\frac{\sin\delta}{3}\right)^2\right).
$$
This applies to any origin and either sign. It counts $4n$ independent binary trials. For an exact rational ratio the forward search can be restricted to one common period. No cost of classical computation is charged.

**Files** [ClockDualToneFour.lean](ClockDualToneFour.lean) · [ClockDualToneFinite.lean](ClockDualToneFinite.lean) · [ClockDualToneUpper.lean](ClockDualToneUpper.lean)

## 401. Why feedback cannot change the order of the cost

Pick the same [hardest origin](../../explainer/index.html#emergence/397) $x$ under both signs. For any binary question let $a,b$ be the probabilities of a yes under those signs. The Bhattacharyya coefficient, also called affinity, is
$$
 B(a,b)=\sqrt{ab}+\sqrt{(1-a)(1-b)} .
$$
One means identical distributions. Zero means disjoint support.

**One question.** Write $a=\cos^2(A/2)$ and $b=\cos^2(B/2)$ for the two predicted angles. Taking absolute values and applying cosine addition shows that the affinity is at least $|\cos((A+B)/2)|$. The mean angle is the phase for that channel at $x$, independent of the offset. Thus the [one-call lower bound](../../explainer/index.html#proof/ClockNetwork.DualTone.blind) is $\cos\delta$ for **every** question.

**A tree of questions.** If the two continuations each have affinity at least $z$ for a given final event, Cauchy–Schwarz gives [affinity at least](../../explainer/index.html#proof/ClockNetwork.DualTone.branch) $B(a,b)z$ after the branch is forgotten. A private coin has affinity one. Induction through an [adaptive decision tree](../../explainer/index.html#proof/ClockNetwork.DualTone.accumulated) of worst-case depth $K$ gives at least $(\cos\delta)^K$ for the event of reporting forward. Waiting without an answer is allowed.

**The final decision.** Let $u,v$ be the probabilities of reporting forward. Failure at most $\varepsilon\le1/2$ on each input forces $u-v\ge1-2\varepsilon$. The standard [affinity inequality](../../explainer/index.html#proof/ClockNetwork.DualTone.tradeoff) gives $B(u,v)^2+(u-v)^2\le1$. Combining the bounds yields the [necessary condition](../../explainer/index.html#proof/ClockNetwork.DualTone.adaptive)
$$
 (\cos\delta)^{2K}\le 4\varepsilon(1-\varepsilon).
$$
This is a bound on fresh binary calls with classical control. The device supplies neither a coherent oracle nor unmeasured copies of a phase state.

**Files** [ClockDualToneAffinity.lean](ClockDualToneAffinity.lean) · [ClockDualToneBranch.lean](ClockDualToneBranch.lean) · [ClockDualToneFeedback.lean](ClockDualToneFeedback.lean) · [ClockDualToneLower.lean](ClockDualToneLower.lean)

## 402. A uniform law for the number of observations

Let $K_*$ be the smallest worst-case depth of a finite binary trial tree with failure probability at most $\varepsilon$ at every origin and sign. For a reduced positive rational ratio with $\delta>0$ and $0<\varepsilon\le1/8$ the [Lean theorem](../../explainer/index.html#proof/ClockNetwork.DualTone.law) gives
$$
 \frac{\log(1/\varepsilon)}6
 \le K_*\delta^2
 \le 150\log(1/\varepsilon).
$$
All logarithms here are natural. For $0\le\delta\le\pi/4<1$ we have $\cos\delta\ge e^{-\delta^2}$ and $\sin\delta\ge\delta/2$. Applying those inequalities to the [necessary](../../explainer/index.html#emergence/401) and [sufficient](../../explainer/index.html#emergence/400) conditions gives the order above after rounding to whole trials. The constants are deliberately loose.

At $\beta=\pi/2$ and odd $q$, $\delta=\pi/(2(p+q))$. The [specialized bound](../../explainer/index.html#proof/ClockNetwork.DualTone.cost) places $K_*$ between $1/24$ and $150$ times
$$
 (p+q)^2\log(1/\varepsilon).
$$
For actual counts the following [four-setting choice](../../explainer/index.html#proof/ClockNetwork.DualTone.count) is often much smaller than the general upper estimate. Use this many repetitions **per setting**.
$$
 n=\left\lceil\frac{9\log(8/\varepsilon)}
                       {2\sin^2\delta}\right\rceil .
$$

**Examples at 99% confidence** with $\beta=\pi/2$, evaluated numerically using the stronger trigonometric formulas. Each row counts total calls.

| Ratio | At least, even with feedback | Sufficient, four settings |
|---|---:|---:|
| 1 | 5 | 244 |
| 2/3 | 33 | 1,264 |
| 5/3 | 84 | 3,164 |
| 7/5 | 188 | 7,064 |
| 41/29 | 6,412 | 238,992 |

The exact minimum is open here. The charge is maximum query depth. A guarantee on expected stopping time would require a further argument. The result assumes a fixed calibration with an exactly known frequency ratio.

**Files** [ClockDualToneScales.lean](ClockDualToneScales.lean) · [ClockDualToneCounts.lean](ClockDualToneCounts.lean) · [ClockDualToneLaw.lean](ClockDualToneLaw.lean)

## 403. Read direction from four numbers

At the [four settings](../../explainer/index.html#emergence/400) let $w_{j0},w_{j1}$ be the observed fractions of yes answers for channel $j$. The subscript 0 means no offset and 1 means a quarter cycle of that channel. Form two complex numbers
$$
 z_j=(2w_{j0}-1)+i(1-2w_{j1}).
$$
For the known reduced positive ratio $r=p/q$, calculate
$$
 S=\sin(q\beta)\,
    \operatorname{Im}\!\left(z_1^q\,\overline{z_0^p}\right).
$$
Report forward precisely when $S>0$. A tie goes to reverse. The [guarantee](../../explainer/index.html#proof/ClockNetwork.ToneRead.decide_direction) excludes ties within its error budget at positive $\delta$.

For exact forward data, [the two numbers](../../explainer/index.html#proof/ClockNetwork.ToneRead.exact_vector) are $e^{it}$ and $e^{i(rt+\beta)}$. For reverse data they are the conjugates. Since $qr=p$, the product cancels the unknown date. The score is $\sin^2(q\beta)$ forward and its negative backward. At zero mismatch the score vanishes in either direction. This is the [balanced product principle](../../explainer/index.html#emergence/388) in a form requiring no search over origins.

**Files** [ClockToneReadComponents.lean](ClockToneReadComponents.lean) · [ClockToneReadProduct.lean](ClockToneReadProduct.lean) · [ClockToneReadDecision.lean](ClockToneReadDecision.lean)

## 404. How much can an estimated phase turn?

Suppose each probability estimate is within $\sin(\delta)/3$ of its true value, where $0<\delta\le\pi/2$. Each Cartesian component in the [phase estimate](../../explainer/index.html#emergence/403) moves by at most twice that amount. Thus the complex error has modulus at most
$$
 \frac{\sqrt{8}}{3}\sin\delta<\sin\delta.
$$
Rotate a single exact phase to one. The [error disk](../../explainer/index.html#proof/ClockNetwork.ToneRead.disk) lies in the right half-plane. If the estimate has argument $e$ after rotation, the perpendicular distance from one to its line is $|\sin e|$. Thus $|e|<\delta$ and the estimated magnitude is strictly positive. This reasoning never subtracts two principal arguments across their branch cut.

For the two phase errors, the error angle in the product is bounded by
$$
 |q e_1-p e_0|<(p+q)\delta=A(q\beta).
$$
The right side is the distance to the nearest sine zero. The sine [cannot change sign](../../explainer/index.html#proof/ClockNetwork.ToneRead.same_sign) without reaching such a zero. The measured magnitudes only supply a positive multiplier. This verifies the decision rule on the entire error box, including its corners.

**Files** [ClockToneReadDisk.lean](ClockToneReadDisk.lean) · [ClockToneReadSpin.lean](ClockToneReadSpin.lean)

## 405. A pair with no local date

Give each half of a device two qubits. Label the four basis states by bits $i=(i_0,i_1)$. Put energies $E_i=i_0+r i_1$ on the first half and $-E_i$ on the second. A common energy shift on the second half can make its levels nonnegative. Encode the logical basis by $V|i\rangle=|i,i\rangle$. Write
$$
 \begin{aligned}
 b(x)&=\frac{|0\rangle+e^{ix}|1\rangle}{\sqrt2},\\
 v&=b(t)\otimes b(rt+\beta).
 \end{aligned}
$$
Prepare $|\Psi\rangle=Vv$. Each populated joint component has total energy zero. The [stationarity proof](../../explainer/index.html#proof/ClockNetwork.ToneRead.fixed) holds even at ratios with extra degeneracies. The relative phases between those components still contain the origin and calibration. Across the two halves this is a product of two entangled pairs with phases.

What can a holder learn from one half? For **every** local operator $M$ the [expectation](../../explainer/index.html#proof/ClockNetwork.ToneRead.marginal) on either half is the real part of $\operatorname{tr}(M)/4$. Off-diagonal terms disappear because the corresponding partner vectors are orthogonal. Each remaining component has weight $1/4$. A local observer with many independent copies still receives the same maximally mixed state at every origin. The information is in correlations.

**Files** [ClockToneReadQubit.lean](ClockToneReadQubit.lean) · [ClockToneReadBank.lean](ClockToneReadBank.lean) · [ClockToneReadPartners.lean](ClockToneReadPartners.lean) · [ClockToneReadPrivate.lean](ClockToneReadPrivate.lean)

## 406. What fixes the direction of the dial?

Apply the relative phase $U_s$ on the first half, multiplying component $i$ by $e^{i E_i s}$. It preserves norm, has inverse $U_{-s}$ and commutes with total energy. On the [encoded family](../../explainer/index.html#emergence/405) it takes $t$ to $t+s$. Test logical bit $j$ against $b(0)$ while leaving the other bit alone. Call that logical projection $Q_j$. The actual joint observable is
$$
 D_j(s)=U_s^\dagger V Q_j V^\dagger U_s.
$$
The [physical theorem](../../explainer/index.html#proof/ClockNetwork.ToneRead.physical) proves sharpness and conservation on the **entire** joint space. A component outside the code contributes zero yes probability. No favorable outcome has been selected. On the prepared state the two probabilities are exactly $(1+\cos(t+s))/2$ and $(1+\cos(r(t+s)+\beta))/2$.

Ask for $s$. The device might use $s$ or $-s$ consistently. The [four-number decoder](../../explainer/index.html#emergence/403) can identify which convention it uses given a known $\beta$ with positive mismatch. The [finite-trial guarantee](../../explainer/index.html#proof/ClockNetwork.ToneRead.certified) uses fresh copies for the four settings. These are joint measurements and externally specified offsets. The state stays fixed under its total Hamiltonian.

There is a [symmetry](../../explainer/index.html#proof/ClockNetwork.ToneRead.mirror) even with infinite data. Negate the preparation phase $\beta$, negate the origin $t$ and reverse the sign of the dial together. Every probability stays unchanged. Calibrating the source fixes a convention against which an intervention can be read. These measurements alone cannot select a preferred future.

**Files** [ClockToneReadShift.lean](ClockToneReadShift.lean) · [ClockToneReadDetector.lean](ClockToneReadDetector.lean) · [ClockToneReadPhysical.lean](ClockToneReadPhysical.lean)

## 407. Does the direction signal require an entangled source?

No. Keep the [joint detector](../../explainer/index.html#emergence/406) fixed and keep **every** outcome. There is a separable, stationary state with the same two locally maximally mixed halves. It produces exactly a quarter of the original yes probability at every setting. That lets us infer the direction with high confidence after calibration. The [quarter factor](../../explainer/index.html#proof/ClockNetwork.SeparableClock.quarter) is the largest common scale possible for **any** separable input to this detector.

Here separable means a finite classical lottery of normalized product vectors on the two four-level halves. The reader sees just the density matrix $\rho$. The preparations can use local superpositions and shared randomness. The readout acts jointly. There is no requirement that the preparation itself can be performed for free under energy conservation.

For positive $r$ put $\omega_0=1,\ \omega_1=r$. For every input state we will obtain the form
$$
 P_j(s)=\tfrac12\left(m+
   \operatorname{Re}(e^{i\omega_j s} z_j)\right).
$$
The two channels share mean $m/2$. Their absolute peak-to-trough contrasts are $a=|z_0|$ and $b=|z_1|$. The normalized visibility divides those contrasts by $m$ when $m>0$. Visibility alone loses the scale distinction.

[Three settings per channel](../../explainer/index.html#proof/ClockNetwork.SeparableClock.samples) suffice to recover these parameters. At phases $0,\pi,-\pi/2$ record probabilities $A,B,C$. Then $m=A+B$, $\operatorname{Re}z_j=A-B$, $\operatorname{Im}z_j=2C-m$. The duplicate mean provides a check of the model.

**Files** [ClockSeparableClockEnsemble.lean](ClockSeparableClockEnsemble.lean) · [ClockSeparableClockSignal.lean](ClockSeparableClockSignal.lean) · [ClockSeparableClockCurve.lean](ClockSeparableClockCurve.lean)

## 408. The square of four matching amplitudes

For any pure joint vector $v$ let $w_i=v_{i,i}$. Only these four components [survive the compression](../../explainer/index.html#proof/ClockNetwork.SeparableClock.signal). Place them at the corners of a square indexed by two bits. The two tests use the two directions of the edges. [Expanding the projection](../../explainer/index.html#proof/ClockNetwork.SeparableClock.formula) gives
$$
 \begin{aligned}
 m &= \sum_i |w_i|^2,\\
 z_0 &=2(\bar w_{00}w_{10}+\bar w_{01}w_{11}),\\
 z_1 &=2(\bar w_{00}w_{01}+\bar w_{10}w_{11}).
 \end{aligned}
$$
For a normalized state, $0\le m\le1$. The inequality $2xy\le x^2+y^2$ gives $a,b\le m$ with [the previous notation](../../explainer/index.html#emergence/407). Each coefficient is linear in the density matrix, so these bounds also hold after mixing.

For a product of normalized halves, $w_i=A_i B_i$. Then $\sum_i |w_i|\le1$. Set $X=|w_{00}|+|w_{11}|$ and $Y=|w_{01}|+|w_{10}|$. Every edge connects the two groups. Consequently
$$
 \begin{aligned}
 a+b&\le2XY\le\tfrac12,\\
 m+a+b&\le(X+Y)^2\le1.
 \end{aligned}
$$
For a mixture take the complex averages first and then absolute values. The triangle inequality can only decrease the contrasts relative to their averages. This proves [both additional bounds](../../explainer/index.html#proof/ClockNetwork.SeparableClock.necessary) on all separable inputs, even with nonstationary preparation and arbitrary local records.

**Files** [ClockSeparableClockEdges.lean](ClockSeparableClockEdges.lean) · [ClockSeparableClockBounds.lean](ClockSeparableClockBounds.lean) · [ClockSeparableClockMix.lean](ClockSeparableClockMix.lean) · [ClockSeparableClockNecessary.lean](ClockSeparableClockNecessary.lean)

## 409. The difference between stationary and fixed energy

A stationary density matrix commutes with the total Hamiltonian. It may be a mixture of several energies. A vector in a single total-energy sector has the stronger property of a definite total energy. The [entangled source](../../explainer/index.html#emergence/405) has both properties. We will require only commutation for a competing mixed state.

A convenient sufficient condition is that a matrix element $\rho_{ij,kl}$ can be nonzero only when

* $i=k,\ j=l$, so the entry is on the diagonal, or
* $i=j,\ k=l$, so both pairs match.

In the first case the two energies are identical. In the second both vanish. [This proves commutation](../../explainer/index.html#proof/ClockNetwork.SeparableClock.stationary) with the full Hamiltonian for every ratio, regardless of extra degeneracies.

Every surviving off-diagonal entry changes **both** halves. An observable on just one half sees only the diagonal table $\rho_{ij,ij}$. If each row and column totals $1/4$, [every local test](../../explainer/index.html#proof/ClockNetwork.SeparableClock.quiet) has the same expectation as in [the original experiment](../../explainer/index.html#emergence/405). This statement includes observables that mix different local energies.

**Files** [ClockSeparableClockSupport.lean](ClockSeparableClockSupport.lean) · [ClockSeparableClockPrivacy.lean](ClockSeparableClockPrivacy.lean)

## 410. A finite preparation with only product tickets

Begin with any product $A\otimes B$. For each of the four basis indices choose $\xi_i$ independently and uniformly from $1,i,-1,-i$. Prepare the product with amplitudes
$$
 A'_i=\xi_i A_i,\qquad B'_i=\bar\xi_i B_i .
$$
Forget the four choices. There are 256 tickets before removing repetitions. This is an exact finite average, with no assumption about irrational frequencies.

The [matching amplitudes](../../explainer/index.html#proof/ClockNetwork.SeparableClock.unchanged) are $A_iB_i$ on every ticket. The population at $(i,j)$ is always $|A_i|^2|B_j|^2$. In the entry between $(i,j)$ and $(k,l)$ the multiplier is
$$
 \xi_i\bar\xi_j\bar\xi_k\xi_l .
$$
Advancing just one random phase by a quarter turn permutes the tickets. The exponent of that phase is between $-2$ and $2$, so any nonzero mean needs exponent zero. Thus $i,l$ must be $j,k$ in some order, exactly the [allowed entries](../../explainer/index.html#emergence/409). Lean proves this by [four permutation symmetries](../../explainer/index.html#proof/ClockNetwork.SeparableClock.masked).

For the quarter-strength example take $A=v$ from [the two logical qubits](../../explainer/index.html#emergence/405) and $B_i=1/2$. All local populations are uniform and $A_iB_i=v_i/2$. The detector sees half the amplitude and hence one quarter of the probability at **every** offset.

**Files** [ClockSeparableClockPhases.lean](ClockSeparableClockPhases.lean) · [ClockSeparableClockTwirl.lean](ClockSeparableClockTwirl.lean) · [ClockSeparableClockTickets.lean](ClockSeparableClockTickets.lean)

## 411. Five ways of choosing which bits carry phase

To make other stationary separable signals, prepare each logical bit on the two halves in one of two ways. An **active** bit uses $b(x)$ on the first half and $b(0)$ on the second, with $b$ as [defined earlier](../../explainer/index.html#emergence/405). A **fixed** bit uses the same fair random basis value on both halves. Apply the [phase average](../../explainer/index.html#emergence/410) to the entire four-level pair. For an extra, dark preparation use two fixed bits and invert the first bit on one half. No matching component then survives.

| Active bits | $m$ | $a$ | $b$ |
|---|---:|---:|---:|
| Both | 1/4 | 1/4 | 1/4 |
| First only | 1/2 | 1/2 | 0 |
| Second only | 1/2 | 0 | 1/2 |
| Neither | 1 | 0 | 0 |
| Dark | 0 | 0 | 0 |

Each active bit has matching amplitudes $(1,e^{ix})/2$ and contributes a factor $1/2$ to the mass. Each fixed bit contributes a single matching component of modulus one. An active bit's contrast equals the whole matching mass. The phase on any active bit can be chosen independently.

The [population check](../../explainer/index.html#proof/ClockNetwork.SeparableClock.prepare) proves both local marginals uniform after averaging the basis choices. The [dark case](../../explainer/index.html#proof/ClockNetwork.SeparableClock.dark) is also stationary and locally uniform. It will let us reduce the total click rate without exposing any local information.

**Files** [ClockSeparableClockPopulation.lean](ClockSeparableClockPopulation.lean) · [ClockSeparableClockBits.lean](ClockSeparableClockBits.lean) · [ClockSeparableClockVertices.lean](ClockSeparableClockVertices.lean) · [ClockSeparableClockDark.lean](ClockSeparableClockDark.lean)

## 412. Exact separable response region

The three real numbers $m,a,b$ describe the common mean and both absolute contrasts as in [`407](../../explainer/index.html#emergence/407). For any positive ratio, a separable source fits the entire pair of curves **if and only if**
$$
 \begin{aligned}
 0\le a,b&\le m,\\
 a+b&\le\tfrac12,\\
 m+a+b&\le1 .
 \end{aligned}
$$
Both phases are arbitrary. The same [classification](../../explainer/index.html#proof/ClockNetwork.SeparableClock.classification) holds if the source must also be stationary and both local states must be maximally mixed.

[The edge bounds](../../explainer/index.html#emergence/408) give necessity. For sufficiency put $h=\max(0,a+b-m)$. Use the [five preparations](../../explainer/index.html#emergence/411) with the following probabilities.

| Preparation | Probability |
|---|---:|
| Both active | $4h$ |
| First only | $2(a-h)$ |
| Second only | $2(b-h)$ |
| Neither | $m-a-b+h$ |
| Dark | $1-m-a-b-h$ |

The [weights](../../explainer/index.html#proof/ClockNetwork.SeparableClock.laws) are nonnegative and sum to one. Align the active phases with the target $z_0,z_1$, choosing any phase for a zero coefficient. Then the mass averages to $m$ and the two [complex averages](../../explainer/index.html#proof/ClockNetwork.SeparableClock.amplitudes) are exactly the target values. Hidden mixing preserves the support condition and both local states. This also handles every boundary case.

For example, if $m=0.9$ then the contrasts can total at most $0.1$, even though the general ceiling is $0.5$. Seeing a large baseline restricts the separable explanations more tightly.

**Files** [ClockSeparableClockBlend.lean](ClockSeparableClockBlend.lean) · [ClockSeparableClockInterpolate.lean](ClockSeparableClockInterpolate.lean) · [ClockSeparableClockWeights.lean](ClockSeparableClockWeights.lean) · [ClockSeparableClockRegion.lean](ClockSeparableClockRegion.lean)

## 413. Which extra signals can entanglement supply?

Allow an arbitrary quantum state for the **same** detector. The [full quantum region](../../explainer/index.html#proof/ClockNetwork.SeparableClock.quantum) is simply
$$
 0\le a,b\le m\le1 .
$$
Both extra inequalities in the [separable test](../../explainer/index.html#emergence/412) disappear. Once again imposing joint stationarity and the two maximally mixed marginals costs nothing within this family of curves.

To see sufficiency at positive $m$, choose two unit phases for each $j$ with average $z_j/m$. They can be taken at
$$
 \arg z_j \ \pm\arccos(|z_j|/m).
$$
Use one fair coin for **both** signs. Each of the two phase pairs can be prepared by [encoding two equatorial qubits](../../explainer/index.html#emergence/405). Take their equal mixture with total weight $m$, and spend the remaining weight on the [dark state](../../explainer/index.html#emergence/411). At $m=0$ the dark state suffices. The [chord proof](../../explainer/index.html#proof/ClockNetwork.SeparableClock.chord) covers both endpoints.

Thus either $a+b>1/2$ or $m+a+b>1$ certifies entanglement, assuming a physical response and this trusted detector. Inside the separable region these measurements cannot certify it. Another joint test could still distinguish two states with the same response curves.

**Files** [ClockSeparableClockQuantum.lean](ClockSeparableClockQuantum.lean) · [ClockSeparableClockRange.lean](ClockSeparableClockRange.lean)

## 414. Read direction from a separable stationary state

Suppose both calibrated yes curves are multiplied by a known factor $c$. Then $a=b=m=c$. Substitution in the [separable region](../../explainer/index.html#emergence/412) gives the [sharp interval](../../explainer/index.html#proof/ClockNetwork.SeparableClock.quarter)
$$
 0\le c\le 1/4 .
$$
The [full-strength device](../../explainer/index.html#emergence/406) has $c=1$. The [quarter-strength device](../../explainer/index.html#emergence/410) gives the same normalized oscillations. For the latter, keep every trial and multiply the four observed yes fractions by four before applying the [sign test](../../explainer/index.html#emergence/403). This arithmetic can yield values above one. The decoder accepts real numbers and requires no clipping.

At positive rational mismatch $\delta$, a raw probability error of at most $\sin\delta/12$ per entry suffices. Using $16n$ independent repetitions per setting gives [at least the same guarantee](../../explainer/index.html#proof/ClockNetwork.SeparableClock.operational) as the full-strength proof with $n$. Indeed
$$
 16n(\sin\delta/12)^2
   =n(\sin\delta/3)^2 .
$$
For [ratio 2/3, quarter-cycle calibration](../../explainer/index.html#emergence/402) that gives 20,224 calls at 99% confidence, counting all four settings. These sufficient counts do not establish an optimal overhead.

**What follows for time?** Entanglement is unnecessary for this calibrated direction task with a mixed stationary source, phase-coherent local preparations and a joint reader. A sufficiently strong response certifies entanglement in this apparatus. The experiment still presumes known relative settings, independent preparations and a calibrated source phase. The [joint reversal ambiguity](../../explainer/index.html#emergence/406) survives scaling.

**Files** [ClockSeparableClockScaled.lean](ClockSeparableClockScaled.lean) · [ClockSeparableClockTrials.lean](ClockSeparableClockTrials.lean)

## 415. Imperfectly fixed total energy

How much relative motion could a separable source imitate if its total energy is almost sharp? Take arbitrary finite systems with local energies $A_x,B_y$ in energy eigenbases. Repeated energies are allowed. Choose one target sum $E$, write $\Pi$ for its projection and measure the leakage
$$
 \ell=\sum_{A_x+B_y\ne E}
      \rho_{xy,xy}.
$$
Shift the first system only, using $U_s=e^{isH_A}\otimes I$, and put $\rho_s=U_s\rho U_s^\dagger$. For the same binary effect $0\le M\le I$ compare two settings $s,t$. Keep two distinct experimental probabilities in view.
$$
 \begin{aligned}
 J_s&=\operatorname{tr}(M\Pi\rho_s\Pi),\\
 P_s&=\operatorname{tr}(M\rho_s).
 \end{aligned}
$$
$J_s$ counts the joint event “inside the chosen energy sector, then yes.” Failed sector checks are included in the denominator. $P_s$ is the yes rate with the sector check omitted.

* For **every separable source**, [the sharp bound](../../explainer/index.html#proof/ClockNetwork.EnergyShell.minimum) is $|J_s-J_t|\le\min(\ell,1-\ell)$.
* If in addition either the source is stationary or the effect conserves total energy, [the full probability](../../explainer/index.html#proof/ClockNetwork.EnergyShell.robust) satisfies $|P_s-P_t|\le2\ell$.

The first inequality is attained in [one fixed setup](../../explainer/index.html#emergence/419) for every $\ell$. The second is an upper estimate. They require no bound on the dimension, no smallest energy gap and no small-delay approximation. Compare [the exact-charge precedent](../../explainer/index.html#literature/13).

**Files** [ClockEnergyShellRead.lean](ClockEnergyShellRead.lean) · [ClockEnergyShellLabels.lean](ClockEnergyShellLabels.lean) · [ClockEnergyShellLeakage.lean](ClockEnergyShellLeakage.lean)

## 416. A bound from the unmatched populations

First take a normalized product $u\otimes v$. Group the first amplitudes by the energy label $i=A_x$, and the second by $i=E-B_y$. Write the corresponding vectors as $u_i,v_i$ and their squared norms as $p_i,q_i$. The filtered vector is a sum of orthogonal vectors $w_i=u_i\otimes v_i$ of weights $p_iq_i$. The unused population is
$$
 \ell=\sum_{i\ne j}p_iq_j.
$$
A delay multiplies each $w_i$ by a unit phase. Diagonal terms in the Born rule stay fixed. For $i\ne j$ the [half bound](../../explainer/index.html#proof/ClockNetwork.EnergyShell.off_diagonal) is
$$
 2|\langle w_i,M w_j\rangle|
 \le \|w_i\|\|w_j\|.
$$
To see it, subtract $I/2$ from the effect. The off-diagonal term is unchanged by orthogonality and the shifted operator has norm at most $1/2$.

The change in a unit phase has modulus at most two. Its contribution to the change of each ordered term is therefore bounded by
$$
 \sqrt{p_iq_i p_jq_j}
   \le\tfrac12(p_i q_j+p_j q_i).
$$
[Sum over ordered pairs](../../explainer/index.html#proof/ClockNetwork.EnergyShell.cap). Both halves on the right add to exactly $\ell$. This argument even permits arbitrary phases constant on each left energy eigenspace.

**Files** [ClockEnergyShellMatch.lean](ClockEnergyShellMatch.lean) · [ClockEnergyShellCross.lean](ClockEnergyShellCross.lean) · [ClockEnergyShellSum.lean](ClockEnergyShellSum.lean) · [ClockEnergyShellPure.lean](ClockEnergyShellPure.lean)

## 417. Reading without an energy filter

Average the [product bound](../../explainer/index.html#emergence/416) over any finite ensemble of pure products. The measured joint probability is linear in the density matrix. So is $\ell$. The triangle inequality gives [the same bound](../../explainer/index.html#proof/ClockNetwork.EnergyShell.inside) without access to the hidden ensemble index.

For the full measurement there might also be interference between the target sector and the rest. Either one of two physical conditions removes that cross term.

* If $[\rho,H_A+H_B]=0$, shifting the first system preserves this commutation relation. The input has no matrix element across the split.
* If $[M,H_A+H_B]=0$, the effect has no such matrix element, regardless of the input.

Under either condition the [probability splits](../../explainer/index.html#proof/ClockNetwork.EnergyShell.separate) as $P_s=J_s+R_s$, where $R_s$ counts yes on the complement. Since $0\le R_s,R_t\le\ell$, their difference costs at most another $\ell$. This gives the [full witness](../../explainer/index.html#proof/ClockNetwork.EnergyShell.witness).

**Example.** Suppose a total-energy measurement bounds the leakage by 1%. With a stationary source, an absolute yes-rate change above two percentage points rules out separability. If one counts only yes events in the target sector with all attempts in the denominator, more than one percentage point suffices. These are population inequalities. Confidence intervals for finite data must also cover errors in the leakage estimate.

**Files** [ClockEnergyShellMixture.lean](ClockEnergyShellMixture.lean) · [ClockEnergyShellSplit.lean](ClockEnergyShellSplit.lean)

## 418. No relative motion in a sharp separable sector

At zero leakage a positive density matrix has no support at all outside the chosen sector. Indeed a nonzero entry $\rho_{ij}$ forces both corresponding diagonal entries strictly positive. The [formal argument](../../explainer/index.html#proof/ClockNetwork.EnergyShell.populated) writes the input as a sum of positive rank-one matrices. Any outside population would contradict zero leakage.

Conversely, a density matrix supported in the chosen sector has zero leakage and automatically commutes with total energy. The [exact corollary](../../explainer/index.html#proof/ClockNetwork.EnergyShell.insensitive) now applies to **every** binary effect, including ones that could mix energies. If the state is also separable then no effect sees a change under the relative delay. This recovers the physical consequence of the [fixed-charge argument](../../explainer/index.html#literature/13).

The [quarter-strength clock](../../explainer/index.html#emergence/414) is separable and commutes with the total Hamiltonian. It uses a population spread over more than one total energy. The distinction matters when interpreting a stationary clock model with a constraint that fixes the total energy of every preparation.

**Files** [ClockEnergyShellSupport.lean](ClockEnergyShellSupport.lean) · [ClockEnergyShellExact.lean](ClockEnergyShellExact.lean)

## 419. One instrument attains the entire sector bound

Even for an entangled state, $J_s$ and $J_t$ both lie between zero and $1-\ell$. Combining that [mass ceiling](../../explainer/index.html#proof/ClockNetwork.EnergyShell.range) with the separable leakage bound gives $\min(\ell,1-\ell)$.

Use the [two-frequency source geometry](../../explainer/index.html#emergence/405) at ratio two. The local energies are $0,1,2,3$ and their negatives. The target sum is zero, so its sector consists exactly of matching basis pairs. Test the first logical bit against $b(0)$. This fixed sharp conserved detector has no support outside that sector. The full and selected yes probabilities coincide.

For any $0\le\ell\le1$, ask the [separable construction](../../explainer/index.html#emergence/412) for
$$
 m=1-\ell,\quad a=\min(\ell,1-\ell),
 \quad b=0
$$
with real nonnegative first amplitude. It is feasible since $a\le m$, $a\le1/2$ and $m+a\le1$. The first curve is $(m+a\cos s)/2$. The difference between $s=0$ and $s=\pi$ is exactly $a$. [Lean verifies](../../explainer/index.html#proof/ClockNetwork.EnergyShell.attain) stationarity, separability, local privacy, actual energy leakage and equality with the bound.

Thus the coefficient one for joint events cannot be reduced. The argument leaves the best universal constant for **unfiltered** measurements with support on other energy sectors open.

**Files** [ClockEnergyShellCeiling.lean](ClockEnergyShellCeiling.lean) · [ClockEnergyShellExample.lean](ClockEnergyShellExample.lean) · [ClockEnergyShellReadout.lean](ClockEnergyShellReadout.lean) · [ClockEnergyShellSharp.lean](ClockEnergyShellSharp.lean)

## 420. Can every changing state reveal the sign?

For a finite stationary density matrix, **yes**, given calibrated joint measurements. Let $i=(x,y)$ denote a pair of local energy eigenvectors, with energies $A_x,B_y$. The total Hamiltonian is additive. These statements are [equivalent](../../explainer/index.html#proof/ClockNetwork.Quadrature.direction).

1. For some $s$, shifting just the first half by $U_s=e^{isH_A}\otimes I$ changes $\rho$.
2. A pair $i,j$ with the same total energy has $\rho_{ij}\ne0$ and different first energies.
3. Two fixed sharp, energy-conserving tests at five settings can identify the sign of the offset with arbitrarily high confidence, uniformly over the unknown origin.
4. Some family of binary tests can beat guessing at every origin and sign using [adaptive fresh trials](../../explainer/index.html#emergence/392), even allowing a different stopping horizon on different inputs.

Here the observer chooses the tests with access to the relevant transition. The queried state is $U_{t+fs}\rho U_{t+fs}^\dagger$ at requested offset $s$. The origin $t$ and sign $f=\pm1$ are fixed across repetitions. This is an operational test of relative shifts. The physical meaning of the chosen offsets is still an input.

Stationarity forces any nonzero matrix element to join equal total energies. Relative motion multiplies the $ij$ entry by $e^{igs}$ with $g=A_x-A_{x'}$. It can change exactly when both $g$ and the entry are nonzero. If all such entries vanish, the entire input matrix is unchanged. No choice of joint measurements, coins or feedback can distinguish even the two signs at origin zero.

**Files** [ClockQuadratureTransition.lean](ClockQuadratureTransition.lean) · [ClockQuadratureResult.lean](ClockQuadratureResult.lean)

## 421. Two phase-sensitive projections

Select a transition from [the criterion](../../explainer/index.html#emergence/420). Use the two normalized vectors
$$
 \begin{aligned}
 |R\rangle&=(|i\rangle+|j\rangle)/\sqrt2,\\
 |I\rangle&=(|i\rangle-i|j\rangle)/\sqrt2.
 \end{aligned}
$$
In the second line, the scalar $i$ is the imaginary unit. Each binary yes test projects onto one vector and answers no on every orthogonal input. Since both vectors lie in one total-energy sector, [both tests are sharp and conserved](../../explainer/index.html#proof/ClockNetwork.Quadrature.legal). Their relative phase is calibrated.

Write $B=(\rho_{ii}+\rho_{jj})/2$ and $z=\rho_{ij}$. For a true offset $u$ their [unconditional probabilities](../../explainer/index.html#proof/ClockNetwork.Quadrature.harmonic) are
$$
 \begin{aligned}
 R(u)&=B+\operatorname{Re}(e^{igu}z),\\
 I(u)&=B+\operatorname{Im}(e^{igu}z).
 \end{aligned}
$$
As $u$ varies, the two probabilities trace a circle about $(B,B)$. The unknown phase of $z$ and the origin select a point on this circle. The sign of the shift decides how the point travels. Just one of these two curves in isolation would have an exact reflection ambiguity.

**Files** [ClockQuadratureProbe.lean](ClockQuadratureProbe.lean) · [ClockQuadratureConservation.lean](ClockQuadratureConservation.lean) · [ClockQuadratureMatrix.lean](ClockQuadratureMatrix.lean) · [ClockQuadratureSignal.lean](ClockQuadratureSignal.lean)

## 422. Five readings remove the unknown baseline

Choose a signed quarter-cycle setting $q=\pi/(2g)$, using the known nonzero local energy difference $g$. Index the observed yes fractions by their test and requested setting. If $e^{igt}z=x+iy$, the [exact table](../../explainer/index.html#proof/ClockNetwork.Quadrature.values) is

| Test | Setting | Probability |
|---|---:|---:|
| R | 0 | $B+x$ |
| I | 0 | $B+y$ |
| R | $2q$ | $B-x$ |
| R | $q$ | $B-fy$ |
| I | $q$ | $B+fx$ |

Call the five observed fractions $w_0,\ldots,w_4$ in this order. Compute
$$
 \begin{aligned}
 X&=w_0-w_2,\\
 Y&=2w_1-w_0-w_2,\\
 U&=2w_3-w_0-w_2,\\
 V&=2w_4-w_0-w_2.
 \end{aligned}
$$
For exact probabilities these are $2x,2y,-2fy,2fx$. The oriented area $XV-YU$ [equals](../../explainer/index.html#proof/ClockNetwork.Quadrature.exact_score) $4f|z|^2$. Report forward when the area is positive.

The fifth setting gives the baseline through $w_0+w_2$. The formula does not use the starting phase, baseline or contrast. Five is a sufficient number of settings for this particular implementation. There is no minimality claim.

**Files** [ClockQuadratureCompass.lean](ClockQuadratureCompass.lean) · [ClockQuadratureFive.lean](ClockQuadratureFive.lean) · [ClockQuadratureError.lean](ClockQuadratureError.lean)

## 423. A calibrated sign from noisy copies

If each probability error is at most $\eta$, the errors in [the four centered quantities](../../explainer/index.html#emergence/422) are bounded by $2\eta,4\eta,4\eta,4\eta$. To see why the determinant keeps its sign, use the identity
$$
 \begin{aligned}
 2ab={}&z^2-(a-z)^2-(b-z)^2\\
       &+(a+b-z)^2 .
 \end{aligned}
$$
Here $a,b$ are two real estimates of one real value $z$. Apply the identity to $X,fV$ targeting $2x$, and $Y,-fU$ targeting $2y$. With $z$ now denoting the original complex coherence again, this yields
$$
 2f(XV-YU)\ge4|z|^2-52\eta^2 .
$$
Thus $\eta=|z|/4$ leaves a strict margin for every nonzero coherence. The [trial bound](../../explainer/index.html#proof/ClockNetwork.Quadrature.trials) with $n$ independent repetitions of each of the five settings is
$$
 \Pr(\text{wrong})\le
 10\exp(-n|z|^2/8).
$$
A lower bound on $|z|$ is needed to choose this sufficient budget for a prescribed confidence. The sign calculation itself uses none.

If one reverses the calibration of the imaginary projection while conjugating the source and reversing the offset and origin, the recorded probabilities are unchanged. The separation comes from two named, relatively calibrated probes of the same transition. This differs from reading a sign using [a calibrated source and two frequencies](../../explainer/index.html#emergence/406).

**Files** [ClockQuadratureSign.lean](ClockQuadratureSign.lean) · [ClockQuadratureConfidence.lean](ClockQuadratureConfidence.lean)

## 424. When entanglement and direction coincide

Restrict to density matrices supported at one total energy $E$. For every matching pair of local energies $a+b=E$, inspect the dimensions of their eigenspaces. Assume that **at least one dimension is one in each pair**. The side that is one-dimensional can differ from pair to pair. In particular, a simple spectrum on either side suffices.

Then [three properties are equivalent](../../explainer/index.html#proof/ClockNetwork.Quadrature.equivalence).

* The state is entangled across the two halves.
* A relative delay changes it.
* Its direction of response can be read with the calibrated tests.

One implication is [the sharp-energy obstruction](../../explainer/index.html#emergence/418). For the converse, suppose the state is insensitive to the delay. Then it has no matrix elements between different left energies. Write its positive matrix as a sum of rays and slice each ray by left energy. Summing the resulting rays recovers the same matrix because all discarded blocks were zero.

Each nonzero slice now lies in a single matched pair of eigenspaces. One factor is one-dimensional, so [every such vector is a product](../../explainer/index.html#proof/ClockNetwork.Quadrature.product). Normalize the two factors and put the squared norm in the lottery weight. Those weights sum to the trace, one. This is an explicit separable decomposition.

**Files** [ClockQuadratureFactor.lean](ClockQuadratureFactor.lean) · [ClockQuadratureNormalize.lean](ClockQuadratureNormalize.lean) · [ClockQuadratureSlices.lean](ClockQuadratureSlices.lean) · [ClockQuadratureThin.lean](ClockQuadratureThin.lean) · [ClockQuadratureEntanglement.lean](ClockQuadratureEntanglement.lean)

## 425. An entangled state that cannot tell time

Suppose a pair of complementary local levels is degenerate on **both** sides. Choose distinct basis vectors $x,x'$ in the first level and $y,y'$ in the second. The state
$$
 \frac{|x,y\rangle+|x',y'\rangle}{\sqrt2}
$$
has total energy $E$ and one fixed local energy on each side. Relative shifts multiply the vector by a common phase. All response curves are constant.

For a separable state the [crossed entries](../../explainer/index.html#proof/ClockNetwork.Quadrature.cross) would have to satisfy
$$
 \begin{aligned}
 2|\rho_{xy,x'y'}| \le{}&
    \rho_{xy',xy'}\\
    &+\rho_{x'y,x'y}.
 \end{aligned}
$$
This follows on a product vector by twice the geometric mean being at most the sum, then by the triangle inequality on mixing. Here the left side is one and both crossed populations vanish. Thus the state is entangled.

The [exact spectral criterion](../../explainer/index.html#proof/ClockNetwork.Quadrature.complete) follows. On one total-energy sector every entangled state supports calibrated direction **if and only if** no matching pair of levels is degenerate on both sides. This is a statement about all states on that sector. An individual entangled state in a larger sector can still use coherences between distinct energies. Compare [the fixed-charge literature](../../explainer/index.html#literature/13).

**Files** [ClockQuadratureCross.lean](ClockQuadratureCross.lean) · [ClockQuadratureSilent.lean](ClockQuadratureSilent.lean) · [ClockQuadratureCriterion.lean](ClockQuadratureCriterion.lean)

## 426. Can two preparations replace phase calibration?

[The five-setting method](../../explainer/index.html#emergence/422) asks which transition moves and measures it in two phase conventions. Here is a different experiment. The detector knows the energies. It receives **two independent preparations from the same source**, one at the unknown origin $t$ and one at $t+fs$. The sign $f=\pm1$ is hidden. The offset $s$ and the roles of the two copies are known. The detector returns a single bit.

Write $H_i$ for the total energy of a joint basis vector and $F_i$ for the energy of its first clock. A stationary density matrix has $\rho_{ij}=0$ unless $H_i=H_j$. Define
$$
 \begin{aligned}
 a_{ij}&=(F_i-F_j)s,\\
 \rho(u)_{ij}&=e^{i(F_i-F_j)u}\rho_{ij},\\
 R_f&=\rho(t)\otimes\rho(t+fs).
 \end{aligned}
$$
The [tensor product is a state](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.prepared). In the product basis the [exchange element](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.exchange) is
$$
 (R_f)_{ji,ij}=e^{if a_{ij}}|\rho_{ij}|^2.
$$
Hermiticity supplies the complex conjugate. Both the starting time and the source phase cancel. The imaginary part changes sign when the delay is reversed.

This protocol needs coherent access to both joint systems. Independently scrambling their phases, or keeping only a classical readout of the first, changes the problem. Nothing here manufactures a second copy from an unknown single state.

**Files** [ClockExchangeReadCopies.lean](ClockExchangeReadCopies.lean) · [ClockExchangeReadMotion.lean](ClockExchangeReadMotion.lean)

## 427. A binary detector that keeps both energies

For $H_i=H_j$ put $m_{ij}=\operatorname{sgn}(\sin a_{ij})$. Otherwise put $m_{ij}=0$. The sign of zero is zero. Act on the two-copy amplitudes by
$$
 (Kv)_{ij}=-i\,m_{ij}v_{ji}.
$$
Return forward with effect $T=(I+K)/2$ and reverse with $I-T$. Since $m_{ji}=-m_{ij}$, the swapped entries are complex conjugates. Each active unordered pair is a two-dimensional block with eigenvalues $\pm1$ for $K$. On all other positions $T$ outputs a fair coin. This gives a [positive contraction](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.valid).

The detector only exchanges positions of equal total energy. It [conserves each copy's total energy separately](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.laws). It also commutes with $D\otimes D$ for every diagonal unitary $D$ since both orderings pick up $d_i d_j$. An ordinary swap expectation takes a real overlap and loses the sign. The factor $-i$ and the antisymmetric choice of orientation read the odd part.

Conservation still permits a joint measurement, control of relative phases *inside* equal-energy sectors and an ordered pair of input ports. Interchanging the ports reverses the convention. A cost for such apparatus is outside this test.

**Files** [ClockExchangeReadSigns.lean](ClockExchangeReadSigns.lean) · [ClockExchangeReadEffect.lean](ClockExchangeReadEffect.lean) · [ClockExchangeReadConserve.lean](ClockExchangeReadConserve.lean)

## 428. One delay for every moving source

Take the trace against $R_f$. The identity gives the baseline, and the real part of each oriented exchange term gives $f|\sin a_{ij}|\,|\rho_{ij}|^2$. Thus with **ordered** pairs,
$$
 \begin{aligned}
 C(s)&=\sum_{i,j}|\sin a_{ij}|\,|\rho_{ij}|^2,\\
 P(\text{correct}\mid f,t)&=\frac{1+C(s)}2 .
 \end{aligned}
$$
The [success law](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.success) includes every attempt, for either direction and every origin. For example, two equal amplitudes in one energy sector have two off-diagonal entries of modulus $1/2$. At a quarter turn $C=1/2$ and the success probability is $3/4$. Replacing that pure state with the diagonal mixture of the same populations gives $1/2$.

Any positive delay with $|a_{ij}|<\pi$ for all pairs works. In fixed numerical units a [conservative choice](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.short) is
$$
 s=\frac{\pi}{1+\sum_{i,j}|F_i-F_j|}.
$$
For such a delay the success probability is strictly above half **exactly when** a relative shift changes the state. This [single detector](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.uniform_reader) works for every stationary pure or mixed source with the given spectrum. The advantage can approach zero as the active coherences shrink. Independent repetitions can amplify a fixed positive advantage, with no source-independent positive margin in this statement.

**Files** [ClockExchangeReadTrace.lean](ClockExchangeReadTrace.lean) · [ClockExchangeReadProbability.lean](ClockExchangeReadProbability.lean) · [ClockExchangeReadDelay.lean](ClockExchangeReadDelay.lean) · [ClockExchangeReadStationary.lean](ClockExchangeReadStationary.lean)

## 429. What an unknown phase convention hides

Give an opponent the choice of **one** arbitrary diagonal unitary $D$ in the specified joint energy basis. Both copies come from $D\rho D^\dagger$. This operation can depend on the joint index. It preserves stationarity and [leaves the success law unchanged](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.same_win). It can be a much larger uncertainty than one unknown time translation.

For an upper bound, let each diagonal entry be independently uniform among the fourth roots of unity, using the same draw on both copies. A matrix entry between $(i,j)$ and $(k,l)$ gets multiplied by
$$
 d_i d_j\overline{d_kd_l}.
$$
It [survives averaging](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.cleared) only if the two pairs contain the same indices with the same multiplicities. To see this, rotate one coordinate by a quarter turn. The average cannot change. But any count mismatch multiplies the term by $i,-i$ or $-1$. Hence its average vanishes.

After averaging, the diagonal probabilities agree for the two signs. On each surviving exchange position their difference is
$$
 2i\sin(a_{ij})\,|\rho_{ij}|^2.
$$
Any binary effect has [off-diagonal modulus at most one half](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.bound) between orthogonal basis vectors. The trace difference is therefore [at most](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.averaged_bound) $C(s)$. This bound allows arbitrary joint measurements without imposing a conservation law on the competitor.

**Files** [ClockExchangeReadRephase.lean](ClockExchangeReadRephase.lean) · [ClockExchangeReadAverage.lean](ClockExchangeReadAverage.lean) · [ClockExchangeReadBlock.lean](ClockExchangeReadBlock.lean) · [ClockExchangeReadKeys.lean](ClockExchangeReadKeys.lean)

## 430. One preparation versus two under phase uncertainty

For equal prior signs a binary effect with forward probabilities $p_+,p_-$ wins with probability $(1+p_+-p_-)/2$. Some common phase choice does at most as well as its average. Combined with the explicit detector, this proves the [exact minimax value](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.minimax)
$$
 \frac{1+C(s)}{2}.
$$
The answer is identical for a worst-case sign. It holds at every fixed delay, even when a competitor knows the origin and the unrotated density matrix. The opponent hides the diagonal phases.

**One preparation.** Give only the state at the signed offset. The same phase average now leaves just the diagonal populations. They carry no sign information. [One copy](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.one_copy) guarantees at most half, even with a finite independent lottery over delays and measurements. Guessing fairly achieves half.

**Two preparations.** Permit a finite lottery with weights $w_k$, a separate baseline and delay $s_k$ on each ticket and a ticket-dependent measurement. [One common rephasing](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.lottery) bounds the whole lottery. The exchange rule on every ticket [attains](../../explainer/index.html#proof/ClockNetwork.ExchangeRead.attains)
$$
 \frac{1+\sum_k w_k C(s_k)}2 .
$$
The opponent does not get to change the phases after learning the ticket. For a given source this average cannot exceed the best supported delay. If the supplied state is uncertain in other ways, choosing a delay robust to that uncertainty is a different optimization.

The result compares one use of a single preparation with one use of a pair. It makes no claim about many-copy collective measurements, a varying phase convention between copies or whether time itself emerges. See the [comparison with overlap and relative measurements](../../explainer/index.html#literature/14).

**Files** [ClockExchangeReadMinimax.lean](ClockExchangeReadMinimax.lean) · [ClockExchangeReadSingle.lean](ClockExchangeReadSingle.lean) · [ClockExchangeReadLottery.lean](ClockExchangeReadLottery.lean)

## 431. A finite average over one unknown time

Now assume the source $\rho$ is known. Only the real starting time $t$ and sign $f$ are hidden. This gives the observer information about phases that are unchanged by shifting the origin. An upper bound based on [arbitrary rephasing](../../explainer/index.html#emergence/429) need no longer apply.

There is no need to put a uniform prior on the whole real line. Given any finite list of real frequencies, flip a separate fair coin for each nonzero frequency $\omega$. On heads add $\pi/\omega$ to the common time, on tails add zero. Flipping that coin multiplies $e^{i\omega t}$ by $-1$. Thus each listed nonzero frequency [averages to zero exactly](../../explainer/index.html#proof/ClockNetwork.Epoch.cancel_time), even for incommensurate frequencies. A zero frequency always contributes one. Translate this finite set by a large enough constant to put [every time beyond any chosen cutoff](../../explainer/index.html#proof/ClockNetwork.Epoch.late).

For a generator with eigenvalues $G_i$, list all differences $G_i-G_j$. The [finite average](../../explainer/index.html#proof/ClockNetwork.Epoch.dephase) now deletes precisely the entries between unequal eigenvalues. This operation is called pinching. On two copies the generator of a common shift has eigenvalue $F_i+F_j$ on $(i,j)$. Different pairs with the same sum can therefore interfere.

The coins serve as an upper-bound argument. They need no implementation in the reader, though the number of possible times and the largest delay in this construction may be very large.

**Files** [ClockEpochToggle.lean](ClockEpochToggle.lean) · [ClockEpochSum.lean](ClockEpochSum.lean) · [ClockEpochLate.lean](ClockEpochLate.lean)

## 432. When one hidden time is enough to hide all phases

On a **single** preparation the average leaves entries with $F_i=F_j$. These acquire no relative phase under either sign. The same average works against every ticket of a finite lottery. Some [actual common origin](../../explainer/index.html#proof/ClockNetwork.Epoch.single) beyond any chosen cutoff gives success at most half for fair signs, and at most half on at least one sign.

For two preparations, first consider a spectrum in which different unordered pairs have different sums on the support, including pairs with repeated indices. This is the Sidon condition. The [precise hypothesis](../../explainer/index.html#proof/ClockNetwork.Epoch.sidon) only needs to exclude collisions when the two relevant entries of $\rho$ are nonzero. For example, three distinct energies $0,1,3$ have six different unordered sums. For $0,1,2$ the middle sum $2$ occurs as both $0+2$ and $1+1$.

In the absence of such occupied collisions, only the diagonal and exchange positions can survive. The [signed exchange](../../explainer/index.html#emergence/427) is already optimal for an unknown starting time. It wins with $(1+C(s))/2$ for both signs at every time. Every other binary effect has some time at least as late as any given cutoff where even its mean success over signs is no larger.

This recovers the stronger uncertainty model's answer without assuming that one time parameter can generate arbitrary basis phases. Matching the surviving entries suffices.

**Files** [ClockEpochSingle.lean](ClockEpochSingle.lean) · [ClockEpochSidon.lean](ClockEpochSidon.lean)

## 433. Turning a signed matrix into a measurement

For a Hermitian matrix $D$ write $\lambda_j$ for its real eigenvalues with multiplicity and $v_j$ for an orthonormal eigenbasis. The signed matrix can be a difference of states. It need not itself be a state. For any effect $T$,
$$
 \begin{aligned}
 \operatorname{Tr}(TD)
 &=\sum_j \lambda_j \langle v_j|T|v_j\rangle\\
 &\le \sum_j\max(\lambda_j,0).
 \end{aligned}
$$
The expectation on a unit vector lies between zero and one. The [optimal effect](../../explainer/index.html#proof/ClockNetwork.BinarySign.optimal) accepts positive eigenvalues, rejects negative ones and gives a fair coin at zero. This is the familiar binary discrimination rule applied to the signed matrix. See the [literature comparison](../../explainer/index.html#literature/14).

The choice at zero matters for symmetry. An operator commuting with $D$ [commutes with the test](../../explainer/index.html#proof/ClockNetwork.BinarySign.commutes). An operator that changes the sign of $D$ [exchanges the two outcomes](../../explainer/index.html#proof/ClockNetwork.BinarySign.complementary). The kernel is carried to itself, where a fair coin is its own complement. These statements apply to full eigenspaces, including repeated eigenvalues.

**Files** [ClockBinarySignMatrix.lean](ClockBinarySignMatrix.lean) · [ClockBinarySignTest.lean](ClockBinarySignTest.lean) · [ClockBinarySignMaximum.lean](ClockBinarySignMaximum.lean) · [ClockBinarySignEquivariance.lean](ClockBinarySignEquivariance.lean)

## 434. Compute the value from equal-sum blocks

At origin zero build the two inputs $R_+$ and $R_-$ of [the baseline experiment](../../explainer/index.html#emergence/426). Subtract them. Keep an entry in row $(i,j)$ and column $(k,l)$ exactly when
$$
 F_i+F_j=F_k+F_l .
$$
Set all other entries to zero. Call this Hermitian matrix $D$. Let $L$ be the sum of its positive eigenvalues. For fair signs, any fixed effect at time $t$ wins with probability
$$
 \tfrac12(1+\operatorname{Tr}(T\Delta_t)),
$$
where $\Delta_t$ is the difference of the two inputs at that time. The [finite average](../../explainer/index.html#proof/ClockNetwork.Epoch.finite_average) replaces $\Delta_t$ by $D$. By [the spectral bound](../../explainer/index.html#emergence/433), the mean success is at most $(1+L)/2$. At least one real time in the finite set satisfies the same bound.

Conversely, use the spectral test of $D$. It commutes with the common generator, so its trace at **every** origin equals its trace on the pinched input. The [general optimization](../../explainer/index.html#proof/ClockNetwork.Epoch.optimal) therefore attains the bound even for an adversarial origin. It also preserves any diagonal conservation law shared by the original input difference. In the clock application each copy has its own such law.

The calculation can be done independently in each equal-sum block. Keep its unnormalized eigenvalues. Renormalizing each block and adding the answers would lose the probability of reaching the block.

**Files** [ClockEpochPinch.lean](ClockEpochPinch.lean) · [ClockEpochBound.lean](ClockEpochBound.lean)

## 435. The best time-blind test also balances the signs

The fair-sign upper bound would be less useful if the optimal strategy could fail badly on one direction. Here it gives the **same** success probability for either direction.

Swapping the ports sends a forward pair at $t$ to a reverse pair at $t+s$. The unknown common shift disappears under pinching. For the swap operator $W$ this gives
$$
 W D W=-D,\qquad W T W=I-T.
$$
The second identity uses the half weight on the kernel. Therefore swapping ports [exchanges the labels](../../explainer/index.html#proof/ClockNetwork.Epoch.fair_signs), and the success probability in either direction equals the fair-sign optimum.

The [full minimax theorem](../../explainer/index.html#proof/ClockNetwork.Epoch.minimax) gives $(1+L)/2$ for any known finite stationary density matrix, including mixed and degenerate cases. The detector conserves the energy of each copy separately and needs the source model, the spectrum and the delay. The upper bound holds even for a competitor free of the conservation constraint. The experiment supplies two ordered inputs sharing the same unknown origin.

**Detection and performance.** The [exchange rule always gives a lower bound](../../explainer/index.html#proof/ClockNetwork.Epoch.exchange_le). For every delay both methods beat half [exactly when](../../explainer/index.html#proof/ClockNetwork.Epoch.criterion) some nonzero coherence has $\sin((F_i-F_j)s)\ne 0$. If no such entry exists, the two signed states themselves coincide. When [occupied sums are unique](../../explainer/index.html#emergence/432), the optimal probabilities [coincide](../../explainer/index.html#proof/ClockNetwork.Epoch.collapse) as well. A collision can leave more information. Deciding whether that information helps requires the actual matrix entries.

**Files** [ClockEpochSwap.lean](ClockEpochSwap.lean) · [ClockEpochOpposite.lean](ClockEpochOpposite.lean) · [ClockEpochReader.lean](ClockEpochReader.lean) · [ClockEpochMinimax.lean](ClockEpochMinimax.lean) · [ClockEpochActive.lean](ClockEpochActive.lean)

## 436. Where the two directions coincide

Some sectors of the two-copy state are guaranteed to carry no direction information. Write $p_i=\rho_{ii}$. Fix any set $B$ of pair sums with this property. Whenever $p_i p_j>0$ and $F_i+F_j\in B$, the two energies coincide. Count the total mass of these sectors by
$$
 b=\sum_{i,j:\ F_i+F_j\in B}p_i p_j.
$$
Keep all degeneracies. The terms are probabilities for **ordered** independent draws.

On any one such sum, every occupied pair has both energies equal to half that sum. Positivity gives $|\rho_{ij}|^2\le p_i p_j$, so a zero population cannot supply an extra coherence. The phases of the signed delay now cancel everywhere inside the block. This makes the two density matrices [identical there](../../explainer/index.html#proof/ClockNetwork.Frozen.blind).

After averaging over the unknown origin the detector can do no better than guessing fairly on that mass. Even perfect success on the remainder would give only
$$
 P_{\text{best}}\le 1-b/2.
$$
The [bound](../../explainer/index.html#proof/ClockNetwork.Frozen.ceiling) counts every attempt. It permits any joint binary effect, by using the optimal conserving effect from [the minimax theorem](../../explainer/index.html#emergence/435).

**Files** [ClockFrozenRestriction.lean](ClockFrozenRestriction.lean) · [ClockFrozenHidden.lean](ClockFrozenHidden.lean) · [ClockFrozenPopulation.lean](ClockFrozenPopulation.lean) · [ClockFrozenPairs.lean](ClockFrozenPairs.lean)

## 437. Why finite clocks leave a chance of error

A finite state has a lowest occupied value of $F$. Call the total probability at this level $p_-$. The lowest occupied pair sum can arise only when both copies have that energy. This alone forces error at least $p_-^2/2$. If the highest occupied value is distinct, let its total probability be $p_+$. [Together the endpoints give](../../explainer/index.html#proof/ClockNetwork.Frozen.bound)
$$
 P_{\text{error}}\ge \frac{p_-^2+p_+^2}{2}.
$$
If there is only one occupied level, count it once. The state is then insensitive to direction. With two equally occupied levels, the bound gives success at most $3/4$, matching the pure quarter-turn example in [the universal test](../../explainer/index.html#emergence/428). With three or more levels this endpoint bound need not be tight.

More precisely, for each fixed finite state and spectrum there is a [strict positive error floor](../../explainer/index.html#proof/ClockNetwork.Frozen.no_perfect) independent of the chosen delay. Given any binary effect and any lower cutoff, some single real origin beyond the cutoff enforces this error for fair signs and for at least one direction. A reader can perform better at a particular known origin. The argument uses no lower bound on the separation of the energy levels.

**Files** [ClockFrozenExtremes.lean](ClockFrozenExtremes.lean) · [ClockFrozenResult.lean](ClockFrozenResult.lean)

## 438. Randomizing the baseline and delay

Let ticket $k$ of a finite independent lottery have probability $w_k$. It chooses a known baseline adjustment $v_k$, delay $s_k$ and joint measurement. The two readings are at $t+v_k$ and $t+v_k+fs_k$. The unknown $t$ is common to the whole experiment.

The exact guaranteed success is
$$
 \sum_k w_k\,P_{\text{best}}(s_k),
$$
with each term given by [the equal-sum calculation](../../explainer/index.html#emergence/434). The optimal detector on each ticket [attains the sum](../../explainer/index.html#proof/ClockNetwork.Frozen.attains). For the converse, the frequencies of the common shift are independent of the ticket. One [finite average](../../explainer/index.html#emergence/431) erases the same entries for all tickets at once. At least one common time limits the entire lottery to [this value](../../explainer/index.html#proof/ClockNetwork.Frozen.lottery). The opponent can choose that time without seeing the draw.

Thus randomization [cannot remove the floor](../../explainer/index.html#proof/ClockNetwork.Frozen.finite_loss). This is a statement about a fixed pair and a required answer. Allowing the observer to report **inconclusive** and obtain fresh copies raises two separate questions. Can a conclusive answer be certain? How often does one occur?

**Files** [ClockFrozenLottery.lean](ClockFrozenLottery.lean)

## 439. What if the clock can say “inconclusive”?

Use the [ordered pair experiment](../../explainer/index.html#emergence/426). Keep the same starting time and the same arbitrary unknown diagonal rephasing on the two inputs. Permit three answers. Forward or reverse must be correct **whenever reported**, for every allowed phase and sign. A third outcome says the evidence was inconclusive. Maximize the guaranteed probability of a report, counting every attempt.

The [three-outcome measurement](../../explainer/index.html#proof/ClockNetwork.Abstain.proper) has conclusive effects $T_+,T_-$ and inconclusive effect $I-T_+-T_-$. All three must be positive. There is no exchange of data between trials in this optimization.

Here is the [answer](../../explainer/index.html#proof/ClockNetwork.Abstain.minimax). Put $p_i=\rho_{ii}$ and $a_{ij}=(F_i-F_j)s$. Sum over ordered pairs satisfying
$$
 |\rho_{ij}|^2=p_i p_j.
$$
The optimal report probability is
$$
 R(s)=\sum_{\text{such }i,j}p_i p_j
       \big(1-|\cos a_{ij}|\big).
$$
The same value applies to the harder sign and to fair signs. The formula assumes the detector knows which equalities hold exactly. The [two-sign decision](../../explainer/index.html#emergence/430) that always answers uses **all** moving coherences. Here only those saturating the population inequality can help.

**Files** [ClockAbstainDevice.lean](ClockAbstainDevice.lean)

## 440. The sharp condition inside one pair

For a distinct pair write $A=p_i p_j$, $r=|\rho_{ij}|^2$ and $u=e^{ia_{ij}}$. Positivity gives $0\le r\le A$. The [fourth-root average](../../explainer/index.html#emergence/429) leaves the two possibilities
$$
 \begin{pmatrix} A&r\bar u\\ ru&A\end{pmatrix},
 \qquad
 \begin{pmatrix} A&ru\\ r\bar u&A\end{pmatrix}.
$$
Let $d$ be the average of the two diagonal entries of a report effect and $z$ its upper-right entry. Testing equal superpositions of the two basis vectors [gives](../../explainer/index.html#proof/ClockNetwork.Abstain.bound) $|z|\le d$. The forward contribution **per ordering** is $Ad+r\,\operatorname{Re}(zu)$. For reverse, conjugate $u$. Either contribution is at least $(A-r)d$.

If $r<A$, a zero wrong rate [forces the effect to vanish](../../explainer/index.html#proof/ClockNetwork.Abstain.full_rank) in that block. If $r=A>0$, zero wrong rate [forces](../../explainer/index.html#proof/ClockNetwork.Abstain.align) $z=-du$ for a forward report. The reverse effect similarly has entry $-e\bar u$ with average diagonal $e$.

The inconclusive effect must be positive as well. Its off-diagonal real part then implies
$$
 (d+e)(1+|\operatorname{Re}u|)\le1 .
$$
The two correct terms per ordering are $2Ad\sin^2 a_{ij}$ and $2Ae\sin^2 a_{ij}$. Their average is [at most](../../explainer/index.html#proof/ClockNetwork.Abstain.limit) $A(1-|\cos a_{ij}|)$. Repeated indices give no report. This is the usual unambiguous two-pure-state bound inside the saturated block.

**Files** [ClockAbstainEntries.lean](ClockAbstainEntries.lean) · [ClockAbstainScalar.lean](ClockAbstainScalar.lean) · [ClockAbstainLimit.lean](ClockAbstainLimit.lean)

## 441. Why a lucky phase cannot rescue the test

A competitor might measure superpositions involving many energy pairs at once. Average the probabilities over independent fourth roots on the joint basis, applied identically to both copies. This [removes all cross-pair terms](../../explainer/index.html#proof/ClockNetwork.Abstain.average). Each remaining block probability is nonnegative. Since every wrong answer had probability zero, [every wrong term](../../explainer/index.html#proof/ClockNetwork.Abstain.excludes) must separately be zero.

Now apply the pair bound and sum. For any competing detector some shared phase choice has fair-sign report probability at most $R(s)$ and at least one sign does no better. This [upper bound](../../explainer/index.html#proof/ClockNetwork.Abstain.upper) allows every joint detector satisfying the zero-error rule.

When $R(s)=0$ the conclusion is stronger. In the finite average, **all** correct probabilities must also vanish because they are nonnegative. Apply the same reasoning after first rephasing by any desired diagonal unitary. The new finite average contains that particular rephasing as one of its tickets. Thus a detector obeying the zero-error rule [never reports](../../explainer/index.html#proof/ClockNetwork.Abstain.impossible), even on one favorable phase. The conclusion needs the rule to hold for all common phases. A known source with only the time origin hidden can have additional information.

**Files** [ClockAbstainTwirl.lean](ClockAbstainTwirl.lean) · [ClockAbstainBlock.lean](ClockAbstainBlock.lean) · [ClockAbstainUpper.lean](ClockAbstainUpper.lean) · [ClockAbstainZero.lean](ClockAbstainZero.lean)

## 442. An exact detector with three outcomes

Use only saturated pairs with equal total energies. For each such distinct pair set $u=e^{ia_{ij}}$ and $d=1/(2(1+|\cos a_{ij}|))$. The two conclusive blocks are
$$
 \begin{aligned}
 T_+ &= d\begin{pmatrix}1&-u\\-\bar u&1\end{pmatrix},\\
 T_- &= d\begin{pmatrix}1&-\bar u\\-u&1\end{pmatrix}.
 \end{aligned}
$$
Each kills the state for the wrong sign. Their sum has largest eigenvalue $2d(1+|\cos a_{ij}|)=1$. Elsewhere abstain. Take the direct sum and complete the measurement with the remaining effect.

[All three outcomes](../../explainer/index.html#proof/ClockNetwork.Abstain.all_laws) preserve each copy's energy separately and respect common diagonal phases. The [actual probabilities](../../explainer/index.html#proof/ClockNetwork.Abstain.outcomes) are $R(s)$ for a correct report, zero for a wrong one and $1-R(s)$ for abstention. They are the same at every origin and for either sign. No assumption that the state is pure enters.

A [positive rate](../../explainer/index.html#proof/ClockNetwork.Abstain.positive) requires and suffices for a nonzero saturated coherence with $\sin a_{ij}\ne0$. At a [short delay](../../explainer/index.html#proof/ClockNetwork.Abstain.short) the last condition is just $F_i\ne F_j$. For a pure state $\rho=|v\rangle\langle v|$ every pair satisfies the equality since $|\rho_{ij}|=|v_i|\,|v_j|$. Thus every pure state that [admits a directional advantage](../../explainer/index.html#proof/ClockNetwork.Abstain.pure) at this delay also admits an occasional error-free answer.

**Files** [ClockAbstainDirect.lean](ClockAbstainDirect.lean) · [ClockAbstainLaw.lean](ClockAbstainLaw.lean) · [ClockAbstainCoefficients.lean](ClockAbstainCoefficients.lean) · [ClockAbstainFeasible.lean](ClockAbstainFeasible.lean) · [ClockAbstainOutcomes.lean](ClockAbstainOutcomes.lean) · [ClockAbstainCriterion.lean](ClockAbstainCriterion.lean) · [ClockAbstainPure.lean](ClockAbstainPure.lean)

## 443. Half is the highest guaranteed report rate

For $0\le x\le1$, $1-x\le1-x^2$. Replace $x$ by $|\cos a_{ij}|$, include every ordered pair and use the double-angle identity. With the second trigonometric moment
$$
 m=\left|\sum_i p_i e^{2i F_i s}\right|^2,
$$
the [universal bound](../../explainer/index.html#proof/ClockNetwork.Abstain.budget) is
$$
 R(s)\le\frac{1-m}{2}\le\frac12.
$$
Indeed the weighted sum of $\cos(2a_{ij})$ is exactly $m$. The proof works at any dimension and permits arbitrary degeneracy.

[Two levels attain half](../../explainer/index.html#proof/ClockNetwork.Abstain.example_state). Take a pure equal superposition in one total-energy sector with $F=0,1$ and $s=\pi/2$. Half the mass goes to pairs with different energies, where the signs are orthogonal. The other half goes to equal energies and the observer abstains. Guessing on those attempts gives $3/4$ forced-choice success. This qubit example is equivalent to a [known phase-covariant multimeter](../../explainer/index.html#literature/15).

For the particular optimal detector with $R=R(s)>0$ and independent fresh pairs, the unresolved probability after $n$ trials is $(1-R)^n$. The [geometric law](../../explainer/index.html#proof/ClockNetwork.Abstain.retry) sums to one. The expected number of pairs is $1/R\ge2$. The extremal example therefore costs four preparations on average. There is no fixed deterministic stopping budget in this retry strategy.

**Files** [ClockAbstainMoment.lean](ClockAbstainMoment.lean) · [ClockAbstainSharp.lean](ClockAbstainSharp.lean) · [ClockAbstainRetry.lean](ClockAbstainRetry.lean)

## 444. Certainty is fragile under dephasing

Consider a precise noise model. Independently on each preparation, keep the source with probability $a$. Otherwise erase all off-diagonal entries in the specified joint basis. The effective density matrix is
$$
 \rho_a=a\rho+(1-a)\operatorname{diag}(\rho).
$$
For $0\le a\le1$ this is a [valid density matrix](../../explainer/index.html#proof/ClockNetwork.Abstain.source) and preserves stationarity. Its diagonal populations stay fixed. Every off-diagonal entry acquires a factor $a$.

**Forced decision.** For the [signed exchange](../../explainer/index.html#emergence/428), the [contrast becomes](../../explainer/index.html#proof/ClockNetwork.Abstain.attenuated) $a^2 C(s)$. Every original strict advantage survives whenever $a>0$.

**Error-free report.** If $a<1$, every nonzero off-diagonal entry is strictly smaller than the geometric mean of the populations. Hence the [rate is zero](../../explainer/index.html#proof/ClockNetwork.Abstain.fragile). An arbitrarily small independent loss of coherence destroys the guarantee of exact reports. At $a=1$ the rate may jump back up to half.

This compares the same two-copy experiment under arbitrary **shared** diagonal rephasing. The noise acts independently before that shared uncertainty. A common unitary applied to both copies alone would leave their coherence magnitudes intact. Small but nonzero error tolerances are a separate decision problem.

**Files** [ClockAbstainDephase.lean](ClockAbstainDephase.lean)

## 445. Does waiting for more copies help?

Give the observer $n$ fresh independent preparations from the same finite source $\rho$. Each slot $k$ has a requested offset $s_k$. The hidden sign $f=\pm1$ and arbitrary common diagonal unitary $D$ are shared. Slot $k$ supplies the state
$$
 D\rho(fs_k)D^\dagger .
$$
Here $\rho(u)$ uses the [same phase convention](../../explainer/index.html#emergence/426). A common time origin is already included in $D$. The observer may make a joint measurement on the full product. A particular reported sign must have probability zero whenever the other sign was true, for **every** allowed common phase. Any strictly positive probability of a correct report is of interest, however small.

[The product matrix](../../explainer/index.html#proof/ClockNetwork.Batch.prepared) has trace one and is positive. To analyze impossible reports, start with one effect $T$ and any positive matrix $A$. Then
$$
 \operatorname{Tr}(TA)=0
 \quad\Longleftrightarrow\quad TA=0.
$$
Decompose $A$ as a sum of outer products. Each term of the trace is nonnegative. If it vanishes, the squared norm after applying $T$ vanishes as well. This [column test](../../explainer/index.html#proof/ClockNetwork.Batch.kills) needs no chosen ensemble in the final statement.

For the product input, [the condition](../../explainer/index.html#proof/ClockNetwork.Batch.zero) is equivalent to annihilating all products made by choosing an arbitrary vector in the range of $\rho$ in each slot and applying that slot's phases. These range vectors are a proof tool. There is no power to choose pure components of the actual source.

**Files** [ClockBatchSupport.lean](ClockBatchSupport.lean) · [ClockBatchProduct.lean](ClockBatchProduct.lean) · [ClockBatchColumns.lean](ClockBatchColumns.lean) · [ClockBatchSchedule.lean](ClockBatchSchedule.lean)

## 446. A support test on a subset of labels

Let $S$ be a subset of the specified joint energy basis. A label includes a degeneracy index where necessary. The **restricted range** $V_S$ is the set of vectors $\rho u$ observed on just those coordinates. Components outside $S$ can be anything. Equivalently, keep the rows indexed by $S$ and take the span of the resulting columns.

Call this range stable if multiplying coordinate $i$ by $g(F_i)$ leaves the result in $V_S$ for **every** complex function $g$ on the energies. This includes projectors onto individual energy levels. For finite spectra stability is equivalent to the range containing each energy component of each of its vectors. Add the components back with the desired coefficients.

A failure on $S$ means that some such energy weighting takes an allowed restricted amplitude outside its range. The [test](../../explainer/index.html#proof/ClockNetwork.Batch.spans) requires at least two distinct energies in $S$. On the full basis it depends only on the support subspace of the density matrix. For a Hermitian matrix the range is the orthogonal complement of the kernel. The [equivalent kernel criterion](../../explainer/index.html#proof/ClockNetwork.Batch.kernel) asks whether all energy weightings leave the null vectors in the kernel.

This distinction matters. A density matrix can vary under a phase shift even if its range fills the whole space. Such variation affects probabilities, while error-free decisions depend on which outcomes are impossible.

**Files** [ClockBatchRestriction.lean](ClockBatchRestriction.lean) · [ClockBatchRange.lean](ClockBatchRange.lean)

## 447. Why a report on n copies needs a failure on n labels or fewer

Suppose one effect can report a direction on $n$ inputs. It never reports on the wrong sign, for any allowed common phase. Then [some subset](../../explainer/index.html#proof/ClockNetwork.Batch.lower) of at most $n$ basis labels must fail the preceding stability test. The lower bound permits any finite list of offsets and imposes no conservation restriction on the effect.

**Isolate a subset.** Give every basis label outside $S$ the same additional phase $e^{i\theta}$. On a product coordinate $x=(i_1,\ldots,i_n)$ this contributes $e^{im\theta}$, where $m$ counts positions outside $S$. Use [a finite average](../../explainer/index.html#emergence/431) deleting every nonzero value of $m$. Since the detector annihilates each wrong-sign vector, it [annihilates the restriction](../../explainer/index.html#proof/ClockNetwork.Batch.projected) to tuples entirely in $S$. This average acts on vectors in the proof of a zero-probability condition.

**Change the sign on the subset.** If $V_S$ is stable, multiply by the ratio of the two sign phases, a function of $F_i$ for each slot. Every right-sign vector on $S$ then agrees with [some wrong-sign vector](../../explainer/index.html#proof/ClockNetwork.Batch.replace) on $S$. The detector annihilates that restriction as well.

**Reassemble.** Each tuple uses at most $n$ distinct labels. Subtract the parts using proper subsets of $S$ from the part entirely inside $S$. This [finite induction](../../explainer/index.html#proof/ClockNetwork.Batch.assembly) isolates the part using exactly $S$. If all subsets of size at most $n$ were stable, every part would vanish after the effect, leaving zero chance to report either sign.

**Files** [ClockBatchCut.lean](ClockBatchCut.lean) · [ClockBatchProject.lean](ClockBatchProject.lean) · [ClockBatchReassemble.lean](ClockBatchReassemble.lean) · [ClockBatchLower.lean](ClockBatchLower.lean)

## 448. When no finite stopping path can certify direction

If the full range is stable, the [two sign inputs](../../explainer/index.html#proof/ClockNetwork.Batch.even_known) have identical zero-probability events even when the origin and all shared phases are known. The sign change can be absorbed into the range vectors directly, without averaging. This includes every full-rank density matrix. It also includes all states with no coherence between unequal local energies.

**Noise.** Apply the independent [dephasing model](../../explainer/index.html#emergence/444) with $0\le a<1$. A vector $v$ belongs to the kernel of $\rho_a$ exactly when it vanishes on every populated coordinate. Indeed its quadratic form includes the nonnegative term
$$
 (1-a)\sum_i p_i |v_i|^2 .
$$
Conversely a zero population means that the corresponding column vanishes. This [kernel](../../explainer/index.html#proof/ClockNetwork.Batch.null) is invariant under every diagonal operation. Thus even weak independent basis dephasing rules out error-free reports for [every finite batch](../../explainer/index.html#proof/ClockNetwork.Batch.finite_noise). It need not erase the measurable direction.

**Stopping.** A terminal report may collect countably many finite paths, each with its own length, offsets and positive effect on the corresponding independent inputs. Assume the path probabilities add to the report probability. If the wrong report has zero probability, every path contributing to it has zero probability. Any positive correct report has [a finite contributing path](../../explainer/index.html#proof/ClockNetwork.Batch.path) meeting the copy lower bound. With stable full range [no path can help](../../explainer/index.html#proof/ClockNetwork.Batch.impossible), even if the number of trials has no fixed upper bound.

This last argument assumes the stated representation of the path probabilities. It does not model arbitrary continuous transcripts, correlated supplies or a device acting on the source between preparations.

**Files** [ClockBatchFull.lean](ClockBatchFull.lean) · [ClockBatchAttenuation.lean](ClockBatchAttenuation.lean) · [ClockBatchBranches.lean](ClockBatchBranches.lean)

## 449. A finite test using rows of the density matrix

Take the mixed clock of [`445](../../explainer/index.html#emergence/445). Look at the rows of $\rho$, with each row still indexed by all the input columns. A **circuit** is a minimally dependent set of rows. The whole set is dependent and deleting any one row leaves an independent set. Keep only circuits containing two different local energies $F_i\ne F_j$.

**Compute the obstruction.** The [lower bound](../../explainer/index.html#emergence/447) on the number of preparations is exactly the size of the smallest retained circuit. If none exists, no finite number can give a positive, error-free report. For a proposed set $S$ of size $k$, compute the [row ranks](../../explainer/index.html#proof/ClockNetwork.CircuitRead.test)
$$
\begin{aligned}
 \operatorname{rank}\rho_{S,:}&=k-1,\\
 \operatorname{rank}\rho_{S\setminus\{i\},:}&=k-1\quad(i\in S).
\end{aligned}
$$
One need only search through [rank plus one](../../explainer/index.html#proof/ClockNetwork.CircuitRead.capped). These are exact ranks. Rounding a small eigenvalue down to zero can change the answer.

**Why dependence enters.** Let $V_S$ be the column space restricted to the rows in $S$. Pick an inclusion-minimal set where multiplying by a function of $F$ can leave $V_S$. There is a [missing vector](../../explainer/index.html#proof/ClockNetwork.CircuitRead.missing) $b$ obtained by such multiplication. It agrees with a range vector after deleting any single coordinate. No nonzero vector concentrated on just one coordinate can belong to $V_S$, since adding a multiple of that vector would repair the missing coordinate.

Subtract the lifts that omit $i$ and $j$. The difference is nonzero on both and zero everywhere else on $S$. Once $j$ is deleted, these [two-coordinate vectors](../../explainer/index.html#proof/ClockNetwork.CircuitRead.pair) give every remaining axis. Hence [each deletion has full row rank](../../explainer/index.html#proof/ClockNetwork.CircuitRead.erased).

Conversely on any circuit, take missing $b$ and form the same differences. If a multiplier takes distinct values at $i,j$, its action on the corresponding difference [leaves the range](../../explainer/index.html#proof/ClockNetwork.CircuitRead.changed). Otherwise subtracting the second value times the difference would produce a forbidden axis. This proves the [equivalence](../../explainer/index.html#proof/ClockNetwork.CircuitRead.subset).

**Total energy.** A stationary state is stable under every function of total energy $H$. Consequently [all labels in a retained circuit have equal total energy](../../explainer/index.html#proof/ClockNetwork.CircuitRead.level), even though at least two of their local energies differ. This will let the measurement conserve $H$ in every slot.

**Files** [ClockCircuitReadMinimal.lean](ClockCircuitReadMinimal.lean) · [ClockCircuitReadPair.lean](ClockCircuitReadPair.lean) · [ClockCircuitReadRows.lean](ClockCircuitReadRows.lean) · [ClockCircuitReadRank.lean](ClockCircuitReadRank.lean)

## 450. How one shifted preparation breaks a zero determinant

Let $S$ be a [retained circuit](../../explainer/index.html#emergence/449) with $k$ labels. Prepare $k$ inputs. For the support calculation choose an arbitrary range vector $\rho u_j$ in each slot. Form the square table
$$
 A_{ij}=(\rho u_j)_i,\qquad i,j\in S.
$$
Its [determinant is always zero](../../explainer/index.html#proof/ClockNetwork.CircuitRead.singular). All columns lie in the same proper subspace $V_S$. This explains the idea of first undoing the phase change predicted by the unwanted sign, then testing an alternating sum of amplitudes.

**A nonzero witness.** Index the shifted slot by a particular label $a$. Suppose a residual multiplier $g(F_i)$ on that column has $g(F_a)\ne0$ and separates $a$ from some other energy in the circuit. By the [two-coordinate argument](../../explainer/index.html#proof/ClockNetwork.CircuitRead.twist) we can make the shifted column a missing vector $b$ with $b_a\ne 0$. For each other column $j$ choose an unshifted lift of $b$ with row $j$ omitted. In that row the value must differ from $b_j$.

In any linear dependence with coefficients $c_j$, the constant row $a$ forces $\sum_j c_j=0$. Every other row then forces $c_j=0$ separately. Only $c_a$ remains, so it too vanishes. The [changed determinant](../../explainer/index.html#proof/ClockNetwork.CircuitRead.nonsingular) can therefore be nonzero.

The range vectors here are mathematical witnesses in the support of the mixed input. The experiment does not select individual components of a mixture or learn which ones were prepared.

**Files** [ClockCircuitReadDeterminant.lean](ClockCircuitReadDeterminant.lean) · [ClockCircuitReadColumn.lean](ClockCircuitReadColumn.lean)

## 451. Exact minimum for a direction report that is never wrong

Consider a stationary mixed clock $\rho$ in finite dimension, with total energies $H_i$ and a local shift generated by $F_i$ in the same basis. Request any finite list of delays. Every preparation receives the same unknown diagonal phases. These may include an unknown time origin. The inputs are independent conditional on those phases and the direction.

**Theorem.** Find a [minimally dependent set of rows](../../explainer/index.html#emergence/449) of $\rho$ containing two different local energies. The **smallest size** of such a set is the exact number of preparations needed for an error-free report with positive probability. If none exists, no finite number suffices. This [classification](../../explainer/index.html#proof/ClockNetwork.OrbitRead.ranks) applies to mixed and pure states, including degenerate energies.

Two versions have [equal cost](../../explainer/index.html#proof/ClockNetwork.OrbitRead.equal_cost).

- Ask for one effect, unrestricted by conservation. It must never announce a specified direction when that direction is wrong, for any common phase. It only has to click at one favorable common phase when correct.
- Ask for a fixed three-outcome measurement. It conserves total energy separately in every slot and always gives the correct direction when it speaks. Both directions have a common strictly positive lower bound on the chance to report, uniform over origins and phases.

**Construction.** For a successful set of $k$ labels, take $k-1$ inputs at the baseline and [one at a short signed delay](../../explainer/index.html#proof/ClockNetwork.OrbitRead.attain). Apply a determinant test in each direction. Neither the detector nor the delay depends on the hidden phases.

**Reading the result.** If a finite budget works, [rank plus one](../../explainer/index.html#proof/ClockNetwork.OrbitRead.budget) works. The usual entangled pair with a left-side shift is a [specialization](../../explainer/index.html#proof/ClockNetwork.OrbitRead.stationary), with $H=A+B$ and $F=A$. A clock can allow a reliable statistical guess and still have [no finite conclusive report](../../explainer/index.html#proof/ClockNetwork.OrbitRead.noise). This result minimizes batch size for a positive report probability. It leaves the best probability at larger batch sizes open.

**Files** [ClockOrbitReadThreshold.lean](ClockOrbitReadThreshold.lean) · [ClockOrbitReadResult.lean](ClockOrbitReadResult.lean)

## 452. Why the shifted determinant is an observable

Use the [circuit](../../explainer/index.html#emergence/449) $S$ as the set of slots. Each assignment of distinct labels to the slots is a permutation $\sigma$ of $S$. Write $x_\sigma(j)=\sigma(j)$. The [linear amplitude](../../explainer/index.html#proof/ClockNetwork.OrbitRead.expand) for a proposed direction sums over these assignments with the permutation sign. A known factor $q_j(i)$ removes the phase predicted by the opposite direction.

$$
\begin{aligned}
 Q_\sigma&=\prod_j q_j(\sigma(j)),\\
 L(u)&=\sum_\sigma \operatorname{sgn}(\sigma)\,Q_\sigma u(x_\sigma).
\end{aligned}
$$

On a product input this evaluates a [determinant](../../explainer/index.html#proof/ClockNetwork.OrbitRead.determinant) of corrected single-slot amplitudes. For a mixed input, zero probability is equivalent to zero amplitude on **every** [product of support vectors](../../explainer/index.html#proof/ClockNetwork.OrbitRead.zero). Nonzero amplitude on a single such product implies [positive Born probability](../../explainer/index.html#proof/ClockNetwork.OrbitRead.possible). This is why the determinant calculation applies to a mixed state with no knowledge of its ensemble.

**Normalization matters.** Write $L(u)=\langle v,u\rangle$. Give each of the two nonzero forms the effect
$$
 E=\frac{|v\rangle\langle v|}{2\|v\|^2}.
$$
A zero form gets the zero effect. Each effect lies [between zero and half the identity](../../explainer/index.html#proof/ClockNetwork.OrbitRead.half). Thus the two tests and the remainder $I-E_+-E_-$ give a [valid measurement](../../explainer/index.html#proof/ClockNetwork.OrbitRead.device). The remainder is a genuine inconclusive outcome and stays in the event count.

**Files** [ClockOrbitReadClick.lean](ClockOrbitReadClick.lean) · [ClockOrbitReadDevice.lean](ClockOrbitReadDevice.lean) · [ClockOrbitReadAlternating.lean](ClockOrbitReadAlternating.lean)

## 453. What the phase correction cancels

Let $f=\pm 1$ be the proposed sign, $e=\pm 1$ the actual sign and $a_j$ the requested delay in slot $j$. Use the [amplitude](../../explainer/index.html#emergence/452) with
$$
 q_j(i)=e^{\mathrm i f F_i a_j}.
$$
The incoming phase is $d_i e^{\mathrm i e F_i a_j}$. The factor $d_i$ is unknown and common to the preparations. Every ordering acquires exactly $\prod_{i\in S}d_i$. It cancels upon squaring. In fact the [three effects](../../explainer/index.html#proof/ClockNetwork.OrbitRead.all_laws) commute with these diagonal rotations and with the total energy in every slot. Hence the [probabilities](../../explainer/index.html#proof/ClockNetwork.OrbitRead.blind) are independent of $d$.

**If the report would be wrong**, $e=-f$. The remaining phase cancels and the [determinant vanishes](../../explainer/index.html#proof/ClockNetwork.OrbitRead.null) for every product in the input support.

**If the report would be right**, $e=f$. Take a single delay $s>0$ with $|(F_i-F_j)s|<\pi$ for all pairs. The residual multiplier on that column is
$$
 g(F_i)=e^{2\mathrm i f F_i s}.
$$
For distinct local energies these factors [differ](../../explainer/index.html#proof/ClockNetwork.OrbitRead.separates). The [shifted-column witness](../../explainer/index.html#emergence/450) gives a [nonzero amplitude](../../explainer/index.html#proof/ClockNetwork.OrbitRead.detected) for some product in the support. This proves strict positivity for each direction.

The [smaller of the two probabilities](../../explainer/index.html#proof/ClockNetwork.OrbitRead.uniform) is a uniform lower bound at any origin. It can be small. The statement assumes independent preparations and a known generator and port assignment. It neither supplies a direction when all delays coincide nor establishes an intrinsic arrow of time.

**Files** [ClockOrbitReadLaw.lean](ClockOrbitReadLaw.lean) · [ClockOrbitReadProbability.lean](ClockOrbitReadProbability.lean) · [ClockOrbitReadDelay.lean](ClockOrbitReadDelay.lean) · [ClockOrbitReadSignals.lean](ClockOrbitReadSignals.lean) · [ClockOrbitReadReports.lean](ClockOrbitReadReports.lean)

## 454. The rank-plus-one bound is sharp at every size

For any $d\ge2$ choose $d$ labels in one total-energy sector, with at least two distinct local energies. On those labels prepare the normalized projector onto vectors whose coordinates sum to zero. Put zero everywhere else. With $u_i=1/\sqrt d$ on the chosen sector of labels, its block is
$$
 \rho_d=\frac{I_d-|u\rangle\langle u|}{d-1}.
$$
This is a [positive trace-one state](../../explainer/index.html#proof/ClockNetwork.FlatClock.source). Every population on the block equals $1/d$. Each off-diagonal entry there is $-1/[d(d-1)]$.

**Why all $d$ inputs are needed.** Outputs in the block sum to zero. Conversely, to prescribe any $d-1$ outputs, fill in the missing one with minus the sum of the rest. The projector fixes that zero-sum vector, and the normalization can be undone by rescaling. The selected rows form [one circuit](../../explainer/index.html#proof/ClockNetwork.FlatClock.only_relation), of [rank](../../explainer/index.html#proof/ClockNetwork.FlatClock.rank) exactly $d-1$. Zero rows elsewhere cannot help form a smaller witness. Thus [the threshold is exactly $d$](../../explainer/index.html#proof/ClockNetwork.FlatClock.sharp).

For three labels the diagonal is $1/3$ and every off-diagonal entry is $-1/6$. Each pair of rows is independent while their total is zero. Two copies can give a statistical advantage. A positive chance of an answer guaranteed correct needs three under the [common phase assumption](../../explainer/index.html#emergence/451).

**Files** [ClockFlatClockPlane.lean](ClockFlatClockPlane.lean) · [ClockFlatClockState.lean](ClockFlatClockState.lean) · [ClockFlatClockCircuit.lean](ClockFlatClockCircuit.lean) · [ClockFlatClockSharp.lean](ClockFlatClockSharp.lean)

## 455. Two quiet halves can need an arbitrarily large batch

Realize [the sharp example](../../explainer/index.html#emergence/454) on two clocks with matched labels $|i,i\rangle$. Use ordinary ladders
$$
 A_i=i,\qquad B_i=d-1-i,\qquad 0\le i<d.
$$
Every occupied pair has total energy $d-1$. The [joint state](../../explainer/index.html#proof/ClockNetwork.FlatClock.every) is stationary, entangled, and has rank $d-1$. It changes under a shift of the first side. More generally the construction works with [complementary spectra](../../explainer/index.html#proof/ClockNetwork.FlatClock.law) having two different values, including degeneracies.

**What an observer sees.** Trace out either side, after any diagonal phase rotation. The [left](../../explainer/index.html#proof/ClockNetwork.FlatClock.left) and [right](../../explainer/index.html#proof/ClockNetwork.FlatClock.right) density matrices both equal $I_d/d$. Tracing forces the partner indices to coincide, leaving just the populations. This also holds after a local time shift.

**Three different readout questions.**

- A calibrated joint observer can [detect the change](../../explainer/index.html#proof/ClockNetwork.FlatClock.joint) using the [five settings](../../explainer/index.html#emergence/422).
- With unknown common phases, two preparations and a short delay already [beat a random guess](../../explainer/index.html#proof/ClockNetwork.FlatClock.pair_advantage) about direction. Some answers can be wrong.
- With those same unknown phases, a detector that never gives a wrong answer and can abstain needs exactly $d$ preparations to speak with positive probability.

Thus the gap in the two preparation counts can grow without bound. The direction in this experiment is the sign of a controlled relative shift between assigned ports. Stationarity of the total state is compatible with this operational test. It supplies neither the port roles nor a physical account of how the shifts are initiated.

**Files** [ClockFlatClockMatched.lean](ClockFlatClockMatched.lean) · [ClockFlatClockMargins.lean](ClockFlatClockMargins.lean) · [ClockFlatClockActive.lean](ClockFlatClockActive.lean) · [ClockFlatClockFamily.lean](ClockFlatClockFamily.lean)

## 456. A stationary clock with a band of hidden Fourier modes

Keep the complementary $d$-level ladders of [`455](../../explainer/index.html#emergence/455). For an integer $1\le r<d$ set $\zeta=\exp(2\pi\mathrm i/d)$. The source picks one of $r$ [orthogonal modes](../../explainer/index.html#proof/ClockNetwork.BandClock.orthogonal) with equal probability, independently for each preparation. In normalized notation,
$$
\begin{aligned}
 |v_m\rangle&=\frac{1}{\sqrt d}\sum_{j=0}^{d-1}
 \zeta^{jm}|j,j\rangle,\\
 \rho&=\frac1r\sum_{m=0}^{r-1}|v_m\rangle\langle v_m|.
\end{aligned}
$$
The mode label is never revealed. In Lean the sum defining the mode omits $1/\sqrt d$ and the [density matrix](../../explainer/index.html#proof/ClockNetwork.BandClock.source) includes its square. All occupied labels have [total energy](../../explainer/index.html#proof/ClockNetwork.BandClock.confined) $d-1$. The [two](../../explainer/index.html#proof/ClockNetwork.BandClock.left) [marginals](../../explainer/index.html#proof/ClockNetwork.BandClock.right) each equal $I_d/d$ even after diagonal rotation.

**What is mixed?** There are $r$ nonzero eigenvalues and [each equals $1/r$](../../explainer/index.html#proof/ClockNetwork.BandClock.eigen). The state is as mixed as possible on its range. This $r$ denotes density-matrix rank. It is independent of the rational rank used in the [reference-cost theorem](../../explainer/index.html#emergence/265).

**What is unknown?** There is a difference between an arbitrary common diagonal phase and a single unknown starting time. In the second model the factor at level $j$ is $e^{\mathrm i j t}$. Products involving the same sum of level indices then have the same common phase, even if the indices come from different pairs.

**Files** [ClockBandClockRoot.lean](ClockBandClockRoot.lean) · [ClockBandClockModes.lean](ClockBandClockModes.lean) · [ClockBandClockSource.lean](ClockBandClockSource.lean) · [ClockBandClockRange.lean](ClockBandClockRange.lean) · [ClockBandClockPrivate.lean](ClockBandClockPrivate.lean)

## 457. Arbitrary common phases cost rank plus one on the band

For the [Fourier mixture](../../explainer/index.html#emergence/456), the exact threshold with arbitrary shared diagonal phases is
$$
 n_{\min}=r+1.
$$
The observer knows which modes are possible and their weights. It has no access to the mode selected in either preparation.

**The lower bound is polynomial interpolation.** On the matched labels all vectors in the support are evaluations of polynomials of degree at most $r-1$. Any $r$ selected labels give a Vandermonde matrix at distinct nodes $\zeta^j$. Its [determinant is nonzero](../../explainer/index.html#proof/ClockNetwork.BandClock.solve), so any prescribed values on those labels are possible. Entries off the matched diagonal are always zero. Multiplying by arbitrary local phases therefore [preserves the restricted range](../../explainer/index.html#proof/ClockNetwork.BandClock.stable) on every set of at most $r$ labels.

**Why a larger batch works.** The constant mode has no zeros on the matched labels. If the full range were stable under arbitrary functions of local energy, multiplying that mode alone would produce every set of values on all $d$ levels. This [contradicts](../../explainer/index.html#proof/ClockNetwork.BandClock.fails) the rank bound $r<d$. The [rank-plus-one theorem](../../explainer/index.html#emergence/451) now supplies a conserving measurement. This proves the [exact cost](../../explainer/index.html#proof/ClockNetwork.BandClock.cost) for this uncertainty model.

The interpolation test relies on exact nonvanishing. It says nothing about the probability of a report when the selected Vandermonde matrix is near singular.

**Files** [ClockBandClockInterpolate.lean](ClockBandClockInterpolate.lean) · [ClockBandClockThreshold.lean](ClockBandClockThreshold.lean)

## 458. Which phases survive an unknown starting time?

Keep the [same source](../../explainer/index.html#emergence/456) with $d\ge 4r$ and $r\ge1$. Change just the uncertainty model. The two preparations now start at the same unknown time $t$. There is no additional arbitrary diagonal phase. In port order they represent $t$ and $t\pm\pi/2$. Each level $j$ advances by the phase $e^{\mathrm i j t}$. Each source draws its hidden mode independently.

**Group equal sums.** Write $|a,b\rangle$ here for a pair of matched labels $|a,a\rangle\otimes|b,b\rangle$ on the two preparations. Within each group use positions
$$
 (a,b)=(h+2r-j,\ g+j)
$$
for $0\le j\le2r$. The [starting indices](../../explainer/index.html#proof/ClockNetwork.BandFilter.count) $h,g$ each range from zero through $d-2r-1$. The sum $a+b=h+g+2r$ stays [fixed](../../explainer/index.html#proof/ClockNetwork.BandFilter.fixed_sum), so all these positions acquire the same unknown phase.

**Two possible signs.** Within a group, modes $m,l$ contribute a factor $z^j$ where $z=\zeta^{l-m}$. To test a label $f=\pm1$ multiply each amplitude by $e^{-\mathrm i f j\pi/2}$. This leaves the phase of the delayed port at $g$ as a common factor. The factors that vary with $j$ are then
$$
\begin{cases}
 z^j & \text{if the label is right},\\
 (-z)^j & \text{if it is wrong}.
\end{cases}
$$

A weighted sum can cancel the second case without learning either hidden mode. Under arbitrary rephasing, the additional factor $D_a D_b$ can depend on $j$ and invalidate this interference.

**Files** [ClockBandFilterQuarter.lean](ClockBandFilterQuarter.lean) · [ClockBandFilterLayout.lean](ClockBandFilterLayout.lean)

## 459. Cancel every unwanted mode with positive weights

All the [ratios](../../explainer/index.html#emergence/458) $z$ have modulus one. The [list of real parts](../../explainer/index.html#proof/ClockNetwork.BandFilter.index) is $c_k=\cos(2\pi k/d)$ for $0\le k<r$. They are nonnegative when $d\ge4r$. For each value build a quadratic
$$
 B_c(w)=\frac{1+2cw+w^2}{2(1+c)}.
$$
Its coefficients are nonnegative and sum to one. For unit $z$ the [identity](../../explainer/index.html#proof/ClockNetwork.BandFilter.value)
$$
 B_c(z)=z\,\frac{c+\operatorname{Re}z}{1+c}
$$
has two consequences. Setting $c=\operatorname{Re}z$ gives $B_c(-z)=0$. For every $c\ge0$ we have $|B_c(z)|\ge\operatorname{Re}z$.

**Use the whole product.** Set
$$
 P(w)=\prod_{k=0}^{r-1} B_{c_k}(w)=\sum_{j=0}^{2r}p_j w^j.
$$
Every allowed ratio has a [killing factor](../../explainer/index.html#proof/ClockNetwork.BandFilter.rejects) at $-z$. At the desired phase the product has [gain](../../explainer/index.html#proof/ClockNetwork.BandFilter.transmitted)
$$
 |P(z)|\ge\cos(2\pi r/d)^r .
$$

Lean indexes each product coefficient before collecting equal powers. A path chooses a degree zero, one or two in each factor. Its weight is the product of the chosen coefficients, and its offset $j$ is their total degree. All paths with that offset contribute to the **same amplitude**. Randomly choosing a single path would erase the cancellation.

**Files** [ClockBandFilterStep.lean](ClockBandFilterStep.lean) · [ClockBandFilterArc.lean](ClockBandFilterArc.lean) · [ClockBandFilterConvolution.lean](ClockBandFilterConvolution.lean) · [ClockBandFilterAccuracy.lean](ClockBandFilterAccuracy.lean)

## 460. Why overlapping intervals give a valid measurement

For each [starting pair](../../explainer/index.html#emergence/458) $h,g$ and direction $f$, the detector measures a linear amplitude. For a vector $u$ its value is
$$
 \sum_{j=0}^{2r} p_j e^{-\mathrm i f j\pi/2}
 \,u_{h+2r-j,\,g+j}.
$$
**Sum the amplitudes inside each interval, square, then sum the probabilities across intervals.** This order matters. The [positive operator](../../explainer/index.html#proof/ClockNetwork.BandFilter.mean_sum) for each sign realizes exactly that quadratic form. Inputs outside the matched labels have no support in either effect.

**One interval.** In the weighted inner product with weights $p_j$, the two phase corrections have unit norm. Their inner product is zero because $P(-1)=0$. Bessel's inequality [bounds the sum](../../explainer/index.html#proof/ClockNetwork.BandFilter.bound) of the two squared amplitudes by the weighted sum of the input intensities on the interval.

**All intervals.** For each fixed $j$, different starting pairs use different coordinates. Thus the [sum across all intervals](../../explainer/index.html#proof/ClockNetwork.BandFilter.all_windows) is at most the total squared norm times $\sum_j p_j=1$. This proof allows the intervals to overlap. The positive remainder is the inconclusive outcome.

**Physical checks.** Each interval contains only matched labels with the same total energy in each preparation and the same summed local energy. The [whole measurement](../../explainer/index.html#proof/ClockNetwork.BandFilter.measurement) preserves [all three observables](../../explainer/index.html#proof/ClockNetwork.BandFilter.legal_reader). Thus [every probability](../../explainer/index.html#proof/ClockNetwork.BandFilter.blind) stays fixed as the common starting time varies. This construction permits joint access to the two preparations.

**Files** [ClockBandFilterWeights.lean](ClockBandFilterWeights.lean) · [ClockBandFilterBessel.lean](ClockBandFilterBessel.lean) · [ClockBandFilterCollect.lean](ClockBandFilterCollect.lean) · [ClockBandFilterOverlap.lean](ClockBandFilterOverlap.lean) · [ClockBandFilterDevice.lean](ClockBandFilterDevice.lean) · [ClockBandFilterPhysical.lean](ClockBandFilterPhysical.lean)

## 461. A growing gap on the very same clock

**Two preparations versus $r+1$.** Take the [uniform mixture of $r$ Fourier modes](../../explainer/index.html#emergence/456) on complementary $d$-level ladders. Let $1\le r$ and $4r\le d$. Ask for the sign of a relative delay with zero false reports, allowing an inconclusive outcome. Both signs must have a nonzero chance to be reported, counting every trial.

- **Unknown starting time only.** [Two inputs suffice](../../explainer/index.html#proof/ClockNetwork.BandRead.time_only) at a quarter-turn. No single input can do this at any fixed delay. Changing the origin by twice that delay absorbs the sign change [exactly](../../explainer/index.html#proof/ClockNetwork.BandRead.one_copy).
- **Arbitrary unknown shared diagonal phases.** The same source has [exact minimum $r+1$](../../explainer/index.html#emergence/457). This lower bound allows any list of requested delays. A short single delayed slot at that budget suffices.

Both readers conserve energy on each preparation. The clocks, populations and density-matrix rank in the two questions are identical. The [separation](../../explainer/index.html#proof/ClockNetwork.BandRead.separation) comes from restricting how phases can be unknown. An observer without a calendar may still know a great deal about how different levels are phased relative to one another.

**The advantage need not be rare.** On ladders of length $d=10r^2$, the [two-input report probability](../../explainer/index.html#proof/ClockNetwork.BandRead.diverge) exceeds $1-1/r$ for both signs at every starting time. It tends to one as the minimum budget under arbitrary shared phases diverges. This is a comparison of preparation counts. Larger ladders and the joint apparatus are real resources outside that count.

**Files** [ClockBandReadResult.lean](ClockBandReadResult.lean)

## 462. Report probability, including abstentions

Use the [two-port measurement](../../explainer/index.html#emergence/460) with the [Fourier mixture](../../explainer/index.html#emergence/456) and $4r\le d$. At any starting time the probability of the correct report equals
$$
 \begin{aligned}
 G_{ml}&=|P(\zeta^{l-m})|^2,\\
 R_{d,r}&=\left(1-\frac{2r}{d}\right)^2
 \frac{1}{r^2}\sum_{m,l=0}^{r-1}G_{ml}.
 \end{aligned}
$$
There are no wrong reports. The chance of abstaining is $1-R_{d,r}$. This [formula](../../explainer/index.html#proof/ClockNetwork.BandRead.formula) evaluates a specific detector and gives an achievable rate.

**Derivation.** At zero origin, the [two independent inputs](../../explainer/index.html#proof/ClockNetwork.BandRead.mix) give equal weights to all ordered mode pairs, including unequal modes. For one ordered pair, the [amplitude in a window](../../explainer/index.html#proof/ClockNetwork.BandRead.amplitude) is a common factor of modulus one times the [polynomial](../../explainer/index.html#emergence/459) evaluated at $\zeta^{l-m}$ or $-\zeta^{l-m}$, before the normalization of the two packets. For the wrong direction that polynomial is exactly zero. The right intensity is the same in all $(d-2r)^2$ windows. Dividing by $d^2$ for the two normalized vectors gives the prefactor. [Origin invariance](../../explainer/index.html#proof/ClockNetwork.BandRead.origin) removes the zero-origin restriction.

Even when the cosine lower bound vanishes, the $r$ equal-mode terms have $G_{mm}=1$. Thus the rate is [strictly positive](../../explainer/index.html#proof/ClockNetwork.BandRead.positive), including at $d=4r$.

**Files** [ClockBandReadPair.lean](ClockBandReadPair.lean) · [ClockBandReadInterval.lean](ClockBandReadInterval.lean) · [ClockBandReadWindow.lean](ClockBandReadWindow.lean) · [ClockBandReadRate.lean](ClockBandReadRate.lean) · [ClockBandReadPositive.lean](ClockBandReadPositive.lean)

## 463. A finite bound and two limits

Set $b=1-2r/d$ and $\theta=2\pi r/d$. The [report formula](../../explainer/index.html#emergence/462) and [filter bound](../../explainer/index.html#emergence/459) give
$$
 R_{d,r}\ \ge\ b^2\cos^{2r}\theta .
$$
Both factors are in $[0,1]$. The first loses at most $4r/d$. For the second, apply Bernoulli's inequality to $(1-\sin^2\theta)^r$ and use $|\sin\theta|\le\theta$. Adding these losses gives a [finite guarantee](../../explainer/index.html#proof/ClockNetwork.BandRead.guaranteed)
$$
 1-R_{d,r}\le\frac{4r}{d}+\frac{4\pi^2r^3}{d^2}.
$$

- **Fixed rank.** For each positive $r$, the [rate tends to one](../../explainer/index.html#proof/ClockNetwork.BandRead.tends) as $d$ increases.
- **Growing rank.** At $d=10r^2$ the right side is $(0.4+0.04\pi^2)/r<1/r$. Thus this [explicit sequence](../../explainer/index.html#proof/ClockNetwork.BandRead.simultaneous) also approaches certainty. Meanwhile the exact copy cost under arbitrary common diagonal phases tends to infinity.

Each experiment is finite. The limit varies the number of levels, the range of the local spectra and the detector. It does not create a perfect detector at a fixed finite size or solve the [finite edge obstruction](../../explainer/index.html#emergence/438).

**Files** [ClockBandReadBound.lean](ClockBandReadBound.lean) · [ClockBandReadLimit.lean](ClockBandReadLimit.lean)

## 464. Check the detector and deliberately break its calibration

The [numerical check](../../explainer/index.html#check/time/check_clock_band) builds the density matrices and all three measurement effects inside every pair-sum sector. It tests positivity, normalization and the Born probabilities directly. Six ladder sizes and three starting times match the [analytic formula](../../explainer/index.html#emergence/462) to absolute tolerance $3\times10^{-11}$. The exact no-error statement comes from [Lean](../../explainer/index.html#proof/ClockNetwork.BandRead.certain).

At $d=48$ and $r=3$, the two-input detector returns the right answer on about **74.014%** of trials and abstains on the rest. Under arbitrary common diagonal phases an error-free detector would instead need at least four preparations.

**Negative control.** Keep the same reader but multiply each preparation by a common factor $e^{0.173\mathrm i j^2}$ on label $j$. All populations and total energies are unchanged. The extra phase varies within a pair-sum sector. The wrong-report probability averaged equally over the two signs is about **16.92%**. This is a deliberate violation of the time-only assumption. It shows how an unmodeled spectral phase can invalidate a guarantee of accuracy.

**Larger instances.** Evaluating the proved formula directly, with $r=100$ and $d=100\,000$, gives a correct report probability near **99.57%** using two preparations. Under arbitrary shared phases the minimum is 101. These larger examples use the formula without constructing the large density matrices.

**Files** [check_clock_band.py](check_clock_band.py)

## 465. An arbitrarily small calibration uncertainty can cost just as much

**Exact zero is a strong requirement.** On the [Fourier clock](../../explainer/index.html#emergence/461), knowing the common phase up to a time shift permits a two-input reader. Now allow the phase on each label to vary within any open tolerance of a fixed calibration. The error is common to all copies. For rank $r$ the minimum becomes **$r+1$ preparations**, no matter how small the tolerance. This follows from a [general theorem](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.tiny) and the [Fourier threshold](../../explainer/index.html#emergence/457). Even a detector that only reports one sign, only sometimes, and only at a favorable calibration needs that budget.

**General statement.** Fix a finite stationary density matrix $\rho$, total energies $H_i$, and delay generator $F_i$ in the same basis. The unknown diagonal phase $d_i$ has modulus one. Choose any nonempty patch open within the product of phase circles. Use arbitrary fixed offsets $a_k$, with phase $d_i e^{\pm\mathrm i F_i a_k}$ on preparation $k$. The following [budgets coincide](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.patch).

- Some effect has zero probability for one sign everywhere on the patch and positive probability for the other somewhere on it.
- There is a separately energy-conserving reader for both signs with zero wrong reports and a uniform positive report probability over **all** common diagonal phases.

The [smallest dependent row set spanning different local energies](../../explainer/index.html#emergence/451) gives the common cost. If there is no such set, no finite batch suffices.

**What changes discontinuously?** It is the minimum preparation count subject to exact exclusion. For a fixed finite apparatus the probabilities vary continuously with the phases. The theorem supplies no positive constant error floor independent of the tolerance.

**Files** [ClockPhaseDriftOpen.lean](ClockPhaseDriftOpen.lean)

## 466. One unknown real parameter can impose the full constraint

Start at an arbitrary calibrated phase $d$. Suppose that the error is only a drift $d_i\mapsto d_i e^{\mathrm iG_i t}$ with known rates and unknown $0\le t<\delta$. The interval can be arbitrarily short. The drift generator $G$ may differ from the generator $F$ of the requested signed delays.

For a tuple of labels $x$, write
$$
 \omega_x=\sum_k G_{x_k},\qquad
 D_x(e)=\prod_k e_{x_k}.
$$
Call a tuple populated if every label in it has a nonzero row of $\rho$. Suppose that whenever two populated tuples of equal length have the same $\omega$, they have the same product $D(e)$ for every phase vector $e$. Then the [segment has the full cost](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.segment). When $G=F$, even uncertainty in [the time origin alone](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.origin) suffices. The condition is sufficient. A failure of this condition alone does not establish a cheaper reader.

**Why these rates exist.** For [rationally independent levels](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.recover), equality of sums forces equality of every label's occupation count. Adding a constant to all rates preserves the property. Only populated labels matter, so [a drift on one half of a matched pair](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.lift) can suffice. To choose independent levels in [any prescribed open intervals](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.generic), select them one at a time. The rational span of the earlier choices is countable and cannot exhaust the next interval. Every open calibration patch therefore [contains](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.includes) a short segment of a suitable drift.

**Two ways to lose information.** On the equally spaced ladder, $0+2=1+1$. These different pairs keep a relative phase under changes of time origin. Independent small calibration changes can scramble that relative phase. This distinction survives even when each model has just one unknown real parameter.

**Files** [ClockPhaseDriftGeneric.lean](ClockPhaseDriftGeneric.lean) · [ClockPhaseDriftCounts.lean](ClockPhaseDriftCounts.lean) · [ClockPhaseDriftSupport.lean](ClockPhaseDriftSupport.lean) · [ClockPhaseDriftCost.lean](ClockPhaseDriftCost.lean)

## 467. Why a finite test inside a short interval suffices

**From probabilities to vectors.** A positive effect $M$ has zero probability on a state precisely when it kills the state's range. For a batch, take products of arbitrary columns from the input ranges, with the delays and starting phases already applied. If $v$ is one such vector, the [drifted vector](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.rotate) has entries $e^{\mathrm i\omega_x t}v_x$.

**Finite interpolation.** Let $m$ count the distinct tuple frequencies, including unpopulated tuples if convenient. Take $m$ [samples](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.small) at $t_k=2sk$ for $0\le k<m$. Choose $s>0$ small enough that all the samples lie in the prescribed interval and every distinct frequency pair satisfies $s|\omega-\omega'|<\pi$. Then $e^{2\mathrm i s\omega}$ are distinct nodes. Their square Vandermonde matrix is invertible. For every desired multiplier $g$ on the frequency set there are [coefficients](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.interpolate) with
$$
 g(\omega)=\sum_{k=0}^{m-1}
  c_k e^{\mathrm i\omega t_k}.
$$
If $M$ kills all sample vectors, linearity makes it kill $(g(\omega_x)v_x)_x$. On nonzero coordinates choose $g(\omega_x)=D_x(e/d)$. The [condition on populated tuples](../../explainer/index.html#emergence/466) makes this single valued. The new vector is exactly the one prepared at the target phase $e$.

**Consequences.** The [same list](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.grid) works for every detector and every choice of signed offsets at this batch size. A [zero on the whole interval](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.extend) therefore extends to all shared phases, even for an unconstrained detector. The [earlier lower bound](../../explainer/index.html#emergence/445) applies. Exact tests at this finite list mean exact probabilities in the model. A finite sample of experimental outcomes with no observed mistakes cannot certify such zeroes. Closely spaced interpolation nodes can be poorly conditioned.

**Files** [ClockPhaseDriftSample.lean](ClockPhaseDriftSample.lean) · [ClockPhaseDriftInterpolate.lean](ClockPhaseDriftInterpolate.lean) · [ClockPhaseDriftModulate.lean](ClockPhaseDriftModulate.lean) · [ClockPhaseDriftLocal.lean](ClockPhaseDriftLocal.lean)

## 468. Change only the interior level spacings

**The same state can jump from two preparations to $r+1$ when only time is unknown.** Fix $4r\le d$ and $r\ge1$. Use the [same rank-$r$ density matrix](../../explainer/index.html#emergence/456), the same signed-delay problem and the same rule allowing a detector to abstain. The true local Hamiltonians are fully known in both problems.

- On the equally spaced ladders the [minimum](../../explainer/index.html#proof/ClockNetwork.BandDetune.regular) is two.
- For every $\delta>0$, there are [complementary ladders](../../explainer/index.html#proof/ClockNetwork.BandDetune.comparison) that move each energy by less than $\delta$, on which the minimum is $r+1$. One choice works for every eligible rank at that size. Both ladders keep their order, extrema and width. The populated total energy stays exactly $d-1$.

Both minima allow a detector unrestricted by conservation in the lower bound. It only needs to rule out false reports and report one sign with positive probability somewhere. The construction meeting each bound is stronger. It reports both signs with uniform positive probability and conserves total energy separately on each preparation. Even knowing that the starting time belongs to **any given interval of positive length** leaves both minimum counts unchanged.

**Scale of the jump.** At $d=10r^2$, the regular ladder [can report correctly](../../explainer/index.html#proof/ClockNetwork.BandDetune.jump) with probability above $1-1/r$ from two preparations. Yet arbitrarily close ladders require $r+1$ for any positive chance of a perfectly reliable report. This discontinuity of the exact minimum concerns sequences of finite experiments. It does not predict a sudden large error for a fixed reader used over a bounded time span.

**Files** [ClockBandDetuneResult.lean](ClockBandDetuneResult.lean) · [ClockBandDetuneCost.lean](ClockBandDetuneCost.lean)

## 469. Keep the endpoints, state and total energy fixed

Let $L=d-1$ and choose $0<\beta\le\min(1,\delta/2)$. Pick rationally independent $G_i$ in $(i,i+\beta)$ for $i=0,\ldots,L$ [one at a time](../../explainer/index.html#emergence/466). Restore the endpoints by setting
$$
 \begin{aligned}
 A_i&=(G_i-G_0)\frac{L}{G_L-G_0},\\
 B_i&=L-A_i.
 \end{aligned}
$$

**Why the displacement stays small.** Put $y=G_i-G_0$ and $w=G_L-G_0$. Both $|y-i|$ and $|w-L|$ are below $\beta$. Because $0\le y/w\le1$, the extra change from rescaling is at most $|w-L|$. Hence [both shifts](../../explainer/index.html#proof/ClockNetwork.BandDetune.restored) have magnitude below $2\beta$.

**Why the sum information survives.** The $A_i$ include zero. They are no longer rationally independent. On tuples of the same length, however, the affine shift cancels and the rescaling is invertible. Equality of sums still [forces identical occupations](../../explainer/index.html#proof/ClockNetwork.BandDetune.resolves). Every populated pair has the form $(i,i)$, so the first clock's occupation counts already give all populated pair counts.

**What is conserved.** The state has the same [total energy](../../explainer/index.html#proof/ClockNetwork.BandDetune.confined) on every occupied label. The original two-port filter [still commutes](../../explainer/index.html#proof/ClockNetwork.BandDetune.allowed) with each preparation's total energy. Its interference within a fixed sum of equally spaced local levels can now acquire a relative phase as the origin varies. Energy conservation and insensitivity to the time origin are separate conditions here.

**Files** [ClockBandDetuneAffine.lean](ClockBandDetuneAffine.lean) · [ClockBandDetuneBounds.lean](ClockBandDetuneBounds.lean) · [ClockBandDetuneLadder.lean](ClockBandDetuneLadder.lean) · [ClockBandDetuneStationary.lean](ClockBandDetuneStationary.lean)

## 470. An interval and an unknown origin have the same exact threshold

For **any finite system**, fix a schedule and a detector. A zero report probability for one sign at every starting time in $[s,t)$ with $s<t$ implies [the same zero at every real starting time](../../explainer/index.html#proof/ClockNetwork.BandDetune.whole). Use [finite interpolation](../../explainer/index.html#emergence/467), now with frequencies given by the actual sums of local energies. To reach a time $v$ from $s$ the multiplier is simply $e^{\mathrm i\omega(v-s)}$. It is constant at equal frequencies regardless of degeneracies or resonances.

Apply this separately to both signs. If a right report has positive probability anywhere on the real line, [some point in every interval](../../explainer/index.html#proof/ClockNetwork.BandDetune.somewhere) must also have positive probability. This proves [equivalence of the exact existence tests](../../explainer/index.html#proof/ClockNetwork.BandDetune.any_interval). Their guaranteed rates can differ.

**Why two is really the minimum on the regular ladder.** With all requested delays equal, changing the time origin absorbs a sign change. That covers [every schedule of size zero or one](../../explainer/index.html#proof/ClockNetwork.BandDetune.minimum). At size two, identify a tuple $x$ indexed by two slots with $(x_0,x_1)$. Transport the two-port effect along this bijection. The [Born tables coincide](../../explainer/index.html#proof/ClockNetwork.BandDetune.observed) entry by entry for the delays $(0,s)$, and the transported effect remains positive and bounded by identity. The [two-port reader](../../explainer/index.html#emergence/461) thus [attains the minimum](../../explainer/index.html#proof/ClockNetwork.BandDetune.pair_cost) in precisely the same batch model used for the detuned lower bound.

**Files** [ClockBandDetuneOrigins.lean](ClockBandDetuneOrigins.lean) · [ClockBandDetuneSingle.lean](ClockBandDetuneSingle.lean) · [ClockBandDetuneReindex.lean](ClockBandDetuneReindex.lean) · [ClockBandDetunePair.lean](ClockBandDetunePair.lean)

## 471. Almost no errors and exactly no errors can cost different amounts

**Keep the same detector.** On the [perturbed ladders](../../explainer/index.html#emergence/468), ask how well the original [two-input detector](../../explainer/index.html#emergence/460) works over $|t|\le T$. Choose a maximum level displacement $\epsilon$, a delay $s=\pi/2$ and the phase budget
$$
 \Delta=\epsilon(2T+\pi/2).
$$
For $0\le\Delta\le\pi/2$, let $R$ be the [correct rate on the regular ladder](../../explainer/index.html#emergence/462). The detector remains a physical measurement. For every start in that window and either sign, [Lean gives](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.finite_time)
$$
 \begin{aligned}
 P_{\mathrm{wrong}}&\le\sin^2\Delta,\\
 P_{\mathrm{right}}&\ge\max(0,L)^2,\\
 L&=\sqrt R\cos\Delta\\
 &\quad-\sqrt{1-R}\sin\Delta.
 \end{aligned}
$$
These probabilities count every trial, including those without a report.

**Example.** With 48 levels, three modes, $T=10$ and level errors at most 0.001 in the ladder's energy units, $\Delta\approx0.02157$. Substituting [the numerical rate](../../explainer/index.html#emergence/464) gives at most about **0.047% wrong** and at least about **72.1% right**. The simple guarantee allows considerably worse performance than the actual detector may have. There are perturbations this small for which even one perfectly reliable report needs four preparations.

**An unbounded separation.** For each $r\ge1$ on $10r^2$ levels and any finite $T$, we can [choose the perturbation](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.simultaneous) within any requested positive tolerance. Its exact minimum is $r+1$ while the two-input detector gives
$$
 \begin{aligned}
 P_{\mathrm{right}}&>1-2/r,\\
 P_{\mathrm{wrong}}&\le 1/r^2.
 \end{aligned}
$$
Choose a displacement small enough for $\Delta\le1/r$. The [regular rate](../../explainer/index.html#emergence/463) exceeds $1-1/r$. Its change is at most $\sin\Delta\le\Delta$. The perturbation can depend on both the rank and the observation horizon. Sending the horizon to infinity at one fixed nonzero displacement is a separate problem.

**Files** [ClockPhaseAccuracyResult.lean](ClockPhaseAccuracyResult.lean) · [ClockPhaseAccuracyBand.lean](ClockPhaseAccuracyBand.lean)

## 472. How a phase budget becomes a probability guarantee

In a finite basis let $\rho$ be any density matrix. Apply a diagonal unitary $D$ whose phases lie between $-\Delta$ and $\Delta$, with $0\le\Delta\le\pi/2$. Test the same positive contraction before and after, obtaining probabilities $x,y$. Their binary [classical affinity](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.controls) satisfies
$$
 \begin{aligned}
 B(x,y)&=\sqrt{x}\sqrt{y}\\
 &\quad+\sqrt{1-x}\sqrt{1-y},\\
 B(x,y)&\ge\cos\Delta.
 \end{aligned}
$$

**Derivation.** Write $\rho=\sum_j |u_j\rangle\langle u_j|$ using unnormalized vectors. The rotated vectors are $v_j=Du_j$. For the effect $E$, positivity of its quadratic form gives [Cauchy–Schwarz](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.cross) for the real cross term. Sum over $j$ and apply scalar Cauchy–Schwarz. This gives
$$
 \sum_j\operatorname{Re}\langle u_j,E v_j\rangle
 \le\sqrt{x}\sqrt{y}.
$$
Apply the same argument to $I-E$ and add. The left side [becomes the overlap](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.fidelity). The real part of every diagonal phase is at least $\cos\Delta$. The vectors have total squared norm one, giving [the bound](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.bound).

**Geometry.** The two square-root probability vectors have unit length. Their angle is at most $\Delta$. Their signed area has magnitude at most $\sin\Delta$. Resolving one along and across the other gives the [two-sided interval](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.both), including the [lower bound](../../explainer/index.html#emergence/471). In particular,
$$
 |y-x|\le\sin\Delta,\qquad
 x=0\ \Rightarrow\ y\le\sin^2\Delta.
$$
The quadratic estimate for a formerly impossible outcome is the reason a detector that loses its perfect exclusion can still be useful.

**Files** [ClockPhaseAccuracyCauchy.lean](ClockPhaseAccuracyCauchy.lean) · [ClockPhaseAccuracyFidelity.lean](ClockPhaseAccuracyFidelity.lean) · [ClockPhaseAccuracyOverlap.lean](ClockPhaseAccuracyOverlap.lean) · [ClockPhaseAccuracyBounds.lean](ClockPhaseAccuracyBounds.lean)

## 473. Two levels realize the entire probability region

The [affinity condition](../../explainer/index.html#emergence/472) describes **every possible pair** of before-and-after probabilities across finite systems under the stated phase budget. The converse [needs only a qubit](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.exact_range). This establishes sharpness at the level of the general inequality. A particular clock, state or detector can have stricter limits.

For a probability $x$ write $a=\arccos\sqrt{x}$. Define $b$ the same way for $y$. The [affinity inequality](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.angular) is equivalent to $|a-b|\le\Delta$. Prepare
$$
 \frac{|0\rangle+e^{2\mathrm i a}|1\rangle}{\sqrt 2}
$$
and project on the equal positive superposition. Its probability is $\cos^2 a=x$. Rotate the two coordinates by $a-b$ and $b-a$ respectively. The new state is the same expression at $b$ [up to a global phase](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.turn). The projection probability is now $y$.

- At $a=\pi/2$ and $b=a-\Delta$ the previously impossible outcome [reaches](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.sharp_zero) $\sin^2\Delta$.
- At $a=\pi/4+\Delta/2$ and $b=a-\Delta$ the absolute probability change [reaches](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.sharp_change) $\sin\Delta$.

The project uses these standard two-level and overlap arguments to quantify the operational cost of the exact-zero requirement.

**Files** [ClockPhaseAccuracyAngle.lean](ClockPhaseAccuracyAngle.lean) · [ClockPhaseAccuracyQubit.lean](ClockPhaseAccuracyQubit.lean) · [ClockPhaseAccuracyTight.lean](ClockPhaseAccuracyTight.lean)

## 474. Charge phase errors on both preparations

Use the nominal frequencies $F_i$, the true frequencies $G_i$ and an initial common calibration phase $L_i$. Assume $|G_i-F_i|\le\epsilon$ and $|L_i|\le\eta$. At a start $t$ with signed delay $\pm s$, the extra phase at coordinate pair $(i,j)$ is [exactly](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.two)
$$
 \begin{aligned}
  &L_i+(G_i-F_i)t\\
  &\quad+L_j+(G_j-F_j)(t\pm s).
 \end{aligned}
$$
For $|t|\le T$ its magnitude is bounded by
$$
 \Delta=2\eta+\epsilon(2T+|s|).
$$

The [same state comparison](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.window) holds for every pair effect and every finite mixed input. Apply it separately to the effects for the right and wrong signs. For a reader whose nominal correct rate is $c$ at all origins and whose false reports are impossible, this gives [both guarantees](../../explainer/index.html#proof/ClockNetwork.PhaseAccuracy.intervals) for $\Delta\le\pi/2$. For instance, a common static phase offset bounded by $\eta$ on each label, with no frequency error, gives wrong probability at most $\sin^2(2\eta)$ if $\eta\le\pi/4$.

The bound is deliberately uniform. Common global phases cancel on density matrices. Phase profiles equivalent to a change of origin can leave the detector entirely unaffected.

**Files** [ClockPhaseAccuracyPorts.lean](ClockPhaseAccuracyPorts.lean) · [ClockPhaseAccuracyWindow.lean](ClockPhaseAccuracyWindow.lean) · [ClockPhaseAccuracyRead.lean](ClockPhaseAccuracyRead.lean)

## 475. Try a quadratic phase without constructing a giant matrix

The [two-input experiment](../../explainer/index.html#time?lab=band) first uses the [calibrated filter](../../explainer/index.html#emergence/459). For the distortion test it adds a phase $\beta j^2$ on level $j$ in both preparations. No signal is supplied to the detector about the distortion. The absolute starting time still cancels within each fixed sum of level labels.

**Derivation of the displayed rates.** Let $p_j$ be the real coefficient of $z^j$ in the filter polynomial and let $N=d-2r$. For window offsets $h,g=0,\ldots,N-1$, the two labels at filter index $j$ are $h+2r-j$ and $g+j$. Compare that term with the one at $j-k$. The difference of their quadratic phases is
$$
 2\beta k(g-h+2j-k-2r).
$$
Averaging its exponential over $g,h$ gives a squared geometric sum times the residual phase. Averaging the independent hidden modes gives another squared geometric sum. Write
$$
 \begin{aligned}
 W_n(x)&=\left|\frac1n
 \sum_{a=0}^{n-1} e^{2\mathrm i a x}\right|^2,\\
 C_k&=\sum_{j=k}^{2r}p_j p_{j-k}\\
 &\quad\cdot\cos(2\beta k(2j-k-2r)),\\
 D_k&=C_k W_r(\pi k/d)W_N(\beta k).
 \end{aligned}
$$
Combine the two orientations of each nonzero separation by conjugation. For either input sign, the correct rate uses $b=1$ and the wrong rate uses $b=-1$ in
$$
 \left(\frac{N}{d}\right)^2
 \left(D_0+2\sum_{k=1}^{2r} b^k D_k\right).
$$
The additional sign comes from the quarter-turn correction on the wrong branch. The remaining probability is the inconclusive outcome. The geometric sum is $(\sin(nx)/(n\sin x))^2$ away from integer multiples of $\pi$ and one at those points.

**Evidence.** The distorted rates are a numerical evaluation of this derivation. The [independent check](../../explainer/index.html#check/time/check_clock_band) uses density matrices and the two effects directly at six sizes. Perfect exclusion at zero distortion follows from the [formal filter proof](../../explainer/index.html#proof/ClockNetwork.BandRead.certain). The expandable [energy-error calculation](../../explainer/index.html#emergence/471) is a different test. It resets the extra phase to zero and bounds performance for all admissible level shifts.

**Why the horizon matters.** A [second calculation](../../explainer/index.html#check/time/check_clock_detune) checks the scalar formula against direct complex amplitudes. It then perturbs the 48-level ladder by $\epsilon j(47-j)/552$, subtracting that amount from the partner. At $\epsilon=0.001$ the wrong-report bound for $|t|\le10$ is below 0.047%. At $t=95\,496$ the very same two-input detector is wrong about **16.92%** of the time for each sign. The phase from the perturbed energy has accumulated to $0.173 j(47-j)$. Its linear part shifts the common origin. Its quadratic part reproduces the distortion test up to the tiny energy difference during the second port's delay. This example tests one specific apparatus and does not optimize over readers.

**Files** [check_clock_detune.py](check_clock_detune.py)

## 476. The jump survives on a rational energy grid

**Finite precision suffices for the construction.** Fix the [Fourier mixture](../../explainer/index.html#emergence/456) with $r\ge1$ and $d\ge4r$. On the regular ladder two preparations suffice to read a delay sign without mistakes. Now restrict every level of **both** clocks to integer multiples of the same $1/D$. There still exist [arbitrarily small changes](../../explainer/index.html#proof/ClockNetwork.FiniteLadder.jump) to the interior levels that raise the exact minimum to $r+1$. Only the starting time is unknown. This holds on the full time axis or on any interval of positive length.

The state, total energy and endpoint conditions are [the same as before](../../explainer/index.html#emergence/468). The perturbed frequencies can all be rational multiples of one frequency. Rational independence of the full spectrum was a sufficient route to the result. It is unnecessary when we only need to rule out a finite list of batch sizes.

**Compatible with high accuracy.** Choose any finite time window and any positive phase budget at most $\pi/2$. A [single rational ladder pair](../../explainer/index.html#proof/ClockNetwork.FiniteLadder.finite_time) realizes the higher exact threshold while retaining the [two-input accuracy bounds](../../explainer/index.html#emergence/471) for the original detector. The [experiment](../../explainer/index.html#time?lab=band) lets you vary the phase budget through its two physical parameters.

**Precision has a price.** The denominator can grow quickly. The [explicit bound](../../explainer/index.html#emergence/478) is a construction. A fixed coarse resolution cannot be assumed to support it. The arithmetic guarantee concerns exact levels on the chosen grid. Uncertainty in the actual Hamiltonian is an additional constraint.

**Files** [ClockFiniteLadderResult.lean](ClockFiniteLadderResult.lean)

## 477. Count only the occupations a smaller batch could test

To prove a minimum of $r+1$, the lower bound only has to exclude batches of at most $r$ preparations. For each such size, suppose that equal sums of populated local levels imply equal occupation counts. The [finite interpolation test](../../explainer/index.html#emergence/467) uses only that one size at a time. In Lean, [the fixed-size implication](../../explainer/index.html#proof/ClockNetwork.PhaseDrift.force_at) yields the [same obstruction](../../explainer/index.html#proof/ClockNetwork.FiniteLadder.necessary) as full phase uncertainty. The [Fourier input's row ranks](../../explainer/index.html#emergence/457) then exclude every smaller batch. The determinant reader at $r+1$ works independently of collisions between sums. This proves the [finite criterion for the higher threshold](../../explainer/index.html#proof/ClockNetwork.FiniteLadder.cost).

**Encode the counts.** Choose an integer base $b>r$, for example $b=r+1$. Let $K$ be a positive integer. Use the integer labels
$$
 M=K b^d,\qquad u_i=M i+b^i
$$
for $0\le i<d$. For a tuple with occupation counts $c_i$ and length $n\le r$, its label sum has remainder
$$
 \sum_{i=0}^{d-1} c_i b^i
$$
modulo $M$. Indeed this remainder is [at most](../../explainer/index.html#proof/ClockNetwork.FiniteLadder.fits) $n b^{d-1}<b^d\le M$. Every count is below the base. Reading successive digits [recovers every count](../../explainer/index.html#proof/ClockNetwork.FiniteLadder.occupation) without any carry. Scaling the labels by $1/M$ gives a ladder with each entry strictly between $i$ and $i+1/K$.

This is an elementary sufficient test for the exact lower bound. A collision by itself need not make an accurate smaller detector possible.

**Files** [ClockFiniteLadderDecode.lean](ClockFiniteLadderDecode.lean) · [ClockFiniteLadderCount.lean](ClockFiniteLadderCount.lean) · [ClockFiniteLadderStair.lean](ClockFiniteLadderStair.lean) · [ClockFiniteLadderFinite.lean](ClockFiniteLadderFinite.lean) · [ClockFiniteLadderCost.lean](ClockFiniteLadderCost.lean)

## 478. An explicit grid with exactly the old endpoints

Take the [integer labels](../../explainer/index.html#emergence/477), $L=d-1$ and write
$$
 \begin{aligned}
 D&=u_L-u_0=LM+b^L-1,\\
 A_i&=L(u_i-u_0)/D,\\
 B_i&=L-A_i.
 \end{aligned}
$$
Every $D A_i$ and $D B_i$ is a [nonnegative integer](../../explainer/index.html#proof/ClockNetwork.FiniteLadder.mesh). Both spectra keep their original ordering and endpoints. On matched labels the total is $L$. The [affine normalization](../../explainer/index.html#emergence/469) preserves the sum test at every required batch size and puts each displacement strictly below $2/K$. To meet a prescribed tolerance $\eta$, choose $K>2/\eta$.

As a small example, $r=2$, $d=8$, $b=3$ and $K=100$ give $D=4\,594\,886$. Two preparations on the regular ladder become three for these levels. Their departures from the original levels are below 0.02. The displayed denominator specifies one sufficient mesh and need not be reduced.

**Files** [ClockFiniteLadderGrid.lean](ClockFiniteLadderGrid.lean) · [ClockFiniteLadderSpectrum.lean](ClockFiniteLadderSpectrum.lean)

## 479. Which equal energies let a detector read the sign?

An exact energy collision can help a clock reader only if the source keeps useful coherence between the alternatives. Here is a [finite test](../../explainer/index.html#proof/ClockNetwork.SliceRead.rank_test) for **two given phase profiles** on any finite mixed state. The unknown starting time is common. A reader can decline to answer. A conclusive answer must always be correct.

In the chosen basis let $ρ$ be a density matrix. The inputs multiply its amplitudes by $D_i e^{itW_i}$ or $E_i e^{itW_i}$, respectively, where $|D_i|=|E_i|=1$ and $t$ is arbitrary. Equivalently rotate the matrix on both indices with conjugation on the right. Set $g_i=E_i/D_i$. Within each sector $S_z=\{i:W_i=z\}$ retain **all columns** of the original matrix and only these rows. Write $R_z=ρ[S_z,:]$ and form
$$
 B_z=[R_z\ \ \operatorname{diag}(g|_{S_z})R_z].
$$
An error-free report with positive chance is possible exactly when some sector passes
$$
 \operatorname{rank} B_z>\operatorname{rank} R_z.
$$
This takes two ordinary complex matrix ranks per distinct energy, given exact equality tests. Numerical thresholds can hide tiny eigenvalues that change the answer.

**A two-row example.** Give the rows the same energy and change the sign of one amplitude. For the equal pure superposition the ranks are 1 and 2. For its equal incoherent mixture both are 2. Even an arbitrarily small admixture of that mixture to the pure source raises the first rank to 2. With two distinct energies each sector has only one row and no rank can increase.

**Files** [ClockSliceReadRank.lean](ClockSliceReadRank.lean) · [ClockSliceReadAugment.lean](ClockSliceReadAugment.lean)

## 480. Why a continuum of origins reduces to row spaces

Let $T$ be any effect announcing the second profile. It has zero probability on the first profile if and only if it kills [every rotated column](../../explainer/index.html#proof/ClockNetwork.SliceRead.kills). Requiring this at every $t$ lets us isolate the part in each sector. The coefficient of each distinct exponential can be [selected by interpolation](../../explainer/index.html#emergence/465). Conversely the sum over sectors restores the time dependence. Thus the [silence condition](../../explainer/index.html#proof/ClockNetwork.SliceRead.bins) is exactly that $T$ kill each sector's column space after multiplication by $D$.

If the augmented rank never rises, every $g$-weighted column already belongs to the old restricted space. Multiplying by $D$ shows the detector must also be [silent on the second input](../../explainer/index.html#proof/ClockNetwork.SliceRead.transfer).

There is a useful local version. A [circuit](../../explainer/index.html#emergence/449) is a minimally dependent set of rows. When a weighted column escapes, take a smallest subset of rows on which its coordinates cannot be reproduced. Deleting any member restores interpolation, and [each deletion has independent rows](../../explainer/index.html#emergence/450). The phase ratio must vary on that set. Conversely two distinct ratios on a circuit [break the dependence](../../explainer/index.html#proof/ClockNetwork.SliceRead.obstruction). Full rank in a sector rules out a report there. A rank deficiency helps only if some circuit sees two different ratios.

**Files** [ClockSliceReadColumns.lean](ClockSliceReadColumns.lean) · [ClockSliceReadBins.lean](ClockSliceReadBins.lean) · [ClockSliceReadDep.lean](ClockSliceReadDep.lean) · [ClockSliceReadNeed.lean](ClockSliceReadNeed.lean)

## 481. A single lucky click gives a uniform three-outcome measurement

Take a circuit within a sector where the ratio varies. A linear functional separates an escaping vector from the original column space. Divide the input coordinates by the first profile, restrict to those rows, and apply this [functional](../../explainer/index.html#proof/ClockNetwork.SliceRead.build). A scaled squared modulus gives a positive effect that can click only for the second profile.

Every diagonal energy function that makes $ρ$ stationary is [constant on the circuit](../../explainer/index.html#proof/ClockNetwork.SliceRead.stationary). The effect therefore conserves that energy as well as $W$. Its [probability is independent of the origin](../../explainer/index.html#proof/ClockNetwork.SliceRead.constant). Swapping the profiles inverts the phase ratio, preserving variation. Build the other effect in the same way. Each is bounded by half the identity, so the residual effect is positive.

Consequently even a single unrestricted effect that fires for just one sign at one lucky origin and never for the other gives a [single legal measurement](../../explainer/index.html#proof/ClockNetwork.SliceRead.uniform) with both signs and abstention. The same positive lower bound on the chance to report holds for both signs and **all** origins. The argument gives existence. It leaves the largest reporting probability open for general inputs.

**Files** [ClockSliceReadSeparate.lean](ClockSliceReadSeparate.lean) · [ClockSliceReadSymmetry.lean](ClockSliceReadSymmetry.lean) · [ClockSliceReadMeasure.lean](ClockSliceReadMeasure.lean)
