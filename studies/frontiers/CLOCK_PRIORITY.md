# Can reading a quantum clock create time?

**The strongest evidence here concerns what a reading lets us infer.** In one stationary model, uncovering one bit makes a unique order visible. The same model reproduces the evidence without anything writing successive entries in a log. This rules out a proposed way of proving that measurement creates time. It leaves the underlying question open.

Three questions help separate the results. Can a reading reveal an order? Can the records rule out every other order? Can the apparatus itself put new information into a lasting memory?

[Start with the reversible record experiment](REVIEW.md) for the most direct test of a proposed change at measurement. This comparison covers three complementary approaches.

## What can the choice of measurement actually create?

**A single four-step cycle can appear or disappear.** Imagine two dials, each marked in quarter turns. The first reader offers four possible turns of the pair. Apply the same rule repeatedly, one quarter turn on the first dial and half a turn on the second. That generates the complete set. A second reader offers two independent half turns. Every choice undoes itself on repetition. No one rule from that set generates all four choices.

This is a concrete positive result about the **structure** of the inferred evolution. The measurement supplies the differences between the two sets. It gives no evidence of anything actually taking four steps. Here is the argument from the clock-record study.

Take the same two clock bits and two probe bits for both readers. The zero-energy states of a penalty for each mismatched pair are spanned by $|a,b\rangle_C |a,b\rangle_S$. Encode every two-bit input linearly in that subspace. Read the clock in a basis of kets

$$
(|0\rangle+i^{-p}|1\rangle)\otimes (|0\rangle+i^{-q}|1\rangle)/2 .
$$

Choose the four pairs $(p,q)$ from either row below. In each row, any two kets differ by half a turn on at least one component, so they are orthogonal.

* **One cycle.** $(0,0),(1,2),(2,0),(3,2)$.
* **Two independent switches.** $(0,0),(2,0),(0,2),(2,2)$.

Taking the inner product with the clock ket multiplies each probe amplitude by $i^{pa+qb}/2$. Thus every outcome has probability $1/4$ for every input, including inputs entangled with another system. The conditional operations compose by adding the pairs modulo four. The two sets are the cyclic group of order four and the Klein four-group. No change of names can turn one into the other. Ignoring the reading removes the same off-diagonal entries in both experiments.

[Albrecht and Iglesias](https://arxiv.org/abs/0708.2743) and [Marletto and Vedral](https://arxiv.org/abs/1610.04773) discuss ambiguity in defining clocks. The useful distinction here is keeping the law, the clock and the named probes fixed while changing only the measurement basis. Choosing the phases is a physical resource. We cannot assume these two readers also obey the same independently prescribed shift symmetry.

**Why this still permits a static explanation.** For any finite set of measurements producing positive subnormalized Choi matrices $J_{j|x}$ with a common sum $J$ for a channel, purify $J$. On its support, the operators $(J^{-1/2}J_{j|x}J^{-1/2})^\top$ form a measurement for each setting $x$. Here the transpose uses the purification basis. Measuring that register gives exactly the target matrices. With normalized Choi states, the input reference is maximally mixed, so the purification is the state of an isometric encoding $W$. The Hamiltonian $I-WW^\dagger$ makes its entire range stationary. This is a direct [channel steering](https://arxiv.org/pdf/1411.0397) construction. It allows an unrestricted Hamiltonian and one chosen reader per trial. Independent local interventions and the physical state of a device after readout impose additional constraints.

The [combined experiment](PASSAGE.md) now proves the two reader tables, a robust obstruction to a single repeated switch step and the reversal predictions in Lean. Its coherent comparison fixes the switch row order explicitly. The general steering argument above is a written derivation.

## 1. A stationary system can pass several tests of chronology at once

In the [three-lab experiment](../../processed/clock-emergence/Joint-test.md), the lamps look like independent fair coins. Reveal one bit about a shared dial and changing a switch can change which lamp answers go with that bit. The responses can pick out A before B before C. A separate set of quantum probes recovers the distances along the same line. Even a probe that appears to rotate at a steady rate can fit the inferred positions.

The explanation is concrete. A, B and C each have access to a set of cells. When the sets are distinct and nested, inclusion fixes the ranking. Exchanging membership with nonmembership reverses the ranking and preserves every distance. The apparent agreement between different tests comes from the same sets. Changing a switch compares equilibrium preparations and can also change the hidden source.

[Page and Wootters](https://journals.aps.org/prd/abstract/10.1103/PhysRevD.27.2885) already described dynamics through correlations with a clock in a stationary system. [Moreva and colleagues](https://arxiv.org/pdf/1310.4691) illustrated this with photons. [Kuypers and Rijavec](https://arxiv.org/pdf/2406.14642) explicitly allow clock measurement. [Hausmann and colleagues](https://quantum-journal.org/papers/q-2025-01-30-1616/) show why measuring an invariant observable and including a physical measuring interaction can give different answers with finite clocks.

**The promising contribution** is the combination of tests that one static construction can imitate, including a quantitative way to challenge it. With an unchanged remote reader, the source must change by at least the largest observed change in any remote event probability. That inequality is standard. The [hidden-source construction](../../processed/clock-emergence/causality/Source.md) attains it for every single-switch comparison in a specified class with one model. [Ried and colleagues](https://arxiv.org/pdf/1406.5036) illustrate why the operations available in a causal experiment matter. Here, a dial that stays unbiased cannot certify a fixed source.

## 2. The best mathematical lead is the cost of excluding another order

Imagine finding a set of stored answers and a set of quantum tests with no dates. Try each order of the tests and calculate the chance of matching **all** the answers. In the [two-display example](../../processed/observer-arrow/history/Joint.md), each display alone leaves the two directions tied. Together, agreement selects one unique winner and disagreement selects its reverse. This works even with no interaction between the ranked cells. The tests themselves share the clock, touch neighboring reports and associate different clock axes with opposite sides of a path. The direction of best fit depends on this design.

The distinction between a winner and a perfect match matters. [Hartle’s strong-record condition, Eq. 3.12](https://arxiv.org/pdf/1608.04145#page=9), gives the perfect-match identity after representing a mixed state by a pure state on a larger system. [Riedel, Zurek and Zwolak](https://arxiv.org/pdf/1312.0331) and [Strasberg](https://arxiv.org/pdf/2610.09845) study how redundant records constrain histories. [Gell-Mann and Hartle](https://arxiv.org/pdf/gr-qc/9304023) examine time-neutral laws with boundary conditions at both ends. [Martellini](https://arxiv.org/pdf/2607.25307) defines chronology by inclusion of accumulated records and assigns duration on a specified sequence of record collections.

The [exact-order test](../../processed/observer-arrow/history/Exact.md) fixes the records and varies the order. If each record projection keeps the state within its occupied space, one perfect match implies **every order matches perfectly**. In particular, the strict winner in the full-rank example must be imperfect. Comparing a product of tests with the records in a way that gives the two ends identical roles also ties each list with its reverse.

In the general case a removal algorithm finds a perfect order if one exists. The sharper candidate result bounds how strongly an exact fit can reject neighboring swaps. On the study’s local measure of disagreement, each maximally rejected swap costs at least one bit of entropy deficit in the supplied state, with equality possible. Arbitrarily weak uniqueness can cost arbitrarily little. This counts a resource in the state. It measures neither elapsed time nor heat released during recording.

## 3. A material memory can acquire a signal under additional assumptions

In Jackiw–Teitelboim gravity, [Chandrasekaran’s gravitational clock, §2](https://arxiv.org/pdf/2611.34924#page=7) allows states with identical reading probabilities and different phases. The [free-field study](../../processed/jt-autonomy/README.md) adds a restriction on the momentum conjugate to the clock. Under that restriction, projecting the absolute geometric reading can leave the allowed states altogether. A separate test concerns a **material marker**. An arriving signal can score 65% at a fixed location while the original memory remains at chance. A permitted comparison does not supply the interaction needed to perform it.

The [ring model](../../processed/jt-memory/README.md) adds matter, uses a [dimensional reduction](https://arxiv.org/pdf/hep-th/9304068) and [shell matching equations](https://arxiv.org/pdf/0812.2297#page=6), and quantizes after solving the constraint on one radial branch. Two results have different starting conditions.

* **Transferring an old correlation.** A [calibrated recorder](../../processed/jt-capacity/gravity/Record.md) moves a joint sign into a stable local display. It retains the full 65% success probability for distinguishing a specified source from one dephased in the marker basis at equal odds. Ideal repeat readings agree even when the guess is wrong. Any process producing the same dephased state gives the same statistics.
* **Learning an independent bit.** For equal priors the [proposed optimum](../../processed/jt-capacity/gravity/Spectrum.md) is ½ + ½ Γ sin(min{B, π/2}). Γ measures how unevenly the old reader’s quantum states are populated in its eigenbasis. B bounds the phase separation available through gravity, measured as a half-angle. A completely mixed independent reader learns nothing. Far along the exterior branch, even a well-prepared reader has little phase left to use.

[Markham and colleagues, Theorem 4](https://arxiv.org/pdf/0711.4286#page=7) already give Γ as the maximum trace distance under unrestricted rotations. The upper bound with the angle correction is also a short deduction from [Massey, Stojanoff and Zárate, Theorem 3.1](https://arxiv.org/pdf/2012.08471#page=14). For a relative rotation with phases in [−B, B] and B ≤ π/2, subtracting cos B times the identity leaves operator norm at most sin B without changing its commutator with the state.

The distinctive claim is the gravitational phase limit together with a family of passive devices approaching it under additive material energies and the stated pressure restriction. The devices use a designed response to radius. A material path through spacetime and a choice of branch are already assumed.

## 4. Does damage to a clock prove that a record exists?

**No.** A clock can lose the same amount of interference in two setups, even though the material memory can tell the readings apart in only one of them. This is a useful control because both setups act identically on the clock, including on a clock initially correlated with a separate reference.

Here is a finite example from the clock-record study. Use a memory of two qubits in state $\tau=(I+rZ)/2\otimes I/2$ for $0<r<1$, initially independent of the clock. The labels zero and one control identity and the following unitary, respectively. $X$ flips a bit, $Z$ changes the sign of the one component, and $0\le v<1$.

$$
U_\theta=vI+i\sqrt{1-v^2}\,(\cos\theta\, Z+\sin\theta\, X)\otimes Z .
$$

The clock keeps its label probabilities. Its interference term gets the multiplier $\operatorname{Tr}(\tau U_\theta)=v$ at every angle, since the second memory bit has zero average sign. Yet the trace distance between the two memory states is $r\sqrt{1-v^2}|\sin\theta|$. To check it, split into the two equally weighted blocks of the last $Z$. In either block, the transition amplitude between the first bit's two basis states has magnitude $\sqrt{1-v^2}|\sin\theta|$. The maximally mixed part is unchanged and the pure part contributes $r$ times this magnitude.

Thus at angle zero the memory guesses the tick at chance. At a right angle it succeeds with probability $(1+r\sqrt{1-v^2})/2$ for equal priors. For example $v=0.6$ and $r=0.75$ give **50% versus 80%**. A reader with access to an additional purifying system is a different observer.

[Englert](https://doi.org/10.1103/PhysRevLett.77.2154) gives the familiar upper tradeoff. [Zwolak, Quan and Zurek](https://arxiv.org/abs/0911.4307) and [García-Pérez and colleagues](https://arxiv.org/abs/1907.12447) already separate decoherence from information accessible in the environment. The value of the example here is as a control for a specific onset rule. It is a written calculation.

A second caution concerns a four-reading calibration with conditional states $u,v,(u+v)/\sqrt 2,(u+iv)/\sqrt 2$ for orthogonal unit $u,v$. Their projectors span the Hermitian operators on the encoded qubit. If the entire exterior has the same reduced state on all four, the missing qubit information must be recoverable in the memory. The crucial precedents are the [four-state Gram matrix of Buscemi, Chiribella and D’Ariano](https://arxiv.org/pdf/quant-ph/0504195#page=3) and [Zhu’s no-hiding result for informationally complete sets, Theorem 1](https://arxiv.org/pdf/2010.07843#page=3). The exact implication follows from known results. How accurate and repeatable the readout can be while preserving a specified stationary sector is the more interesting question.

## What would change the assessment?

For the clock experiment, specify an operation an internal observer can actually perform while preserving the source seen by other labs. Predict a lasting report that cannot be reproduced by selecting an existing correlation. For gravity, retain both radial branches and test whether the signal survives when the observer cannot read the gravitational degrees of freedom. These are open tests.

This is a targeted comparison with primary papers and preprints. [Lean checks](lean.tsv) cover selected steps. The entropy argument, gravitational reduction and physical attainability still require mathematical and physical review. Priority remains uncertain.
