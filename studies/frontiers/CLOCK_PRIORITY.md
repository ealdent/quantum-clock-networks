# Can reading a quantum clock create time?

**The strongest evidence here concerns what a reading lets us infer.** In one stationary model, uncovering one bit makes a unique order visible. The same model reproduces the evidence without anything writing successive entries in a log. This rules out a proposed way of proving that measurement creates time. It leaves the underlying question open.

Three questions help separate the results. Can a reading reveal an order? Can the records rule out every other order? Can the apparatus itself put new information into a lasting memory?

[Start with the reversible record experiment](REVIEW.md) for the most direct test of a proposed change at measurement. This comparison covers three complementary approaches.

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

## What would change the assessment?

For the clock experiment, specify an operation an internal observer can actually perform while preserving the source seen by other labs. Predict a lasting report that cannot be reproduced by selecting an existing correlation. For gravity, retain both radial branches and test whether the signal survives when the observer cannot read the gravitational degrees of freedom. These are open tests.

This is a targeted comparison with primary papers and preprints. [Lean checks](lean.tsv) cover selected steps. The entropy argument, gravitational reduction and physical attainability still require mathematical and physical review. Priority remains uncertain.
