# Does a black hole bring its own time?

30 December 2026 · Research notes · Unreviewed, with Lean checks

**A black hole with two sides does. Its state does not change if time runs forwards on one side and backwards on the other, and it still contains a row of moments with a law. The state itself supplies the energy that drives them, and three natural demands leave no other. This own time is the time of the outside, multiplied by the temperature. The number of completely different moments is finite, and it is at most the exponential of the entropy. One side alone does not show this time. A black hole with one side, which is what a star leaves behind, contains a time together with its radiation, as long as it has more states than the radiation. After that the own time of the radiation runs backwards.**

- **What is used for two sides.** That a black hole has a finite number of states with different energies, and that the two sides are joined in the state that belongs to its temperature. Both are widely held and not proved for real black holes.
- **What is used for one side.** That hole and radiation have one state with one total energy, that the number of states of the hole is the exponential of its entropy, and that all states with the right energy have the same chance.
- **More general.** The own time belongs to every pair of parts that are entangled, whether they have to do with gravity or not. It stands still only if all weights are equal.
- **Smooth spacetime.** If one treats spacetime as smooth, there are as many moments as one likes. The limit comes from the finite number of states.

See [Limits](#limits). The whole answer is on the page [Does time emerge from quantum clocks?](../VERDICT.md)

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The setting

A pair of parts has a state $\Psi=\sum_k\sqrt{p_k}\,|k\rangle|k\rangle$. Every state of two parts can be written in this form. The numbers $p_k$ are the weights, and they add up to one.

The black hole has two outsides, a left and a right one, which are joined behind the horizon. Each side has the energies $E_k$. The state is a pair with the weights $p_k=e^{-\beta E_k}/Z(\beta)$, where $1/\beta$ is the temperature and $Z(\beta)=\sum_ke^{-\beta E_k}$. This is the usual state of a black hole with two sides (Israel 1976, Maldacena 2003).

## The results

### Every pair brings a time along

> **No energy is put in.** Let the left part move with the energy $-\ln p_k$ and the right part with the opposite one. Then the pair does not change ([Ownclock](Ownclock.lean) `unchanging`). So every state of two parts is an unchanging universe for an energy that it brings along.

> **When something moves.** The left part really moves relative to the right one exactly if the weights are not all equal (`moves`). The speed is the spread of the logarithms of the weights: after the time $t$, the state still has at least $1-\frac{t^2}2\sum_kp_k(\ln p_k-m)^2$ in common with itself (`pace`).

> **Any other time must respect the weights.** Let the two parts move in any way that leaves the pair unchanged. Then the movement of the left part never connects states with different weights (`respects`). So many energies are possible for one state: each state $k$ of the left part may have any energy, if the right part has the opposite one (`others`). If all weights are equal, every movement at all can be undone by the other part (`open_`). Such a state prefers no movement.

> **There is only one natural rule.** Suppose a rule turns the weight of a state into an energy. A smaller weight never gets a lower energy, and the energies of independent parts add up. Then the energy is $-T\ln p$ with one number $T\ge0$ ([Rulebook](Rulebook.lean) `only`). If $T>0$, the weights are those of heat at the temperature $T$ (`heat`).

### The black hole

> **It never changes as a whole.** If time runs forwards on the left and backwards on the right, the state stays exactly the same ([Twins](Twins.lean) `unchanging`).

> **Its own time is the time of the outside.** The movement that the pair brings along is the one by the energies $E_k$, up to a number. The own time is the outside time divided by $\beta$ (`own_time`).

> **It has many moments.** Two moments at a distance $t$ have $|Z(\beta+it)/Z(\beta)|^2$ in common (`overlap`). If all energies are different, then for every $K$ there are $K$ moments of which any two have at most about $(K-1)Z(2\beta)/Z(\beta)^2$ in common (`has`).

> **But not endlessly many.** There are at most $Z(\beta)^2/Z(2\beta)$ moments that are completely different (`moments`). No measurement on both sides finds the right one of more than $\dfrac{Z(\beta/2)^2}{s\,Z(\beta)}$ moments with a chance of at least $s$ (`told`). These numbers are exponentials of entropies of the black hole.

> **One side alone does not show this time.** Every question about one side has the same answer at every moment (`one_side`). This time is in the relation of the two sides. Clocks inside one side could still have a time among themselves, but in thermal equilibrium a crowd of them has none ([Thermal](../accord/Thermal.lean) `none`).

> **It has a middle and two directions.** Every question about both sides that has real numbers in the states of sharp energy has the same answer at the time $t$ before the middle and at the time $t$ after it (`mirror`). In the literature the inside of the black hole grows in both directions from the middle.

### Smooth spacetime

> **As many moments as one likes.** For the simplest theory of gravity, with two dimensions, the literature has $Z(\beta)=C\beta^{-3/2}e^{a/\beta}$ if spacetime is treated as smooth. Then what two moments have in common goes to zero with their distance ([Disk](Disk.lean) `is_common`, `fades`). So there is an endless row of moments (`unlimited`).

### Black holes with one side

A real black hole has one outside. It is a pair together with what it has radiated. The energy of the hole and the energy of the radiation add up to one fixed total energy $M$.

> **The pair never changes as a whole, and it contains a time.** This needs only the fixed total energy ([Shell](Shell.lean) `rest`). The radiation moves relative to the hole exactly if two different energies of the radiation occur in the state (`still`). The radiation alone shows nothing of it (`blind`).

> **The own time of the radiation is the outside time multiplied by Hawking's temperature.** Let all pairs of states with the total energy $M$ have the same chance, with any signs. For almost all choices of the signs the own movement of the radiation is the outside time multiplied by $1/(8\pi GM)$, with an error that is computed ([Radiates](Radiates.lean) `hole`). It is small as long as the hole has more states than the radiation, and the radiation has little energy compared with $M$. The two sides are not needed for this, and that the radiation is in the state of a temperature is not assumed. It comes out.

> **The temperature is the one at each stage.** The own time compares two energies of the radiation at the temperature that the hole has in between (`stage`). A black hole is never exactly in the state of one temperature (`never`).

> **After half of the entropy is gone the own time runs backwards.** Once the radiation has more states than the hole, a higher energy of the radiation means a lower own energy ([Halfway](Halfway.lean) `whole`, `turned`). When the hole is gone, there is no time between the two parts any more (`gone`). A time must then be looked for inside the radiation.

> **The quanta that come out are records in an order.** An unchanging state can contain the whole evaporation, and the quanta outside say which stage is earlier ([Outflow](Outflow.lean) `row`). Their number is of the order of the entropy that is lost (`records`). The own time that passes during the evaporation is the entropy that the hole loses, times a constant (`clock`, `life`).

> **For a hole that radiates into empty space there is a correction.** The barrier around the hole holds back part of the radiation. The own energy of a quantum is then its energy divided by the temperature plus a term between zero and $-\ln\Gamma$, where $\Gamma$ is the chance to get out (`barrier`).

[Worked](Worked.lean) has one example that meets all conditions at once. In it the turn comes when 29 percent of the energy has been radiated (`evaporation`).

> **The own time of any pair is stable.** If the weights of a state are close to known ones, its own movement is close to the known one, with an exact bound ([Nearly](Nearly.lean) `nearly`).

## Numbers

[numerics.py](numerics.py) has a model of a black hole with 1500 energies. They are the energies of a random matrix, stretched to the density of the smooth formula with $a=2$. The temperature is $1/2$.

- At early times the sum over the energies follows the smooth formula, within 0.04.
- At late times the smooth formula falls below $10^{-10}$. The sum over the energies stays at 0.028 on average, and $Z(2\beta)/Z(\beta)^2$ is 0.027. So at most 37 moments are completely different.
- No measurement can tell more than 329 moments apart.

The unit of the own time is $\hbar/k_BT$. For a black hole with the mass of the sun this is about $1.2\cdot10^{-4}$ seconds.

## What this says about time

In the other studies the energy operator is given, and the time comes out. Here the state gives the energy as well. That a state brings a movement along has been known for a long time, and Connes and Rovelli proposed in 1994 that this movement is time. Two things are added here. The first is a reason for the rule: it is the only one that depends on the weight alone, is never lower for a smaller weight, and adds up for independent parts. The second is what the movement is good for in an unchanging universe: whether there are moments that can be told apart, and how many.

This fits with the [criterion for clocks](../accord/README.md), which says that a crowd of clocks in thermal equilibrium has no common time. One side of the black hole is in thermal equilibrium. The time is in the agreement of the two sides. A state with equal weights, which is the limit of infinite temperature, gives no energy and no time of its own. Then an energy must be put in again.

For the question whether time emerges from black holes this means: from a black hole with two sides, as the literature describes it, it does, by the same mathematics as from a pair of clocks. Gravity enters in one place only, the energies. That a quantum black hole has finitely many moments and a smooth one has endlessly many shows what the emergence costs.

## Limits

- **The state of the two sides is taken from the literature.** So are the finite number of energies and the smooth formula. For black holes in our universe none of this is proved.
- **The two sides are given.** What divides the universe into two parts is not derived here.
- **Equal chances.** The results on one side take all states with the right energy as equally likely. This describes a hole that is in balance with its radiation. That a hole which a star leaves behind gets there is not shown. For a hole that radiates into empty space the state is a different one (`barrier`).
- **Almost all signs.** What is shown for almost all states is shown for almost all signs of the amplitudes, with given sizes. Other random states are not covered.
- **The rule $-T\ln p$ with $T>0$** gives an energy that grows with the physical energy only for the part with fewer states. For the larger part it falls.
- **Order and law.** The stages of the evaporation in `row` have an order, but the law that is used there does not lead from one to the next. The moments of the outside time follow a law, but nothing there says which is earlier.
- **The temperature** remains as one free number. It is the unit of time.
- **`has` needs energies that are all different.** Without a symmetry this is expected.
- **Finitely many states on each side.** For infinitely many the own movement still exists for ordinary matrices. In field theory, with the smooth horizon, more care is needed (Tomita and Takesaki).

## Prior work

| Source | What it has | Relation |
|---|---|---|
| Connes and Rovelli 1994, [arXiv:gr-qc/9406019](https://arxiv.org/abs/gr-qc/9406019) | Time as the movement that a state brings along. | The movement of `Ownclock`. |
| [Chua 2025](https://consensus.app/papers/details/w:838d1f57-2da7-4116-b147-aaef5a9403a5/?utm_source=claude_desktop) | The proposal may already use time where it speaks of equilibrium. | `unchanging` and `only` do not use equilibrium. They use weights and independent parts. |
| [Frembs 2023](https://consensus.app/papers/details/w:4e3108fe-fc04-44a4-bafa-1371e21aaa2c/?utm_source=claude_desktop); [Kishore K 2026](https://consensus.app/papers/details/w:3cb53b41-57af-40c6-ba97-3c4611e945fd/?utm_source=claude_desktop), preprint | What the movement says about entangled pairs, and an argument that it cannot be avoided. | Near `respects`. |
| [Sorce 2023](https://consensus.app/papers/details/w:198a5e81-8a61-4a74-b53b-cd19cf3eafe9/?utm_source=claude_desktop) | An introduction to this movement in field theory. | The infinite case. |
| Israel 1976; Maldacena 2003, [arXiv:hep-th/0106112](https://arxiv.org/abs/hep-th/0106112) | The state of the two sides. Late times show the finite number of states. | The setting of `Twins`. |
| [Miyaji 2025](https://consensus.app/papers/details/w:082aa279-ee55-42b5-9692-32ad6aef91da/?utm_source=claude_desktop); [Miyaji, Ruan and others 2025](https://consensus.app/papers/details/w:e1088711-dd05-4646-bba8-9d07402350e6/?utm_source=claude_desktop) | The time shift between the sides has a discrete and finite set of values in the simplest theory of gravity. Growing and shrinking holes are equally likely at late times. | The nearest work. It counts the states in the gravitational theory. `moments` and `told` give the bound for every pair, without gravity. |
| [Balasubramanian and others 2024](https://consensus.app/papers/details/w:19063fd1-b026-42a2-b7d3-c5df0f181bc8/?utm_source=claude_desktop) | The finite number of inner states counted in gravity. | Supports the finite number of energies. |
| [Leutheusser and Liu 2023](https://consensus.app/papers/details/w:140d2c59-614e-4953-a009-b9230b6e21ff/?utm_source=claude_desktop) | A sharp horizon and a time inside appear only for infinitely many degrees of freedom. | The same difference as between `moments` and `unlimited`. |
| [Del Campo and others 2017](https://consensus.app/papers/details/w:d2f7ab1f-c50f-464c-89e6-a89a6526fb20/?utm_source=claude_desktop) | $Z(\beta+it)/Z(\beta)$ as the overlap of the moving pair. | The formula of `overlap`. |
| Page 1993; [Page 2013](https://arxiv.org/abs/1301.4995) | How much of the entropy is in the radiation, and the turn after half of it. | `Halfway` has the same turn for the own time. |
| Goldstein, Lebowitz, Tumulka and Zanghì 2006; Popescu, Short and Winter 2006 | A small part of a typical state looks like heat. | The idea behind `Radiates`. |
| Parikh and Wilczek 2000, [arXiv:hep-th/9907001](https://arxiv.org/abs/hep-th/9907001) | The chance of a quantum follows the change of the entropy. | `chain`. |
| Wald 1975, Hawking 1976 | The chances of the quanta with a barrier. | The input of `barrier`. |
| Zurek 1982; Bekenstein and Mayo 2001 | The entropy that a hole loses and gives off. | Near `clock`. |

The parts are known. No paper was found that puts them together as a statement on when a pair has a time of its own and how many moments a measurement can find. The search cannot show that there is none. No priority is claimed.

## What Lean does not cover

- That black holes have these states and energies, and the smooth formula.
- That every state of two parts can be written with weights $p_k$ on both sides at once. This is a textbook theorem (Schmidt). `Nearly` has the part that is used for one side.
- The numbers above.
- The names: black hole, side, temperature, time.

## Files

| File | Contents |
|---|---|
| [Ownclock.lean](Ownclock.lean) | The movement that every pair brings along, when it moves, and what other movements must respect. Twelve audited declarations. |
| [Rulebook.lean](Rulebook.lean) | The only rule from weights to energies. Two. |
| [Twins.lean](Twins.lean) | The black hole with two sides. Eleven. |
| [Disk.lean](Disk.lean) | The smooth formula. Four. |
| [Nearly.lean](Nearly.lean) | The own time of a pair is stable. Thirteen. |
| [Shell.lean](Shell.lean) | A pair with one total energy: when it has a time and how fine. Nine. |
| [Radiates.lean](Radiates.lean) | A hole and its radiation, with the hole larger. Twenty-two. |
| [Halfway.lean](Halfway.lean) | The whole evaporation, and the turn. Nine. |
| [Outflow.lean](Outflow.lean) | Quanta as records, the life of the hole in its own time, the barrier. Eleven. |
| [Worked.lean](Worked.lean) | An example that meets all conditions. Eleven. |
| [check.py](check.py), [numerics.py](numerics.py) | Examples with fractions, and the model with random energies. |
