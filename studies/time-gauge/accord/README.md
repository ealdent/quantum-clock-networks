# When does a crowd of quantum clocks have a time?

30 December 2026 · Research notes · Unreviewed, with Lean checks

**When pairs of clocks agree with each other, and only then. Take a universe that never changes as a whole and contains many clocks. If the pairs keep a fixed amount of agreement however many clocks there are, then the state of this universe is exactly a sum of moments. Schrödinger's equation leads from each moment to the next, and the clocks show which moment it is. If the pairs do not agree, nothing in the universe shows what the clocks show. Most states with a fixed energy are of the second kind.**

- **What was open.** The other studies show that a time can come out of a timeless state. They do not say which timeless states have one. Many of them also choose one thing as the clock by hand.
- **What is used.** The clocks and one state of the whole. No clock is singled out. For the main theorem the total energy is fixed and the hands of the clocks turn at one rate.
- **One time.** What the crowd shows is unique. Any two observers who look at enough clocks read the same time.
- **Not automatic.** A time is a kind of order among the clocks. Typical states and thermal equilibrium do not have it. An exchange of energy between the clocks brings it about at low energy.
- **Where the order can come from.** If the clocks were set alike once, the unchanging universes contained in that state have a time.
- **Uncertain weight.** If the weight of a clock is uncertain, the clocks share one time if the weight changes all of their rates by the same factor. Otherwise there is one time for each weight.
- **Gravity.** Clocks that act on each other only by their weight have no common time in a universe that is exactly unchanging, unless their places are special.

See [Limits](#limits).

Part of [Which part of a quantum clock fixes the history?](../README.md) The question about uncertain weights comes from [A quantum theory of gravitational waves that act on each other](../polarized/README.md)

## The setting

There are $N$ clocks. Each has a hand, which is an operator $a_i$ of size at most one. For a dial with angles it is $e^{i\theta}$. For an atom with two levels it is the step from the upper to the lower level. The state of the whole is $\Psi$. Let

$$M=\frac1N\sum_i a_i,\qquad c=\frac1{N^2}\sum_{i,j}\langle a_i\Psi,a_j\Psi\rangle=\|M\Psi\|^2 .$$

$M$ is the average hand, and $c$ is the average agreement of the pairs. It lies between 0 and 1. Clocks that know nothing of each other have $c\le1/N$.

An unchanging universe is a state with a fixed total energy, $e^{-itH}\Psi=p_t\Psi$ with a number $p_t$. All hands turn at the rate $\omega\ne0$ under $H$. The clocks may act on each other and on everything else in any way that leaves this true.

## The results

### Whether there is a time

> **Nothing agrees with the clocks better than they agree with each other.** Let $X$ be anything at all, inside the universe or outside it, of size at most one on $\Psi$. Its average agreement with the clocks is at most $\sqrt c$, and the average hand reaches this ([Accord](Accord.lean) `best`, `reached`, `needed`).

> **There is only one time.** Two things that both agree with the clocks almost as well as possible do almost the same to the state (`only`, `same`). If the clocks are divided into groups with times of their own, at most $1/\varepsilon$ different times have a strength of $\varepsilon$ or more (`few`). Two observers with $m$ clocks each read the same time, up to $\sqrt{2/m}$ (`observers`). Reading the average hand disturbs a single clock by at most $2/N$ (`quiet`).

> **From agreement to a time.** Let the universe be unchanging and let $c>(K-1)/N$. Then $\Psi$ is exactly $\frac1{\sqrt K}\sum_k\Phi_k$ with $K$ moments $\Phi_k$ that can be told apart perfectly. The total energy takes each moment to the next, so everything else changes by Schrödinger's equation. At the moment $\theta$ the average hand points at $\theta$, with a length of at least $(1-\frac1K)\sqrt{c-\frac{K-1}N}$ ([OneTime](OneTime.lean) `emerges`, `law`).

> **A clock alone shows nothing** (`alone`). If the clocks are alike, then in a crowd every single one shows the time (`each`).

> **The other direction.** If $\Psi$ is an equal sum of moments, if something else records which moment it is, and if the clocks point at the moment with length $s$, then $c\ge s^2$ (`otherwise`).

> **The criterion.** Take universes with more and more clocks. Something keeps showing what the clocks show if and only if $c$ stays above a fixed positive number. If the universes are unchanging, they then have as many moments as one likes ([Whether](Whether.lean) `criterion`, `time`).

> **Asking the time.** Ask one group of clocks. This is a measurement on that group only, and every answer has the same probability. After each answer another group that agrees with the first points at the answer ([Asked](Asked.lean) `legal`, `even`, `told`).

### Whether it comes by itself

> **Most states have no time.** Let every clock keep its own energy, whatever its rate depends on. Take any list of orthogonal states that spans all states with one total energy. Then $c$ is at most $1/N$ on average over the list, and at most a share $1/(\varepsilon N)$ of them has $c\ge\varepsilon$ ([Mostly](Mostly.lean) `average`, `mostly`).

> **Thermal equilibrium has no time.** There $c\le\dfrac1{N(e^{\beta\omega}-1)}$ ([Thermal](Thermal.lean) `none`).

> **An example with a time.** $N$ atoms share $n$ quanta, and all ways to share them have the same amplitude. Then $c=\dfrac{n(N-n+1)}{N^2}$. With half of the atoms in the upper level there are $K$ moments as soon as there are $4K$ atoms ([Dicke](Dicke.lean) `agree`, `half`). Almost all other states with the same energy have none (`rare`).

> **Exchange brings it about.** Let every clock pass its quantum to every other clock with strength $J/N$. The energy of this exchange is exactly $-JNc$. So a state with low energy must have a time, and does not need to be chosen specially ([Forced](Forced.lean) `price`, `agrees`, `time`).

> **A common beginning leaves a time.** Let $\Phi$ be a state in which the clocks agree with $c$, for instance because they have been set alike. Split $\Phi$ into its parts with fixed total energies. Each part is an unchanging universe, and $c$ is the average of the agreements in the parts ([Began](Began.lean) `average`). So there is a part with an agreement of at least $c$ (`inherits`), and with a chance of at least $c/2$ the energy is one with an agreement of at least $c/2$ (`often`). If every clock was set by itself with the average $\alpha$ of its hand, then $c\ge(1-\frac1N)|\alpha|^2$, and there are as many moments as one likes if there are enough clocks (`set`, `time`).

### Uncertain weight and gravity

> **One time or one for each weight.** Let the weight be uncertain and the total energy fixed. Two clocks agree at most with the probability that their rates are equal ([EachWeight](EachWeight.lean) `only_where`). If the weight changes all rates by the same factor, there is one time for all weights, and nothing in the universe shows that its pace is uncertain (`one_for_all`). If the ratio of the rates depends on the weight, there is one time for each weight (`within`).

> **A clock that is weighed drops out.** If something else has a record of the energy of a clock, the clock agrees with nothing that leaves the record alone ([Recorded](Recorded.lean) `weighed`). So if the waves record the weight of a heavy clock, this clock has no part in the common time.

> **Gravity takes the common time away.** A clock runs only if it is undecided which clock has the quantum. If a quantum moves from clock $j$ to clock $i$, the energy of gravity changes by $\sum_k(g_{jk}-g_{ik})$ over all other quanta $k$ ([Drifts](Drifts.lean) `move`). If this is never zero, no two clocks agree in an unchanging universe (`nothing`, `none`). If the total energy has the uncertainty $\kappa$ and the change is at least $\Delta$, the agreement is at most $2\kappa/\Delta$ (`price`).

> **Exchange brings it back.** Let gravity spread the energies of the ways to share $n$ quanta over a range $\sigma$. With exchange, the state with the lowest energy has $c\ge\dfrac{n(N-n+1)}{N^2}-\dfrac{\sigma}{JN}$ ([Locks](Locks.lean) `agrees`, `time`).

> **Small disturbances.** If the hands turn unevenly by $\varepsilon$ and the total energy is fixed up to $\eta$, the moments still follow each other, with an error of at most a fixed number times $\eta+K\varepsilon$ ([Roughly](Roughly.lean) `follows`).

## Numbers

[numerics.py](numerics.py) uses ten clocks with two levels and five quanta. [check.py](check.py) repeats the exact statements in fractions.

The state with equal amplitudes has $c=0.300$. It is a sum of three moments, with a hand of length 0.359. The theorem gives at least 0.211. If five of the clocks are asked, the other five point at the answer with length 0.267. Random states with the same energy have $c=0.049$ on average, and the bound is 0.100.

**Gravity.** The clocks are at random places. The more exactly the total energy is fixed, the less they agree:

| Uncertainty of the total energy | Agreement of different clocks |
|---|---|
| 2.815 | 0.250 |
| 1.271 | 0.214 |
| 0.477 | 0.105 |
| 0.149 | 0.035 |
| 0.052 | 0.016 |
| 0.001 | 0.000 |

**Exchange against gravity.** The first column is the strength $JN$ of the exchange over the spread $\sigma$ of the energies by gravity, and the second is $c$ in the state with the lowest energy:

| $JN/\sigma$ | 0 | 0.25 | 0.5 | 1 | 2 | 4 | 8 | 16 | 32 |
|---|---|---|---|---|---|---|---|---|---|
| $c$ | 0.050 | 0.056 | 0.063 | 0.086 | 0.159 | 0.260 | 0.293 | 0.299 | 0.300 |

**How large the effect of gravity is.** Two atoms one metre apart, each with a quantum of 2 eV, attract each other with an energy of $8.5\cdot10^{-82}$ J. A total energy that is fixed this exactly needs a universe that stays the same for about $10^{47}$ seconds. The age of our universe is $4\cdot10^{17}$ seconds. So this is a matter of principle and not of practice.

## What this says about time

The clock need not be chosen. Which quantity shows the time was one of the steps that the [main page](../README.md) lists as not settled. In a crowd of clocks the state answers it: the time is what most clocks agree on, there is only one, and it exists if and only if they agree.

The answer to "does time emerge from quantum clocks" is then neither yes nor no for all states. That the universe is unchanging and contains clocks is not enough. The clocks must also be in order with each other. This order is of the same kind as the order in a laser or a superfluid, and what is known about such order can be used for time. It appears at low energy if the clocks exchange quanta strongly enough. It is absent in thermal equilibrium with clocks that run evenly.

Why should our universe have this order, if most states do not? Such a state and a beginning in which the clocks were set alike contain each other. The state is a sum of moments, and in each of them the clocks point the same way (`emerges`). In the other direction, if one starts with such a beginning and keeps only what has a fixed energy, so that no time is left as a parameter, the agreement of the clocks is still there (`inherits`). So the question why there is time becomes the question why the clocks had a common beginning. That the early universe was in a very special state is known from cosmology for another reason, the direction of time. A common time needs a low entropy as well ([Payment](../direction/Payment.lean) `price`). Whether both have the same cause is open.

With gravity alone, a common time and a universe that never changes at all exclude each other. Either the clocks also exchange energy, or the energy of the universe is not exactly fixed, or something tells how long ago the clocks were set. The size of an expanding universe can do the last. The studies that use the size as the clock are of this kind.

## Limits

- **The agreement is an average over all pairs.** If there are two groups that are in step within themselves and not with each other, then $c$ is about one half. The average hand then has a time, and each group follows it only in part. All clocks follow it equally well if all pairs agree equally well (`observers`), or if the clocks are alike (`each`). In general at most $1/\varepsilon$ groups can have times of their own (`few`).
- **Quantum mechanics is put in.** The state, the operators for the hands and the total energy are given. What comes out is the time, the moments and Schrödinger's equation between them.
- **One rate.** The hands must turn at one rate $\omega$. For clocks with a fixed ratio of rates, suitable hands must be chosen, for instance a higher harmonic of the slower clock. The zero points of the hands must be chosen too.
- **The time is periodic**, with the period $2\pi/\omega$. A longer time needs slower clocks as well.
- **The theorem on agreement and the theorem on exchange do not fully fit together.** For clocks with two levels, the exchange itself makes the rate depend on how many quanta there are. In `Locks` the moments follow each other exactly if quanta are counted, and by the total energy only approximately and for a limited time, by `Roughly`.
- **Every clock exchanges with every other.** Real atoms exchange light with a strength that falls with the distance. Whether the order survives then in three dimensions is known for some models of magnets. It is not proved here.
- **Two levels are a weak clock.** Such clocks have $c$ of at most about one quarter.
- **"Special places"** are those where the attraction of all other quanta is exactly the same at two clocks. For eight clocks at sample places there was no such case.
- **No agreement in an unchanging universe** means on average over its whole history. If something tells how long ago the clocks were set, they can agree given this.
- **A common beginning is put in** in `Began`. It has finitely many energies there. That something sets the clocks alike is not derived.
- **No direction of time.** The moments are in a circle and are all present in the state together. Nothing here says which way is later. The page on the [direction of time](../direction/README.md) takes this up.
- **Gravity is Newton's attraction between energies** in `Drifts` and `Locks`, and any energy that depends on where the quanta are. It is not a quantum theory of general relativity.

## Prior work

| Source | What it has | Relation |
|---|---|---|
| Page and Wootters 1983 | A clock and a system in an unchanging state. | The starting point. One clock is chosen, and the state is chosen so that it works. |
| Penrose and Onsager 1956; Dicke 1954 | Order in a superfluid as agreement of pairs. States of atoms with shared quanta. | The quantity $c$ and the example. |
| Watanabe and Oshikawa 2015, [arXiv:1410.2143](https://arxiv.org/abs/1410.2143); Bruno 2013; [Moriya 2023](https://consensus.app/papers/details/w:cfb09cf4-a2da-4ea2-858e-794adfc6ed66/?utm_source=claude_desktop) | Matter in equilibrium does not change periodically. | The same conclusion as `Thermal`, for other quantities and much more general energies. |
| Khemani, Moessner and Sondhi 2019, [arXiv:1910.10745](https://arxiv.org/abs/1910.10745), preprint | Review of matter that orders in time. | Such order needs a time from outside. Here it supplies the time. |
| Li and others 2026, [arXiv:2601.20186](https://arxiv.org/abs/2601.20186), preprint | Order in time can be recognized from pairs. | Near `criterion`. It has a time from outside. |
| [Favalli and Smerzi 2022](https://consensus.app/papers/details/w:17450d69-32e9-4b22-b9d5-d38e537565da/?utm_source=claude_desktop) | Almost every state of a large environment gives a small system a time. | Looks opposed to `mostly`, and is not. There the whole environment is one clock and no two clocks have to agree. |
| Castro-Ruiz, Giacomini and Brukner 2017, [arXiv:1507.01955](https://arxiv.org/abs/1507.01955) | Clocks that attract each other disturb each other's rates. | The effect used in `Drifts`, with a time from outside. |
| [Rijavec 2023](https://consensus.app/papers/details/w:15c81bca-b7c5-4072-ad86-faad638f1cea/?utm_source=claude_desktop); [Kuypers and Rijavec 2025](https://consensus.app/papers/details/w:473e04c5-7a09-412c-9f27-e996470ab9ad/?utm_source=claude_desktop); [Mendes and Soares-Pinto 2019](https://consensus.app/papers/details/w:3b2cf9ef-6f32-4dbe-bdf4-03c9e082df6b/?utm_source=claude_desktop) | How a clock in an unchanging universe is read, and time from coherence inside it. | One clock and a rest. |
| [Novickis 2026](https://consensus.app/papers/details/w:0b49eb93-2715-4ca9-b80f-121fe3c403be/?utm_source=claude_desktop), preprint | By its summary, the quality of a relational clock follows the order in a magnet. | Seems near to `price` in `Forced`. The text could not be read here. |

The ingredients are known: the inequality of Cauchy and Schwarz, order as agreement of pairs, and the absence of such order in equilibrium. No paper was found that states when a crowd of clocks in an unchanging universe has a time, with both directions. The search cannot show that there is none. No priority is claimed.

## What Lean does not cover

- That real clocks have hands of this kind, and that gravity gives the energy in `Drifts`.
- That the places of real clocks are not special.
- The numbers above.
- The names: clock, time, weight, gravity.

## Files

| File | Contents |
|---|---|
| [Accord.lean](Accord.lean) | Agreement of pairs, the one time they show, and how many there can be. Imports Mathlib only. Eighteen audited declarations. |
| [Instants.lean](Instants.lean), [OneTime.lean](OneTime.lean) | From one state without change to moments, and the theorem for clocks. Seventeen, twelve. |
| [Whether.lean](Whether.lean) | The criterion for more and more clocks. Two. |
| [Asked.lean](Asked.lean) | Asking some of the clocks. Seven. |
| [Mostly.lean](Mostly.lean), [Thermal.lean](Thermal.lean) | Typical states and equilibrium. Four, three. |
| [Dicke.lean](Dicke.lean), [Forced.lean](Forced.lean) | The example, and exchange. Fifteen, three. |
| [Began.lean](Began.lean) | What a common beginning leaves behind. Thirteen. |
| [EachWeight.lean](EachWeight.lean), [Recorded.lean](Recorded.lean) | Uncertain weight, and a clock that is weighed. Ten, four. |
| [Drifts.lean](Drifts.lean), [Locks.lean](Locks.lean), [Roughly.lean](Roughly.lean) | Gravity, exchange against gravity, and small disturbances. Ten, six, four. |
| [check.py](check.py) | The example, the energy of a move and clocks that are set alike, in exact arithmetic. |
| [numerics.py](numerics.py) | The numbers above. |
