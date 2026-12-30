# Does the direction of time come out too, and how long can time last?

30 December 2026 · Research notes · Unreviewed, with Lean checks

**Earlier and later can be read from a universe that never changes, if it contains records. But the direction has limits. If the state has a finite length and the clock and the rest do not act on each other, everything comes back and nothing grows for ever. If they do act on each other, a direction can last for ever, but the later a moment is, the less weight it has in the end. The number of moments is limited by the entropy of the energies. A beginning without a direction of its own has two futures, one on each side. And many clocks can only show a common time if the entropy is below its largest value.**

- **What was open.** The [criterion for a crowd of clocks](../accord/README.md) says when a timeless universe has moments, a law and a common time. It does not give a direction, and it does not say how many moments there can be.
- **Direction.** It comes from records. It is a property of the state and not of the law.
- **No direction for ever.** A quantity that grows in every state does not exist if there are finitely many states. In an unchanging universe of two separate parts, nothing that they show together keeps growing.
- **Ways out.** A direction can last for ever if clock and rest act on each other. Then late moments have less and less weight. It can also last in a state of no finite length.
- **An outside time.** Whether the universe also changes in a time outside of it makes no difference to any comparison of things inside. If observers can do nothing else, no observation can decide it.

See [Limits](#limits). The whole answer is on the page [Does time emerge from quantum clocks?](../VERDICT.md)

Part of [Which part of a quantum clock fixes the history?](../README.md)

## The setting

The universe has a state $\Psi$ and an energy operator $H$. It never changes: $e^{-itH}\Psi=p_t\Psi$ with a number $p_t$. It contains moments, which are states $\Phi_k$ with $\Psi=\sum_k\Phi_k$ that can be told apart. A time in this sense is the row of these moments.

## The results

### Whether there is a direction

> **Records give earlier and later.** Let there be registers that are written one after the other: at the moment $k$ the records up to $k$ are there. Then the state $\Psi$ alone says which moment is earlier. Whenever the record $j$ is found, the record $i$ is found too, exactly if $i\le j$ ([Blank](Blank.lean) `before`). No clock is read, and no other order fits (`only`).

> **The law does not choose.** Almost every law of physics works the same way backwards. If a state never changes, its reverse does not change either, and it shows everything in the opposite order ([Janus](Janus.lean) `allowed`, `opposite`). So the direction can only come from the state.

> **Two directions from one beginning.** If the beginning is its own reverse, everything is the same at the time $t$ after it and at the time $t$ before it (`two_ways`). What grows after the beginning also grows before it, towards the past (`away`). Nothing grows all the way through (`neither`).

> **Records do not vanish by themselves.** A register that is written can have $d$ contents, a blank one has only one. Start with any of the contents of $k$ written registers. The chance that the law leads to only $l<k$ written ones is at most $d^{-(k-l)}$ on average, forwards and backwards ([Likely](Likely.lean) `records`). In general, the chance to get from $n$ states into $m$ states is at most $m/n$ on average (`both_ways`).

### Whether it can last

> **A quantity that always grows is a clock that never goes back**, and the other way round ([Growing](Growing.lean) `clock`, `always`). In a state that never changes it shows nothing (`still`).

> **With finitely many states there is none.** For any quantity, gains and losses over all states cancel exactly (`balance`). If it falls in no state, it does not change in any (`finite`).

> **In an unchanging universe nothing grows for ever.** Let the state have a finite length, and let the clock and the rest not act on each other. They may have infinitely many states and any energies. Then the two parts come back relative to each other, as close as one likes and as late as one likes ([Comeback](Comeback.lean) `narrow`, `again`). If anything that they show together never falls, it never changes (`no_lasting`).

> **If clock and rest act on each other, a direction can last, but it gets fainter.** In a state of finite length the weights of an endless row of moments go to zero ([Dimmer](Dimmer.lean) `fades`). So endlessly many moments with equal weight do not exist (`unequal`). With falling weights they do. There is an energy that ties each moment to the next one only, is never negative, and leaves one state unchanged. In this state the records grow without end (`possible`).

> **In a universe that does change, a direction can last for ever** if there are infinitely many states. For a movement along an endless line, the chance to be on the left half never falls, in no state, and in some states it grows from zero to one ([Unending](Unending.lean) `grows`, `really`).

### How many moments there are

> **At most as many as the entropy allows.** Let the state have the weights $P_e$ on energies $E_e$. Whatever the energies are and however long one waits, there are at most $1/\sum_eP_e^2$ moments that are completely different, and this is at most $e^S$ with the entropy $S=-\sum_eP_e\ln P_e$ of the weights ([Howmany](Howmany.lean) `most`, `entropy`). This also holds for infinitely many energies (`endless`).

> **No measurement gets around this.** If a measurement finds the right one of $K$ moments with a chance of at least $s$, then $K\le(\sum_e\sqrt{P_e})^2/s$ (`tell`, `told`).

> **There really are many.** If all energies are different, then for every $K$ there are $K$ times such that any two of the states have at most about $(K-1)\sum_eP_e^2$ in common, as a probability ([Manytimes](Manytimes.lean) `many`).

### What a time costs

> **Clocks that agree have a low entropy.** Take $N$ clocks with finitely many positions of the hands that average to zero, and anything else besides. Take any list of different states in which the pairs of clocks agree with at least $c$, with the same measure $c$ as in the criterion. Their number is at most the number of all states times $\frac8c\,e^{-Nc/8}$ ([Payment](Payment.lean) `pairs`). The entropy of a condition is the logarithm of the number of different states in it. So it is below the largest possible one by at least $\frac{Nc}8-\ln\frac8c$ if the clocks agree (`price`).

> **If the direction is given, the price is higher.** If the average hand has a length of at least $s$ in one given direction, the number of states falls by $e^{-Ns^2/2}$, and the entropy by $Ns^2/2$ ([Costly](Costly.lean) `few`, `price`).

> **Clocks do not come to agree by chance.** Let the universe start in any state of a complete list, each with the same chance. The chance that the law takes it to a place where the clocks agree with at least $c$ is at most $4e^{-Nc/4}$, forwards and backwards ([Payment](Payment.lean) `chance`).

### All at once, and the time outside

> **One small universe has everything.** It has $N$ clocks and $n+1$ registers that do not act on each other. Its one state never changes. The clocks agree perfectly, the moments follow each other by a law, and the state alone says which moment is earlier ([Toy](Toy.lean) `everything`). After the last moment comes the first, and all records but one are gone (`price`).

> **A time outside makes no difference.** A question inside compares things in the universe with each other, such as the hands of two clocks ([Redundant](Redundant.lean) `hands`). Suppose the universe does change in an outside time. Then universes that never change, with certain chances, give the same answer to every question inside, at every outside time (`same_answers`, `undecided`).

## Numbers

[check.py](check.py) repeats the finite statements in fractions, and [numerics.py](numerics.py) has examples with decimals.

The share of all places of $N$ hands with two positions in which the average hand is at least $s$ in a given direction:

| $N$ | $s$ | Share | Bound $e^{-Ns^2/2}$ |
|---|---|---|---|
| 10 | 0.5 | $5\cdot10^{-2}$ | $3\cdot10^{-1}$ |
| 100 | 0.2 | $3\cdot10^{-2}$ | $1\cdot10^{-1}$ |
| 100 | 0.5 | $3\cdot10^{-7}$ | $4\cdot10^{-6}$ |
| 1000 | 0.2 | $1\cdot10^{-10}$ | $2\cdot10^{-9}$ |
| 1000 | 0.5 | $7\cdot10^{-59}$ | $5\cdot10^{-55}$ |

A clock with six energies without a common rhythm comes back to within 0.7 percent after about 7600 of its units of time. For large systems this time is far longer than the age of our universe.

## What this says about time

The direction of time is not one more thing that has to be put in next to time. It can be in the same unchanging state. But it is there in another way than time itself. The order of the moments, with the law, belongs to every state in which the clocks agree. The direction needs records, and records need registers that are still blank. That is a state of low entropy, and the law gives no reason for it.

There is a link between the two. A common time already needs a low entropy (`price`). So a universe in full disorder has neither a common time nor a direction. The reverse does not follow: a low entropy does not make clocks agree. For our universe the price is small. A crowd of $10^{23}$ atoms with $c=0.25$ needs an entropy that is about $3\cdot10^{21}$ units below the largest one. The entropy of the early universe was lower than it could be by far more than this.

An endless time in which all moments count the same does not fit into a state of finite length. There the row of moments has an end, or closes on itself, or late moments weigh less and less. If our universe has an endless future in which every moment counts the same, its state has no finite length. The [models of the expanding universe](../questions/UNIVERSES.md) in this project are of this kind.

## Limits

- **`no_lasting` needs parts that do not act on each other.** `Dimmer` shows that this condition cannot be dropped. The energy in it is made for the purpose and is not one that is known from nature.
- **Very late is not soon.** Coming back takes extremely long for large systems. A direction for all practical purposes is not excluded, and `Likely` shows why it holds.
- **Records are put in.** `Blank` says what follows if registers are written in order. It does not derive that they are. If blank and written are exchanged everywhere, the order turns around. What makes them different is that a written register has many possible contents and a blank one has one.
- **A beginning that is its own reverse** is an assumption about the state. A state that is not its own reverse can have one direction only.
- **The bounds in `Likely` are averages** over the starting states. Single states can do otherwise. In `records` the blank registers and everything else that could take up the contents are not counted. If the contents go somewhere else, records can vanish.
- **`Costly` and `Payment` are about clocks whose hands have sharp positions** in one common list of states. This is the case for separate clocks. They speak about moments. In the unchanging state as a whole the average hand is zero, and only the agreement of the pairs is left.
- **`Manytimes` gives moments that differ in pairs.** That one measurement can tell all of them apart is not proved. The largest number for one measurement is in `told`.
- **`Redundant` has finitely many energies.** A question inside is defined as one that does not depend on the outside time. That observers can only ask such questions is an assumption. It is natural if they are part of the universe. The universe without change is then in one of several states, each with a certain chance.

## Prior work

| Source | What it has | Relation |
|---|---|---|
| Poincaré 1890; Bocchieri and Loinger 1957 | Finite systems come back. | `Comeback` uses the same argument. It is applied to a universe that never changes, and needs no sharp energies in the parts. |
| Unruh and Wald 1989; Hegerfeldt and Ruijsenaars 1980 | With an energy that has a floor, no quantity always grows. | The infinite relatives of `finite`. Named in [Stoica 2026](https://consensus.app/papers/details/w:254e77e9-ec43-474a-8006-1d2e07cd9506/?utm_source=claude_desktop), preprint. |
| [Strauss and others](https://consensus.app/papers/details/w:dd1b2520-a541-46f2-b85f-e2ccc85e117c/?utm_source=claude_desktop), [arXiv:0802.2448](https://arxiv.org/abs/0802.2448); [Strauss 2010](https://consensus.app/papers/details/w:23473dfd-e3c5-4309-bc7e-a275f6253da0/?utm_source=claude_desktop) | Quantities that always fall, for infinitely many states. | Near `Growing` and `Unending`. |
| Barbour, Koslowski and Mercati 2014, [arXiv:1409.0917](https://arxiv.org/abs/1409.0917) | Two directions of time from one middle point, for particles with gravity, without a special beginning. | `Janus` has the two directions for any quantum system, and needs a beginning that is its own reverse. |
| [Al-Khalili and Chen 2024](https://consensus.app/papers/details/w:2fe9c734-60a3-4875-b206-0eb1b17601be/?utm_source=claude_desktop) | The direction of time from little entanglement in the beginning. | The same view of where the direction comes from. |
| [Chataignier, Kiefer and Tyagi 2025](https://consensus.app/papers/details/w:61f23c1a-7224-4ca6-98bf-f949d9d15c89/?utm_source=claude_desktop) | Time and its direction in quantum cosmology. | A model of the universe. Here the statements hold for any system. |
| [Erker and others 2017](https://consensus.app/papers/details/w:e56a9eda-2ef8-45da-8673-706e62b91773/?utm_source=claude_desktop); [Milburn 2020](https://consensus.app/papers/details/w:bb62dee6-1ee1-485a-b4a5-471d3849f84b/?utm_source=claude_desktop); [Pearson and others 2021](https://consensus.app/papers/details/w:23675a52-dc1f-42a1-9bfb-0d6dc7f329fa/?utm_source=claude_desktop) | A clock that ticks must produce entropy. | Another price. There a single clock pays while it runs. In `Payment` the agreement of many clocks needs a low entropy at each moment. |
| [Do Carmo and Soares-Pinto 2021](https://consensus.app/papers/details/w:6fcd6a73-5d22-4c17-a69a-2a49e747c1e9/?utm_source=claude_desktop) | Shared asymmetry in the setting of Page and Wootters. | The resource behind the agreement of clocks. |
| Page and Wootters 1983; Bartlett, Rudolph and Spekkens 2007, [arXiv:quant-ph/0610030](https://arxiv.org/abs/quant-ph/0610030) | An unknown outside phase or time can be left out. | `Redundant` is this statement. |

The ingredients are known. The bound on the number of moments is a simple relative of the bounds on how much a state can tell. No paper was found that has the price of agreement in the form of `price` in `Payment`, or `no_lasting` for an unchanging universe without assumptions on the energies. The search cannot show that there is none. No priority is claimed.

## What Lean does not cover

- That records in nature are written in the way of `Blank`, and that the universe had a beginning of a certain kind.
- The numbers above, and what is said about our universe.
- The names: record, moment, beginning, time.

## Files

| File | Contents |
|---|---|
| [Growing.lean](Growing.lean), [Unending.lean](Unending.lean) | Quantities that always grow: none with finitely many states, an example with infinitely many. Six, seven audited declarations. |
| [Comeback.lean](Comeback.lean), [Dimmer.lean](Dimmer.lean) | An unchanging universe of two separate parts comes back. With parts that act on each other, an endless direction with falling weights. Five, nineteen. |
| [Howmany.lean](Howmany.lean), [Manytimes.lean](Manytimes.lean) | The largest number of moments, and that there are many. Seven, six. |
| [Janus.lean](Janus.lean) | A beginning has two directions. Six. |
| [Blank.lean](Blank.lean) | Earlier and later from records. Four. |
| [Payment.lean](Payment.lean), [Costly.lean](Costly.lean), [Likely.lean](Likely.lean) | The price of a common time in entropy, and what does not happen by chance. Six, six, five. |
| [Toy.lean](Toy.lean) | One small universe with everything. Sixteen. |
| [Redundant.lean](Redundant.lean) | An outside time makes no difference. Six. |
| [check.py](check.py), [numerics.py](numerics.py) | The same statements for examples, with fractions and with decimals. |
