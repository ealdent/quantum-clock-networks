# Where do the clocks come from?

31 December 2026 · Research notes · Unreviewed, with Lean checks

**From an ordinary quantum field, such as light. The study [Does this hold for our universe?](../ours/README.md) shows that a state that never changes is a mixture of histories, if there are clocks in it that the law turns at the same rate. There the clocks are given. Here they are made from the field.**

- **The waves of light are clocks.** Any exchange of quanta that changes the energy of the field is the hand of a clock.
- **The light moves.** Take a state of light in a room of any shape that never changes, with enough quanta in it. It is a mixture of histories. In each of them the light has nearly a sharp value at every place and time, and these values follow the classical wave equation.
- **Counters see it.** Whoever only counts quanta, at any places and times, finds what a randomly chosen moving wave would give. One count tells where the next ones are likely.
- **This is the usual case.** If the energy is large, nearly all states that never change are of this kind.

So time and movement need not be put into the state. They are in nearly every state of enough light, although the state as a whole never changes. What this does not explain is order. In nearly all of these states the waves are random, as in the light of a glowing body, and things that are not compared with the light hardly change with its time.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## What is proven

The field is in a box, so its waves can be counted. A pattern says how many quanta are in each wave. The rest of the universe can be anything with any law, as long as it does not act on the waves that are used.

> **An exchange of quanta is the hand of a clock.** Take the quanta $q$ out of the field and put the quanta $p$ into it. The law turns this operation evenly, at the rate that belongs to the change of the energy ([Waveclocks](Waveclocks.lean) `swap_ticks`). Two exchanges with the same change of the energy and with no wave in common are two clocks with one rate (`clocks`). The simplest pair are two waves of one frequency (`pair`), for example the two polarisations of one wave of light. One quantum that goes from one wave to another one with nearly the same frequency gives a slow hand (`beat`).

> **An unchanging state with enough quanta is a mixture of histories.** Let the state never change, and let the chance that there are too few quanta be at most $x^4$. Here enough means that the two clocks can be compared $5K^2/x^3+K$ times. Then the state is a mixture of histories with $K$ moments. They follow the law, and in each of them both hands show the same time. The errors are at most $5/\sqrt K$ for the clocks and $11\,x$ for everything else (`light`).

### All waves go on together

Two waves give two clocks. But all waves can be used at once, in a room of any shape. Their frequencies can be anything. Ask each wave for its position.

> **Every unchanging state with enough light is a mixture of moving waves.** Let the state never change, and let $n$ waves have at least $4n/x^3$ quanta each, except with a chance of at most $x^2$. Then the state is a mixture of finitely many histories. Each of them follows the law, for ever. In each of them every one of these waves is at every time where a wave of its frequency has to be, up to $x$. At every time the mixture shows what the unchanging state shows, up to $2x$, for everything that does not disturb the hands of these waves ([Anyroom](Anyroom.lean) `any_room`).

> **These are classical waves.** In each history the field has nearly a sharp value at every place and time (`sharp`). The values follow the equation of the room, for light the wave equation (`follows`). The same holds for sound, for weak gravitational waves in a box and for every other field without interaction, with its own equation.

The rest of the universe can be anything with any law, and it is part of the histories.

> **What counters find.** A counter takes one quantum out of the field and cannot tell from which wave it comes. Take any list of at most $N$ counts, at any places and times. The chance of all these counts together is the average over the classical waves of the mixture: the product of the squared values of the wave at these places and times. The error is at most $(2N+3)\,x$ in units of the largest possible value (`counters`).

So two counts in a state that never changes are connected in the way in which a moving wave connects them. This has been seen: Hanbury Brown and Twiss found in 1956 that the quanta of steady light do not arrive independently of each other.

A small calculation shows it for a square room with 1600 standing waves ([numerics.py](numerics.py)). The side of the room has the length $\pi$, in units in which light goes the distance 1 in the time 1. All waves have the same number of quanta, so the state never changes and no time is special in it. A counter in the middle finds a quantum. Then a second count is most likely on a circle around the first one, and this circle grows with the speed of light. After the times 0.3, 0.6, 0.9 and 1.2 its radius is 0.24, 0.58, 0.88 and 1.18. The effect is small here, between 1 and 6 percent, because so many waves take part.

### The comparison leaves an unchanging state

In the section above every wave is asked for its position. One can ask for less, and only compare the waves with each other. Then the state still never changes after the question. This works for waves whose frequencies are whole multiples of one frequency, as for light between two mirrors or in a ring.

> **All waves show one time.** Let the state never change, and let there be enough quanta in each of the waves, except with a chance of at most $x^4$. Then it is a mixture of histories that follow the law. In each history every wave is at every time where a wave of its frequency has to be, up to $5m/\sqrt K$ for a wave with $m$ times the lowest frequency ([Travels](Travels.lean) `together`).

> **So the light has a shape, and the shape moves.** Look at the field in a ring. At the time $t$ its mean at the place $y$ is $f(y+\omega t)$, with a function $f$ that belongs to the history. The number $f(y)$ is a sum of waves, and the strength of each wave in it does not depend on the history (`moves`). Between two mirrors the light runs in both directions.

For somebody who knows only the lowest wave this movement is hidden. In most of these states the mean of the field is nearly zero at every place, whatever time the lowest wave shows, as long as the waves are not compared.

The same script shows this for three waves. They have the frequencies 1, 2 and 3 and share 120 quanta of energy. The state is a sum of all 1261 patterns with this energy, with random weights. Asked for the time, the lowest wave finds a mean field of at most 0.02 at every place. After the comparison the field has a crest of the height 0.76. It is at the place 0.91 at first, at 2.40 when the lowest wave shows the time 1.5, and at 3.90 when it shows 3.0.

### How common are such states?

A state of a universe that never changes has one energy. Take all states of length one with the energy $E$. There is exactly one average over them that prefers none, so one can ask for the share of them that have some property. It does not matter with which state one starts ([Frequent](Frequent.lean) `share_any`).

> **Clocks are common.** Take two exchanges of quanta as above, and let $\Delta$ be the energy that has to be there to compare them often enough. Let $D(E)$ be the number of independent states with the energy $E$. Then the share of the states with the energy $E$ that are not mixtures of histories in the sense above is at most ([Frequent](Frequent.lean) `common`)
>
> $$\frac1{x^4}\left(1-\frac{D(E-\Delta)}{D(E)}\right).$$
>
> Nothing else is asked of the universe. So if there are nearly as many states with a little less energy, then nearly every state that never changes contains the clocks.

The logarithm of the number of states is the entropy. For a universe with many parts the quotient is about $e^{-\Delta/kT}$, where $T$ is its temperature. So the clocks are common if the energy that they need is small compared with $kT$. They are found at most energies whenever the entropy grows more slowly than the energy: in steps of $\Delta$, the losses $1-D(E-\Delta)/D(E)$ of all steps together are at most the entropy at the end (`most`).

> **Light between two mirrors is full of clocks.** The frequencies are whole multiples of the lowest one, up to a highest frequency, and there is nothing else in the universe. The two clocks are the two polarisations of the lowest wave. If the energy goes up, the share of the states that do not contain these clocks goes to zero, with a bound that is computed ([Overtones](Overtones.lean) `light`).

> **Light moves in nearly every state that never changes.** Take a room of any shape with finitely many waves, and nothing else. Take all energies up to $E$, each with the number of its states as its weight. The average share of the states that are not mixtures of moving waves is at most
>
> $$\frac{L\,2^{d+1}F}{E\,x^2}.$$
>
> Here $d$ is the number of waves, $L$ the number of quanta that each of the used waves needs, and $F$ the sum of their frequencies. So the share goes to zero if the energy goes up ([Anyroom](Anyroom.lean) `nearly_every`). For light between two mirrors it goes to zero for every single energy ([Travels](Travels.lean) `mirrors`).

A count shows how large the share is ([numerics.py](numerics.py)). With 40 waves, up to 20 times the lowest frequency, and an energy of 20000 quanta of the lowest wave, 1.9 % of the patterns have fewer than 10 quanta in one of the lowest waves, and 18 % have fewer than 100. The proven bound is about twenty times larger than the count for small numbers.

### A counter sets two waves together

In [the study before](../ours/README.md), the comparison of two clocks was a question that one can ask, and nothing was said about how. For two waves it can be done by counting quanta. Let two waves of one frequency meet at a half mirror, with a delay that is set to one of three or more values by chance. Count $r$ quanta behind the mirror. Nobody can tell from which wave a quantum came.

> **Counting makes two clocks agree.** Let each wave have more than $r$ quanta. After $r$ counts the hand of the second wave does what the hand of the first one does, times a number $u$ that the counts tell. The mean square of the difference, over all possible lists of counts, is exactly $3/r$ ([Counted](Counted.lean) `counted`, [Countedlight](Countedlight.lean) `light_counted`). If quanta are missing with a chance of $\varepsilon^2$, it is at most $2\,\varepsilon^2$ more (`nearly`).

> **So a state that never changes becomes a mixture of histories by counting.** Each list of counts leaves a state that still never changes. For nearly all lists it is a history in which both waves show the same time (`light_histories`).

That such counts set two waves together is known for beams of light and of atoms. The exact number for this counter, and the step to histories, are worked out here.

### Events elsewhere are rare

In nearly all states with one energy the light moves in the histories. But this does not mean that much happens in other things. Take a thing $B$ that leaves one wave alone, and ask what it shows when this wave shows the time.

> **Hardly anything is connected with a single wave.** Take $D$ independent states of the universe with one energy, each with a definite number of quanta in the wave. Take all states that are combinations of them. The share of the states in which the mean of $B$ changes by more than $\eta$ in the course of $K$ moments of this wave is at most $K^2\lVert B\rVert^2/((D-1)\,\eta^2)$ ([Uneventful](Uneventful.lean) `uneventful`).

If there are many states with the same energy, this share is tiny. It is the reason why the movement of the light is hidden from somebody who knows only one wave: the other waves are such things as well. With only two states, $D=2$, an atom can swing fully with the time of the wave (`atom_swings`). What an atom does in the histories of `any_room`, in which all waves have their positions, is not worked out here. From what is known about nearly all states of large systems one expects that it moves at random. So a universe with an ordered history, like ours, seems to be a rare one among all universes with its energy.

### Real light acts on other things

So far the law turned the hands exactly evenly. Real light is absorbed and scattered, so this holds only nearly and only for a while.

> **Clocks are common for any law.** Take any law that turns two hands at one rate up to an error $\gamma$ during the stretch $T$, and any finite number of independent states that this law changes by at most $\rho$. Then the share of all their combinations that are not nearly mixtures of histories is at most $m/x^4$. Here $m$ is the chance that quanta are missing in the even mixture of all these states. The errors $\gamma$ and $\rho$ have to be small compared with $x^2/(K L^3)^{1/2}$ and $x^2/(KL)^{1/2}$ ([Allstates](Allstates.lean) `any_law`).

The condition on $\gamma$ is hard. It is the one from the section on clocks that gain and lose in [the study before](../ours/README.md).

> **How long a clock can run.** Use the hand once on the unchanging state, and wait. If the hand is exactly even, then the overlap of the state with what it was does not get smaller, however long one waits (`never`). If the hand is even only up to $\gamma$ during the time $t$, the overlap at the time $t$ is smaller by at most the share $(\gamma+\rho)/\lVert c\,\Phi\rVert$ ([Endure](Endure.lean) `memory`). So a clock runs evenly only as long as the universe remembers that it was touched. An exact clock needs a second state of the universe that never changes, with another energy (`second`). In a box there are many. If there is only one such state, there is no exact clock.

## Limits

- **A field in a box.** Its waves can be counted. In infinite space the frequencies of a field lie dense, and in thermal equilibrium there no exact clock of this kind is to be expected. This case is not treated.
- **The hands have the length one.** The hand of a wave takes out one quantum with the strength one. Real light and real counters take it out with a strength that grows like the root of the number of quanta. The law moves both in the same way. But the values of the field and the chances of counts are computed here for the hands. In a random state the strength of the real field is not sharp.
- **Asking for the position changes the numbers.** The mixture shows what the unchanging state shows for everything that leaves the hands alone, and for what counters find. Whoever measures the number of quanta in a wave can tell the state from the mixture.
- **No matter that acts on the waves.** The exact statements need waves that nothing acts on. With absorption and scattering only `any_law` is left, with its hard condition.
- **The number of moments.** In the comparison with $K$ moments in one round of the lowest wave, everything that happens faster is lost. In `any_room` there is no such limit.
- **The bound for all rooms is weak.** The factor $2^{d+1}$ makes it useful only for few waves or very large energies. The bound for two mirrors is better.
- **"Nearly all states" is a way of counting.** It says what is usual if no state with this energy is preferred. It does not say that our universe was picked in this way. The order that we see speaks against it.

## Prior work

| Source | What it has | Relation |
|---|---|---|
| [Susskind and Glogower 1964](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.49) | The operator that takes one quantum out of a wave with the strength one. | The hand of a single wave. |
| [Glauber 1963](https://doi.org/10.1103/PhysRevLett.10.84); [Sudarshan 1963](https://doi.org/10.1103/PhysRevLett.10.277) | Every state of light can be written as a weighted sum of classical waves. The weights can be negative. For light in thermal equilibrium they are positive. | So it was known that equilibrium light can be seen as a mixture of waves that move. A state with one exact energy is not covered by this, because its weights are not positive. |
| Brańczyk, Chenu and Sipe 2017, [arXiv:1605.06518](https://arxiv.org/abs/1605.06518) | Thermal light in one dimension as a mixture of sets of pulses. A mixture of single pulses is not enough ([arXiv:1409.1926](https://arxiv.org/abs/1409.1926)). | Near `any_room` and `Travels`, for one state, the thermal one. Time and clocks are not discussed there. |
| Rovelli 1990, [Phys. Rev. D 42, 2638](https://doi.org/10.1103/PhysRevD.42.2638); Colosi 2007, [arXiv:0711.4641](https://arxiv.org/abs/0711.4641); Milburn and Poulin 2005, [arXiv:quant-ph/0505175](https://arxiv.org/abs/quant-ph/0505175) | Two oscillators with a fixed total energy. One can tell the time for the other. | The simplest case of the pair of clocks used here. |
| Hanbury Brown and Twiss 1956, [Nature 177, 27](https://doi.org/10.1038/177027a0) | Counts of quanta in steady light come in groups. | An observation of what `counters` says for two counts. |
| Javanainen and Yoo 1996; Castin and Dalibard 1997; Mølmer 1997 | Counting atoms or quanta from two sources, without knowing from which, gives them a phase difference. | The mechanism of `Counted`. |
| Sanders, Bartlett, Rudolph and Knight 2003, [arXiv:quant-ph/0306076](https://arxiv.org/abs/quant-ph/0306076) | Light with a fixed number of quanta behaves like light with a phase if only phase differences are asked for. | The reason why comparing waves makes a field visible. |
| Favalli and Smerzi 2022, [arXiv:2112.04057](https://arxiv.org/abs/2112.04057) | In a randomly chosen state of the universe, a small part changes with the time of its large surroundings. | The nearest work to `common`. There the clock is the whole of the surroundings, and it is assumed to have suitable levels. Here the clock is one wave of a field, the other waves show its time as well, and the share of the exceptions is bounded. |
| Popescu, Short and Winter 2006, [arXiv:quant-ph/0511225](https://arxiv.org/abs/quant-ph/0511225); Goldstein and others 2016, [arXiv:1104.5482](https://arxiv.org/abs/1104.5482) | Nearly all states of a large universe with one energy look alike to a small part of it. | The method of `Frequent`: an average over all states and a bound for the exceptions. |
| Albrecht and Iglesias 2008, [arXiv:0708.2743](https://arxiv.org/abs/0708.2743) | Other clocks give other laws. | Here the law is given, and it decides what is a clock. |
| Boddy, Carroll and Pollack 2014, [arXiv:1405.0298](https://arxiv.org/abs/1405.0298) | In a state that never changes nothing fluctuates, as long as nothing in it makes a record. | Not in conflict with this page: the histories are found by comparing things inside. |

No paper was found that says that nearly every state of one energy is a mixture of histories with moving light, that takes the clock from the field itself, or that has these bounds. The search cannot show that there is none, and no priority is claimed. The mathematics is simple: a comparison, an average and a count.

## Files

| File | Contents |
|---|---|
| [Stored](Stored.lean) | A state for each pattern, operators that move the patterns, and chances. Twenty-three machine-checked statements |
| [Waveclocks](Waveclocks.lean) | Exchanges of quanta as the hands of clocks. Twenty-seven machine-checked statements |
| [Frequent](Frequent.lean) | The share of all unchanging states with one energy that contain the clocks. Twenty-two machine-checked statements |
| [Overtones](Overtones.lean) | The same for light between two mirrors, with the states counted. Twelve machine-checked statements |
| [Anyroom](Anyroom.lean) | Light in a room of any shape: moving waves, counters, and the share of the states. Twenty-five machine-checked statements |
| [Travels](Travels.lean) | All waves compared with the lowest one, for whole multiples of one frequency. Fourteen machine-checked statements |
| [Counted](Counted.lean) | Counting quanta makes two clocks agree. Sixty-three machine-checked statements |
| [Countedlight](Countedlight.lean) | The same for two waves of a field. Six machine-checked statements |
| [Uneventful](Uneventful.lean) | In nearly all states hardly anything is connected with a single clock. Fifty-one machine-checked statements |
| [Allstates](Allstates.lean) | The share for any law and any states that change little. Five machine-checked statements |
| [Endure](Endure.lean) | How long a clock can run evenly. Four machine-checked statements |
