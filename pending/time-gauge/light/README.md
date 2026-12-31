# Where do the clocks come from?

31 December 2026 · Research notes · Unreviewed, with Lean checks

**From an ordinary quantum field, such as light. The study [Does this hold for our universe?](../ours/README.md) shows that a state that never changes is a mixture of histories, if there are clocks in it that the law turns at the same rate. There the clocks are given. Here they are made from the field.**

- **The waves of light are clocks.** Any exchange of quanta that changes the energy of the field is the hand of a clock.
- **The light moves.** Take a state of light between two mirrors that never changes, with enough quanta in it. It is a mixture of histories. In each of them the light has a fixed shape, and this shape goes back and forth with a constant speed.
- **This is the usual case.** If the energy is large, nearly all states that never change are of this kind.

So time and movement need not be put into the state. They are in nearly every state of enough light, although the state as a whole never changes. What this does not explain is order. In nearly all of these states the shapes are random, as in the light of a glowing body.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## What is proven

The field is in a box, so its waves can be counted. A pattern says how many quanta are in each wave. The rest of the universe can be anything with any law, as long as it does not act on the waves that are used.

> **An exchange of quanta is the hand of a clock.** Take the quanta $q$ out of the field and put the quanta $p$ into it. The law turns this operation evenly, at the rate that belongs to the change of the energy ([Waveclocks](Waveclocks.lean) `swap_ticks`). Two exchanges with the same change of the energy and with no wave in common are two clocks with one rate (`clocks`). The simplest pair are two waves of one frequency (`pair`), for example the two polarisations of one wave of light. One quantum that goes from one wave to another one with nearly the same frequency gives a slow hand (`beat`).

> **An unchanging state with enough quanta is a mixture of histories.** Let the state never change, and let the chance that there are too few quanta be at most $x^4$. Here enough means that the two clocks can be compared $5K^2/x^3+K$ times. Then the state is a mixture of histories with $K$ moments. They follow the law, and in each of them both hands show the same time. The errors are at most $5/\sqrt K$ for the clocks and $11\,x$ for everything else (`light`).

### All waves go on together

Two waves give two clocks. But all waves can be compared at once. Take waves whose frequencies are whole multiples of one frequency, as for light between two mirrors or in a ring.

> **All waves show one time.** Let the state never change, and let there be enough quanta in each of the waves, except with a chance of at most $x^4$. Then it is a mixture of histories that follow the law. In each history every wave is at every time where a wave of its frequency has to be, up to $5m/\sqrt K$ for a wave with $m$ times the lowest frequency ([Travels](Travels.lean) `together`).

> **So the light has a shape, and the shape moves.** Look at the field in a ring. At the time $t$ its mean at the place $y$ is $f(y+\omega t)$, with a function $f$ that belongs to the history. The number $f(y)$ is a sum of waves, and the strength of each wave in it does not depend on the history (`moves`). Between two mirrors the light runs in both directions.

In a universe with nothing but light, this is a history in which something happens. The state as a whole has no such movement in it: before the waves are compared, the mean of the field is zero at every place, whatever time the lowest wave shows.

A small calculation shows it ([numerics.py](numerics.py)). Three waves have the frequencies 1, 2 and 3 and share 120 quanta of energy. The state is a random mixture of all 1261 patterns. Asked for the time, the lowest wave finds a mean field of at most 0.02 at every place. After the comparison the field has a crest of the height 0.76. It is at the place 0.91 at first, at 2.40 when the lowest wave shows the time 1.5, and at 3.90 when it shows 3.0.

### How common are such states?

A state of a universe that never changes has one energy. Take all states of length one with the energy $E$. There is exactly one average over them that prefers none, so one can ask for the share of them that have some property. It does not matter with which state one starts ([Frequent](Frequent.lean) `share_any`).

> **Clocks are common.** Take two exchanges of quanta as above, and let $\Delta$ be the energy that has to be there to compare them often enough. Let $D(E)$ be the number of independent states with the energy $E$. Then the share of the states with the energy $E$ that are not mixtures of histories in the sense above is at most ([Frequent](Frequent.lean) `common`)
>
> $$\frac1{x^4}\left(1-\frac{D(E-\Delta)}{D(E)}\right).$$
>
> Nothing else is asked of the universe. So if there are nearly as many states with a little less energy, then nearly every state that never changes contains the clocks.

The logarithm of the number of states is the entropy. For a universe with many parts the quotient is about $e^{-\Delta/kT}$, where $T$ is its temperature. So the clocks are common if the energy that they need is small compared with $kT$. They are found at most energies whenever the entropy grows more slowly than the energy: in steps of $\Delta$, the losses $1-D(E-\Delta)/D(E)$ of all steps together are at most the entropy at the end (`most`).

> **Light between two mirrors is full of clocks.** The frequencies are whole multiples of the lowest one, up to a highest frequency, and there is nothing else in the universe. The two clocks are the two polarisations of the lowest wave. If the energy goes up, the share of the states that do not contain these clocks goes to zero, with a bound that is computed ([Overtones](Overtones.lean) `light`).

> **Light moves in nearly every state that never changes.** The same holds for all waves at once. If the energy goes up, the share of the states that are not mixtures of histories with moving light goes to zero ([Travels](Travels.lean) `mirrors`).

A count shows how large the share is ([numerics.py](numerics.py)). With 40 waves, up to 20 times the lowest frequency, and an energy of 20000 quanta of the lowest wave, 1.9 % of the patterns have fewer than 10 quanta in one of the lowest waves, and 18 % have fewer than 100. The proven bound is about twenty times larger than the count for small numbers.

### Real light acts on other things

So far the law turned the hands exactly evenly. Real light is absorbed and scattered, so this holds only nearly and only for a while.

> **Clocks are common for any law.** Take any law that turns two hands at one rate up to an error $\gamma$ during the stretch $T$, and any finite number of independent states that this law changes by at most $\rho$. Then the share of all their combinations that are not nearly mixtures of histories is at most $m/x^4$. Here $m$ is the chance that quanta are missing in the even mixture of all these states. The errors $\gamma$ and $\rho$ have to be small compared with $x^2/(K L^3)^{1/2}$ and $x^2/(KL)^{1/2}$ ([Allstates](Allstates.lean) `any_law`).

The condition on $\gamma$ is hard. It is the one from the section on clocks that gain and lose in [the study before](../ours/README.md).

> **How long a clock can run.** Use the hand once on the unchanging state, and wait. If the hand is exactly even, then the overlap of the state with what it was does not get smaller, however long one waits (`never`). If the hand is even only up to $\gamma$ during the time $t$, the overlap at the time $t$ is smaller by at most the share $(\gamma+\rho)/\lVert c\,\Phi\rVert$ ([Endure](Endure.lean) `memory`). So a clock runs evenly only as long as the universe remembers that it was touched. An exact clock needs a second state of the universe that never changes, with another energy (`second`). In a box there are many. If there is only one such state, there is no exact clock.

The operator that takes one quantum out of one wave is known since [Susskind and Glogower](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.49).

## Files

| File | Contents |
|---|---|
| [Stored](Stored.lean) | A state for each pattern, operators that move the patterns, and chances. Twenty-three machine-checked statements |
| [Waveclocks](Waveclocks.lean) | Exchanges of quanta as the hands of clocks. Twenty-seven machine-checked statements |
| [Frequent](Frequent.lean) | The share of all unchanging states with one energy that contain the clocks. Twenty-two machine-checked statements |
| [Overtones](Overtones.lean) | The same for light between two mirrors, with the states counted. Twelve machine-checked statements |
| [Travels](Travels.lean) | All waves go on together, and the light moves. Fourteen machine-checked statements |
| [Allstates](Allstates.lean) | The share for any law and any states that change little. Five machine-checked statements |
| [Endure](Endure.lean) | How long a clock can run evenly. Four machine-checked statements |
