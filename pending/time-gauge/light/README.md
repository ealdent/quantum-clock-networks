# Where do the clocks come from?

31 December 2026 · Research notes · Unreviewed, with Lean checks

**From an ordinary quantum field, such as light. The study [Does this hold for our universe?](../ours/README.md) shows that a state that never changes is a mixture of histories, if there are clocks in it that the law turns at the same rate. There the clocks are given. Here they are made from the field. Any exchange of quanta between waves that changes the energy is the hand of a clock. Two exchanges that change it by the same amount, and that have no wave in common, are two clocks with one rate. If a state of a universe with such a field never changes, and there are enough quanta in the waves, then it is a mixture of histories that follow the law.**

Part of [Which part of a quantum clock fixes the history?](../README.md)

## What is proven

The field is in a box, so its waves can be counted. A pattern says how many quanta are in each wave. The rest of the universe can be anything with any law, as long as it does not act on the waves that are used.

> **An exchange of quanta is the hand of a clock.** Take the quanta $q$ out of the field and put the quanta $p$ into it. The law turns this operation evenly, at the rate that belongs to the change of the energy ([Waveclocks](Waveclocks.lean) `swap_ticks`). Two exchanges with the same change of the energy and with no wave in common are two clocks with one rate (`clocks`). The simplest pair are two waves of one frequency (`pair`), for example the two polarisations of one wave of light. One quantum that goes from one wave to another one with nearly the same frequency gives a slow hand (`beat`).

> **An unchanging state with enough quanta is a mixture of histories.** Let the state never change, and let the chance that there are too few quanta be at most $x^4$. Here enough means that the two clocks can be compared $5K^2/x^3+K$ times. Then the state is a mixture of histories with $K$ moments. They follow the law, and in each of them both hands show the same time. The errors are at most $5/\sqrt K$ for the clocks and $11\,x$ for everything else (`light`).

### How common are such states?

A state of a universe that never changes has one energy. Take all states of length one with the energy $E$. There is exactly one average over them that prefers none, so one can ask for the share of them that have some property. It does not matter with which state one starts ([Frequent](Frequent.lean) `share_any`).

> **Clocks are common.** Take two exchanges of quanta as above, and let $\Delta$ be the energy that has to be there to compare them often enough. Let $D(E)$ be the number of independent states with the energy $E$. Then the share of the states with the energy $E$ that are not mixtures of histories in the sense above is at most ([Frequent](Frequent.lean) `common`)
>
> $$\frac1{x^4}\left(1-\frac{D(E-\Delta)}{D(E)}\right).$$
>
> Nothing else is asked of the universe. So if there are nearly as many states with a little less energy, then nearly every state that never changes contains the clocks.

The logarithm of the number of states is the entropy. For a universe with many parts the quotient is about $e^{-\Delta/kT}$, where $T$ is its temperature. So the clocks are common if the energy that they need is small compared with $kT$. They are found at most energies whenever the entropy grows more slowly than the energy: in steps of $\Delta$, the losses $1-D(E-\Delta)/D(E)$ of all steps together are at most the entropy at the end (`most`).

> **Light between two mirrors is full of clocks.** The frequencies are whole multiples of the lowest one, up to a highest frequency, and there is nothing else in the universe. The two clocks are the two polarisations of the lowest wave. If the energy goes up, the share of the states that do not contain these clocks goes to zero, with a bound that is computed ([Overtones](Overtones.lean) `light`).

A count shows how large the share is ([numerics.py](numerics.py)). With 40 waves, up to 20 times the lowest frequency, and an energy of 20000 quanta of the lowest wave, 1.9 % of the patterns have fewer than 10 quanta in one of the lowest waves, and 18 % have fewer than 100. The proven bound is about twenty times larger than the count for small numbers.

The operator that takes one quantum out of one wave is known since [Susskind and Glogower](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.49).

## Files

| File | Contents |
|---|---|
| [Stored](Stored.lean) | A state for each pattern, operators that move the patterns, and chances. Twenty-three machine-checked statements |
| [Waveclocks](Waveclocks.lean) | Exchanges of quanta as the hands of clocks. Twenty-seven machine-checked statements |
| [Frequent](Frequent.lean) | The share of all unchanging states with one energy that contain the clocks. Twenty-one machine-checked statements |
| [Overtones](Overtones.lean) | The same for light between two mirrors, with the states counted. Twelve machine-checked statements |
