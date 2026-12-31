# Where do the clocks come from?

31 December 2026 · Research notes · Unreviewed, with Lean checks

**From an ordinary quantum field, such as light. The study [Does this hold for our universe?](../ours/README.md) shows that a state that never changes is a mixture of histories, if there are clocks in it that the law turns at the same rate. There the clocks are given. Here they are made from the field. Any exchange of quanta between waves that changes the energy is the hand of a clock. Two exchanges that change it by the same amount, and that have no wave in common, are two clocks with one rate. If a state of a universe with such a field never changes, and there are enough quanta in the waves, then it is a mixture of histories that follow the law.**

Part of [Which part of a quantum clock fixes the history?](../README.md)

## What is proven

The field is in a box, so its waves can be counted. A pattern says how many quanta are in each wave. The rest of the universe can be anything with any law, as long as it does not act on the waves that are used.

> **An exchange of quanta is the hand of a clock.** Take the quanta $q$ out of the field and put the quanta $p$ into it. The law turns this operation evenly, at the rate that belongs to the change of the energy ([Waveclocks](Waveclocks.lean) `swap_ticks`). Two exchanges with the same change of the energy and with no wave in common are two clocks with one rate (`clocks`). The simplest pair are two waves of one frequency (`pair`), for example the two polarisations of one wave of light. One quantum that goes from one wave to another one with nearly the same frequency gives a slow hand (`beat`).

> **An unchanging state with enough quanta is a mixture of histories.** Let the state never change, and let the chance that there are too few quanta be at most $x^4$. Here enough means that the two clocks can be compared $5K^2/x^3+K$ times. Then the state is a mixture of histories with $K$ moments. They follow the law, and in each of them both hands show the same time. The errors are at most $5/\sqrt K$ for the clocks and $11\,x$ for everything else (`light`).

The operator that takes one quantum out of one wave is known since [Susskind and Glogower](https://doi.org/10.1103/PhysicsPhysiqueFizika.1.49).

## Files

| File | Contents |
|---|---|
| [Stored](Stored.lean) | A state for each pattern, operators that move the patterns, and chances. Twenty-three machine-checked statements |
| [Waveclocks](Waveclocks.lean) | Exchanges of quanta as the hands of clocks. Twenty-seven machine-checked statements |
