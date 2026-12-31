# Which ways led to an answer?

31 December 2026 · Working list · Unreviewed

**The question is whether time emerges from quantum clocks and black holes. This list has every branch that came up after the [criterion for a crowd of clocks](accord/README.md), what was decided about it, and why.**

A branch is taken if its answer could change the answer to the main question. A branch is dropped if it only refines a case that is already covered.

## What was still put in by hand

The criterion says when a timeless state has a time. Five things were still put in.

1. The direction of time.
2. The energy operator, which says how things change.
3. The division of the universe into clocks and the rest.
4. One common rate, so the time is a circle.
5. That real things, above all black holes, meet the conditions.

## Branches

| Branch | Question | Decision | Outcome |
|---|---|---|---|
| A1 | Can the direction of time be a fact that lasts for ever? | Taken | Not in an unchanging universe whose state has a finite length and whose clock does not act on the rest ([Comeback](direction/Comeback.lean)). See A8 for the other case |
| A2 | Does a common beginning give one direction or two? | Taken | Two, if the beginning is its own reverse ([Janus](direction/Janus.lean)) |
| A3 | Does the existence of a time already imply a special, orderly state? | Taken | Yes. The entropy is below the largest one by at least $Nc/8-\ln(8/c)$, where $c$ is the agreement of the pairs ([Payment](direction/Payment.lean)). The reverse is false |
| A4 | Do records give the order of moments without a clock? | Taken | Yes, with the direction ([Blank](direction/Blank.lean)) |
| A5 | How many different moments can there be? | Taken | At most the exponential of the entropy, if they are to be completely different, and there really are many that differ in pairs ([Howmany](direction/Howmany.lean), [Manytimes](direction/Manytimes.lean)) |
| A6 | Can all conditions hold at once? | Came up on the way, taken | Yes, in a small universe that is written down in full ([Toy](direction/Toy.lean)) |
| A7 | Could there be a time outside as well? | Came up on the way, taken | No comparison of things inside can show it ([Redundant](direction/Redundant.lean)) |
| A8 | Can a direction last if clock and rest act on each other and there are infinitely many states? | Came up on the way, taken | Yes, but the weights of late moments must go to zero ([Dimmer](direction/Dimmer.lean)) |
| B1 | Can the energy operator be read off from the state? | Taken | The state supplies one, for every pair of entangled parts with different weights. Others would fit the state too ([Ownclock](holes/Ownclock.lean)) |
| B2 | If so, is there only one way? | Taken | Yes, up to the temperature, if the energy depends on the weight alone, is never lower for a smaller weight, and adds up for independent parts ([Rulebook](holes/Rulebook.lean)) |
| C1 | Does a two-sided black hole have a time? | Taken | Yes, if the literature is right about its state. One side alone does not show it ([Twins](holes/Twins.lean)) |
| C2 | How does the time of a classical black hole differ from that of a quantum one? | Taken | Endlessly many moments against finitely many ([Disk](holes/Disk.lean)) |
| C3 | Black holes that evaporate and have one side | Dropped at first, taken later | They have a time together with their radiation until the radiation has more states than the hole ([Radiates](holes/Radiates.lean), [Halfway](holes/Halfway.lean)) |
| D1 | Exchange of energy that gets weaker with distance | Dropped | Decides which materials are in order, not whether time emerges |
| D2 | More kinds of gravitational waves | Dropped | Further examples of something already known to be possible |
| D3 | Clocks at different rates | Dropped at first, taken later | In a universe without change they never agree. If the rates have a common measure, hands that count several steps do ([Assorted](ours/Assorted.lean)) |
| D4 | Collapse or other changes of quantum mechanics | Dropped | Changes the question |

## Our own universe

The answer above was one about what is possible. These branches ask what is left of the conditions for the universe we live in ([ours](ours/README.md)).

| Branch | Question | Outcome |
|---|---|---|
| E1 | Does the universe have to be one that never changes? | No. If one names some things in it and says how each of them turns, every universe has exactly one unchanging counterpart with the same comparisons ([Anyhow](ours/Anyhow.lean), [Nochoice](ours/Nochoice.lean)). So this is a choice of description, and no evidence |
| E2 | Do clocks have to be perfect? | No. A known error is enough ([Within](ours/Within.lean)). First attempts asked that the clocks are even in every state ([Imperfect](ours/Imperfect.lean)), then only in our history ([Foretold](ours/Foretold.lean), [Ourtime](ours/Ourtime.lean)). The last version asks nothing about how the clocks disturb each other |
| E3 | Does the whole history come out, or only the clocks? | The whole history, up to errors that are computed, for questions whose chance does not change too fast ([Within](ours/Within.lean) `time`) |
| E4 | Can the parts be left out? | Yes ([Partless](ours/Partless.lean)). But which operators are the hands cannot be read from energy and state ([Retold](ours/Retold.lean)) |
| E5 | Does the state say which things are clocks? | For given parts with given rates, yes ([Found](ours/Found.lean)). What a crowd shows settles how each clock in it is to be read, a single clock does not. One state can hold two crowds with different times ([Preferred](ours/Preferred.lean)) |
| E6 | What if only comparisons between clocks have a meaning, as in gravity? | They are enough for the time that the clocks show ([Unaided](ours/Unaided.lean)), and they fix it ([Pinned](ours/Pinned.lean)). Comparisons of pairs are not enough. That the clocks run has to be known: clocks that all stand still agree as well |
| E7 | Do real black holes have a time? | Yes, in two ways. For the time in the relation between hole and radiation see C3. If its quanta come out as the literature describes, an evaporating hole is also a clock itself, for its whole life, with up to about $\sqrt S/26$ moments, where $S$ is its entropy ([Remaining](holes/Remaining.lean), [Hawking](holes/Hawking.lean)) |
| E8 | Can the moments of one universe have both an exact law and an order? | An exact law and an order that is sure up to a small chance, for moments that are far enough apart ([Fuller](holes/Fuller.lean)) |
| E9 | Do the moments come from the clocks, or from the time that was left out? | From the clocks, if each clock is one fixed thing ([Within](ours/Within.lean)). The version before this one ([Realclocks](ours/Realclocks.lean)) let the hand be another operator at each time. Then an empty universe has moments as well, so that version alone does not answer the question |
| E10 | Does one need a history to begin with? | No. A state that never changes, a law and clocks that agree and do not disturb each other are enough, and the history comes out ([Unfolds](ours/Unfolds.lean)), also with clocks that gain and lose a little ([Loosely](ours/Loosely.lean)). Only somebody who reaches all clocks at once could tell the state from the mixture of its moments |
| E11 | What if every place can be moved on by itself, as in general relativity? | Then clocks at different places never agree, and there is no common time. Every place where clocks are read together and agree has a time of its own ([Somewhere](ours/Somewhere.lean)) |
| E12 | Why do the clocks agree? | Because the law turns them at the same rate and they have been compared. The difference of two such clocks does not change, so it can be asked in a state that never changes. The answer leaves an unchanging state in which they agree. So the agreement is no condition: every unchanging state with two such clocks is a mixture of histories in which both show the same time ([Matched](ours/Matched.lean)) |
| E13 | What is the history a history of? | Of everything that is connected with the hand of a clock in the unchanging state, and of nothing else. What a thing shows at each time is a sum over these connections ([Happens](ours/Happens.lean)) |
| E14 | Where do clocks come from? | From an ordinary field. Taking quanta out of a wave or putting them in is an operation that the law turns evenly ([Waveclocks](light/Waveclocks.lean)). Nearly all states of light with one high energy contain two clocks with one rate and enough quanta to compare them ([Overtones](light/Overtones.lean)) |
| E15 | Do the clocks need one rate? | No. Every unchanging state is a mixture of histories in which any finite number of clocks go on, each at its own rate ([Anyclocks](ours/Anyclocks.lean)). For light in a room of any shape these can be any finite number of its waves, and no quanta are needed if the hands put quanta in ([Anyroom](light/Anyroom.lean)) |
| E16 | Would anybody notice? | Counters do. Every list of counts has the chance that a randomly chosen moving wave gives ([Counters](light/Counters.lean)), also with the true strengths ([Truecounts](light/Truecounts.lean)) |
| E17 | Does matter have a time in such light? | Yes. On average over the histories, and up to a small error, it obeys Schrödinger's equation with a moving classical wave ([Atomlight](light/Atomlight.lean)), also with the strength of real light ([Truelight](light/Truelight.lean)) |
| E18 | Does anything happen in these histories? | A thing that does not act on the light is hardly connected with a single wave in most states ([Uneventful](light/Uneventful.lean)). Matter that has interaction energy with the light has to move, if the light acts with the strength one ([Eventful](light/Eventful.lean)) |
| E19 | Does this work with real gravity? | For a closed universe with light, if gravity has only the size of space. There are solutions whose histories have a big bang and follow Friedmann's equation ([Friedmann](light/Friedmann.lean)). With matter that acts on the light, all three have one time in common ([Populated](light/Populated.lean)). One such universe is written down in full, and in its histories the light moves an atom ([Movedatom](light/Movedatom.lean)) |
| E20 | Is the division into histories a matter of taste? | Only in part. If light is to act on atoms as an outside force, the waves have positions in all parts, and the chances of these positions are fixed. The parts can still be split further ([Onlywaves](light/Onlywaves.lean)) |
| E21 | Must a state be arranged so that something happens in it? | Not for an atom with two levels and a wave with very many quanta. If nothing is left out of their interaction, the atom goes up and down in the histories of every state of the two that never changes and has enough quanta in the wave, for any frequency of the wave and any two different levels ([Goesup](light/Goesup.lean)). In a box every state is nearly a sum of states that never change ([Enoughstates](light/Enoughstates.lean)). For each of the states with enough quanta there is a closed universe whose histories have a big bang, light that goes on and an atom that the light moves ([Nothingtuned](light/Nothingtuned.lean)). The size is still tied to a wave by the way in which the state is made, and a constant energy is set to fit |
| E22 | When does matter stand still in light? | Only if nothing acts on it. For matter with finitely many levels and a state of its own in each history, this means that the light leaves one of its states alone ([Notstill](light/Notstill.lean)). Otherwise it changes in every unchanging state with strong light, also in a closed universe, and also beside other bodies ([Commontime](light/Commontime.lean)). If only the waves have positions in the histories, matter can also stand still because all its levels have the same chance ([Onlyeven](light/Onlyeven.lean)). There are such states with two waves ([Evenpair](light/Evenpair.lean)) |
| E23 | Does the unchanging state itself show that something happens, without any division into histories? | In part. If strong light of one frequency acts on a body and leaves none of its states alone, whatever its amplitudes and phases are, the body has no state of its own in it. It is entangled with the rest, by at least a fixed amount ([Commontime](light/Commontime.lean) `no_body_state`) |
| E24 | Do several bodies in the same light share one time? | Yes, for finitely many bodies that do not act on each other directly. They can have finitely many levels, or infinitely many of which mostly finitely many are used ([Levelstime](light/Levelstime.lean)). If a single quantum acts weakly enough, every unchanging state is a mixture of histories with the same classical waves for all bodies. In them each body follows its own equation, on average and up to a small error. What two bodies show only together is not covered ([Commontime](light/Commontime.lean), [Twobodies](light/Twobodies.lean) `half_odd`). For equal bodies the change can come from asking each of them for its state. If no two states of all bodies together have the same energy, the whole changes also without that ([Wholebody](light/Wholebody.lean)) |
| E25 | Does anything still have to happen if the light has very many waves with nearly the same frequency? | Yes. For bodies without a mean force in their states of one energy, such as atoms without an outside field, the change is at least a fixed number times the strength of the light. This number does not depend on how many waves there are and how near their frequencies are, only on the highest frequency, on the body, and on the sum of the strengths of all waves ([Everylight](light/Everylight.lean)). There are closed universes with such light ([Litwaves](light/Litwaves.lean)). But if the same sum is spread over more waves, the strength of the light falls, and with it the change that the theorem promises |
| E26 | Does the error have to grow with the number of waves and quanta? | Not with the number of quanta, and with the waves only through the strengths of their single quanta. If all waves are asked for amplitude and phase at once, the matter follows Schrödinger's equation in the classical light, in every solution of the equation without time. After the time t the mean square of the error is at most (g t)². Here g² is the sum of the squared strengths of single quanta. There is no largest number of quanta ([Lighttime](light/Lighttime.lean) `light_time`). For matter with finitely many levels there are such solutions with strong light in every wave, also with the total energy zero ([Truestates](light/Truestates.lean), [Zeroenergy](light/Zeroenergy.lean)) |

Tried and found false: that the average hand of clocks with different rates can show a time; that comparisons in a quantum theory can fail to close by an operator that loses nothing; that the best choice of the hands is always unique; that the own time of the radiation of a black hole is always the outside time times a temperature.

## Where this ends

The five things that were put in are now settled as far as proofs go. The direction comes from the state. The state supplies an energy. The agreement of clocks singles out the time, and light contains the clocks. The time need not be a circle if there are infinitely many states ([questions](questions/README.md)). Black holes meet the conditions if the literature is right about their states. The division of the universe into parts is still given in the black hole. A crowd of clocks and the [questions](questions/README.md) study need none.

For our universe the conditions are met as far as clocks go. What is left is not a matter of proof: whether quantum mechanics holds for the universe as a whole, and why its state is one of the orderly ones. The answer is on the page [Does time emerge from quantum clocks?](VERDICT.md)
