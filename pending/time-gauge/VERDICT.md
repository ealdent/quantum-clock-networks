# Does time emerge from quantum clocks?

31 December 2026 · The answer so far · Unreviewed, with Lean checks

**It can, and for our universe it does, if quantum mechanics holds for all of it. Our clocks show the time with small errors. Leave out the time in the stretch of history in which they do so. What remains is one state that hardly changes. The clocks alone divide this state into moments. In each moment every question has nearly the chance that it had at that time, if this chance does not change too fast. If there is a law, it leads from each moment to the next, up to small errors. So a time outside is not needed.**

**A crowd of clocks has one common time exactly if the pairs of clocks agree on average, and in most unchanging universes in which every clock keeps its own energy they do not. But then comparing the clocks is enough. Every unchanging state with two clocks that the law turns at the same rate is a mixture of histories in which both show the same time, and after the clocks have been compared they agree. Such clocks need not be put in: the waves of an ordinary field, such as light, are clocks of this kind. None of this shows that there is no time outside. It shows that no comparison of things inside could tell.**

The theorems in the table are checked by Lean, for systems that obey the rules of quantum mechanics. What they take for granted is listed below.

| Statement | Answer | Theorem |
|---|---|---|
| A universe that never changes can contain a complete time | Proved | [Toy](direction/Toy.lean) `everything`, [OneTime](accord/OneTime.lean) `emerges` |
| Every unchanging universe with clocks has one common time that can be read without comparing them | **Disproved** | [Mostly](accord/Mostly.lean) `mostly`, [Thermal](accord/Thermal.lean) `none`, [Drifts](accord/Drifts.lean) `nothing` |
| A single question about the universe can tell time | Proved near every question, exactly if some state never comes back. Different questions see a different rest. If no state comes back, there are two near any two questions that share one time | [Beats](questions/Beats.lean) `exactly`, [Typical](questions/Typical.lean) `typical`, [Jointly](questions/Jointly.lean) `pairs` |
| There is an exact condition for a common time of many clocks | Proved: the pairs of clocks agree on average | [Whether](accord/Whether.lean) `criterion`, `time` |
| What a crowd of clocks shows is unique | Proved | [Accord](accord/Accord.lean) `only`, `same` |
| Everything else changes by Schrödinger's equation in this time | Proved | [OneTime](accord/OneTime.lean) `law` |
| An energy has to be put in | **Disproved** for two entangled parts with different weights. The state supplies one, and it is the only one that depends on the weight alone, is never lower for a smaller weight, and adds up for independent parts | [Ownclock](holes/Ownclock.lean) `unchanging`, `moves`, [Rulebook](holes/Rulebook.lean) `only` |
| A black hole with two sides contains a time | Proved, if it has the state and the energies that the literature gives it, and if time runs forwards on one side and backwards on the other | [Twins](holes/Twins.lean) `unchanging`, `own_time`, `has` |
| One side of it alone shows this time | **Disproved** | [Twins](holes/Twins.lean) `one_side` |
| Earlier and later can be read from the unchanging state | Proved, if it contains records | [Blank](direction/Blank.lean) `before` |
| The law gives the direction of time | **Disproved** for laws that also work backwards | [Janus](direction/Janus.lean) `allowed`, `opposite` |
| A direction can last for ever | **Disproved** in an unchanging universe whose state has a finite length and whose clock does not act on the rest. Possible if they act on each other, but then the weights of late moments go to zero | [Comeback](direction/Comeback.lean) `no_lasting`, [Dimmer](direction/Dimmer.lean) `fades`, `possible` |
| A state can move through as many completely different moments as one likes | **Disproved** at finite entropy. Proved for a black hole in smooth spacetime, if the known formula holds | [Howmany](direction/Howmany.lean) `entropy`, `told`, [Disk](holes/Disk.lean) `unlimited` |
| Clocks that have not been compared agree by chance | **Disproved**, up to a chance that falls exponentially with the number of clocks | [Payment](direction/Payment.lean) `chance`, `price` |
| Our universe has to be one that never changes | **Disproved.** Name some things in it and say how each of them turns. Then every universe, changing or not, has exactly one unchanging counterpart with the same answers to all comparisons of these things, as far as they reach | [Anyhow](ours/Anyhow.lean) `always`, [Nochoice](ours/Nochoice.lean) `exactly_one` |
| Real clocks, with errors and for a limited stretch, are enough | Proved. Without the time the state of everything in this stretch hardly changes, and the clocks in it divide it into the moments of this history. This holds in any spacetime | [Within](ours/Within.lean) `time`, `anywhere` |
| The clocks have to be put in by hand | **Disproved** for a universe that contains a field such as light, in a box. Every exchange of quanta that changes the energy is the hand of a clock. Every state that never changes is a mixture of histories in which all waves go on | [Waveclocks](light/Waveclocks.lean) `clocks`, [Anyroom](light/Anyroom.lean) `any_room` |
| The clocks have to turn at the same rate | **Disproved** for a mixture of histories. Any finite number of clocks with any rates will do | [Anyclocks](ours/Anyclocks.lean) `Runs.histories` |
| A law that does not depend on time can give one that does | Proved. In a state of light and matter that never changes, the matter of each history obeys Schrödinger's equation with a moving classical wave. The hands have the strength one there | [Atomlight](light/Atomlight.lean) `in_light`, `sure` |
| Such histories are empty: nothing happens in them | **Disproved** wherever the unchanging state has interaction energy between light and matter. The matter then has to move | [Eventful](light/Eventful.lean) `moves`, `typical` |
| A closed universe that never changes can have a beginning | Proved for one that is filled with light, if gravity has only the size of space and weak waves. In all its histories the size begins near zero and follows Friedmann's equation, and the light shows the time since then. Such universes are rare among the solutions | [Friedmann](light/Friedmann.lean) `every`, `big_bang`, `mostly_still` |
| A history that follows the law comes out of a state that never changes, if clocks agree in it and the law turns them | Proved, for clocks that do not disturb each other. For everything that leaves one of the clocks alone, the state is the even mixture of this history. Two clocks are enough, and small errors do no harm | [Unfolds](ours/Unfolds.lean) `Crowd.history`, `two`, [Loosely](ours/Loosely.lean) `Loose.history` |
| That the clocks agree is one more condition for this | **Disproved.** Take any state that never changes, with two clocks in it that the law turns at the same rate. Comparing them leaves a state that never changes and in which they agree. For everything that leaves the second clock and their difference alone, the state is a mixture of such histories even without the comparison | [Matched](ours/Matched.lean) `Two.time`, `Pair.often`, `strange_rest` |
| What happens in a history can be read from the unchanging state | Proved. A thing changes in the history exactly if it is connected with the hand of the clock in the unchanging state | [Happens](ours/Happens.lean) `happens`, `idle`, `silent` |
| A universe in which nothing happens has moments too | **Disproved.** No thing in it is a clock | [Within](ours/Within.lean) `none` |
| If every place can be moved on by itself, as the constraints of general relativity say, there is one common time for all places | **Disproved.** Clocks that belong to different places never agree in such a state. But every place where clocks are read together and agree has a time of its own, and this time does not depend on how the other places are moved on | [Somewhere](ours/Somewhere.lean) `never`, `here`, `slices` |
| Comparisons between clocks fix the time that the clocks show, its moments and its movement | Proved, for comparisons of any number of hands that turn at a known rate. Pairs alone do not | [Pinned](ours/Pinned.lean) `fixed`, `pairs_fail` |
| A black hole with one side contains a time together with its radiation | Proved for almost all states in which all possibilities with the right energy have the same chance, as long as the hole has more states than the radiation | [Radiates](holes/Radiates.lean) `hole`, [Halfway](holes/Halfway.lean) `turned` |
| An evaporating black hole is itself a clock and alone makes a time | Proved for its whole life, if it loses energy at random and on average as Hawking's law says. There are up to about $\sqrt S/26$ moments, where $S$ is its entropy | [Hawking](holes/Hawking.lean) `Hole.time`, [Remaining](holes/Remaining.lean) `hole`, [Fuller](holes/Fuller.lean) `both` |
| A question inside can show whether there is also a time outside | **Disproved**, for questions that compare things inside with each other | [Redundant](direction/Redundant.lean) `undecided` |

## How the pieces fit together

1. Take a universe that never changes as a whole. The equation of Wheeler and DeWitt says this about a closed universe.
2. Let it contain many clocks, with hands that turn at one rate. If the pairs of clocks agree on average, the state is a sum of moments, and the energy leads from each moment to the next. The average hand shows which moment it is. All clocks show it equally well if all pairs agree equally well.
3. If the pairs do not agree, nothing in the universe shows what the clocks show. A single clock can still have a time of its own, but there is no common one. Comparing two clocks changes this. If the law turns both hands at the same rate, their difference does not change, so it can be asked without a time. After that they agree. The state before was a mixture of all these possibilities.
4. If the universe has two entangled parts, its state supplies an energy: minus the logarithm of the weights, times one constant. Many other energies would leave the state unchanged as well. This one is singled out by three natural demands. For a black hole with two sides it is the known energy, and the constant is the temperature.
5. If something keeps records, the state also says what is earlier. This direction is a property of the state. It does not last for ever if the state has a finite length and clock and rest do not act on each other. If they do, it can, with late moments that weigh less and less.
6. Clocks that agree have an entropy below the largest one. In full disorder there is no common time until clocks are compared.
7. No comparison of things inside depends on a time outside. One can add such a time or leave it out, and no answer changes.

## What this means for our universe

Our clocks do agree. The time scales of the national laboratories are within a few nanoseconds of each other. If such clocks show the time up to 10 nanoseconds for 30 days, the theorem gives ten billion moments, one every quarter of a millisecond. In each of them every question with the answers yes and no has the chance that it had at that time, up to 0.2 percent and up to what changes within a second. The page [Does this hold for our universe?](ours/README.md) has the details.

For this it is not needed that the universe as a whole never changes. It is not needed either that the clocks are perfect, that somebody divides the universe into parts, or that there is a model of spacetime. What is needed is quantum mechanics for the whole universe. This is physics, and mathematics cannot supply it. What remains for observation is whether quantum mechanics holds for very large systems.

Mathematics also cannot refute somebody who says that there is a time outside as well, because this makes no difference to anything inside. In this sense the question whether time is *only* emergent has no answer, and proofs cannot go further here.

## What is taken for granted

- **Quantum mechanics.** The universe has a state in a space with inner products, and probabilities are squares.
- **What the clocks are.** The hands are given. That they turn has to be known as well: clocks that all stand still agree with each other too. The state can say which operators of given parts make a crowd of clocks, but energy and state alone never say what is the case at which moment ([ours](ours/README.md)). If one starts from a single question about the universe, no clock and no parts are given ([questions](questions/README.md)).
- **What observers can do.** They are part of the universe and can only compare things in it with each other.
- **That there are clocks with the same rate.** We observe it. An ordinary field contains such clocks, for example two waves of light with one frequency, and they are found in nearly all of its unchanging states with much energy ([light](light/README.md)). That the universe contains a field is taken for granted. That they agree need not be taken for granted. One comparison is enough ([Matched](ours/Matched.lean)). Agreement can also come from a common beginning ([Began](accord/Began.lean)) or from an exchange of energy at low temperature ([Locks](accord/Locks.lean)).
- **For the statements on black holes:** finitely many states with different energies, and for two sides that they are joined in the state of their temperature. For one side, that all states with the right energy have the same chance. For the evaporating hole as a clock, that the quanta come out by chance as the literature describes it.

## What is not shown

- **A full theory of gravity.** The results for our universe use no model of spacetime. They assume that a theory of gravity obeys the rules of quantum mechanics, and that in it things can be followed from slice to slice or clocks can be compared. The studies of relativity here have a symmetry or finitely many places. They show that a time comes out for closed universes with a big bang, for gravitational waves that act on each other and for matter as we know it, each in a simplified model. The [main page](README.md) lists them.
- **Why our universe is orderly.** In most unchanging states of light the waves are random, as in the light of a glowing body. A clear history with records is rare among them.
- **The number of dimensions and the constants of nature.**
- **Why we feel that time passes.** The moments are all in the state together. Nothing moves from one to the next.

## Known before, and added here

That time could come out of an unchanging state was proposed by Page and Wootters in 1983. That a state brings its own movement along is behind the proposal of Connes and Rovelli in 1994. That an outside time can be left out is known too. Added here are the condition for many clocks with both directions, the counting of states with and without a common time, the price in entropy, the limits on direction and on the number of moments for any energies, and Lean proofs. For our universe the errors for real clocks were added, that the unchanging state and the history can be made from each other, that comparing two clocks is enough to make them agree in any unchanging state, and that comparisons of more than two hands are needed and enough. For light the histories in every unchanging state were added, with bounds for matter and for the size of a closed universe. Each step uses known mathematics, and single steps may be in print where the search did not find them. No priority is claimed. See the lists of prior work on the pages about [our universe](ours/README.md), [light](light/README.md), [clocks](accord/README.md), [direction](direction/README.md) and [black holes](holes/README.md).

The routes that were considered on the way, and why some were not taken, are in [PATHS.md](PATHS.md).
