# Does time emerge from quantum clocks?

30 December 2026 · The answer so far · Unreviewed, with Lean checks

**It can, and there is an exact condition for it. A universe that never changes can contain a complete time, with moments, a law, one time for all clocks and an order from earlier to later. A crowd of clocks that run at one rate has a common time exactly if the pairs of clocks agree on average. In most unchanging universes in which every clock keeps its own energy, they do not. The direction needs records as well. A black hole with two sides, as the literature describes it, contains a time too. So the sentence "time emerges from quantum clocks" is proved as a statement about what is possible and when, and it is disproved as a statement about every quantum universe. If observers can only compare things inside the universe, nothing they see can tell them whether there is a time outside as well.**

The theorems in the table are checked by Lean, for systems that obey the rules of quantum mechanics. What they take for granted is listed below.

| Statement | Answer | Theorem |
|---|---|---|
| A universe that never changes can contain a complete time | Proved | [Toy](direction/Toy.lean) `everything`, [OneTime](accord/OneTime.lean) `emerges` |
| Every unchanging universe with clocks has a common time | **Disproved** | [Mostly](accord/Mostly.lean) `mostly`, [Thermal](accord/Thermal.lean) `none`, [Drifts](accord/Drifts.lean) `nothing` |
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
| Clocks come to agree by chance | **Disproved**, up to a chance that falls exponentially with the number of clocks | [Payment](direction/Payment.lean) `chance`, `price` |
| A question inside can show whether there is also a time outside | **Disproved**, for questions that compare things inside with each other | [Redundant](direction/Redundant.lean) `undecided` |

## How the pieces fit together

1. Take a universe that never changes as a whole. The equation of Wheeler and DeWitt says this about a closed universe.
2. Let it contain many clocks, with hands that turn at one rate. If the pairs of clocks agree on average, the state is a sum of moments, and the energy leads from each moment to the next. The average hand shows which moment it is. All clocks show it equally well if all pairs agree equally well.
3. If the pairs do not agree, nothing in the universe shows what the clocks show. A single clock can still have a time of its own, but there is no common one.
4. If the universe has two entangled parts, its state supplies an energy: minus the logarithm of the weights, times one constant. Many other energies would leave the state unchanged as well. This one is singled out by three natural demands. For a black hole with two sides it is the known energy, and the constant is the temperature.
5. If something keeps records, the state also says what is earlier. This direction is a property of the state. It does not last for ever if the state has a finite length and clock and rest do not act on each other. If they do, it can, with late moments that weigh less and less.
6. Clocks that agree have an entropy below the largest one. In full disorder there is no common time.
7. No comparison of things inside depends on a time outside. One can add such a time or leave it out, and no answer changes.

## What this means for our universe

Our clocks do agree. The best atomic clocks in different places keep the same time to better than one part in $10^{17}$, after known corrections. So the condition is met as far as anyone can check it, which is for our stretch of the history. If the universe as a whole never changes and quantum mechanics holds for it, then our time is in the state of the universe, and it is what the clocks share. It is not needed as an extra ingredient.

The two "ifs" are physics, and mathematics cannot remove them. It also cannot refute somebody who says that there is a time outside as well, because this makes no difference to anything inside. In this sense the question whether time is *only* emergent has no answer, and proofs cannot go further here. What remains for observation is whether quantum mechanics holds for very large systems, and in the end for the universe as a whole.

## What is taken for granted

- **Quantum mechanics.** The universe has a state in a space with inner products, and probabilities are squares.
- **The universe as a whole never changes.** For a closed universe this comes out if general relativity is treated like other theories in quantum mechanics. It is not an observation.
- **What the clocks are.** The hands are given in the criterion, and so are the two parts of a pair. If one starts from a single question about the universe, no clock and no parts are given ([questions](questions/README.md)).
- **One rate.** The hands of a crowd turn at one rate, and their zero points fit together. The time of a crowd is then a circle. A longer time needs slower hands.
- **What observers can do.** They are part of the universe and can only compare things in it with each other.
- **That the state is one of those with a time.** Most are not. This can come from a common beginning ([Began](accord/Began.lean)) or from an exchange of energy at low temperature ([Locks](accord/Locks.lean)). Why our universe is in such a state is not explained.
- **That black holes have finitely many states with different energies**, and that two sides are joined in the state of their temperature.

## What is not shown

- **Gravity without a symmetry.** The studies of relativity here have a symmetry or finitely many places. They show that a time comes out for closed universes with a big bang, for gravitational waves that act on each other and for matter as we know it, each in a simplified model. The [main page](README.md) lists them.
- **The number of dimensions and the constants of nature.**
- **Why we feel that time passes.** The moments are all in the state together. Nothing moves from one to the next.

## Known before, and added here

That time could come out of an unchanging state was proposed by Page and Wootters in 1983. That a state brings its own movement along is behind the proposal of Connes and Rovelli in 1994. That an outside time can be left out is known too. Added here are the condition for many clocks with both directions, the counting of states with and without a common time, the price in entropy, the limits on direction and on the number of moments for any energies, and Lean proofs. Each step uses known mathematics, and single steps may be in print where the search did not find them. No priority is claimed. See the lists of prior work on the pages about [clocks](accord/README.md), [direction](direction/README.md) and [black holes](holes/README.md).

The routes that were considered on the way, and why some were not taken, are in [PATHS.md](PATHS.md).
