# Does time emerge from quantum clocks?

30 December 2026 · The answer so far · Unreviewed, with Lean checks

**It can, and there is an exact condition for it. A universe that never changes can contain a complete time, with moments, a law, one time for all clocks and an order from earlier to later. Its clocks have a common time exactly if they agree with each other in pairs, and most unchanging universes have none. The direction needs records as well. A black hole with two sides has a time, and brings its own energy along. So the sentence "time emerges from quantum clocks" is proved as a statement about what is possible and when, and it is disproved as a statement about every quantum universe. Whether our universe also has a time outside of it cannot be decided by anything that happens in it.**

Every line of the table is a theorem that Lean has checked, for systems that obey the rules of quantum mechanics. What the theorems take for granted is listed below.

| Statement | Answer | Theorem |
|---|---|---|
| A universe that never changes can contain a complete time | Proved | [Toy](direction/Toy.lean) `everything`, [OneTime](accord/OneTime.lean) `emerges` |
| Every unchanging universe with clocks has a common time | **Disproved** | [Mostly](accord/Mostly.lean) `mostly`, [Thermal](accord/Thermal.lean) `none`, [Drifts](accord/Drifts.lean) `nothing` |
| A single question about the universe has a time of its own | Proved for almost every question, if some state never comes back. Different questions have different times | [Beats](questions/Beats.lean) `all_or_none`, [Typical](questions/Typical.lean) `typical` |
| There is an exact condition for a common time of many clocks | Proved: the pairs of clocks agree | [Whether](accord/Whether.lean) `criterion`, `time` |
| The common time is unique | Proved | [Accord](accord/Accord.lean) `only`, `same` |
| Everything else changes by Schrödinger's equation in this time | Proved | [OneTime](accord/OneTime.lean) `law` |
| An energy has to be put in | **Disproved** for two entangled parts with different weights. The state gives the energy, and there is only one rule for it | [Ownclock](holes/Ownclock.lean) `unchanging`, [Rulebook](holes/Rulebook.lean) `only` |
| A black hole with two sides has a time | Proved, if it has the state and the energies that the literature gives it | [Twins](holes/Twins.lean) `unchanging`, `own_time`, `has` |
| One side of it alone has a time | **Disproved** | [Twins](holes/Twins.lean) `one_side` |
| Earlier and later can be read from the unchanging state | Proved, if it contains records | [Blank](direction/Blank.lean) `before` |
| The law gives the direction of time | **Disproved** for laws that also work backwards | [Janus](direction/Janus.lean) `allowed`, `opposite` |
| A direction can last for ever | **Disproved** in an unchanging universe of finite length whose clock does not act on the rest. Possible with infinitely many states | [Comeback](direction/Comeback.lean) `no_lasting`, [Growing](direction/Growing.lean) `finite`, [Unending](direction/Unending.lean) `grows` |
| There can be as many moments as one likes | **Disproved** at finite entropy. Proved for smooth spacetime in the simplest theory of gravity | [Howmany](direction/Howmany.lean) `entropy`, `told`, [Disk](holes/Disk.lean) `unlimited` |
| A common time comes about by chance | **Disproved**, up to a chance that falls exponentially with the number of clocks | [Costly](direction/Costly.lean) `price`, [Likely](direction/Likely.lean) `both_ways` |
| Something inside can show whether there is also a time outside | **Disproved** | [Redundant](direction/Redundant.lean) `undecided` |

## How the pieces fit together

1. Take a universe that never changes as a whole. The equation of Wheeler and DeWitt says so for a closed universe.
2. If its clocks agree, its state is a sum of moments, and the energy leads from each moment to the next. The clocks show which moment it is. All clocks show the same time, and there is no other.
3. If the clocks do not agree, nothing in the universe shows what the clocks show. A single clock can still have a time of its own, but there is no common one.
4. The energy that leads from moment to moment is itself in the state if the universe has two entangled parts. It is minus the logarithm of the weights, times one constant. For a black hole with two sides it is the known energy, and the constant is the temperature.
5. If something keeps records, the state also says what is earlier. This direction is a property of the state. It needs blank registers, and it does not last for ever if the state is finite and clock and rest do not act on each other.
6. A common time and a direction both need an entropy below the largest one. In full disorder there is neither.
7. Nothing inside depends on a time outside. One can add such a time or leave it out, and no answer changes.

## What this means for our universe

Our clocks do agree. The best atomic clocks in different places keep the same time to better than one part in $10^{17}$, after known corrections. So the condition is met as far as anyone can check it, which is for our stretch of the history. If the universe as a whole never changes and quantum mechanics holds for it, then our time is in the state of the universe, and it is what the clocks share. It is not needed as an extra ingredient.

The two "ifs" are physics, and mathematics cannot remove them. The second part of the answer is as firm as the first: whoever says that there is also a time outside cannot be refuted, because this makes no difference to anything. That is the end of this road for proofs. What remains for observation is whether quantum mechanics holds for the universe as a whole.

## What is taken for granted

- **Quantum mechanics.** The universe has a state in a space with inner products, and probabilities are squares.
- **The universe as a whole never changes.** This follows from general relativity if it is treated like other theories in quantum mechanics. It is not an observation.
- **What the clocks are.** The hands are given in the criterion, and so are the two parts of a pair. If one starts from a single question about the universe, no clock and no parts are given ([questions](questions/README.md)).
- **That the state is one of those with a time.** Most are not. This can come from a common beginning ([Began](accord/Began.lean)) or from an exchange of energy at low temperature ([Locks](accord/Locks.lean)). Why our universe is in such a state is not explained. Any theory in which the state is given freely leaves this open.
- **That black holes have finitely many states** and that two sides are joined in the state of their temperature.

## What is not shown

- **Gravity without a symmetry.** The studies of relativity here have a symmetry or finitely many places. They show that a time comes out for closed universes with a big bang, for gravitational waves that act on each other and for matter as we know it, each in a simplified model. The [main page](README.md) lists them.
- **The number of dimensions and the constants of nature.**
- **Why we feel that time passes.** The moments are all in the state together. Nothing moves from one to the next.
- **A direction for ever when clock and rest act on each other** and there are infinitely many states.

## Known before, and added here

That time could come out of an unchanging state was proposed by Page and Wootters in 1983. That a state brings its own movement along is behind the proposal of Connes and Rovelli in 1994. Added here are the exact condition for many clocks with both directions, the counting of states with and without a time, the price in entropy, the limits on direction and number of moments that need no assumption on the energies, and Lean proofs for all of it. Each step uses known mathematics, and single steps may be in print where the search did not find them. No priority is claimed. See the lists of prior work on the pages about [clocks](accord/README.md), [direction](direction/README.md) and [black holes](holes/README.md).

The routes that were considered on the way, and why some were not taken, are in [PATHS.md](PATHS.md).
