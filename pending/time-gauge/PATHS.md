# Which ways led to an answer?

30 December 2026 · Working list · Unreviewed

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
| A1 | Can the direction of time be a fact that lasts for ever? | Taken | Not in an unchanging universe of finite length with a separate clock, and not with finitely many states. It can with infinitely many ([Comeback](direction/Comeback.lean), [Growing](direction/Growing.lean), [Unending](direction/Unending.lean)) |
| A2 | Does a common beginning give one direction or two? | Taken | Two, if the beginning is its own reverse ([Janus](direction/Janus.lean)) |
| A3 | Does the existence of a time already imply a special, orderly state? | Taken | Yes. The entropy is below the largest one by at least $Ns^2/2$ ([Costly](direction/Costly.lean)). The reverse is false |
| A4 | Do records give the order of moments without a clock? | Taken | Yes, with the direction ([Blank](direction/Blank.lean)) |
| A5 | How many different moments can there be? | Taken | At most the exponential of the entropy, and there really are many ([Howmany](direction/Howmany.lean), [Manytimes](direction/Manytimes.lean)) |
| A6 | Can all conditions hold at once? | Came up on the way, taken | Yes, in a small universe that is written down in full ([Toy](direction/Toy.lean)) |
| A7 | Could there be a time outside as well? | Came up on the way, taken | Nothing inside can show it ([Redundant](direction/Redundant.lean)) |
| A8 | Can a direction last if clock and rest act on each other and there are infinitely many states? | Came up on the way, not taken | Open. An answer would change how long a direction lasts, and not whether time emerges |
| B1 | Can the energy operator be read off from the state? | Taken | Yes, for every pair of entangled parts with different weights ([Ownclock](holes/Ownclock.lean)) |
| B2 | If so, is there only one way? | Taken | Yes, up to the temperature, if the energies of independent parts add up ([Rulebook](holes/Rulebook.lean)) |
| C1 | Does a two-sided black hole have a time? | Taken | Yes. One side alone has none ([Twins](holes/Twins.lean)) |
| C2 | How does the time of a classical black hole differ from that of a quantum one? | Taken | Endlessly many moments against finitely many ([Disk](holes/Disk.lean)) |
| C3 | Black holes that evaporate | Dropped | The hole and its radiation together are one closed system, and A1, A5 and B1 use nothing about the parts. It would need a model of the radiation and would not change the answer |
| D1 | Exchange of energy that gets weaker with distance | Dropped | Decides which materials are in order, not whether time emerges |
| D2 | More kinds of gravitational waves | Dropped | Further examples of something already known to be possible |
| D3 | Clocks at different rates | Dropped | Changes the length of the period only |
| D4 | Collapse or other changes of quantum mechanics | Dropped | Changes the question |

## Where this ends

The five things that were put in are now settled as far as proofs go. The direction comes from the state. The energy can come from the state. The agreement of clocks singles out the time. The time need not be a circle if there are infinitely many states ([questions](questions/README.md)). Black holes with two sides meet the conditions if the literature is right about their states. The division of the universe into parts is still given, in the black hole and in the crowd of clocks. The [questions](questions/README.md) study needs none.

What is left is not a matter of proof: whether the universe as a whole never changes, whether quantum mechanics holds for it, and why its state is one of the orderly ones. The answer is on the page [Does time emerge from quantum clocks?](VERDICT.md)
