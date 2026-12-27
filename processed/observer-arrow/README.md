# Can reading a quantum clock select a direction of time?

Research notes · December 25, 2026 · Unreviewed, AI-assisted mathematics

**Two clock displays can select a unique ordering together even when neither can do so alone. The same ordering can win when none of the systems being ordered interact with one another.** That is the strongest result in this round. It establishes a way to infer an order from a measurement context and a concrete failure of the inference from unique order to physical causation.

The original question remains open. No result here makes an observer initiate a particular act, produces a single outcome, or proves that time begins with measurement. We did find stronger tests for what an internal observer could verify without a blank memory or an external schedule.

## The experiment in ordinary language

Imagine several devices arranged along a line with no designated beginning. Each has a quantum question and a separate stored answer. There are also two clock displays. All signs are individually random. There are no timestamps.

Try every possible ordering of the questions. For each proposed list, compute how well its quantum predictions match **all the specified answers together**. The order is an argument of a mathematical test. There is no assumption that anyone has already performed the list. In the basic model, every order gives the same probabilities for the answers in isolation, and passes the usual test for consistent quantum alternatives. Comparing the alternatives to the physical answer registers gives a different result.

| Information available | What best fits the records |
|---|---|
| Neither display | The two directions tie |
| Either display alone | The two directions still tie |
| The displays agree | One unique order |
| The displays disagree | Its exact reverse |

This holds for any finite path length in [the two-display model](history/Joint.md). The displays are ordinary two-level systems with fixed interactions. The law has no hidden direction switch. Both answers occur equally often in the same equilibrium ensemble, and the joint sign can be checked repeatedly without changing that ensemble. Every degree of freedom has full support. No empty log, pure starting state, preferred first reading or control pulse is prescribed.

There is a substantial design input. The questions use the two complementary clock components on opposite sides of each device. Those tests can touch neighboring answer registers. Reflect the line and exchange the clock axes and the design is unchanged. The geometry and the association of sides with axes are supplied. Treating the selected end as the past would add a premise.

## What the internal observer can verify

Now hide one of the two displays. Connect it through an observer with a writable memory, a physical command, a target and a separate witness to a stable archive. The archive has no direct connection to the setting or the command. Give the observer the other clock display and the remote archive.

* The two available signs still select an ordering in the exactly solved model. Reversing the actuator reverses the winner for the same visible answers. Removing the sign interaction at the target makes the directions tie.
* In [a connected twelve-cell example](history/Joint.md), the target-positive probability differs by **more than 80.97 percentage points** between the two conserved internal settings. This comparison uses the whole target state in each setting sector, with no selection of clock readings. The remote archive guesses the setting with accuracy **above 83.21%**. The preferred global order persists under the additional contacts. The individual-display ties are exact in the unperturbed model, with only small deviations guaranteed after the contacts are added.
* The setting and archive are both conserved. Either predicts the other equally well. The model verifies physical contact within a calibrated class and distinguishes stationary alternatives. It gives no mechanism by which the observer decides to exchange them.

### The counterexample that matters most

Remove the physical links **between the ranked cells**, keeping the clock reader and observer. The ranking survives. Indeed the state of the ranked cells can be independent of the displayed signs. All the preference then comes from the way the questions use the shared clock correlations. A reading changes which description fits the records without showing that one event influenced another.

The distinction can also go the other way. An equilibrium system with two equally strong readers of complementary clock signs can have informative permanent displays and no preferred orientation. In the single-axis model, an unequal bare clock calibration with no reader can reproduce the entire reduced clock evidence. [The reader bounds and counterfeits](history/Reader.md) explain exactly which assumptions are needed to exclude these cases.

## Mathematical results

| Question | Result and scope |
|---|---|
| Can a ranking be identified without an input chronology? | [The ordering theorem](history/README.md) derives every pair score and the global winner. A nonzero clock correlation difference fixes all adjacent comparisons. Every other permutation has strictly lower global score. The proof applies to a specified path family. |
| How strongly must a reader affect that ranking? | [The equilibrium bound](history/Reader.md) gives the exact minimum score preference at any given accuracy over arbitrary finite readers coupled through one sign of a symmetrically calibrated clock. One conserved spin attains it. |
| Can both clock readings be internal? | [The joint construction](history/Joint.md) makes the contrast equal to the product of the readers' guessing advantages times their parity. [The direct connection](history/Bridge.md) proves strict evidence along a physical sign path and a stability bound for connecting all the cells. |
| Can a single order fit perfectly? | [The exact-record criterion](history/Exact.md) gives an elimination algorithm, an entropy cost for rejecting swapped neighbors, and a restriction from independent copies. If the entire record bank preserves the occupied space and one order fits perfectly, **every order does**. Uniqueness of a best approximate fit is a strictly weaker claim. |
| Can the observer change its command and keep a trustworthy external report? | [The five-spin study](witness/README.md) obtains an exact tradeoff in an isolated ground sector. At a 4 to 1 coupling ratio the fault test is 96.89% accurate. Even an arbitrary observer-only operation has at most 6.23% probability of passing the opposite stationary test. In an odd chain the general bound is attained at every energy for the paired alternatives. |
| Can a closed reversible comparison carry one-way influence? | [The return-path theorem](orientation/README.md) forces a compensating route across every separating cut at complete coverage. A one-way classical signal can conceal a perfect reverse bit in a different quantum basis. This is a graph of dependencies between laboratories identified across sections, with no assertion of a loop in time. |
| Does one observer having more information make it later? | [The archive construction](archive/README.md) realizes any finite ranking, including ties and incomparability, in a stationary exchange network. A stronger observer can reproduce a weaker observer's complete quantum evidence on arbitrary inputs. This still fails to establish a temporal sequence. |

These models are distinct unless their combination is proved explicitly. In particular the 96.89% and 6.23% figures are for the isolated five-spin test. They are **not** assumed to hold after attaching the clock and archive.

## What would discriminate a stronger theory?

The two displays already commute with the stationary energy, so an unread projection of either display leaves the ensemble unchanged. A claim that this projection itself starts time cannot be inferred from that ensemble. An actual theory of onset would need a prediction beyond selecting a conditional state.

The next discriminating question is whether a resident with access only to the specified physical contacts can alter an internal setting while preserving independently audited input data and leaving a report that distinguishes that act from a change in the selected stationary sector. The report would need to exclude the competing equilibrium model even when the competing model matches the observed clock correlations. The results here identify why three simpler proposals fail. A unique list can survive disconnection, predictive asymmetry can hide a return route, and a reliable archive can make local switching harder.

## Verification

[verification.txt](verification.txt) records **13 Lean files, 109 named theorem checks and six calculation suites**. The [runner](verify.py) checks the local manifest, invokes Lean 4.24.0 with trust level zero and warnings as errors, and allows only standard Lean axioms in the reported dependencies. It uses the existing compiled Mathlib cache in [the cycle-obstruction project](../../papers/cycle-obstruction/formal/lakefile.toml). From the repository root with Python 3.10 or newer and the pinned Lean executable on the search path, run

~~~sh
python3 -B pending/observer-arrow/verify.py
~~~

Set the environment variable **LEAN** to the executable if needed. The runner does not fetch dependencies or update the project. The tests include 7,040 explicit quantum branch calculations, 502 nonempty edge-reversal patterns, exact thermal matrices, certified exponential remainders, 180 chain cuts, every labelled preorder through four observers, and complete small transfer tests.

Lean checks selected algebraic, order, operator and inequality steps. The general physical reductions, equilibrium entropy arguments, interpretation and some spectral estimates are written proofs. Details and relevant literature are in each note. There has been no independent peer review, exhaustive priority review or experimental validation.
