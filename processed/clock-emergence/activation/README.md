# Can an observer activate an interaction in a stationary universe?

December 24, 2026 · Quantum clock networks · AI-assisted research notes · Unreviewed

**A stationary law can make an interaction depend on a switch, even when the switch is a physical part of the law. We still have no derivation of an observer initiating it, or of time beginning with a clock measurement.** The models below separate several ideas that initially looked like a single event.

- A switch value can label different correlations in one state.
- A physical interaction can mix the switch values in the energy operator.
- A device may be able to record or change something while satisfying the same law.
- An observer might initiate such a change and experience its consequences in a history.

Each of the first three passes at least one test below. None implies the fourth. All examples are finite and synthetic.

## The most direct test of the original hypothesis

Imagine a clock with three possible positions, two switches and a quantum bit whose relation between positions depends on those switches. The positions have no dates. The rule on each link can be read from either end by inverting the matrix. One further rule excludes a particular joint switch outcome at the middle. It selects no starting position. This is the [unmarked model](contact/README.md).

Three solutions have a sharp branching origin, one for each possible position. In such a solution, switching a setting in a conditional comparison leaves the tracked bit unchanged on one side and changes it on the other. A device cannot assume it knows which solution it has. The solutions overlap, and the same law admits coherent combinations with no definite origin.

**A perfect position measurement can destroy the conditions it was supposed to reveal.** Give the reader unrestricted operations on the clock and private memory. It can even replace the clock. It cannot touch the switches or the tracked bit. Use an arbitrary unknown carrier input and require a record accurate on the position basis. Test whether the returned coherent system still obeys the law.

| Three equally weighted positions and perpendicular rotations | Smallest possible failure or proved lower bound |
|---|---:|
| Perfect record, keep every position in place, link rules alone | Exactly 66.67% |
| Perfect record, rebuild the clock freely, link rules alone | Exactly 38.56% |
| At least 99% accurate, rebuild freely, link rules alone | At least 22.70% |
| Perfect record, rebuild freely, full unmarked law and known middle origin | Exactly 39.97% |

The [proof and general formula](contact/Reader.md) also show that a clock-only device preserving all link rules exactly must be the identity on the whole clock and can learn nothing, even given one known sharp origin. The setting words must all be available, and the instrument has to work on unknown inputs. This is a protection result about one chosen physical law. A detector included in a different interaction, a leaky measurement or a reader with access to other systems has a different test.

## Where the extra structure comes from

| Question | Result | Remaining input or limitation |
|---|---|---|
| Can the observer and the tracked bit interact through a dial alone? | [Three dial labels suffice](trigger/README.md). Pairwise couplings force an exact entangling comparison. Two labels cannot implement the same idle-versus-active task. | One coupling routes the carrier conditionally. The example conserves the switch and permits either comparison direction. |
| Can the same comparison coexist with redundant, perfectly readable clock records? | For this exact coherent solution space, $m$ separate copies of a dial bit require at least one interaction touching $m+2$ subsystems. A construction attains the threshold. | The [record theorem](trigger/README.md) fixes the subsystem count, coherence and full ground space. Extra mediators and ordinary classical records can change the answer. |
| Is a single point of contact enough for a real switch edit? | In the [earlier model](../intervention/graph/README.md), touching the switched leaf suffices. A middle-only contact reaches 64.76% on the three-position test. Coherently rerouting one third of the amplitude **weight** through that contact can reach certainty. | [The access proof](support/README.md) distinguishes possible transformations from a schedule for executing them. These are switch-edit probabilities, unlike the measurement failures above. |
| Can the law select an order without an origin label? | [Local switch constraints](contact/README.md) force a rooted tree when each switch has an exact endpoint of coherent agreement. Without prescribed endpoints the entire solution space is spanned by overlapping rooted alternatives. | The graph, switch basis, couplings and coherence tests are inputs. A branching order has no duration, and coherent states need not have a sharp origin. |
| Can one determine the origin by reading the clock? | [No guaranteed information](contact/Readout.md) from the clock alone for unknown input. On three positions a joint measurement can sometimes identify a promised origin without error. A separate entangled partner can sometimes select one. | Identifying an origin and selecting a conditional state use different resources. Neither establishes that an origin occurred. |
| Can an observer use clock position to control something? | [Yes for a known origin](contact/Access.md). Two incident switches can be made to agree perfectly while each stays fair. Switch access alone cannot do this. | The device uses coherent position control. It does not need to store a reading, and no activation mechanism is supplied. |
| Must every universal controller fail? | On three positions any device on the entire apparatus that preserves every allowed state within the solution space acts trivially there. A star with seven leaves always has a measurable collective property under this access model. | The [criterion and counterexamples](contact/Access.md) grant all apparatus operations, excluding the tracked bit. A collective property need not be a particular physical switch. |
| Can the switch itself participate in the interaction? | A [stationary ring](witness/README.md) has a switch that flips at a single contact. Only one microscopic crossing couples to the carrier. Opposing contributions to the switch current cancel exactly. | A perfect value-preserving record costs 50% failure of the original ground test. Including a copy in a different law restores consistency. Circulation supplies no decision or preferred future. |

## What would count as progress beyond these tests?

No result starts with an ordered communication channel, a pulse time, a first clock position or a prepared blank at one endpoint of a history. There are substantial inputs. We specify what the subsystems are, which observables are switches and clocks, the energy constraints and a criterion for control. A proposed input and output of a mathematical channel are tests of admissible transformations. Calling that channel a process already taking place would import exactly what is at issue. In particular, every positive penalty in the zero-energy constructions annihilates the allowed state. Its off-diagonal entries alone cannot establish an ongoing act.

The next concrete test would put a **physical reader, its own selectable setting and the carrier in one fixed bounded-size interaction model**, allowing extra mediators rather than giving the reader an external operation. Require coherent control on independent test inputs, a separate verifiable record, and evidence that changing the setting has a direction distinguishable from the inverse comparison. Test the same state against an alternative stationary law that reproduces its records. The many-copy bound above explains why simply appending perfect records to the current exact code will fail with only pair interactions. A successful model would still have to explain the physical status of selecting the setting.

## Reproduction and scope

From the repository root, with Python 3.10 or newer and the local Lean 4.24.0 toolchain available, run

~~~sh
python3 -B pending/clock-emergence/activation/verify.py
~~~

Set the environment variable **LEAN** to the executable if it is outside the search path. The [runner](verify.py) imports the [existing dependency and audit helpers](../verify.py) and uses the compiled Mathlib cache described in the [original instructions](../README.md). It does not download packages. [verification.txt](verification.txt) records seven Lean files, 72 named axiom reports and four calculation suites. All reported dependencies were standard Lean axioms or no axioms. The checks include all 23 tree shapes on three through seven vertices, with one finite rank certificate per shape. The direct proofs address continuous parameters under their stated assumptions.

The Lean files verify selected graph, operator and inequality arguments. The complete physical reductions, some general theorems and their interpretation remain written arguments. The linked notes cite relevant precedent. There has been no comprehensive priority search, independent peer review, or experimental verification.
