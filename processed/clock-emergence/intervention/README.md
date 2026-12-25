# Can an observer intervene inside one stationary universe?

Research note for the quantum clock networks project · December 23, 2026 · AI-assisted derivations, proofs and checks · Unreviewed

**An observer can have the entire clock, every switch and every clock record and still lack the ability to change one switch consistently.** We obtain an exact limit in a quantum model without naming a first moment. We also construct transformations that succeed with certainty when the observer can touch the physical system being tracked.

This narrows the original question. Reading a clock can resolve which change to make. It does not automatically provide the physical ability to make that change. We can now separate these claims experimentally in the models, and prove how far apart they are. We have not derived an observer's ability to initiate an act or the existence of time from stationary constraints.

## The shortest route through the results

1. **[Give the observer the entire clock](graph/Access.md).** The main result requires no least-disturbance rule. It allows arbitrary operations on everything except the quantum system being tracked and a test reference.
2. **[Make the two switches independent](graph/README.md).** What a clock reading adds to choosing between possible changes, and the cost of making those choices agree with a permanent part of the state description.
3. **[Test the previous counterexample](constraints/README.md).** Two models with identical observable predictions give opposite answers about reversible interventions. One has explicit switch symmetries inside one fixed physical law. Those symmetries require remote access.
4. **[Try to send an independent quantum choice](quantum/README.md).** Sharp bounds on convincing conditional transfers and on whether an untouched memory can recognize their success.
5. **[Stress-test every classical table](classical/README.md).** An equilibrium imitation exists for every strictly positive finite classical table. In the binary case a network with just three neighbors per spin suffices. Two neighbors fail in general. This uses potentially exponential hidden hardware and tuned couplings.

A [separate calculation](constraints/Cycles.md) asks when two reversible switches can commute while preserving each other's records. It relates a familiar four-setting correlation inequality to three precise measures of incompatibility. It assumes uniform states within the settings.

## Why flipping a bit can fail

Imagine three positions linked like two rooms attached to a common hall. A quantum system must agree across each doorway according to a rule set by its switch. A doorway can be described from either side with inverse rules. The names of the rooms have no dates.

Both switches off is one permitted test configuration. The system then agrees across all three positions. With one switch on, it must differ across that doorway. If the operator changes only the displayed switch, the original correlations no longer satisfy the rule. Giving the operator every clock register, every switch and unlimited private memory does not fix this problem.

Here **success** means that the resulting state passes the full check for the requested switch assignment and the unchanged physical law. The operator has to handle an unknown quantum input. Failed trials count. These are exact worst-case optima for the three-position example.

| Permitted operation | Best guaranteed success | What makes the optimum possible |
|---|---:|---|
| Touch the whole apparatus, preserve the clock's position probabilities | $5/9$ | The bare flip already attains this. |
| Touch the whole apparatus and allow any clock distribution | $2/3$ | Concentrate the clock on the larger side of the cut. |
| Also allow the required joint operation on the tracked system | $1$ | Change the carrier on one side consistently with the fixed constraint. |

The middle line is particularly generous. The observer is permitted to discard some of what made the clock useful. Even then the switch is imperfect. For unequal position probabilities the unrestricted apparatus-only ceiling is the total probability on the heavier side of the doorway. More generally we give a largest-eigenvalue formula for a two-level system, including a sharp operational distance to the nearest perfect edit. These are limits under specified laboratory access, without a limit on the laboratory's cleverness.

## What the measurement actually buys

For two switches acting on different axes of the same quantum bit, choose the reversible adjustment closest to simply flipping each bit. The two best adjustments can conflict. If we separately optimize for every outcome of a clock reading, the conflict disappears exactly when each reading narrows the possible clock positions to one position or two joined by one edge. This extends to any finite tree under the stated rotation assumptions.

There are two important qualifications.

- The rule for deciding which adjustment is best is an extra assumption. A different rule that favors the largest region left exactly unchanged admits mutually compatible changes with no readout.
- When the apparatus storing the reading is inside one fixed coherent stationary space, the optimal changes for the different readings generally cannot be carried out together. On three equal positions, even optimizing the readout itself, at least one of the two switch tests has error at least $(1-\sqrt2/3)/2$, about **26.43%**. An explicit four-symbol readout attains this bound with separate optimal devices.

That percentage tests the desired conditional quantum changes while staying in the stationary space. It answers a different question from the table above, which tests membership in the stationary space with the tracked system inaccessible. The percentages should not be added.

## How far the argument against measurement goes

The [previous joint test](../Joint-test.md) established the risk of confusing different equilibria with interventions. We now impose the stronger demand that every switch be a reversible symmetry of **one** physical model, preserving other switches and all protected records. A model with a hidden selector passes. Remove that selector by summing it out and every visible probability stays identical. The resulting smaller model fails even if arbitrary global reversible actions are allowed. The eigenvalues of the setting blocks cannot match.

In the passing model the required generator must involve at least three sites in some of its terms, provided the selector coordinates and each energy term are conserved. The lower bound is attained. The operation can reach another lab's lamp. A conditional pattern of responses therefore establishes neither that such an operation exists in the underlying device nor that the apparent source lab has access to it.

The quantum study tests a complementary possibility. If a clock reading could deliver an independent unknown quantum bit to a separate receiver along one fixed generator, could the receiver identify successful readings using a separate untouched memory? Under the stated joint independence condition, perfect conditional transfer is possible on at most half the trials. The receiver's memory can do no better than always predicting failure. Both bounds are tight. Independence of each pair of systems taken separately can give the wrong answer.

## Assumptions and the next unresolved question

No result assumes a direction of time, a schedule of clock readings, a blank initial memory, a preferred endpoint or a channel already ordered between the two labs. There is structure in the inputs. The clock graph supplies undirected adjacency, the switches have defined physical locations and roles, and the laboratory has an explicit set of accessible systems. The coherent input is a resource for testing a proposed transformation. A mathematical map between allowed states specifies an alternative. It does not explain who can implement that alternative or when.

The remaining problem is concrete. Can the same stationary law identify an internal agent and make the required joint carrier interaction available to it, in a way that distinguishes operation from a global symmetry? An interesting test would allow a local coupling to the shared carrier at one clock configuration, while prohibiting independent control of every other configuration. One must derive the effect on the rest of the solution from the same constraint, and explain why the agent can activate the coupling without an externally scheduled pulse. Simply permitting a global unitary or prescribing which side receives the signal would settle that choice by assumption.

## Checks and scope

[verification.txt](verification.txt) records 6 new Lean files, 42 named axiom reports and 5 exact calculation scripts. The scripts cover 82,944 microscopic configurations of the previous model, 10,082 small cycle tables, 85,787 supports on 1,441 labeled trees, 4,116 possible small readout matrices, 3,179 quantum parameter cases, and additional checks. The latter two grids are examples, not exhaustive over the continuous parameters.

From the repository root run

~~~sh
python3 -B pending/clock-emergence/intervention/verify.py
~~~

Use Python 3.10 or later with assertions enabled and Lean 4.24.0 on the search path, or set the variable **LEAN** to its executable. The [runner](verify.py) reuses the [previous verifier](../verify.py) for the pinned Mathlib cache and axiom audit. It does not fetch dependencies. The [previous instructions](../README.md) describe that cache.

The Lean checks cover finite algebraic reductions, support arguments and bounds. The full quantum operator reductions, physical constructions, graph geometry, and universal classical construction include written proofs outside Lean. The examples are synthetic. The results have not received independent review, a comprehensive priority search or experimental testing.
