# Can an internal observer choose, act and keep proof?

December 25, 2026 · Quantum clock networks · AI-assisted research notes · Unreviewed

**A stationary system can favor the right command, contain the corresponding physical interaction and carry evidence of it. We did not derive an observer initiating a particular act and retaining proof of that event.** There is a concrete reason to be skeptical. An apparent response can go from 0% to 100% at a clock reading even when the complete physical state of the target and its record stays unchanged.

The positive results are about what can coexist in a single law. The negative results rule out particular stronger interpretations under explicit conditions. They do not prove that all forms of internal agency are impossible or that time has to be fundamental.

## Start with the counterfeit

Imagine a set of photographs. In half, a lamp is on. A log agrees with the lamp in every picture. A dial decides which photographs count as “the observation.” One setting can select just the pictures with the lamp on. Another can select just those with the lamp off. Both settings show the observation mark equally often.

The observer now appears to have perfect control, with an infallible independent log. The lamp and log never had to change. The [sampling theorem](direction/Sampling.md) realizes that example within one stationary quantum sector and gives a sharp bound between the two extremes. It identifies two checks that equal observed clock frequencies miss.

1. **Does the clock sample all allowed alternatives equally?** Include alternatives distinguished by the stored answer, even when they have not been separately prepared.
2. **Can the log be read without leaving the allowed space of solutions?** A reliable answer at one dial position can be incompatible with the state that ties the dial positions together.

If both checks pass exactly and the agent cannot touch the log, the conditional target response can change by at most twice the report error. A perfect report means zero change. This is a restriction on an **untouched** witness. A device allowed to change its memory or interact with the witness is a different case.

## The strongest construction

The [seven-bit response model](direction/README.md) has a physical switch, two occupied memory slots, a target, an internal stimulus, a goal and a two-position dial. The switch interacts with the target. One region favors target agreement with the stimulus, the other favors agreement with the goal. No term connects the switch directly to either answer. The energy law mixes switch values. There is no first dial position, clock pulse, or prescribed initial memory.

Solving the whole law gives the following results for every lowest-energy state, even with arbitrary quantum data in the old memory.

| Test | Result |
|---|---:|
| Switch favors the command that meets the goal at the switch region | $400/596$ or 67.11% |
| Target meets the goal at the record region | $225/229$ or 98.25% |
| Weight of the record region | $229/825$ or 27.76% |
| Joint read of three slots recovers the command in that region | 100% |
| Separate target and stimulus signs identify the executed transformation sign there, within the two-wiring model | 100% |

Reverse the wiring and the favored command reverses. The score stays the same. The model behaves as if the observer compensated for the fault. There is no evidence of a sequence in which it discovered a fault and corrected it. In fact **no change within the allowed sector can alter those success odds**. The low-energy condition also enforces a perfect stimulus–target correlation in one region. We did not assume a blank memory, but the device uses that correlation and its specially arranged interactions.

A stronger identification test fixes the onsite terms and restricts the unknown link to the slots and target. Within that class, stationarity of the **full normalized ground projector** fixes every matrix element of the actuator. An arbitrary static table of reports does not. One end of the link admits a command change on one slot. The inverse relation requires a majority on three slots. The physical distinction is concentrated versus distributed control. Treating the simpler end as earlier would add a premise.

## Three obstructions and the ways around them

### 1. A record of the rule can survive even when a record of the outcome cannot

[The retention theorem](direction/Retention.md) gives an exact criterion for a stable, truthful binary record in a fixed eigenspace. Project the yes and no events into that space. They must occupy orthogonal subspaces. With access to the whole apparatus that condition also suffices. For a specified local memory there is a further distinguishability test.

In the seven-bit model a stable observer can guess “success” and be right 98.25% of the time. **No compatible stable record distinguishes even one failure statistically** in that sector. A perfectly truthful unrestricted projection is possible if its unread measurement may violate the sector constraint. The smallest worst-case probability of doing so is about 0.965%. This is a price for a projective readout, with no external repair. The exact accuracy versus disturbance curve is in the proof.

### 2. A verifiable action and a selectable action need different access

The [four-action audit](audit/README.md) lets an inaccessible fault replace a command by an omission or another operation. A separate display has no command or fault wire. It certifies the actual coupling exactly at zero energy. In a specified full-rank equilibrium ensemble it scores **91.36%** versus **25%** for every competitor diagonal in the dial that respects the same restrictions on contacts. The comparison fails if an adversary is free to hand-pick a stationary state or add forbidden interactions. The law is reversible. A perfect result identifies a coupling without deciding which end came first.

Changing any perfect alternative into another at fixed fault and calibration requires access to at least five subsystems. A unitary on exactly five suffices as a mathematical comparison. Adding an interaction to force a coherent combination sacrifices the independent nature of the pointer. More generally a unique lowest-energy state with a balanced binary choice and perfect report needs a simultaneous interaction of norm at least half the energy gap, where all other terms must commute with at least one of the two signs. The example attains this bound.

The [local choice analysis](choice/README.md) treats arbitrary pure alternatives with a local action marker. When an inaccessible witness has different states in those alternatives, no deterministic local change of their populations stays in their two-dimensional space. A single symmetric 99%-accurate witness caps the unconditional probability of passing the opposite-branch test at 3.96%. The notes give the optimal cost for noncommuting witness states, the exception when failures may be discarded, and a model with many mutually correlated reports and bounded-size interactions.

### 3. A working actuator can be indistinguishable from a disconnected one

The [pairwise model](mediator/README.md) answers the previous [activation study](../clock-emergence/activation/README.md) with one 90-position dial and five physical bits. Every interaction involves the dial and at most one bit. A coherent link implements a controlled flip on arbitrary target inputs and exchanges old memory with the lever. The same memory answer is available at 22 readings per ring. The policy register is conserved.

One counterfeit leaves the target completely disconnected. For a family of full-rank **material** inputs, it reproduces **every** joint test at any definite dial reading, even at every auxiliary reading. [The reader analysis](direction/Counterfeit.md) shows how the answer changes when we allow measurements across dial positions, with equal prior odds.

| What the reader may do | Best accuracy or condition |
|---|---|
| Measure at a definite reading, including arbitrary joint material tests | 50% |
| Use any coherent global test | 73.065% |
| Preserve both candidate density matrices, with arbitrary additional systems | 50% |
| Preserve just the respective solution spaces with a closed unitary and independent full-rank memory | 50% |
| Reach 73.065% by a closed unitary with only a memory readout and preserve the respective solution spaces | Possible exactly when memory dimension is at least three times its initially occupied rank |

In the last row the optimal construction transfers the distinction into the memory and moves the device into the common solutions of both laws. That requires unused capacity. It is a deliberate relaxation of the no-blank test. For a direct optimal binary projection instead, the minimum average failure of the solution-space test is 3.235%.

[The separate memory bound](direction/Capacity.md) asks what can be distributed reversibly when the command and old bits jointly fill the register. With three slots and no entropy sink, each can be 75% reliable at best if all three must be equally good. There is a reversible encoding where a joint read is still perfect.

## What this means for emergent time

The constructions use unlabelled-in-time configurations, Hermitian interactions and stationary states. They specify subsystems, distinguishable signs, allowed contacts and a choice of sector or ensemble. A mathematical operation compares configurations and gives an upper bound on access. Its existence supplies no physical occasion to perform it. Retention here means preservation of a stationary sector and repeatable access to a sign. There is no assumed duration over which a memory survives.

The main negative result for the original hypothesis is that **even perfect conditional control and a matching record are insufficient evidence that measuring a clock created a causal order**. The strongest positive result is that physical coupling and a difference in the locality of control can sometimes be inferred without a temporal coordinate. Those conclusions coexist. The models do not derive experienced time, single outcomes, or a unique direction for physical acts.

The next test should give the same observer access to **a writable record and a second witness it cannot address directly**. Allow the agent to couple to the target while requiring the witness to track the target through its own local interaction. Demand a change in the target's unconditional state, or a certificate of the physical interaction on independent probes. Measure success across the full stationary subspace, bound sampling variation and require a repeatable report. The witness must be allowed to respond through the target. Simply making it unreachable by every part of the proposed transformation would invoke the local obstruction by construction. The open problem is whether a single local law can supply this change without a scheduled operation, a low-entropy ready sector or a redefinition of the clock samples.

## Verification and provenance

From the repository root with Python 3.10+ and Lean 4.24.0 on the search path, run

~~~sh
python3 -B pending/internal-observer/verify.py
~~~

If needed, set **LEAN** to the executable. The [runner](verify.py) uses the existing [repository cache and audit helpers](../clock-emergence/verify.py) and does not download dependencies. [The captured output](verification.txt) covers **10 Lean files, 118 named theorem checks and four exact calculation suites**. The files are checked with trust level zero and warnings as errors. The named reports use only standard Lean axioms or none. Each note separates the formalized statements from the written physical and mathematical arguments. Passing the suites does not constitute a formal proof of every claim.

For background on the distinction between a unitary relation and an operational causal model, see [Barrett, Lorenz and Oreshkov](https://arxiv.org/abs/1906.10726) and [Oreshkov and Cerf](https://iopscience.iop.org/article/10.1088/1367-2630/18/7/073037). The individual notes identify further precedent. No exhaustive priority review, independent peer review or experimental validation has been performed.
