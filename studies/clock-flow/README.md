# 26 · How much time can quantum clocks determine?

[Study map](../README.md) · [Starting question](../frontiers/CLOCK_PRIORITY.md) · [Related work](RELATED_WORK.md) · [Proof inventory](lean.tsv) · [Kernel replay](replay.json) · [Checks](checks.json) · [Source hashes](sources.tsv)

## What can we derive without assuming time?

**The finite models distinguish three claims.**

1. **The data select a rule.** A bare stationary state and a single constraint leave too much symmetry to specify a concrete laboratory. Richer static data can identify a laboratory in one model and a full channel in another.
2. **A resident can implement the rule.** This can be decided for specified apparatus and interactions. The stationary description alone has yet to explain why those resources are physically available to the resident.
3. **A transition occurs.** This remains open. The [stationary channel construction](GroundMap.md) illustrates the gap. Its inferred operation acts on every possible data input, yet its implementing unitary fixes every vector in the occupied space. Even [two records that disagree](BasisLinks.md#no-succession-is-required-to-see-this-statistic) can coexist in a single stationary state.

**Could one sharp measurement reproduce the whole history?** [Hide the notebook](Partition.md) and give the remaining system to a reader. A single sharp account can reproduce the entire joint state exactly when that reader can recover the whole label perfectly. Requiring the source to remain unchanged gives a second test. [Two coexisting copies](Paired.md) let a resident test both claims without knowing the proposed state. The distinction between independence and equal marginals matters. [Allowing an inaccessible system](Unseen.md) changes the criterion to absence of interference on the notebook alone. A single sharp device can then match the entire visible state from a pure stationary source with compensating charges. For two sharp questions [independent local readings](Separated.md) work exactly when ignoring the first answer leaves the input unchanged. With [general local instruments](Remote.md), the only obstruction is variation of the visible marginal across commands, provided that marginal can be chosen freely.

**Two clocks give a decisive example.** [A relative shift is detected with certainty](Shifts.md#the-half-period-example) in a calibrated comparison even though the shift and the unread first question each leave the mixture unchanged. Every permitted comparison gives identical results for shifting the first clock and shifting the second in the opposite direction on that sector. [One reading with two labels](Twins.md) reproduces the **entire** final quantum state, including the remaining system, on both the pure and mixed example inputs. The static reading uses the command to assign the first label. [Keeping the command coherent](Coherence.md) separates the two accounts on the mixture with a sharp probability gap of one half. The detected state itself still lies in the same zero-charge sector. A [test on the notebook alone](Commands.md) clicks with probability one eighth. It rules out every sharp reading of a fixed source with the stated phase calibration, even with an arbitrarily large hidden register.

**The strongest order comparison so far** allows a resident to inspect every retained quantum record. With no independent changes of setting, [both orders of making two records](RecordOrder.md) reproduce the same final amplitudes, including phases, under the stated conservation and control assumptions. With settings, a test on one stationary state can leave a unique compatible order. Even that state can be read as a joint correlation. What remains open is whether the stationary description itself can establish the access and independence assumptions that would make a sequence physically necessary.

**Holding the observer fixed gives a stronger restriction.** Suppose the candidate branches add up to the same state of the universe, including the notebook. If a fixed reader always recovers the proposed branch, [the present state and the reader determine every branch](Readable.md). The same calculation gives sharp limits on what an imperfect record could hide, even if a validation test were handed the true label. For a binary record, [two proposed accounts with the same state and reader](Compare.md) have a different sharp bound.

## Results by question

**Can an internal observer tell whether a transition happened?** [A sharp range](Snapshot.md) gives the greatest disagreement between proposed adjacent memories consistent with the full snapshot distribution. In the quantum example, two contacts with one cell across an exchange and two readings of coexisting cells give identical outcome probabilities for every input and measurement branch. With a matched reference and an independent setting, [a perfect signal](Tag.md) can exclude isolated readers of a common source. A single stationary joint measurement still gives the same result. [Four comparisons on one fixed state](Answers.md) decide whether two answers can be stored together in a classical record. [Related experiments](ObserverSources.md) show how much depends on calibration, choice and discarded trials.

**Could more uses of an unknown operation reveal a missed difference?** With a fixed number of uses on each path and full access to the conserving operations, [one binary question asked twice](Repeat.md) detects every statistically visible difference between two candidate unitaries. Even this comparison has a one-question interpretation on the same stationary state. [Coherently bypassing the operation](Bypass.md) can expose a relative phase. A shift generated by a total constraint remains invisible even then on its zero sector.

**Can the resident tell which contact came first?** [The order test](RecordOrder.md#the-criterion) distinguishes all four possibilities for two settings and two records. A reference measurement can be decisive even when the entire pair of visible records is uniformly distributed. The theorem compares possible circuits, which may use different interactions.

**Can a stationary description supply its own laboratory?** A finite-dimensional stationary state and its single Hermitian constraint cannot [pick even a finite list of proper tensor factors](StaticChoice.md) by a rule that respects their symmetries. Every reversible operation chosen in a finite list fixes that state. An irreversible operation can change the populations. Even [one shared eigenvector](OneRay.md) of arbitrarily many operators forces a continuum of alternatives. [Near stationarity](PhaseGap.md), finite lists remain unstable. Giving [two separate energy terms](TwoCosts.md) changes the answer. In a specific stationary model their matrix equations recover all the qubits. [Compare earlier approaches](StaticSources.md).

**Can any reversible device selected by the data change the state?** [Two rounds of linear equations](LinearMove.md) decide this under arbitrary specified conservation laws. Two extra terms can together specify a legal exchange even when each alone fails and neither is itself a conserving operation. With [distinguishable basis labels and diagonal charges](BasisLinks.md), every permitted exchange has the full probability range from zero to one. A stationary pair of registers can reproduce the label statistics even when both marginal states must stay fixed.

**Can one device act correctly on several superpositions?** [A third linear system](OrbitTransfer.md) identifies the matrices to test. Comparing their entries between all proposed inputs and between all corresponding outputs determines whether one candidate unitary can make every transfer. Extra comparisons decide when the same device can also undo them all. With [mixed inputs](OrbitRecord.md) a feasible table can force some further predictions while leaving uncountably many possibilities for others. A full-rank stationary density and a purification of that density have different powers to identify a device. [Two stationary inputs](OrbitRecord.md#the-exact-boundary-of-stationary-calibration) suffice to fix every stationary prediction under a common unitary.

**Which changes are possible inside the qubit model?** [Legal one-site channels](LocalChoice.md) can set a bit and cannot erase it. The total energy and stationary state alone leave even that verdict ambiguous. An [apparatus conserving total energy](WriteEnergy.md) on all inputs cannot make the one-site write. With [connected two-site control](JointChoice.md), every unitary on the legal space becomes available while conserving total energy.

**How much control does a resident need?** Given independent phases on a distinguished basis and fixed reversible devices, [two finite tests](MixControl.md) determine every available unitary and the finest predictable reading. The zeros of the device matrices suffice. The proof builds operations by finite products. This also classifies [all quantum observables with finitely many orientations](MixQuantum.md), including bases the resident did not start with. With one connected device [a count of matrix entries along closed walks](MixPeriod.md) determines the number of readings. A coherent option to act or stay still can reduce that number to one.

**What if a reading is only usually right?** [Success strictly above three quarters](ClockTolerance.md) for every reversible operation and every state with the stated input reading forces the predictions to compose exactly. On a connected family of settings, a prediction that always beats one half cannot change. Both thresholds are sharp. [Every group defined only by simultaneous conservation laws](ControlSymmetry.md) on finite complex matrices is connected. This also gives an exact test for which unitary channels can appear in a finite list selected by static symmetries.

**Which devices could a resident build?** A [finite matrix criterion](StationaryMeter.md) characterizes every instrument compatible with independent stationary apparatus and unrestricted energy-conserving couplings. Every such instrument has a reversible implementation which undoes itself on a second application. The blank input still singles out one side of the operation.

**Can the stationary state identify that blank?** Given a register and data, [one rule recovers the blank and a full channel](GroundMap.md) from a stationary projection even after erasing the register basis. Every finite channel on the data admits such an encoding with one extra neutral qubit. The unitary that exchanges the two sides leaves every ground vector unchanged. [Preparing a certain blank](GroundStart.md) requires exactly half the weight outside the ground space. When that constraint is conserved, an independent stationary apparatus cannot push the blank probability above half, even by keeping only selected outcomes.

**Can the blank itself be relational?** [One stationary two-level reference](RelativeStart.md) allows a joint coupling to prepare a relative blank with certainty. Both sides look identical to each subsystem alone. A finite list of operations selected by the initial phase symmetry cannot choose that preparation. More generally [a single fixed-charge sector](RelativeSpace.md) can carry all finite instruments on the data system, at an exact cost in reference dimension.

**Does a stationary current tell us which transitions occur?** [Six measurement settings](SharpCurrent.md) rule out any one fixed quantum channel between two sharp readings as a universal explanation of a nonzero current. The proof also gives the exact smallest error on these settings in a range of small currents. This tests a particular account of transitions. It presupposes the reading order and access to those measurements. [Two coexisting records](JointCurrent.md) can show that very same current in a stationary joint state. A finite list of inequalities decides when. [Two energy-preserving tests](SwapCurrent.md) reveal when entanglement is necessary. Unentangled records can always reach half strength.

**Does a lasting memory imply a clock?** [One exact bit](Latch.md) forces every integer date to be distinguishable under a fixed closed unitary step. [Any nonzero allowance for error changes the answer](DateGuess.md). A memory can be reliable at every later tick while even the best joint measurement on any fixed number of copies becomes arbitrarily bad at naming an unknown date. Both models have the same mean energy and bounded Hamiltonians. In the example, [the number of copies needed](Copies.md) grows like the logarithm of the logarithm of the date range.

**What if the memory keeps improving?** Even when the probability of a false blank tends to zero through all late real times, [the date can still be lost](Decay.md). Any inverse-power decay at integer ticks suffices for recovery on a finite number of copies of a pure state. The measurement may abstain, but every date it does report is correct.

**Can a reading start a lasting record?** [Two readers](Reader.md) give identical outcomes and identical immediate local states. One changes a joint phase and starts a writer which sets two memories and uses the second to light a lamp. The other leaves the lamp dark half the time. A control that applies a phase without reporting any outcome starts the same writer with certainty. More generally, in a stationary device initially certain to be blank, a Lüders outcome of probability $q$ leaves at least probability $q$ of a blank at **every** later reading under the same law. This bound allows arbitrary clock interactions.

**Where does the timing come from?** If the start must work under time translations and the extra devices are stationary, a successful permanent write implies the [incoming apparatus already distinguishes all integer delays](Supply.md) with the same conclusive probability. The proof pulls an actual measurement back to the input. It rules out producing that resource from wholly stationary inputs in this class. Covariance itself presumes a comparison of displacements.

**One clock is insufficient, even with exact knowledge of its state and all its experiments in the model below.** Keep those data fixed. One extension returns every state after a common period. In another extension every excitation eventually has vanishing overlap with its initial state. A [joint experiment](Curvature.md) distinguishes them.

**Two suitably related clocks can determine a geometry of time.** Under explicit assumptions on an infinite quantum system, one can recover translations, a future cone and the elapsed time along a path in one spatial dimension. No list of instants or prescribed Hamiltonian on that spacetime enters the tests. There is still a physical choice of which observables count as local, an assumption of exact access, and a choice to interpret positive energy as future. No argument here shows that reading a clock makes events happen.

**Finite tests can miss a return.** In a [family of periodic models](Return.md), every fixed finite protocol of the specified kind approaches the predictions of the nonreturning model. A test comparing the two orders of displacement resolves a difference at a window proportional to the return period raised to the power $2/3$ for a fixed excited input. [Redesigning the input under the same mean energy ceiling](Echo.md) reduces this to the square root of the period.

These are research drafts prompted by the clock-record study. The examples and implications below have different hypotheses. They are not steps of one proof about our universe.

## What changed since the clock-record experiment?

In the [starting example](../frontiers/CLOCK_PRIORITY.md), a change of reader turned four cyclic steps into two independent flips. A general obstruction explained why better single-reader statistics would not settle the question. If all settings give the same quantum channel when their outcomes are discarded, purify its Choi matrix once. Measurements on the purifying system reproduce every labeled branch of every setting. The whole encoding can be put in a stationary space.

Here we hold more fixed. Ask what law must work for **untried** interactions. Ask whether two independently reconstructed clocks are compatible. Then include the physical system that will have to keep the answer. These changes expose structure invisible in one table of readings.

| If the claim is… | What the evidence supports |
| --- | --- |
| A stationary law can force an order of quantum updates. | Yes in [two finite models](#finite-tests). Individual link twists can force a tree. A separate overlap test forces all its paths to be prefixes of one list. |
| One clock uniquely selects time for everything else. | False for the [same first clock](Curvature.md). Even separate calibration of two clocks and successful flatness tests can leave different particle masses. |
| A state plus suitable accessible operators can determine a relativistic duration. | Yes in the [two-clock theorem](#the-two-clock-theorem). Its requirements exclude every finite matrix algebra. |
| A resident can freely edit a stationary history at just one position. | False in the [tree model](Records.md). An untouched position fixes every amplitude of a legal history in that sector. |
| A record readable somewhere remains readable by a specified small observer. | False for [passive qubit storage](Broadcast.md) under the stated assumptions. A growing laboratory [can do more](LabMemory.md). |
| Clock readings or the above reconstructions establish that time comes into existence. | Open. These are statements about inference, realizations and operations inside specified theories. |

## Can a resident write a lasting bit?

One fixed binary effect is certainly blank now and certainly written at every later tick. With a fixed unitary step this **forces an orthogonal clock**, even if nobody can read a date. [The construction](Latch.md) supplies an independent input, two copies and a controlled output under one bounded Hamiltonian. Exact ticks and [continuous retention](LatchNoise.md) have different energy costs.

How often can a passive clock reader supply the exact start? Among $N$ tested dates with false blank probability at most $\epsilon$, any [common unread state](Archive.md) can do so for each date with probability at most $[1+(N-1)\epsilon]/N$. For indefinite exact use, preparing the start with probability $q$ forces [at least $q$ trace distance](Pump.md) from invariance under one independent step. This bound is attained. The proof allows arbitrary reference dimensions. It assumes independent free steps and a physical preparation of the specified seed.

## The two-clock theorem

1. Specify a laboratory by an algebra $M$ of observables with trivial center and a state vector $\Omega$ that is cyclic and separating. Acting on the vector generates a dense space, and no nonzero laboratory operator kills it. The choice of $M$ fixes which operations are candidates. A logarithmic calibration comes from the state and algebra. [Independent spectators](Calibration.md) single it out within a specified class of rates.
2. Apply a bounded spectral filter computed from that pair. For one set of probes require **all** nonnegative powers to commute with a second set, in a squared-commutator test on $\Omega$. Require each two-sided orbit to generate the lab. [One line](CausalLine.md) turns this into a standard half-sided modular inclusion, a subalgebra preserved by one half of a modular group. Established reconstruction theorems then give a positive translation generator $P$. Repeat with opposite orientation to obtain $Q$.
3. Compare the two orders of displacement at one pair of positive distances. [Comparability by inclusion](Square.md) of the resulting algebras forces **all** translations to commute. This single pair still involves an entire algebra. Even [a finite uniform ratio](Ratio.md) of the two filtered success probabilities on **all inputs** works. Absolute errors give a [much weaker conclusion](Undamping.md).
4. [Recover the cones](LightCone.md). With displacements $u=t+x,\ v=x-t$, taking a wedge inside itself means $x\ge |t|$. Having a nonnegative generator means $t\ge |x|$. Minimizing the same probe's generator mean over boosts and dividing by the reference minimum gives $\sqrt{t^2-x^2}$ for future timelike displacements. [Five state comparisons](Ruler.md) can also recover coordinates of a wedge known to belong to this family.

This gives a conditional meaning to emergence. The algebraic data determine spacetime relations in clock units. To identify them with the behavior of a watch, the watch needs a preparation, coupling and readout. A direction of positive energy also differs from entropy increase, memory growth and the experience of passage.

## Finite tests

Start with a finite Hermitian constraint with one bare zero mode, nonzero at every position. No order on those positions is supplied.

* [Change contacts](Resonance.md). Measurements involving singles, pairs and triples can force a circular list of quantum updates for arbitrary finite payloads. Scalar resonances alone can hide the labels. Three calibrated Pauli contacts reveal a comparison by the presence or absence of a zero mode. See [one simultaneous test](Tests.md), [closest incorrect order](Rivals.md), [hidden sectors](Hidden.md) and [wiring](Wiring.md).
* [Change connections](Branches.md). Twist the phase of every coupling individually in both directions. Under the complete wiring hypothesis, survival of a zero mode forces a tree. Arbitrary unitary replacements then act along its unique paths. [Include the program and memories](Records.md) to see why switching between complete histories has a price.
* [Refine a clock](Refinement.md). Two slope tests control the limit of the updates. [A positivity obstruction](Scale.md) explains why simply adding more positions can fail.

## Other approaches and their tests

| Starting question | Derivations |
| --- | --- |
| Can the optimal probability at two distant endpoints force every intervening layer? | [Finite bound](Distance.md), [coarser clocks](Decimation.md), [continuum model](Continuum.md), [static response](Detuning.md) |
| Do different local coordinates agree on the occupied space? Do extended controls enforce dynamics? | [Local clock](LocalClock.md), [signed response](Directional.md), [Schrödinger law](Splicing.md), [finite spacing error](ControlError.md) |
| Can the same clock keep succeeding at arbitrarily distant readings? | [Indefinite use](Sustained.md), [finite lists](Sparse.md), [explicit realization](HalfLine.md) |
| Could a signal with a preferred side come from a stationary mixture? | [Fluctuations](Arrow.md), [spin examples](Spin.md), [finite noise](WeakTests.md) |
| What survives noisy calibration? | [Rate error](ClockError.md), [sharp exponent](SharpError.md), [calibrated response](Modular.md), [near silence](Outer.md), [rare outcomes](Rare.md) |
| What matter and clocks can a flat model support? | [Spectrum](Matter.md), [perfect ticks and continuous readings](TimePOVM.md), [optimal precision](TickOptimum.md), [limits at both ends](TickLimits.md) |
| Which observers can keep and share information? | [Lifetime access](Tube.md), [energy cost](Messages.md), [growing register](LabMemory.md), [small readers](Broadcast.md), [velocity windows](Velocity.md), [localized writer](Packets.md) |

## Verification

Follow the [Python and pinned Lean setup](../README.md#verification) and run from the repository root.

~~~sh
python3 -B tools/verify_clock_flow.py
~~~

[The verifier](../../tools/verify_clock_flow.py) compiles fresh temporary copies with Lean 4.24.0, zero import trust and warnings as errors. It checks the joint import, declaration dependencies and name collisions with the earlier inventories. It replays the local logical declarations in the kernel over external imports. The allowed foundational dependencies are `propext`, `Classical.choice` and `Quot.sound`. The replay record lists compiler-generated executable recursion helpers separately. The logical definitions they implement must pass. The proof inventory includes intermediate lemmas and the exact hypotheses. Use `--only lean` or `--only checks` for a partial comparison and `--packages PATH` for another build of the pinned dependencies. `--write` refreshes the four records on a full run.

Lean checks selected mathematical arguments. In particular the spectral representation, several limiting arguments, the passage from observations to operator-algebra hypotheses and the use of published reconstruction theorems include written mathematics. A passing experiment checks its examples. It cannot certify infinitely many hypotheses. See the proof notes in each chapter and [AI contributions](../../AUTHORSHIP.md). Independent review and priority assessment remain open.
