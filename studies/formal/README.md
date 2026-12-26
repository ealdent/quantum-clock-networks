# New Lean proofs

These additions to the [original packages](../README.md) use Lean 4.24.0 and [Paper I’s pinned Mathlib](../../papers/cycle-obstruction/formal/lake-manifest.json). Run `python3 tools/verify.py --only lean` from the repository root after the [setup steps](../README.md#verification). The [inventory](../lean-audit.tsv) and [proof index](../../explainer/index.html#library?type=lean) give each statement, its source and its axiom dependencies.

The [direction paper](../direction-window/README.md) uses the clock results below. Its [reader](../../explainer/index.html#direction) and [statement map](../direction-window/lean/theorems.tsv) connect the paper to 64 declarations. The [portable checker](../direction-window/lean/README.md) compiles a focused selection of the same proofs. These do not add to the full inventory count.

The [literature review](RELATED_WORK.md) gives precedents, deductions and remaining questions for the observation window, measurement cost, three-clock agreement and ring readout. Its [searchable version](../../explainer/index.html#literature) links each comparison to the relevant proofs.

## Independent interventions

[Begin with two people and a clock each](../frontiers/LINK_RECORDS.md) · [Try the prediction](../../explainer/index.html#review/links) · [Read the comparison of claims](../frontiers/REVIEW.md)

| Question | Study | Lean entry points |
|---|---|---|
| Does combining copies help? | [Finite batches](../frontiers/COPIES.md) | [All sizes](ClockInterveneActivation.lean) · [Exact example](ClockInterveneFirstBatch.lean) |
| Which finite preparations separate the hypotheses? | [Local energy rule](../frontiers/VISIBILITY.md) | [Local signal](ClockInterveneModesTest.lean) · [Complete equivalence](ClockInterveneClassification.lean) |
| Does testing the handoff require recording anything on the links? | [Reversible switches](../frontiers/PULSES.md) | [Clock turns](ClockInterveneSwitched.lean) · [Sharp errors](ClockIntervenePulseLimit.lean) |
| Can local records exclude all stationary inputs at the handoff? | [Two bits per link](../frontiers/LINK_RECORDS.md) | [Agreement and sharp error](ClockInterveneReadLinks.lean) · [Ten-level obstruction](ClockInterveneTenRungs.lean) |
| When can a stationary source imitate independent preparations? | [Memory spectrum](../frontiers/CARRIER.md) | [Capacity](ClockInterveneCapacity.lean) · [Surviving labels](ClockInterveneMarked.lean) |
| Does the observed agreement require independent pairs? | [Four settings](../frontiers/PAIRING.md) | [Correlation](ClockInterveneCorrelation.lean) · [Swap](ClockInterveneSwap.lean) |
| What remains after attempting to undo a reading? | [Repeated comparison](../frontiers/RETURN.md) | [Loss](ClockInterveneRetention.lean) · [Reversal](ClockInterveneEcho.lean) |
| Is it the start or the reported state that is stationary? | [Relay](../frontiers/RELAY.md) · [Two-site test](../frontiers/CONTACT.md) | [One read](ClockInterveneOneRead.lean) · [Two-site scores](ClockInterveneSharp.lean) |

From the root, run `python3 tools/verify_clock_interventions.py --jobs 3` with the same pinned dependencies as above. This focused clean check repeats the numerical experiments, recompiles every `ClockIntervene*` module and its project imports in isolation, checks the joint proof inventory and replays the safe declarations over the external imports. Repeated identical equation theorems are checked again under fresh names. The report identifies generated unsafe recursion code omitted from logical replay and requires its safe parent. The check establishes the formal implications. It cannot certify the physical wiring of an experiment.

## Reversing a clock record

[Try the experiment](../../explainer/index.html#emergence/743) · [Read the literature comparison](../../explainer/index.html#literature/44) · [Numerical check](check_clock_order_echo.py) · [Expected output](check_clock_order_echo.txt)

| Question | Proof |
| --- | --- |
| What can a preassigned lab order explain? | [Order inequality, witnesses and sharpness](ClockOrderBound.lean) |
| Does undoing both copies restore interference? | [Clock gates and phase counterexample](ClockOrderEcho.lean) · [Measurement probabilities](ClockOrderLink.lean) |
| Can a definite-order device match the entire table? | [Explicit simulator and exact boundary](ClockOrderModel.lean) |
| What happens with weak interference or a prewritten tag? | [Optimal symmetric angles and random tick challenge](ClockOrderPower.lean) |
| Could a stationary law still exceed the bound? | [Unrestricted programmed coupling](ClockOrderStatic.lean) |

Run `python3 studies/formal/check_clock_order_echo.py` from the root with NumPy. The physical setup, spacetime assumptions and statistical design are written arguments. The simulation supplies two time slots. It does not derive the origin of those slots.

## Operating the clock from inside

[Change a local command](../../explainer/index.html#emergence/748) · [Compare earlier work](../../explainer/index.html#literature/45) · [Numerical check](check_clock_local.py) · [Expected output](check_clock_local.txt)

| Question | Proof |
| --- | --- |
| What can one resident do? | [Lab contacts and coin operations](ClockLocalPorts.lean) |
| Does the carrier finish without a timed measurement? | [Absorption and mean waiting time](ClockLocalAbsorb.lean) · [Gate transport, output and stationary live block](ClockLocalWalk.lean) |
| Could a private edit of a fixed archive do this? | [Remote invariance and error floor](ClockLocalEdit.lean) |
| What changes in the joint records? | [Scores, matched axes and hidden copy](ClockLocalScore.lean) · [Leakage and route information](ClockLocalLeak.lean) |
| Could the final records be stationary anyway? | [Local history, accuracy and preparation gap](ClockLocalHistory.lean) |

Run `python3 studies/formal/check_clock_local.py` from the root with NumPy and SciPy. The check constructs the ten-qubit contact matrices, verifies the reduction of the live generator on each prepared subspace, and compares the distributions with the earlier circuit and a weighted history. The Lean proofs cover the component identities. The lab layout, launch, independent choice, bath and readout are assumptions. The model still uses time in its equation of motion.

## A prediction without a beginning

[Compare the two measurements](../../explainer/index.html#emergence/753) · [Related work](../../explainer/index.html#literature/46) · [Numerical check](check_clock_still.py) · [Expected output](check_clock_still.txt)

| Question | Proof |
| --- | --- |
| What selects the state? | [Local penalties and their joint kernel](ClockStillGround.lean) · [Why stationarity alone fails](ClockStillNeutral.lean) |
| Can the bet work on every trial? | [Five sites and the complete prediction distribution](ClockStillBet.lean) |
| Can all the earlier answers be recovered? | [Nine qubits, local support and uniqueness](ClockStillModel.lean) · [Basis changes and exact tables](ClockStillRead.lean) |
| What would a classical prediction change? | [Coherence and measurement disturbance](ClockStillAudit.lean) · [Hidden copy, sign test and limits on a separate memory](ClockStillTests.lean) |
| Can the resident supply a choice? | [Released constraint and reversible exchange](ClockStillChoice.lean) · [Sharp obstruction for isolated labs](ClockStillLimit.lean) |

Run `python3 studies/formal/check_clock_still.py` with NumPy and SciPy. It independently diagonalizes the local operators, checks the physical supports, compares four complete tables with the circuit and tests the command symmetry. Lean proves the state and readout identities and the bounds. The numerical gaps, sampling plan and physical implementation are separate. The state selection rule, locality graph and readout bases are inputs. No trajectory or preparation method follows from the result.

## An undated notebook

[Compare possible pasts](../../explainer/index.html#emergence/758) · [Related work](../../explainer/index.html#literature/47) · [Independent calculation](check_clock_resident.py) · [Expected output](check_clock_resident.txt)

In a single stationary state one report contains a complete reconstruction of another and one answer that the other could only guess. No common predecessor is implied. The central [ambiguity theorem](../../explainer/index.html#proof/ClockNetwork.Resident.Ring.ambiguity) keeps every lamp, the complete state and its energy operator fixed.

| Question | Lean sources |
| --- | --- |
| [What counts as knowing a new fact?](../../explainer/index.html#emergence/758) | [Recovery and local comparison](ClockResidentView.lean) · [Fair guesses and capacity](ClockResidentBranch.lean) |
| [What makes one contact eligible?](../../explainer/index.html#emergence/759) | [Minima](ClockResidentMask.lean) · [Connectivity](ClockResidentLinks.lean) · [Unique neighbours](ClockResidentOrder.lean) |
| [What can the resident reconstruct?](../../explainer/index.html#emergence/760) | [Immediate inclusions](ClockResidentCovers.lean) · [Certainty and open alternatives](ClockResidentRecall.lean) |
| [What selects the state?](../../explainer/index.html#emergence/761) | [Penalties](ClockResidentEnergy.lean) · [Operator](ClockResidentHamiltonian.lean) · [Unique ground ray](ClockResidentGround.lean) · [Range and diagonal control](ClockResidentLocal.lean) |
| [Can the wrong lamp pass every fixed-flag test?](../../explainer/index.html#emergence/762) | [Substitution](ClockResidentWiring.lean) · [Distinguishing sources](ClockResidentIdentity.lean) · [Exact error](ClockResidentAgreement.lean) |
| [Can the notebook itself expose the difference?](../../explainer/index.html#emergence/763) | [Local choice](ClockResidentMatching.lean) · [Detector](ClockResidentProbe.lean) · [Matrix elements](ClockResidentPartner.lean) · [Arbitrary phases](ClockResidentContrast.lean) · [Exact predictions](ClockResidentRates.lean) |
| [What can a second memory keep?](../../explainer/index.html#emergence/765) | [Coherence bound](ClockResidentTrace.lean) · [Copies](ClockResidentCopies.lean) · [Common information](ClockResidentRegister.lean) · [Joint state](ClockResidentMaterial.lean) |
| [Was that configuration occupied?](../../explainer/index.html#emergence/766) | [Opposite local assignments](ClockResidentTurn.lean) · [Invariant state and law](ClockResidentSymmetry.lean) · [Failure of identification](ClockResidentPassage.lean) |
| [Does a receipt settle the question?](../../explainer/index.html#emergence/767) | [Frozen receipt](ClockResidentWitness.lean) · [Stationary imitation](ClockResidentTransport.lean) |
| [What about a long history?](../../explainer/index.html#emergence/768) | [Nested recall and depth counts](ClockResidentSpan.lean) |
| [Could everyone be learning?](../../explainer/index.html#emergence/769) | [Equal access and distinctions](ClockResidentLearning.lean) · [Population balance](ClockResidentFlow.lean) · [Rank changes](ClockResidentDepth.lean) · [Sharp examples](ClockResidentBounds.lean) |
| [Can a fixed bit give the test result?](../../explainer/index.html#emergence/770) | [Local basis](ClockResidentAxes.lean) · [Born probabilities](ClockResidentReadout.lean) · [Conjugated law](ClockResidentStaticBit.lean) · [Local support](ClockResidentRange.lean) · [Witness saturation](ClockResidentMarker.lean) |
| [Can a phase change imitate a bad memory?](../../explainer/index.html#emergence/771) | [Neighbour choice](ClockResidentNeighbour.lean) · [Disagreement](ClockResidentDisagree.lean) · [Joint law](ClockResidentPairedReadout.lean) · [Rates](ClockResidentTwoRates.lean) · [Matched control](ClockResidentPhaseControl.lean) · [Stationary realization](ClockResidentPhaseLaw.lean) |
| [What do the two signs certify?](../../explainer/index.html#emergence/772) | [Agreement interval and witness bound](ClockResidentTwoSigns.lean) · [Partial copy](ClockResidentVisibility.lean) |
| [Can one fixed cell detect a second notebook?](../../explainer/index.html#emergence/773) | [Parity](ClockResidentParity.lean) · [Arbitrary states](ClockResidentUnconditional.lean) · [Fixed address](ClockResidentFixed.lean) · [Stationary comparison](ClockResidentCompanion.lean) · [Exact interval](ClockResidentEnvelope.lean) |
| [How reliable can a neighbour be?](../../explainer/index.html#emergence/774) | [Joint predictions](ClockResidentCell.lean) · [Local projection](ClockResidentLocalCheck.lean) · [Reduction](ClockResidentExtract.lean) · [All pairs](ClockResidentEveryPair.lean) · [Flag inference](ClockResidentAdjacent.lean) · [Optimal encodings](ClockResidentExtensions.lean) |
| [What counts would distinguish them?](../../explainer/index.html#emergence/775) | [Rejection errors](ClockResidentNoise.lean) · [Verified answer](ClockResidentReliable.lean) · [Sharp examples](ClockResidentSharp.lean) · [Binomial thresholds](ClockResidentCounts.lean) |
| [Can all cells be read together?](../../explainer/index.html#emergence/776) | [One setting](ClockResidentArray.lean) · [Squared differences](ClockResidentCycle.lean) · [Paths](ClockResidentArc.lean) · [Weight bounds](ClockResidentVariation.lean) · [Total sign](ClockResidentTotal.lean) · [Separate receipt](ClockResidentReceipt.lean) · [Rates](ClockResidentReadings.lean) |
| [What if the lamps are untrusted?](../../explainer/index.html#emergence/777) | [Two bases](ClockResidentWalsh.lean) · [Observable equivalence](ClockResidentNotebook.lean) · [Exact comparison](ClockResidentVerdict.lean) |
| [How often can a witness guess the poorer pattern?](../../explainer/index.html#emergence/778) | [Local tests](ClockResidentGuards.lean) · [Shared data](ClockResidentFactor.lean) · [Compatible words](ClockResidentLikelihood.lean) · [Optimal readout](ClockResidentOptimum.lean) · [Six-cell counts](ClockResidentSix.lean) |
| [What if a local check sometimes fails?](../../explainer/index.html#emergence/779) | [Error probability](ClockResidentTolerance.lean) · [Comparison count](ClockResidentDistance.lean) · [Imperfect tests](ClockResidentImperfect.lean) |

Run `python3 studies/formal/check_clock_resident.py` from the root with NumPy and SciPy. It checks the two three-cell devices on the full physical basis, tests the two possible descriptions of a receipt and computes the four- and six-cell probabilities from local matrices.

Run `python3 studies/formal/check_clock_neighbour.py` with NumPy for the [single-cell comparison](check_clock_neighbour.py). It traces out the unused registers on rings of three through six cells and reproduces the [probability bounds and count thresholds](check_clock_neighbour.txt).

Run `python3 studies/formal/check_clock_labels.py` to [change the hidden reading](check_clock_labels.py), compare the full notebook states and reproduce the [optimal counts](check_clock_labels.txt).

## Matching without observer labels

[Six-cell experiment](../../explainer/index.html#emergence/780) · [Local gain test](../../explainer/index.html#emergence/801) · [Related work](../../explainer/index.html#literature/48) · [Full derivation](EMERGENCE.md#780-can-the-records-themselves-tell-us-who-learned-what)

A match can be measurable even when the proposed predecessor of the **whole pair** is ambiguous. Start with [the three pairs](ClockOverlapExample.lean) and [the present-only test](ClockOverlapOperational.lean). Each part of the derivation lists all its source files. These are the main entry points.

| Question | Key proofs |
| --- | --- |
| [Can anonymous alternatives be named consistently?](../../explainer/index.html#emergence/781) | [Local partners](ClockOverlapPorts.lean) · [Global names](ClockOverlapNames.lean) · [Notebook reduction](ClockOverlapNotebook.lean) |
| [Can every cell report the obstruction?](../../explainer/index.html#emergence/783) | [Exact equations](ClockOverlapSyndrome.lean) · [New information](ClockOverlapInformation.lean) · [Seven rings](ClockOverlapSamples.lean) · [Unique binary rule](ClockOverlapUnique.lean) |
| [What survives every local comparison?](../../explainer/index.html#emergence/785) | [Hidden data](ClockOverlapLocal.lean) · [Invariants](ClockOverlapInvariant.lean) · [Commutant](ClockOverlapCommutant.lean) · [Visible tests](ClockOverlapInternal.lean) |
| [Why does the six-cell pair work?](../../explainer/index.html#emergence/787) | [Allowed pairs](ClockOverlapSeam.lean) · [Both neighbours](ClockOverlapCycle.lean) · [Local sign](ClockOverlapStrands.lean) · [Unrestricted flags](ClockOverlapUnrestricted.lean) |
| [How much can the proposed probability vary?](../../explainer/index.html#emergence/789) | [Complete interval](ClockOverlapOdds.lean) · [Local Hamiltonian](ClockOverlapPairLaw.lean) · [Ground space](ClockOverlapPairGround.lean) · [Reading both banks](ClockOverlapBoundary.lean) |
| [Do coherent copies help?](../../explainer/index.html#emergence/791) | [One pair](ClockOverlapCoherence.lean) · [Two pairs](ClockOverlapTwoPairs.lean) · [All averaged data](ClockOverlapTomography.lean) · [Unknown phase](ClockOverlapOrbit.lean) |
| [Is a stationary detector enough?](../../explainer/index.html#emergence/793) | [Signs](ClockOverlapReadout.lean) · [Full physical basis](ClockOverlapBlocks.lean) · [Pointer error](ClockOverlapLayer.lean) · [Counterexample](ClockOverlapStationary.lean) |
| [Would a longer stack help?](../../explainer/index.html#emergence/796) | [Three-bank check](ClockOverlapTriple.lean) · [Any adjacent pair](ClockOverlapAnchor.lean) · [Sharp knowledge threshold](ClockOverlapThreshold.lean) · [Acquisition](ClockOverlapStackLaw.lean) |
| [What can a local term measure?](../../explainer/index.html#emergence/798) | [Distance](ClockOverlapDistance.lean) · [Exchange test](ClockOverlapMeasurement.lean) · [Arbitrary errors](ClockOverlapLeakage.lean) · [Gap bound](ClockOverlapBalance.lean) |
| [Can A answer a question that B cannot?](../../explainer/index.html#emergence/801) | [Local criterion](ClockOverlapGain.lean) · [Difference from acquisition](ClockOverlapReading.lean) |
| [How many comparisons are necessary?](../../explainer/index.html#emergence/802) | [Cover](ClockOverlapSites.lean) · [Two flags at minimum energy](ClockOverlapMass.lean) · [Stationary counterexample](ClockOverlapFailure.lean) |
| [Can I learn the joint flag distribution?](../../explainer/index.html#emergence/804) | [Three-flag test](ClockOverlapReadAll.lean) · [Lower bound](ClockOverlapTwoBits.lean) |
| [Which other probabilities are fixed?](../../explainer/index.html#emergence/806) | [Admissible tables](ClockOverlapEvidence.lean) · [Path criterion](ClockOverlapSharpCut.lean) · [Exact range](ClockOverlapInterval.lean) |
| [Can the original bits alone do it?](../../explainer/index.html#emergence/808) | [Physical rule](ClockOverlapPadHardware.lean) · [Exact neighbours](ClockOverlapPadResult.lean) · [All boards](ClockOverlapPadUniversal.lean) · [Window bound](ClockOverlapWindowLimit.lean) |

Run the six checks from the repository root with Python, NumPy and SciPy. [Matching](check_clock_matching.py) enumerates the binary rules and computes connected components from physical cells. [Pair phase](check_clock_pair_phase.py) diagonalizes a four-flag device and measures coherent products. [Overlap](check_clock_overlap.py) tests the interference detector across all lamp settings through eight cells and the full pointer operator through four. [Stacks](check_clock_stacks.py) enumerates the layouts and checks examples of the error and gap bounds. [Contacts](check_clock_contacts.py) checks the local gain and alignment rules, reconstructs the joint law and compares stationary waves. [Pads](check_clock_pads.py) counts physical configurations and identifies the neighbours by direct comparison. These are finite numerical checks. The Lean sources prove the size-independent statements under the indicated hypotheses.

## Ring cost

[Open the proof in the reader](../../explainer/index.html#cost) · [Read the derivation](RING_COST.md) · [General Lean statements](RingResult.lean) · [Six stations](RingSixResult.lean)

Take one balanced probe per edge and independent uniform station phases. The readout uses local operations, classical messages and up to k preassigned ideal Bell pairs in each run. It scores the mean cosine of the error on each edge, including all outcomes. Let R count pairs for simultaneous attainment of the joint optimum in the closure of randomized scores, and Rᶠⁱⁿ for exact attainment by a finite protocol.

For N ≥ 4, **⌈N/2⌉ ≤ R ≤ Rᶠⁱⁿ ≤ N − 2**. The two costs are both **N − 2 for 3 ≤ N ≤ 6**. At six stations [`six_threshold`](../../explainer/index.html#proof/RingResult.six_threshold) includes a finite construction with four extra pairs and excludes three pairs even in the closure. [`six_physical_gap`](../../explainer/index.html#proof/RingResult.six_physical_gap) gives a single positive mean deficit for every cheaper arrangement, without an explicit numerical value. Seven stations are the first unresolved size here.

| Question | Where to check |
|---|---|
| What state and which measurements? | [Occupation-basis inputs](RingPairs.lean), [state expansion](RingPhysical.lean), [local operations](RingLaboratory.lean), [actual incident ports](RingPorts.lean), [joint receivers](RingBenchmark.lean) |
| Can the number or type of outcomes matter? | [Local memory](RingMemory.lean), [matrix measures](RingChoi.lean), [finite replacement](RingContinuum.lean) |
| Why is the loss uniform? | [Reference probabilities](RingObservation.lean), [physical factorization](RingAssemble.lean), [single-row inequality](RingLimit.lean), [path selection](RingGap.lean), [forbidden transition](RingCrossing.lean) |
| What realizes the upper bound? | [Joint receiver](RingReceiver.lean), [lifting to all registers](RingJointLift.lean), [local protocol](RingConcentrate.lean) |
| Which limits are allowed? | [Score closure and a fixed layout](../../explainer/index.html#proof/RingResult.fixed_allocation), [unfinished trials](RingTail.lean), [observable reports on infinite records](RingTranscript.lean) |
| How are all three-pair layouts excluded at six? | [Case split](../../explainer/index.html#ring/15), [Lean coverage](RingSixTable.lean), [independent enumeration](check_ring_six.py), [path](../../explainer/index.html#ring/19), [alternating triangle](../../explainer/index.html#ring/20) |

Start with the [physical gap](../../explainer/index.html#proof/RingResult.physical_gap) and [operational equivalence](../../explainer/index.html#proof/RingResult.operational_iff). They compare local and joint experiments using the same raw occupation-basis input. [RingResult.greatest](../../explainer/index.html#proof/RingResult.greatest) identifies the joint optimum on all edges at once.

For the infinite-record theorem the joint law must realize each finite observation with the given initial pairs. A final report is measurable for the information generated by those observations. The separate cutoff theorem starts with a local machine and assigns zero on unfinished paths. Both results concern unconditional scores and finite-dimensional local memories at each step. These assumptions and the interpretation of the formal model still warrant independent review.

To try concrete cycles, run this from the repository root after setup. The extra file imports the very modules checked in that run.

```sh
python3 tools/verify.py --only lean --jobs 4 --lean-file - <<'LEAN'
import Formal.RingSixResult

example : RingResult.cost (RingResult.cycle 4) = 2 :=
  RingResult.four _ (Fintype.card_fin _)

example : RingResult.finiteCost (RingResult.cycle 5) = 3 :=
  RingResult.small_finite _ (by decide) (by decide)

example : RingResult.cost (RingResult.cycle 6) = 4 :=
  RingResult.six _ (Fintype.card_fin _)

example : RingResult.finiteCost (RingResult.cycle 6) = 4 :=
  RingResult.six_finite _ (Fintype.card_fin _)

#print axioms RingResult.six_threshold
#print axioms RingResult.six_physical_gap
#print axioms RingResult.interval
#print axioms RingResult.operational_iff
#print axioms RingResult.transcript
LEAN
```

To check another local example, use `python3 tools/verify.py --only lean --lean-file path/to/example.lean`. The combined verifier builds in a temporary directory. Read the [Lean inventory](../lean-audit.tsv) for the statements and dependencies after it exits. The [prefix checks](check_ring_prefix.py) and [receiver checks](check_ring_receiver.py) run with `python3 tools/verify.py --only checks`. The notes on regular rows and the original finite stopping lemma below give extra detail on those two files.

## Stationary clock models

[Read the derivation](EMERGENCE.md) · [Try the experiments](../../explainer/index.html#time) · [Search the declarations](../../explainer/index.html#library?type=lean&book=time&q=ClockNetwork)

Each numbered section of the derivation lists its Lean modules. The following questions distinguish conditional results from evidence of a physical time direction.

| Question | Starting point |
|---|---|
| Does a reversible local rule select a consistent order? | [Ground state](ClockQuantum.lean), [order](ClockOrder.lean), [loss of distant sensitivity](../../explainer/index.html#emergence/6) |
| How can distant records persist? | [One particle](ClockTokenEnergy.lean), [relay](ClockSignal.lean), [programmed choices](ClockInternal.lean), [quantum carrier](ClockEntanglement.lean) |
| Which interventions are meaningful? | [A fixed state](ClockNoSignal.lean), [paired changes](ClockPerturb.lean), [joint use](../../explainer/index.html#emergence/16) |
| When does a relative reading predict a spin? | [Matching rule](ClockMatchingRule.lean), [fringe](ClockVisibility.lean), [continuum limit](../../explainer/index.html#emergence/20), [calibration](ClockCalibration.lean) |
| Can a full bond and record space select the starting point? | [Frustration](ClockWall.lean), [all ground modes](ClockWallDimension.lean), [failure when the colors close](ClockCompatible.lean) |
| Can an observer recover order after discarding the clocks? | [Hidden settings](ClockHidden.lean), [asymptotic yield](ClockYield.lean), [a single revealing input pattern](ClockCriterion.lean) |
| Can measurements certify preparation? | [Coherent readout](ClockWallCoherence.lean), [gap](ClockWallGap.lean), [orthogonal counterexample](ClockWallInvisible.lean), [sharp visible threshold](ClockWallThreshold.lean) |
| Is a coherent local order distinguishable from a mixture? | [Neighboring clocks](../../explainer/index.html#emergence/51), [alternating sites](../../explainer/index.html#emergence/41), [noise and energy](../../explainer/index.html#emergence/50) |
| How do internal settings change a prediction? | [Memory](../../explainer/index.html#emergence/57), [blanks](../../explainer/index.html#emergence/61), [minimum cost](../../explainer/index.html#emergence/64), [intervention conditions](../../explainer/index.html#internal) |
| When does conditioning yield actual Hamiltonian dynamics? | [Two free rings](../../explainer/index.html#emergence/65), [direction mixtures](../../explainer/index.html#emergence/75), [local detector](../../explainer/index.html#emergence/80), [guessing limit](../../explainer/index.html#emergence/84) |
| How many rings give six perfectly readable ticks? | [Exact evolution](../../explainer/index.html#emergence/87), [offset](../../explainer/index.html#emergence/88), [minimum size](ClockRegisterSix.lean), [copy tests](../../explainer/index.html#emergence/90) |
| Can the law select that clock? | [Full-space threshold](ClockSelectorPhysical.lean), [sharp gap](ClockSelectorGap.lean), [mixed-state bound](ClockSelectorFidelity.lean), [scaling](ClockSelectorCalibration.lean) |
| Can a separate memory predict the shared tick? | [Independent memory](ClockWitnessNoCopy.lean), [width](ClockWitnessVariance.lean), [optimal prediction](ClockWitnessTradeoff.lean), [minimum coupling](ClockWitnessCoupling.lean), [mixtures](ClockWitnessMixed.lean) |
| How often can three uncoupled clocks agree? | [Every detector outcome](ClockWitnessThree.lean), [general bound](ClockWitnessThreeMixed.lean), [exact optimum](ClockWitnessExact.lean), [six ticks](ClockWitnessPriceResult.lean), [overlap guarantee](ClockWitnessSharpness.lean) |
| Can an internal intervention write an offset? | [Private controls](ClockOffsetControl.lean), [readout](ClockOffsetResponse.lean), [sharp gap](ClockOffsetGap.lean), [physical conservation](ClockOffsetResult.lean), [visibility](ClockOffsetDetectability.lean), [matrix test](check_clock_offset.py) |
| Is that comparison favored over idle banks? | [Crossing](ClockOffsetThreshold.lean), [six-site frequency](ClockOffsetSixRate.lean), [capacity](ClockOffsetCapacity.lean), [energy test](ClockOffsetFidelity.lean), [operator norm](ClockOffsetStrength.lean), [energy zero](ClockOffsetUnitBudget.lean), [interval limit](ClockOffsetResolution.lean), [numerical checks](check_clock_coupling.py) |
| What can a coherent detector learn? | [Trace](ClockFlagTrace.lean), [optimal guess](ClockFlagOptimum.lean), [gain](ClockFlagGain.lean), [binary decision](ClockFlagSeparation.lean), [full invariance](ClockFlagScalar.lean), [matrix checks](check_clock_flag.py) |
| How much reference energy spread is necessary? | [Calibration](ClockApparatusReference.lean), [binary test](ClockApparatusBinary.lean), [guessing](ClockApparatusGuess.lean), [small spread](ClockApparatusLow.lean), [limits](ClockApparatusLimit.lean), [classical mixtures](ClockApparatusMixture.lean), [matrix checks](check_clock_apparatus.py) |
| What survives a common detector across interventions? | [Sharp classification](ClockUniversalClassification.lean), [local response](ClockUniversalBlind.lean), [all supports](ClockUniversalFamily.lean), [best pair guess](ClockUniversalOptimum.lean), [conservation error](ClockUniversalStable.lean), [matrix checks](check_clock_universal.py) |
| How fast does a per-answer tolerance reveal the pair? | [Reduction](ClockToleranceNecessary.lean), [scalar optimum](ClockToleranceScalar.lean), [full operator](ClockToleranceFull.lean), [exact score](ClockToleranceOptimum.lean), [six ticks](ClockToleranceSix.lean), [numerical checks](check_clock_tolerance.py) |
| What if the reader combines outcomes? | [One change](ClockEventOptimal.lean), [perfect pairs](ClockEventThreshold.lean), [offset score](ClockEventLagAll.lean), [fixed group size](ClockEventLagOptimal.lean), [six ticks](ClockEventRates.lean), [numerical checks](check_clock_event.py) |
| What can a sealed pointer reveal? | [Transfer](ClockMonitorNecessary.lean), [full bound](ClockMonitorFull.lean), [response tables](ClockMonitorEquivalent.lean), [physical optimum](ClockMonitorPhysical.lean), [binary comparison](ClockMonitorDistinguish.lean), [numerical checks](check_clock_monitor.py) |
| Can a finite timing reference recover coherent measurements? | [Energy transfer](ClockReservoirInstrument.lean), [variance](ClockReservoirVariance.lean), [general implementation](ClockReservoirUniversal.lean), [sharp order](ClockReservoirScaling.lean), [six ticks](ClockReservoirPhysical.lean), [numerical checks](check_clock_reservoir.py) |
| How many preparation energies are there? | [All states](ClockSpectrumComplete.lean), [converse](ClockSpectrumPresence.lean), [factors](ClockSpectrumFactors.lean), [count](ClockSpectrumIndex.lean), [moments](ClockSpectrumMoments.lean), [gap and norm](ClockSpectrumExtrema.lean), [numerical checks](check_clock_spectrum.py) |
| Can every bank use the same reference? | [Bands](ClockGroupedBands.lean), [conservation](ClockGroupedConserve.lean), [calibration](ClockGroupedCalibrate.lean), [physical clock](ClockGroupedClock.lean), [variance](ClockGroupedReference.lean), [brackets](ClockGroupedBrackets.lean), [numerical checks](check_clock_grouped.py) |
| How much input storage suffices? | [Reduction](ClockCompressedCopy.lean), [18 coordinates](ClockCompressedCoordinates.lean), [count](ClockCompressedSharpSize.lean), [costs](ClockCompressedPhysical.lean), [six ticks](ClockCompressedSix.lean), [numerical checks](check_clock_compressed.py) |
| Can a finite reference read the light perfectly? | [All inputs](ClockStorageQuestion.lean), [shifts](ClockStorageVisible.lean), [lower bound](ClockStoragePower.lean), [upper bound](ClockStorageUpper.lean), [clock](ClockStoragePhysical.lean), [numerical checks](check_clock_storage.py) |
| How fast does the minimum dimension grow? | [Prime maps](ClockArithmeticFrobenius.lean), [rank test](ClockArithmeticRank.lean), [schedule](ClockArithmeticSchedule.lean), [all relations](ClockArithmeticRelations.lean), [18 gaps](ClockArithmeticIndependent.lean), [sharp power](ClockArithmeticClock.lean), [qubits](ClockArithmeticQubits.lean), [integer checks](check_clock_arithmetic.py) |
| Is the compressed count exact? | [Collisions](ClockCapacityEquality.lean), [realization](ClockCapacityFill.lean), [count](ClockCapacityExact.lean), [limit](ClockCapacityLimit.lean), [optimality](ClockCapacityOptimal.lean), [reconstruction](check_clock_capacity.py) |
| Can a fixed set of inputs certify the exponent? | [Product bound](ClockChallengeProduct.lean), [equality](ClockChallengeEquality.lean), [randomization](ClockChallengeRandom.lean), [ticket scores](ClockChallengeDraw.lean), [physical exam](ClockChallengeClock.lean), [tests](check_clock_challenge.py) |
| Can a fixed energy contain a changing reading? | [Stationary inputs](ClockStationaryObservable.lean), [joint tests](ClockStationaryBalance.lean), [28 levels](ClockStationaryPhysical.lean), [equations](ClockStationaryEquation.lean), [settings](ClockStationarySettings.lean), [checks](check_clock_stationary.py) |
| Can the marker conceal a whole bit? | [Two phases](ClockHiddenBitPhases.lean), [physical block](ClockHiddenBitClock.lean), [worst-case error](ClockHiddenBitResult.lean), [exchange](ClockHiddenBitExchange.lean), [checks](check_clock_conceal.py) |
| Can one measurement give both time and lamp? | [Finite rule](ClockFiniteDialRule.lean), [joint test](ClockFiniteDialClock.lean), [span](ClockFiniteDialWindow.lean), [decoding](ClockFiniteDialResult.lean), [checks](check_clock_sampling.py) |
| What is the shortest full time window? | [Equivalence](ClockWindowCertPhysical.lean), [attainment](ClockWindowCertMinimum.lean), [lower](ClockWindowCertGrid.lean), [upper](ClockWindowCertMass.lean), [scope](ClockWindowCertResult.lean), [data](check_clock_window.py) |
| Can one stationary clock show opposite trends? | [Phase approximation](ClockDensityDense.lean), [physical clock](ClockDensityClock.lean), [arbitrary finite patterns](ClockDensityResult.lean), [example](check_clock_recurrence.py) |
| Which gaps determine the dimension of a conserving reader? | [Visible blocks](ClockRankCostBlocks.lean), [half-rank law](ClockRankCostOrder.lean), [rank zero](ClockRankCostTrivial.lean), [clock](ClockRankCostClock.lean), [examples](check_clock_rank.py) |
| Can a fixed pair of states cost as much as universal calibration? | [Density matrices](ClockBinaryStatesPool.lean), [risk identity](ClockBinaryStatesEquality.lean), [all positive ranks](ClockBinaryStatesPair.lean), [clock](ClockBinaryStatesClock.lean), [strict mixedness](ClockBinaryPurityClock.lean), [experiment](check_clock_states.py) |
| How much program memory do two uniform estimation and simulation bounds imply? | [Single-use decoding](ClockProgramSuccess.lean), [hypotheses](ClockProgramEstimates.lean), [sharp dimension bound](ClockProgramSharp.lean), [literature](../../explainer/index.html#literature/4) |
| Can mixed references reduce the cost? | [Pure simulation](ClockMixedReferenceCanonical.lean), [finite minima](ClockMixedReferenceMinimum.lean), [lotteries](ClockMixedReferenceAccuracy.lean), [clock pair](ClockMixedReferenceClock.lean), [dephasing test](check_clock_mixed_reference.py) |
| What must a phase cloner discard at the same score? | [Rigidity](ClockCloningRigidity.lean), [filters](ClockCloningFilters.lean), [phase averages](ClockCloningPhysical.lean), [attainment](ClockCloningOptimum.lean), [common frontier](ClockCloningComparison.lean), [independent Choi test](check_clock_cloning.py) |
| Is the successful phase cloner unique? | [Central shifts](ClockCloningCenterShift.lean), [successful map](ClockCloningUnique.lean), [Kraus count](ClockCloningParity.lean), [coherence tests](check_clock_choi.py) |
| Can a finite clock show a sharp onset? | [Earlier grid](ClockOnsetSchedule.lean), [conserved detector](ClockOnsetWitness.lean), [stationary bit](ClockOnsetClock.lean), [limits](ClockOnsetLimits.lean), [selection](ClockOnsetRare.lean), [examples](check_clock_onset.py) |
| Can an earlier event carry a fixed share of a later contrast? | [Earlier criterion](ClockOnsetRemote.lean), [calibration](ClockOnsetNoise.lean), [hidden bit](ClockOnsetTwins.lean), [matrix test](check_clock_past.py) |
| How likely can one time be? | [Integer code](ClockPhaseCodeMatch.lean), [ordered rules](ClockPhaseCodeHeavy.lean), [sharp supremum](ClockPhaseCodeSupremum.lean), [hidden bit](ClockPhaseCodeBit.lean), [entropy](ClockPhaseCodeShannon.lean), [two certificates](check_clock_phase_code.py) |
| Does a more probable target mean a better readout? | [Optimal decision](ClockLampDecisionLamp.lean), [refinement](ClockLampDecisionLevels.lean), [target indicator](ClockLampDecisionTarget.lean), [counterexample](check_clock_resolution.py) |
| What limits the full lamp record? | [Signal](ClockLampLimitSignal.lean), [upper bound](ClockLampLimitReadout.lean), [rational enclosure](ClockLampLimitBracket.lean), [price of a perfect target](ClockLampLimitPeak.lean), [physical inputs](ClockLampLimitClock.lean) |
| Can independent phase rows reach the lamp bound? | [Four rows](ClockLampFrameCore.lean), [arbitrary group sizes](ClockLampFrameResult.lean), [application](ClockLampFrameFive.lean), [sixteen-row calculation](check_clock_frame.py) |
| Can real clock schedules approach that bound? | [28 levels](ClockLampOrbitFill.lean), [exact correction](ClockLampOrbitCombine.lean), [745 rows](ClockLampOrbitSelect.lean), [transfer](ClockLampOrbitTransfer.lean), [physical supremum](ClockLampOrbitClock.lean) |
| How little success can real times lose? | [Exact loss](ClockLampDeficitClock.lean), [neighborhood and endpoint](ClockLampDeficitResult.lean), [two certified examples](check_clock_deficit.py) |
| Can uncalibrated joint statistics fix the order? | [Any order and spacing](ClockLampOrderReplay.lean), [uniform error](ClockLampOrderUniform.lean), [conserved measurements](ClockLampOrderPhysical.lean) |
| Is a chronological bit and the lamp enough? | [Physical score](ClockLampCutParity.lean), [equal suprema](ClockLampCutClock.lean), [2,984 cuts](check_clock_cut.py), [data](clock_cuts.tsv) |
| Which signed profiles can the clock realize? | [Exact interior](ClockLampProfileInterior.lean), [closure](ClockLampProfileClosure.lean), [stationary pair](ClockLampProfileClock.lean), [reported scores](ClockLampProfileReadout.lean) |
| What can opposite rules read on one schedule? | [Path region](ClockLampPathClock.lean), [tradeoff](ClockLampPathTradeoff.lean), [common score](ClockLampPathBalanced.lean), [746-reading certificate](check_clock_balanced.py) |
| Can a finite clock identify an unbounded date? | [Unique peak](ClockLampReturnClock.lean), [common near periods](ClockLampReturnRecur.lean), [adaptive questions](ClockLampReturnAdaptive.lean), [optimal guarantee](ClockLampReturnHorizon.lean) |
| Can direction be stable when the date is ambiguous? | [Stationary experiment](ClockLampDirectionClock.lean), [source of the sign](ClockLampDirectionSign.lean), [exact identification](ClockLampDirectionIdentify.lean), [noise certificate](check_clock_direction.py) |
| What if the preparation phase and the two input labels are unknown? | [Common physical device](ClockLampMirrorClock.lean), [exact mirror ambiguity](ClockLampMirrorClassify.lean), [uniform classification](ClockLampMirrorResult.lean) |
| Can feedback or waiting for enough trials reveal more? | [Majority obstruction](ClockLampTrialsMajority.lean), [statistical equivalence](ClockLampTrialsResult.lean), [trial count](ClockLampTrialsClock.lean) |
| Is the actual numerical filter verified in Lean? | [Three stored rows](ClockLampFilterTable.lean), [0.045 margin](ClockLampFilterParity.lean), [99% on physical settings](ClockLampFilterClock.lean) |
| Which finite spectra reveal a direction? | [Complete test](ClockSpectralDirectionResult.lean), [common near reflections](ClockSpectralDirectionMirrors.lean), [finite grid](ClockSpectralDirectionSamples.lean) |
| What can feedback and unlimited stopping time buy? | [Exact question criterion](ClockTrialsDecision.lean), [confidence](ClockTrialsConfidence.lean), [stationary experiment](ClockTrialsStationary.lean), [745 settings](ClockTrialsClock.lean) |
| What is the cost for two calibrated rhythms? | [Noise threshold](ClockDualToneRadius.lean), [irrational gap](ClockDualToneFinite.lean), [adaptive lower bound](ClockDualToneLower.lean), [quadratic cost](ClockDualToneResult.lean) |
| Can a stationary pair supply both rhythms? | [Direct sign](ClockToneReadDecision.lean), [local privacy](ClockToneReadPrivate.lean), [conserved joint detector](ClockToneReadDetector.lean), [calibration symmetry](ClockToneReadPhysical.lean) |
| Is entanglement necessary to read direction? | [Separable region](ClockSeparableClockRegion.lean), [quantum region](ClockSeparableClockRange.lean), [quarter scale](ClockSeparableClockScaled.lean), [finite trial guarantee](ClockSeparableClockTrials.lean) |
| What if the total energy is nearly sharp? | [Leakage bound](ClockEnergyShellLeakage.lean), [exact sector](ClockEnergyShellExact.lean), [mass ceiling](ClockEnergyShellCeiling.lean), [sharp example](ClockEnergyShellSharp.lean) |
| Does every relative shift carry an observable direction? | [Five-setting test](ClockQuadratureConfidence.lean), [equivalence](ClockQuadratureResult.lean), [silent entanglement](ClockQuadratureSilent.lean), [spectral criterion](ClockQuadratureCriterion.lean) |
| Do two copies replace phase calibration? | [Universal detector](ClockExchangeReadStationary.lean), [minimax law](ClockExchangeReadMinimax.lean), [one-copy obstruction](ClockExchangeReadSingle.lean), [lotteries](ClockExchangeReadLottery.lean) |
| What if only the real starting time is unknown? | [Finite average](ClockEpochLate.lean), [binary optimum](ClockBinarySignMaximum.lean), [mixed states](ClockEpochMinimax.lean), [criterion](ClockEpochActive.lean) |
| Can two finite preparations guarantee perfect direction? | [Blind sectors](ClockFrozenPairs.lean), [finite error floor](ClockFrozenResult.lean), [random delays](ClockFrozenLottery.lean) |
| What if an inconclusive report is allowed? | [Exact rate](ClockAbstainOutcomes.lean), [criterion](ClockAbstainCriterion.lean), [dephasing](ClockAbstainDephase.lean), [one-half ceiling](ClockAbstainMoment.lean), [retries](ClockAbstainRetry.lean) |
| When can more inputs produce a certain answer? | [Product source](ClockBatchProduct.lean), [support test](ClockBatchRestriction.lean), [copy lower bound](ClockBatchLower.lean), [noise](ClockBatchAttenuation.lean), [stopping](ClockBatchBranches.lean) |
| Can the number of preparations be read off a density matrix? | [Row circuits](ClockCircuitReadRows.lean), [rank test](ClockCircuitReadRank.lean), [determinant](ClockCircuitReadColumn.lean) |
| Is the row bound tight under exact conservation? | [Measurement](ClockOrbitReadDevice.lean), [conservation](ClockOrbitReadLaw.lean), [reports](ClockOrbitReadReports.lean), [exact budget](ClockOrbitReadResult.lean) |
| Can an entangled clock pair need more than two preparations? | [State](ClockFlatClockState.lean), [exact rank](ClockFlatClockCircuit.lean), [marginals](ClockFlatClockMargins.lean), [every size](ClockFlatClockFamily.lean) |
| How much do arbitrary phases cost for a band of Fourier modes? | [Mixture](ClockBandClockSource.lean), [interpolation](ClockBandClockInterpolate.lean), [exact threshold](ClockBandClockThreshold.lean) |
| How can a joint reader cancel all the wrong phases at once? | [Positive filter](ClockBandFilterConvolution.lean), [gain](ClockBandFilterAccuracy.lean), [overlap bound](ClockBandFilterOverlap.lean), [conservation](ClockBandFilterPhysical.lean) |
| How large is the separation between unknown time and arbitrary phases? | [Rate](ClockBandReadRate.lean), [limits](ClockBandReadLimit.lean), [two versus rank plus one](ClockBandReadResult.lean), [independent check](check_clock_band.py) |
| Does a tiny unknown calibration already impose the full preparation cost? | [Open phase patch](ClockPhaseDriftOpen.lean), [drift](ClockPhaseDriftCost.lean), [finite test](ClockPhaseDriftLocal.lean) |
| Can the exact time-only minimum jump under arbitrarily small detuning? | [Comparison](ClockBandDetuneResult.lean), [fixed endpoints](ClockBandDetuneLadder.lean), [origin intervals](ClockBandDetuneOrigins.lean) |
| What happens if small error is allowed over a finite horizon? | [Guaranteed rates](ClockPhaseAccuracyResult.lean), [qubit equality](ClockPhaseAccuracyQubit.lean), [two-port phase bound](ClockPhaseAccuracyWindow.lean) |
| Can a clock read dates accurately yet lose the direction at late starts? | [Date projectors, inverse reader and windowed amplitudes](check_clock_detune.py) |
| Does the exact jump survive on a rational energy grid? | [Finite-length test](ClockFiniteLadderFinite.lean), [integer labels](ClockFiniteLadderCount.lean), [rational comparison](ClockFiniteLadderResult.lean) |
| Which energy coincidences allow an error-free report? | [Augmented ranks](ClockSliceReadRank.lean), [circuit criterion and measurement](ClockSliceReadMeasure.lean) |
| What can any time-only schedule do on at most n copies? | [One slot](ClockTimeReadBudget.lean), [row tests](ClockTimeReadRank.lean), [legal reports](ClockTimeReadUniform.lean) |
| How many sum values and grid points are necessary? | [General bound](ClockSumCapacitySums.lean), [grid precision](ClockSumCapacityBits.lean), [nearby ladders](ClockSumCapacityNear.lean) |
| How many precision bits do the best grids require? | [Order theorem](ClockCompactGridResult.lean), [affine avoidance](ClockCompactGridAvoid.lean), [paired grid](ClockCompactGridMesh.lean) |
| Can one integer search cover a whole range of tolerances? | [Exact threshold](ClockGridRadiusResult.lean), [pattern test](ClockGridRadiusPattern.lean), [finite bounds](ClockGridRadiusFinite.lean) |
| Does a collision between two distinct subsets force a report? | [Determinant obstruction](ClockAlternatingSumUnique.lean), [48-level certificate](ClockAlternatingSumExample.lean) |
| When do two preparations suffice for a Fourier band? | [Sharp dimension threshold](ClockTwoReadResult.lean), [rank-two classification](ClockTwoReadWeak.lean) |
| What is the exact eight-level grid radius? | [Pair comparisons](ClockPairGridCriterion.lean), [kernel check](ClockPairGridObstruction.lean), [minimum](ClockPairGridOptimal.lean) |
| How coarse can a three-preparation grid be at rank two? | [Repeated gaps](ClockPairSpanGaps.lean), [denominator bound](ClockPairSpanBound.lean) |
| What if the eight-level ladder may move by a whole step or more? | [Kernel search](ClockEightGridSearch.lean), [exact answer at all tolerances](ClockEightGridResult.lean) |
| How long a start-time window already enforces the all-time sign bound? | [Finite period](ClockEpochPeriodResult.lean), [random waits and delays](ClockEpochPeriodLottery.lean) |
| What happens to the clock when its spacings acquire quadratic shifts? | [Pair sums](ClockQuadraticLadderPairs.lean), [optimal detector](ClockQuadraticLadderValue.lean), [purity bound](ClockQuadraticLadderLottery.lean) |
| Can near certainty on any requested finite interval coexist with near chance over all dates? | [Conservation](ClockHorizonEnergy.lean), [inverse window law](ClockHorizonResult.lean), [limiting comparison](ClockHorizonLimit.lean) |
| What does the calibration advantage guarantee on a concrete 48-level ladder? | [Ideal rate](ClockBand48Rate.lean), [fair tie](ClockBand48Coin.lean), [duration](ClockBand48Duration.lean), [numerical theorem](ClockBand48Result.lean) |
| How can phase differences be optimized with correlated weights? | [Circle bound](ClockPhaseCirclePolygon.lean), [equality](ClockPhaseCircleRigidity.lean), [finite-size correction](ClockPhaseCircleLimit.lean) |
| Under completely unknown shared phases, how good can two preparations be? | [Purity bound](ClockExchangeLimitBound.lean), [lotteries](ClockExchangeLimitLottery.lean), [orthogonal ticks](ClockExchangeLimitTicks.lean) |
| Can single-input readings be perfectly identified on arbitrary schedules? | [Packing](ClockTickLimitPacking.lean), [projective measurement](ClockTickLimitMeter.lean), [operational equivalence](ClockTickLimitOperational.lean), [row test](ClockTickLimitRow.lean) |
| How does a Fourier mixture attain the sign bound, and when does it also constrain an unknown date? | [Equality test](ClockBandMaximumCriterion.lean), [attainment](ClockBandMaximumDecision.lean), [sixteen ticks](ClockBandMaximumSixteen.lean), [full-period comparison](ClockBandMaximumPeriod.lean) |
| How close can two preparations get to the limit at fixed purity while error-free cost diverges? | [Cyclic criterion](ClockCyclicReadReturn.lean), [weights](ClockCyclicReadChoose.lean), [supremum](ClockCyclicReadSupremum.lean), [simultaneous separation](ClockCyclicReadFamily.lean) |
| How close does a quadratic ladder come to perfect ticks and the best sign score? | [Obstruction](ClockBentMaximumCurve.lean), [optimal delay](ClockBentMaximumOptimal.lean), [lottery](ClockBentMaximumLottery.lean), [48-level enclosure](ClockBentMaximumLimit.lean) |
| How close to orthogonal are the ticks of a near-optimal direction reader? | [Exact overlap](ClockCircleStabilityCalendar.lean), [integrated bound](ClockCircleStabilityIntegral.lean), [reverse comparison](ClockCircleStabilityQuarter.lean), [sharp constant](ClockCircleStabilityResult.lean) |
| Can unequal tick spacing repair the quadratic clock? | [Frequencies](ClockScheduleGapQuadratic.lean), [arbitrary dates](ClockScheduleGapImpossible.lean), [two inverse-square laws](ClockScheduleGapOrder.lean) |
| What is the smallest wrong-date probability when every answer counts? | [Simultaneous reader](ClockDateReaderLocal.lean), [two-sided comparison](ClockDateReaderTwoSided.lean), [direction](ClockDateReaderConversion.lean), [date error](ClockDateReaderSchedule.lean) |
| Can a sharp reader be extremely accurate even though perfection is impossible? | [Variance control](ClockDatePrecisionSensitivity.lean), [quadratic moments](ClockDatePrecisionMoment.lean), [sixteen dates](ClockDatePrecisionExample.lean) |
| How much total error does a small overlap force? | [Rank defect](ClockDateRiskDefect.lean), [all measurements](ClockDateRiskAny.lean), [square-root reader](ClockDateRiskSuccess.lean), [two-sided bound](ClockDateRiskInterval.lean), [relative limit](ClockDateRiskLimit.lean) |
| Can stationary clocks reach both error bounds? | [One shifted source](ClockDateEdgesOrbit.lean), [optimal measurement](ClockDateEdgesMatch.lean), [two limits](ClockDateEdgesLimit.lean), [extrema](ClockDateEdgesExtrema.lean) |
| Can all binary tests miss a difference in calendar accuracy? | [Two and three dates](ClockDateTripleCycles.lean), [binary test](ClockDateTripleBinary.lean), [strict comparison](ClockDateTripleStrict.lean), [sharp ratio](ClockDateTripleRatio.lean) |
| Which part of a three-date trace records order? | [Projectors](ClockCycleProbeSector.lean), [score](ClockCycleProbeScore.lean), [two biases](ClockCycleProbeDates.lean) |
| Do two samples still reveal order if all axes are unknown? | [Invariant average](ClockUnitaryAverageFixed.lean), [exchange symmetry](ClockUnitaryAverageReversal.lean), [sharp obstruction](ClockUnitaryAveragePair.lean) |
| What survives a simultaneous change of basis on three samples? | [Support](ClockThreeSymmetrySupport.lean), [substitution](ClockThreeSymmetryCollapse.lean), [permutation span](ClockThreeSymmetrySix.lean) |
| When is a single cycle outcome optimal? | [Worst basis](ClockCycleMaximumReduce.lean), [bound](ClockCycleMaximumPayoff.lean), [sharp decision](ClockCycleMaximumOptimum.lean) |
| How many uncalibrated samples reveal a signed delay? | [Calendar examples](ClockFrameOrderCalendar.lean), [two samples](ClockFrameOrderTwo.lean), [three-sample criterion](ClockFrameOrderCriterion.lean) |
| How does mixedness limit an uncalibrated clock? | [Projector bound](ClockCycleSpreadProjectors.lean), [spectral sums](ClockCycleSpreadSum.lean), [ceiling](ClockCycleSpreadResult.lean) |
| Can one clock attain every prescribed spectral optimum? | [Qubit pair](ClockSpreadPairRays.lean), [direct sum](ClockSpreadPairAdvance.lean), [maximum](ClockSpreadPairOptimum.lean), [flat rank](ClockSpreadPairFlat.lean) |
| Can stationary pairs reveal the sign through correlations alone? | [Fixed marginals](ClockFrameShellLocal.lean), [allowed operations](ClockFrameShellAll.lean), [two ports](ClockFrameShellPair.lean), [three ports](ClockFrameShellResult.lean), [matrix check](check_clock_axes.py) |
| Can one copy per pure-state label reveal a different order? | [Criterion](ClockRayFrameResult.lean), [phase recovery](ClockRayFrameSeparate.lean), [conserving reader](ClockRayFrameTest.lean) |
| Is there a finite complete window for distinguishing two pure evolutions? | [General bound](ClockSignWindowBound.lean), [unitary reversal](ClockSignWindowUnitary.lean), [unknown start](ClockSignWindowStart.lean) |
| Can a clock hide its sign until date 2d−2? | [Delayed return](ClockLateSignEcho.lean), [impossibility](ClockLateSignSilent.lean), [cutoff](ClockLateSignThreshold.lean), [optimal triangle](ClockLateSignMaximum.lean) |
| Which pure clocks attain this cutoff? | [Forced relation](ClockLastWindowLine.lean), [model](ClockLastWindowModel.lean), [classification](ClockLastWindowResult.lean), [arbitrary sampling](ClockLastWindowSelection.lean), [stationary theorem](ClockLastWindowOperational.lean) |
| How strong is the first three-port signal? | [Placement](ClockLastSignalPlacement.lean), [circle](ClockLastSignalLocus.lean), [sharp bound](ClockLastSignalUniversal.lean), [stationary attainment](ClockLastSignalAttain.lean), [limit](ClockLastSignalLimit.lean), [stability](ClockLastSignalStability.lean) |
| Are the extremal clocks unique? | [Unitary normal form](ClockLastFormCanonical.lean), [converse](ClockLastFormConverse.lean), [complete invariants](ClockLastFormIdentify.lean), [two optimal orientations](ClockLastFormTwo.lean) |
| Can the full window outperform a triple? | [Five-date separation](ClockFiveDatesSeparation.lean), [surviving cycle](ClockFiveDatesChain.lean), [gain](ClockFiveDatesSignal.lean), [stationary comparison](ClockFiveDatesShell.lean), [benchmark](ClockFiveDatesBenchmark.lean) |
| How close is the earlier real gate? | [Basis comparison](ClockReturnTwistIdentification.lean), [start at d = 2](ClockReturnTwistStart.lean), [phase formula](ClockReturnTwistCircle.lean), [consequences](ClockReturnTwistResult.lean) |
| Can all joint effects be bounded from overlap products? | [Adverse basis](ClockPortAverageBound.lean), [finite polarization](ClockPortAveragePolarize.lean), [contraction](ClockPortAverageTransform.lean) |
| When do two permutation products determine the optimum? | [Support](ClockSparseCycleSupport.lean), [upper bounds](ClockSparseCycleAdverse.lean), [exact scores](ClockSparseCycleResult.lean) |
| Does one more distinct date help? | [All four-date scores](ClockFourDatesResult.lean), [two graphs](ClockFourDatesGraph.lean), [phase identity](ClockFourDatesPhase.lean) |
| How many stationary pairs beat the best triple? | [Compression](ClockDateLimitCompression.lean), [stationary upper bound](ClockDateLimitStationary.lean), [minimum](ClockDateLimitMinimum.lean), [small dimensions](ClockDateLimitBoundary.lean) |
| When does a fourth copy help? | [Signed permutations](ClockRepeatDateCertificate.lean), [detector](ClockRepeatDatePayoff.lean), [all schedules](ClockRepeatDatePhysical.lean), [minimum](ClockRepeatDateMinimum.lean), [sharp maximum](ClockRepeatDatePeak.lean) |
| Can the gate, aliasing example and minimax scores be checked numerically? | [Independent test](check_clock_delay.py), [results](check_clock_delay.txt), [derivation](../../explainer/index.html#emergence/742) |
| What changes if neighboring states overlap? | [Sharp d+1 window](ClockNearSignResult.lean), [path test](ClockNearSignChain.lean), [triangles](ClockNearSignTriangles.lean) |
| Can a direction test need all d+1 positions? | [Periodic clock](ClockFullPeriodClock.lean), [cycle detector](ClockFullPeriodBias.lean), [schedule theorem](ClockFullPeriodResult.lean) |
| How many ports must a sign test keep? | [Sharp joint guarantee](ClockRayBasisWindow.lean), [common comparison labels](ClockRayBasisSelect.lean), [any pure alternative](ClockRayBasisResult.lean), [lower bound](ClockRayBasisSharp.lean) |
| Can an arbitrary unitary step be embedded in stationary correlations? | [Spectral construction](ClockUnitaryClockNormal.lean), [continuous samples](ClockUnitaryClockModel.lean), [stationary pair](ClockUnitaryClockLaboratory.lean) |
| Do the clock bounds survive on stationary pairs? | [Allowed frame](ClockShellSignObstruction.lean), [physical joint inputs](ClockShellSignStates.lean), [equivalence](ClockShellSignCriterion.lean), [sharp examples](ClockShellSignWindow.lean) |
| Can the sign be invisible at every real delay? | [Energy distribution](ClockOddLagSpectrum.lean), [finite symmetry test](ClockOddLagOrder.lean), [all schedules](ClockOddLagSilent.lean) |
| Which pure clocks reveal direction at short delays? | [Leading term](ClockOddPowerCalendar.lean), [real-delay classification](ClockOddPowerCriterion.lean), [minimum of three distinct dates](ClockOddPowerList.lean) |
| How well can three dates reveal the sign? | [Physical optimum](ClockOddScoreOptimum.lean), [leading coefficient](ClockOddScoreLimit.lean), [equal spacing](ClockOddScoreMidpoint.lean) |
| What if the middle date moves with the span? | [Uniform curvature](ClockOddBendConcavity.lean), [exact timing](ClockOddBendTiming.lean), [all short lists](ClockOddBendCalendar.lean) |
| Must the detector know either delay? | [Signed rate](ClockOddMeterPhysical.lean), [one bit of calibration](ClockOddMeterCommon.lean) |
| Can longer observations replace calibration? | [All-date reflection](ClockOddFlipFrame.lean), [any number of readings](ClockOddFlipPool.lean), [exact cost](ClockOddFlipExact.lean), [two-level example](ClockOddFlipQubit.lean) |
| How weak can the first signal be? | [Constructing the law](ClockOddLateLevels.lean), [sharp order in all dimensions](ClockOddLateSharp.lean) |
| How strong can the first odd response be at fixed radius? | [Cosine bound](ClockOddPeakBound.lean), [polygon distribution](ClockOddPeakPolygon.lean), [attainable ceiling](ClockOddPeakStrength.lean) |
| Could a different distribution tie at the ceiling? | [Finite moments](ClockOddMatchMoment.lean), [recover the law](ClockOddMatchRecover.lean), [uniqueness up to reflection](ClockOddMatchOnly.lean) |
| Can a triple identify more than the sign? | [First mismatch](ClockOddProbeTriple.lean), [physical rates](ClockOddProbeDetector.lean), [one common step](ClockOddProbeCatalogue.lean) |
| Which unknown sources permit uniformly reliable sign estimation? | [Finite alternatives](ClockOddTrialFinite.lean), [continuous response](ClockOddTrialContinuity.lean), [closure criterion](ClockOddTrialUniform.lean) |
| Can a more general joint reader bypass a limiting reflection? | [Entire trajectory](ClockOddPathRecord.lean), [obstruction](ClockOddPathGap.lean), [criterion](ClockOddPathClassification.lean) |
| Can the repeated sign experiment be one conserving test? | [Operator construction](ClockBatchReadBranch.lean), [exact schedule](ClockBatchReadSchedule.lean), [confidence and port counts](ClockBatchReadResult.lean) |
| What limits a joint detector on unknown qubit populations? | [Two origins](ClockPortPolyProduct.lean), [polynomial sign](ClockPortPolyWitness.lean), [degree recursion](ClockPortPolyReduce.lean) |
| Is the degree test sharp for unknown two-level populations? | [Swap](ClockPortReadSwap.lean), [construction](ClockPortReadRealize.lean), [equivalence](ClockPortReadCriterion.lean), [uniform advantage](ClockPortReadUniform.lean) |
| How many ports do finitely many possible populations need? | [Root count](ClockPortCutRoots.lean), [construction](ClockPortCutBuild.lean), [exact minimum](ClockPortCutResult.lean) |
| Can arbitrarily many possible populations share a finite port budget? | [Pointwise criterion](ClockPortSetResult.lean), [cuts](ClockPortSetCut.lean), [uniform criterion](ClockPortSetCompact.lean) |
| Can the sign be read without knowing the step size? | [Calibration identity](ClockBlindStepCalibrate.lean), [fixed pattern](ClockBlindStepPattern.lean), [reader](ClockBlindStepReader.lean) |
| Can finitely many spacings force a lower bound? | [Positive weights](ClockLagMomentPick.lean), [compression](ClockLagMomentWitness.lean), [polynomial test](ClockLagMomentTest.lean) |
| How can the origins be centered inside a lower bound? | [Invariant contrast](ClockBlindFrameCenter.lean), [phase balance](ClockBlindFrameBalance.lean), [physical reduction](ClockBlindFrameSigned.lean) |
| What is the exact cost of hiding the clock spacing? | [Full matrix reduction](ClockBlindCostPhysical.lean), [spacing exam](ClockBlindCostFinite.lean), [exact minimum](ClockBlindCostExact.lean), [finite witness](ClockBlindCostWorst.lean) |
| Can a short explicit list force the full fifteen ports? | [Weights](ClockSevenStepsWeights.lean), [exact cancellation](ClockSevenStepsAverage.lean), [seven-step example](ClockSevenStepsExam.lean) |
| Can a lottery over sampling layouts evade the lower bound? | [Common average](ClockLotFrameFixed.lean), [full reduction](ClockLotFrameForm.lean), [finite exam](ClockLotFrameLower.lean), [interval](ClockLotFrameInterval.lean) |
| Which finite calibration lists can lower the lottery cost? | [Criterion](ClockLotSignExact.lean), [interpolation](ClockLotSignPad.lean), [smallest hard list](ClockLotSignThreshold.lean) |
| What is the worst cost at each calibration-list size? | [Integer tables](ClockLotListWeights.lean), [lower bound](ClockLotListLower.lean), [full curve](ClockLotListProfile.lean), [integer and matrix check](check_clock_calibration.py), [interactive example](../../explainer/index.html#time?lab=lag) |
| How fast does the optimal gain vanish as the step shrinks? | [Uniform bound](ClockLagPowerRemainder.lean), [low powers](ClockLagPowerLow.lean), [achievability](ClockLagPowerAttain.lean), [sharp exponents](ClockLagPowerResult.lean) |
| Which signal powers are possible with partial calibration? | [Readers](ClockLagShapeAchieve.lean), [classification](ClockLagShapeClassify.lean), [budget](ClockLagShapeStability.lean), [angular window](ClockLagShapeWindow.lean) |
| When can two extra ports change the power? | [Integer tests](ClockLagProfilePositive.lean), [integer obstructions](ClockLagProfileNegative.lean), [exact profile](ClockLagProfileResult.lean), [reproduce certificates](check_clock_degrees.py) |
| How well can an observer compare two signs with independently hidden bases? | [Signed product](ClockParityReadBound.lean), [conserving comparison](ClockParityReadScore.lean), [minimax theorem](ClockParityReadResult.lean) |
| Can clocks agree on direction without a distinguished first port? | [Shuffles](ClockRelativeClockShuffle.lean), [optimum](ClockRelativeClockOptimal.lean), [independent reversal](ClockRelativeClockReverse.lean), [noise threshold](ClockRelativeClockRobust.lean) |
| Can the comparison avoid an individual sign convention? | [Fixed effect](ClockTwinCompassUniversal.lean), [ceiling](ClockTwinCompassBound.lean), [attaining qubits](ClockTwinCompassQubit.lean) |
| How many readings are necessary to compare two signs? | [Joint ticket](ClockTwinMinimumSchedules.lean), [five fail](ClockTwinMinimumCost.lean), [short triples](ClockTwinMinimumShort.lean), [classification](ClockTwinMinimumResult.lean) |
| Can the dates be fixed for all possible sources? | [Grid](ClockGridLawSchedule.lean), [meters](ClockGridLawMeasurement.lean), [reconstruction](ClockGridLawRecovery.lean), [centered energies](ClockGridLawLabels.lean) |
| Can a shared unknown source reveal relative direction? | [Comparator](ClockTwinFamilyDevice.lean), [limit](ClockTwinFamilyLimit.lean), [universal test](ClockTwinFamilyResult.lean), [mirror example](ClockTwinFamilyExample.lean), [matrix verification](check_clock_comparison.py) |
| When can a network accept arbitrary reversible event replacements? | [Criterion](ClockWalkClockGraph.lean), [qubit probe](ClockWalkProbeUniversal.lean), [equivalence](ClockWalkClockTest.lean), [stationary history](ClockWalkClockPhysical.lean) |
| What remains when the initial mark is removed? | [Unpinned Hamiltonian](ClockFreeClockEdges.lean), [normalized projector](ClockFreeClockIntrinsic.lean), [coherences](ClockFreeClockBlocks.lean), [dimension test](ClockFreeClockDimension.lean), [relative record](ClockFreeClockResult.lean) |
| How many stationary qubit modes survive arbitrary loops? | [Even and odd returns](ClockWalkReturnsDimension.lean), [edge tests](ClockWalkReturnsGenerators.lean), [finite count](ClockWalkReturnsCount.lean) |
| How much success does a single operator lose? | [Sharp bound](ClockCloningSingleResult.lean), [six levels](ClockCloningSingleSix.lean), [coherent combinations](check_clock_single.py) |

All probabilities and limits refer to the specified finite models and their sequences. The assumptions include a local tensor decomposition, the difference between unused and written memory, particular interactions and preparation conditions. The proofs do not establish a unique physical future.

## A common distribution for two descriptions

[What survives a clock change?](../clock-choice/What_Survives_a_Clock_Change.pdf#page=4) compares the conditional records of two clocks after the clock outcomes are forgotten. The finite statement now follows from the positive decompositions themselves.

Take two finite families of positive semidefinite complex matrices with the same sum `∑ Fᵢ = ∑ Gⱼ = ρ` and `Tr ρ = 1`. Write `S = √ρ` and `S⁺` for its spectral inverse, zero on its kernel. For an observable `O`, the family `F` gives probabilities `pᵢ = Tr Fᵢ`, means `xᵢ = Tr(Fᵢ O) / pᵢ` and total average conditional variance `V(F,O) = ∑ᵢ [Tr(Fᵢ O²) − pᵢ xᵢ²]`. A zero-weight term has mean zero by convention and contributes nothing. Use `yⱼ` for the corresponding means under `G`.

[`QuantumMatching.density_matching`](../../explainer/index.html#proof/QuantumMatching.density_matching) constructs a single distribution with both prescribed marginals. For every finite list of Hermitian observables it gives

```text
πᵢⱼ = Re Tr(Fᵢ S⁺ Gⱼ S⁺)

√[∑ₖᵢⱼ πᵢⱼ (xᵢₖ − yⱼₖ)²] ≤ √[∑ₖ V(F,Oₖ)] + √[∑ₖ V(G,Oₖ)].
```

The same weights work for noncommuting observables. The conclusion concerns a mathematical pairing. It supplies no joint measurement of the two clocks and imposes no chronological order.

1. [ClockMatching.lean](ClockMatching.lean) works in a real inner product space. Each family sums to the same vector. Cross inner products supply the weights. Within-family positivity bounds the norm of the weighted estimate by its second moment. Calibration then bounds its distance from the observable. `single` and `matching` combine the residuals for one and then all observables.
2. [QuantumMatching.lean](QuantumMatching.lean) uses the real Hilbert–Schmidt inner product. Put `T = √S`, `J = T⁺` and `Q = I − JT`. Since `TQ = 0`, the positive matrices `Q† Fᵢ Q` sum to zero. Each vanishes, so `Fᵢ Q = 0`. The theorem `support` recovers `T(J Fᵢ J)T = Fᵢ` even for singular states.
3. The vectors `J Fᵢ J` sum to `S`. Their inner products with `T O T` give the unnormalized means. The lemma `weight_trace` identifies the cross inner products with `π`. Expanding the squared norm of the commutator of `S` and `O` proves `Tr(S O S O) ≤ Tr(ρ O²)`. This bounds the residuals by the actual conditional variances.

The proof covers finite dimensions and finite outcome sets. The integral extension, the entropy counterexample and the asymptotic existence criterion are separate arguments in the manuscript.

## Regular rows in the small-ring argument

[Ring Cost, pp. 3–6](../relational-time/Ring_Cost.pdf#page=3) analyzes readout with a minimum cover tree. [RingCorners.lean](RingCorners.lean) begins after the protocol has been reduced to a rescaled row with nonzero satellite entries `X,Y` and corner sum `u + v = r`. The physical value is `r = √2`.

- **One assisted leaf.** `regular_row` assumes the displayed four-by-four table is a sum of two outer products. Three-by-three minors give `X = Y = 1` and `(u − 1)(v − 1) = 0` when `r ≠ 2`. `example_row` demonstrates that the restriction permits regular rows.
- **Two assisted leaves.** [`two_leaf`](../../explainer/index.html#proof/RingCorners.two_leaf) uses a shorter argument than the manuscript. Freeze the middle column `y = cd` and reshape the four endpoint entries into `Aₜ Bᵧ Cₜᵀ`. By `det_contract` its determinant `D(t,y)` factors into one term for `t` and one for `y`. Consequently `D(0,00) D(1,11) = D(1,00) D(0,11)`. The all-ones slice gives `D(1,00) = 0`. The left side is `(u − 1)(v − 1)XY`. Thus the two corners are `1` and `r − 1` in either order. This needs only three specified endpoint tables and no four-by-four inverse.
- **Dark outcomes.** Given the expected weight balance and positive mean nonconstant weight `q`, `dark_weight` proves that the remaining weight per corner is `(√2 − 1)q > 0`.

## Selecting a critical step on a finite tree

[RingStopping.lean](RingStopping.lean) gives a finite version of the path selection on [pp. 4–5](../relational-time/Ring_Cost.pdf#page=4). Each node has finitely many children with positive conditional probabilities that sum to one, or it is a leaf. Branches can end early. The depth bound is specific to each tree. The two corner weights `a,b`, the reference weight `q` and tested weights `pᵢ` are nonnegative and equal the respective averages over the children. The family can include inputs obtained by swapping a satellite.

Take `c,d > 0`, `0 < r ≤ 1`, `0 < ε < d/4` and set `η = cd/4`. Assume `a ≤ 1` everywhere and `a = q` at the root. Let `E` be the terminal event `a,b ≥ c` and `q < rη`. Write `L = ∑ᵢ |pᵢ − q|` on the leaves. Suppose `Pr(E) ≥ d/2` and `𝔼[L] ≤ ε²`.

1. The conditional average `f = ε Pr(E | prefix) − 𝔼[L | prefix]` starts above `εd/4`. By averaging, at least one child remains above this value. A leaf above it must lie in `E`.
2. Along the selected path the conditional probability of `E` exceeds `d/4`, so both corners are at least `η`. Each deviation is bounded by the conditional expected loss, which is at most `ε`. This follows by propagating both signed comparisons from the leaves.
3. [`Weights.finite_stopping`](../../explainer/index.html#proof/RingStopping.Weights.finite_stopping) returns the first edge across which `q` drops below `r min(a,b)`. At the parent `q ≥ rη` and `|pᵢ/q − 1| ≤ ε/(rη)`. At the child `q < r` and `pᵢ < r + ε`. Taking `ε = r³` gives a parent relative error at most `r²/η`.

The [binary example](../../explainer/index.html#proof/RingStopping.Example.binary_example) has two equiprobable children, constant corners ½ and reference weights 0 and 1. The tested weights are 1/4096 and 4095/4096. The expected loss is exactly `ε²` for `ε = 1/64`. This is a test of the hypotheses on abstract data.

This earlier lemma uses a different threshold constant from the manuscript. The full proof derives its own budgets from physical rows in [RingLimit](RingLimit.lean) and selects a path with [RingGap.uniform_gap](../../explainer/index.html#proof/RingGap.uniform_gap). It works at a fixed positive threshold throughout. The [derivation](../../explainer/index.html#ring/9) explains how that avoids the need to control the support of a weak limit.
