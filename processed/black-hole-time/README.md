# Can one black hole and one observer supply the first tick?

Research notes · 24 December 2026 · AI-assisted mathematics and verification · Unreviewed

**We can reconstruct a clock face from undated correlations in a universe with a single transferable quantum. We cannot recover a first tick or a direction of travel from those data, even if the observer knows the current reading.** This holds with a coherent observer and with a projective collapse onto the observer's readings. The same geometry can also be destroyed by measuring a different property. A single detection does not tell the observer which physical description is correct.

This is a finite model of energy exchange and inaccessible information. It neither derives Hawking radiation nor decides whether physical time exists independently of all measurements. The negative results concern sufficiency and identification under specified assumptions. There is no priority claim.

## What counts as progress toward time?

We separate the ability to distinguish alternatives, measure intervals on a dial, choose a successor, infer a history and attach durations. Each step calls for evidence. A mere statistical dependence has no units, orientation or claim that a sequence was physically traversed.

| Hypothesis tested | Positive result | Counterexample or limit |
|---|---|---|
| **H1** Distinguishable configurations suffice | A hole's mass and occupation of an exterior mode can identify the same bit perfectly. | A diagonal mixture reproduces that entire table. Neither phase nor temporal order follows. |
| **H2** Quantum correlations suffice | Coherence can encode a measurable relative phase. In the three-configuration model an observer can recover which readings lie opposite one another. | The hole can hide all the relevant coherence from an exterior observer. Even the visible square has no intrinsic first or next reading. |
| **H3** Measurement or a physical record supplies time | A mixed memory can be perfectly correlated with a hidden tag. Sorting data by the observer's reading can reveal otherwise hidden geometry. | The same sorted observations occur without a physical projection. A reversible exchange explains perfect records in either orientation. A definite record need not supply a history. |

The simplest counterexample to using a guaranteed particle as the clock is particularly stark. If the specified outgoing mode is certainly occupied, positivity forces the coherence between zero and one to vanish. There could be other clocks in a particle's internal structure. Those require additional degrees of freedom. The stronger positive example allows the *location* of one unit of energy to vary.

## One explicit universe

Take three configurations with the same total energy. In A the extra energy resides in the heavy hole. In B it is in the free field. In C it is in the observer's absorber. The observer also has four possible memory symbols. The absorber's energy is separate from memory contents. Every symbol is allowed in each configuration. A, B and C label alternatives with reciprocal couplings. No temporal order, detection rate, external clock, empty record or reset is specified.

Use a single neutral mode truncated to zero or one quantum. A literal positron requires an additional charge balance and is a poor representative of a cold, massive neutral hole's typical radiation. A hidden lower-mass label suffices for the information test. No local electron trajectory inside a horizon is assumed. The optional [entropy calculation](flow/Balance.md) explains why a cold exterior does not eliminate black-hole thermodynamics. Assuming an already outgoing Hawking flux would import causal and boundary information into a question about its origin.

[The construction](flow/README.md) specifies an undirected coupling and a matching memory energy splitting. We choose a correlated state in one allowed eigenspace. In the [four-symbol example](flow/Pointer.md) the observer's memory alone is exactly $I/4$. It has no favored symbol, even in another basis. The whole state is highly structured. Neither maximal mixing nor that structure is a claim that the universe prepared itself this way. A different state in the same space need not supply a dial.

Every symbol gives identical probabilities for energy in A, B and C, namely $8/25$, $1/2$ and $9/50$. Counting the particle supplies no clue about the layout. An interference measurement comparing the field and absorber can do more, since B and C have equal exterior energy and the same hidden mass. Sort those measurements by memory symbol and compare the resulting exterior states in pairs.

| Pair of symbols | Predicted overlap |
|---|---:|
| Same | $1412/2500$ |
| Adjacent | $962/2500$ |
| Opposite | $512/2500$ |

The rule is to group the smallest overlaps as opposite pairs. The other distinct pairs form the edges of a square. Its shape follows from the overlaps without a supplied numbering. Observing the table requires equivalent samples or equivalent modes. One observer with only one actual detection cannot estimate it from that detection.

**Two impossibility proofs.** Any unique first symbol extracted solely from that table would have to be unchanged by every renaming preserving it. Exchanging all opposite pairs moves every symbol while preserving the table. Even if one symbol is designated as present, reflection about its diameter fixes it and swaps both possible successors. Thus no rule respecting the measured symmetries can select either neighbor uniquely. [Square.lean](flow/Square.lean) proves both claims on the calculated table. Assigning an arbitrary numbering would break the symmetry by convention. The claims concern these data, without denying that extra probes or boundary conditions could supply further distinctions.

## Collapse is three different experiments here

Each row compares the same coherent square against one proposed projective collapse with all outcomes included. The numbers are optimal probabilities of guessing which of two *specified* models supplied one sample, given equal prior odds.

| Alternatives separated by collapse | Is the conditional square visible? | Memory symbol alone | Best exterior test |
|---|---|---:|---:|
| Heavy versus light hole | Yes | 50% | 50% |
| Free or untransferred energy versus capture | No | 50% | 65% |
| The observer's four memory symbols | Yes | 50% | 62.5% |

The hole already hides the first kind of interference. Capture projection removes the visible interference. Memory projection preserves every conditional exterior state but removes interference *between* symbols. For that last comparison, requiring error-free reporting of the symbol on sharp calibration states reduces success to 50%. The optimum 62.5% requires at least 25% calibration error. See [the discrimination proof](flow/Detection.md). Evidence of dephasing alone would not establish fundamental collapse.

There is a separate consistency test. The coherent example obeys a specified constraint $K\rho=0$. After projection onto memory symbols, the state has exactly **one quarter of its weight outside the allowed space**. This is a test of the same physical constraint, separate from calibration error. The cost is forced for any such square with four maximally mixed internal symbols. Supplying external storage and optimizing all measurement operations lowers the minimum to about 14.64%. The model cannot simply assume the projected state still satisfies the original law.

A separate [balance proof](flow/Balance.md) shows that every net current across a complete cut vanishes for any closed stationary finite model. On the line A–B–C each link is such a cut. More generally, for the injective links specified there, if both the coherent and capture-projected states commute with the same constraint, capture projection has made no change. Neither fact rules out conditional change. Neither derives an onset of collapse. Conditioning on a selected outcome is a statistical comparison. Postulating that an actual irreversible transition occurred is more structure.

## What if the observer emits absolutely nothing?

The dial describes correlations. **It does not demonstrate a perfectly silent detector that acquires a quantum.** To test that extra demand, compare the response of the same coupling to an empty and to an occupied field mode. This is an auxiliary experiment with an explicit independence assumption on the probe and the detector, separate from the correlated square.

For a full-rank thermal detector, let $f$ be emission probability on the empty probe, $a$ absorption probability on the occupied probe and $r=\exp(-\beta\Delta)>0$ the thermal weight ratio for the energy gap. If the joint channel preserves the thermal state, then

$$
f=ra,\qquad
\tfrac12\|\sigma_0-\sigma_1\|_1\le (1+r)a ,
$$

where $\sigma_0,\sigma_1$ are the two detector states. Exact silence forces zero absorption and identical memory statistics. Energy-conserving reversible exchange and energy-respecting projective collapse averaged over outcomes obey this bound. It does not follow from a ban on spontaneous emission with the coupling absent.

Two counterexamples clarify the assumptions.

- [Zero **net** exchange](memory/README.md) permits a perfect record. A thermal detector swaps its old random bit into the field. The same memory test agrees with the hidden tag with probabilities $17/25$ and $1$ at the two undated contacts. Reversing their description exchanges recording and erasure.
- [Strict silence](flow/Silence.md) permits absorption under an additional irreversible rule that maps two distinct equal-energy inputs to the same state. This rule breaks thermal balance by a provably minimal amount for its response. Its information loss is supplied by hand. A nonthermal correlated detector can also detect without absorbing.

## Scope and verification

The studies share a question and information split. The two-configuration coherence test, three-configuration dial and two-probe detector benchmark have different hypotheses. In particular, thermal independence of a probe and memory is never imposed on the correlated dial. Some comparisons grant ideal joint tests or additional outcome storage to obtain upper bounds. The internal square needs no such outcome register for its definition. The explicit assumptions still include a subsystem split, a choice of measurable pointer, coherent access to field and absorber for reconstruction, a tuned spectrum and correlations. No mechanism selects those ingredients from a generic universe.

| Technical note | Main calculation |
|---|---|
| [Hidden hole and field](horizon/README.md) | Single-mode coherence, rotated projection, indistinguishable exterior states and joint tests across multiple modes |
| [Stationary dial](flow/README.md) | Reconstruction, noisy-data bounds and optimal constraint retention for general measurements |
| [Observer's own memory](flow/Pointer.md) | Classification of maximally mixed internal pointers, exact three- and four-symbol costs and limits on an untouched copy |
| [Flow and thermodynamics](flow/Balance.md) | Net currents, degeneracy counts, compatibility of projected states and reversal |
| [Memory exchange](memory/README.md) and [strict silence](flow/Silence.md) | Arbitrary old correlations, optimal thermal exchange, projective alternatives and a saturating irreversible exception |
| [General collapse witness](collapse/README.md) and [application](flow/Detection.md) | Optimal interference tests, cost of retaining a calibrated record and uncertainty about inaccessible dimensions |

Run the [verification script](verify.py) from the repository root with Python 3.10 or newer, Lean 4.24.0 on the path or supplied as the LEAN executable, and the existing Mathlib cache under papers/cycle-obstruction/formal/.lake/packages. It reuses the [earlier local runner](../clock-emergence/verify.py) without modifying it.

~~~sh
python3 -B pending/black-hole-time/verify.py
~~~

[Verification output](verification.txt) covers eight Lean files, 67 audited declarations and four exact calculation scripts. Lean checks the concrete square and its symmetry obstructions, plus selected algebraic and finite reductions throughout the studies. The operator arguments, optimizations beyond those reductions and physical modeling are written proofs subject to review. Synthetic examples test the calculations. They are not observations of Hawking radiation.

**Remaining question.** Can a physical observer restricted to the exterior infer that a reading was acquired, even when old correlations are unrestricted and the mirror description is equally admissible? These calculations give explicit static alternatives that any proposed witness must exclude. A model of actual evaporation would also need to justify its choice of incoming and outgoing conditions without counting that choice as a derived arrow.
