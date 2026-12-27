# Can a JT observer acquire an interference signal without outside control?

24 December 2026 · Working research notes · Unreviewed

**Yes for a quantum signal in an existing material memory, in two explicit extensions of Jackiw–Teitelboim (JT) gravity. A permanent, self-reading classical instrument inside a black hole remains open.** The strongest construction uses a self-gravitating ring with two internal angles. The test is simply whether they point within a quarter turn of one another. At the outer horizon this sign distinguishes a specified coherent source from its unread projection with over **59.54%** success at equal odds. It scores over **59.25%** even if the projected alternative has arbitrary old memory within the same encoding.

These are predictions of a chosen reduced theory. Neither a human observer nor a spontaneous-collapse law is assumed. The original [free-scalar model](../jt-autonomy/README.md) does not supply this interaction. The observer and marker are new matter. The black hole and the exterior mass are held fixed, and the observer's own stress is included. No scheduled gate, prescribed exposure time, reset bit or outside clock supplies the comparison.

## What changed since the last result?

A gravitational signal was already available in the previous study. A free wave could also carry the signal into the position where an observer used to be. The problem was to change the state of the **same material carrier**. Here is how the ring does that.

1. Imagine a ring in a three-dimensional gravity model. Ignore the circular direction in the description. The ring becomes a point observer in a two-dimensional spacetime. Its radius becomes the gravitational field called the **dilaton**. The gravity reduction is standard [Achúcarro–Ortiz](https://arxiv.org/pdf/hep-th/9304068#page=4).
2. Put four independent angular fields on that ring. Two form a quantum marker. The other two form the observer's memory. Even with ordinary kinetic terms, the energy of these fields depends on the radius. This derives a direct dependence of memory on the dilaton.
3. The field energy also determines how the ring moves through the geometry. The [gravitational matching equations](https://arxiv.org/pdf/0812.2297#page=6) supply this feedback. The comparison between two radii gives the memory a different phase for each marker alternative. Free motion along the same imposed path would lose that difference.
4. The angular separation is a property of the same two fields throughout. Under the coherent hypothesis an old correlation makes alignment more likely near the horizon. After the specified unread projection the two contributions almost cancel. The outside observer never chooses a pulse or tells the internal angles to stop.

The marker projection resolves the plus or minus superposition of two matter configurations and ignores the result. It acts on physical states with the associated radial momentum adjusted to respect the constraint. The test asks whether that projection is present in the candidate state. We do not assume or derive a physical device that performs the projection.

## How strong is the result?

| Question | Result at equal odds | Qualification |
|---|---:|---|
| Can the two-angle sign tell the specified states apart? | **>59.54%** | Black hole at fixed mass, specified parity correlations |
| Can the sign work without knowing the projected memory state? | **>59.25%** | Uniform over the projected family on the code, with the coherent alternative fixed |
| Does it require hitting the exact horizon? | **>59.3%** | For the matched pair across the entire tested band, including both sides |
| What could an ideal two-level readout achieve? | **>64.99%** | Requires a more selective phase observable |
| Can an isolated energy-only report see the difference? | **50%** | Exact for the additive couplings studied, even with internal reference registers |
| Does the earlier single-marker source work by itself? | **50%** | Its discarded part is proportional to identity on memory |
| Can another gravitational mechanism produce the ideal signal? | **65%** | A dynamical spacetime boundary carrying two spins, with coherent access across their rest masses |
| Can the same sign retain an unrelated fact and detect projection? | **62% old, 56% new** | Exact boundary example with the old record originally 74% reliable and a different mass splitting |

The concrete ring version of the last test gives over **57.6%** retention and **53.8%** new success with the simpler angle sign. This is a separate apparatus calibration. No old truth is used to make the new guess.

### Why unknown memory is interesting

A projected state has identical memory distributions conditional on either of the marker's two action labels, since exchanging those labels leaves the state invariant. Even if the memory is strongly biased, the two opposite rotations almost erase that bias in the final sign. The residual ideal mean is at most 0.01785 in magnitude. The coherent example gives a mean exceeding 0.5998. The simple position sign retains a fraction $2/\pi$ of each mean. This gives a witness that is robust to uncertainty in the projected state.

A completely random and independent memory still learns nothing from this coupling. The successful coherent example has an entirely random memory **when observed alone**, already predicting another sign with 80% reliability. The signal comes from rearranging information already in joint correlations. It costs a choice of correlation structure. It supplies no universal detector of every coherent state.

### What remains conditional

- **Time.** The law compares geometric sections in a Lorentzian solution. Reversing the orientation leaves the decision scores unchanged. No state of alarm, time origin, preferred orientation, or duration is supplied. There is a physical asymmetry in where the two candidate joint states are specified and where the report is evaluated. The spacetime, causal structure and boundary data are inputs. These results do not derive time.
- **Memory and control.** The coupling is autonomous. The positive statement concerns an internal observable. Reading the angle alignment at fixed radius mixes different sheet rest energies while preserving the full gravitational constraints. No external actuator is used in the equations. A separate register that automatically captures and permanently displays that sign has not been derived. If only isolated energy-conserving reports are physical, the answer falls to chance.
- **Persistence.** The horizon signal survives over a finite band. A different ring solution retains an asymptotic phase indefinitely but requires a negative interior mass parameter and has no black hole. The two features have not been combined.
- **Quantum gravity.** The ring uses homogeneous fields and quantizes one branch after solving the radial constraint. The boundary example extends a [known stationary quantum problem](https://arxiv.org/pdf/2104.01184#page=12) to coherent rest-mass sectors. Neither calculation establishes that an unrestricted quantum gravity theory has the same accessible observables.
- **Collapse.** The score discriminates two classes of states. Ordinary entanglement with an inaccessible system can produce the same unread projection. A random unrecorded application of the marker exchange with probability one half does too. The test cannot identify the underlying interpretation. Absolute radius binning does not even preserve the same branch solution space. This is a test of material coherence, not evidence that measuring a clock starts time.

## Where to inspect the arguments

| Note | Main test |
|---|---|
| [The material ring](shell/README.md) | Action, pressure and gravitational matching, stationary transfer, local sign, horizon bounds, unknown-memory witness and absolute-radius obstruction |
| [The dynamical boundary](boundary/README.md) | Independent quantum mechanism, exact reflection resonance, finite cuts, normalizable packets and the rest-energy obstruction |
| [Memory and old records](record/README.md) | Arbitrary initial correlations, exact blind cases, two sharp tradeoffs and a gravitational realization retaining an old fact |
| [A false positive in minimal JT](relational/README.md) | Two smooth matter profiles with the same corner and exterior data. Moving the location of a query can perfectly distinguish them while the entire material memory is unchanged |

The next physical issue is whether dynamics can convert this angle signal into a report commuting with the final isolated energy. Any collection of modes entering only through a common additive $J/r$ fails that stronger test. A way forward would have to derive a second physical coupling with different radius dependence and show that its action changes the populations of a durable register. Giving the observer a prescribed control operation would evade the question.

## Verification

[verification.txt](verification.txt) records **105 audited theorem declarations across nine Lean files** on version 4.24.0 and four exact calculation scripts. The [runner](verify.py) treats warnings as errors, checks the manifest and the printed axiom dependencies, and uses the existing [verification helpers](../clock-emergence/verify.py). With Python 3.10+, the repository Mathlib cache and the pinned Lean executable on the path or assigned to LEAN, run from the repository root

~~~sh
python3 -B pending/jt-memory/verify.py
~~~

The [horizon integral proof](shell/Horizon.lean) alone gives conservative lower bounds of 64.4% and 59.1% from the explicit formulas. [Exact rational enclosures](shell/check.py) sharpen them. [Witness.lean](shell/Witness.lean) uses phase bounds certified by those enclosures. The geometry, interpretation of the observables, reduction and quantization choices, continuum arguments, and links from physical actions to the formal identities include written arguments. The verification is not an end-to-end formalization of JT gravity. No claim of novelty or experimental validation is made.
