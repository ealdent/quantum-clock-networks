# Can the JT observer keep a permanent classical record?

24 December 2026 · Research notes · Unreviewed

**The original free ring cannot. A modified observer can, in the reduced theory, if “permanent” means a sharp material bit with the same answer on every section of an unbounded end of its worldline.** A different answer applies if permanence requires a new physical reader to be able to extract the bit arbitrarily far out. For a reader sharing the same bounded gravitational resources we get a no-go result. No construction here produces fundamental collapse, a thermodynamic arrow, or a macroscopic observer that survives arbitrary disturbances.

The positive example adds a mechanical contact whose response depends on a local gravitational field. It is a designed material property. Neither a control pulse nor an externally chosen duration is needed. The construction uses an existing memory with two equally likely values and nontrivial old correlations. The observer is an idealized material system with a report, without any assumptions about consciousness.

## The short explanation

In the [previous model](../jt-memory/README.md), two angular fields could point roughly together more often under one hypothesis than the other. That is an interference signal. The angles can keep changing, so someone looking again could get a different answer.

The new observer has two possible ways to store energy in that same pair. One distinguishes which angular mode is occupied. The other distinguishes the symmetric and antisymmetric combinations. The latter is exactly the sign that measured the old interference signal. A passive elastic contact responds to the size of the ring. As one side loses contact, both modes briefly have the same energy. The other side then engages. From there on the sign is an energy population and the equations forbid transitions between its two values.

The ring itself gravitates. Its energy changes how it moves through the geometry, which sets the relative phase. No agent measures the angles and decides when to engage the contact. The gravitational part uses a [circular reduction to Jackiw–Teitelboim (JT) gravity](https://arxiv.org/pdf/hep-th/9304068#page=4) and [thin-shell matching](https://arxiv.org/pdf/0812.2297#page=6). The contact and the choice to quantize the reduced system are our modeling assumptions. Keeping only the old material terms gives no such conversion.

## Results

All discrimination scores use equal prior odds. A 65% score means success in guessing which state supplied one sample. In contrast, zero disagreement means ideal rechecks of the **same** stored answer agree exactly, even when that answer was a poor guess.

| Question | Answer in the specified model |
|---|---|
| Does the old ring already carry a permanent bit? | No. Its ideal sign has **2.9369–2.9380%** disagreement between the two tested sections on opposite sides of the horizon. |
| Can the contact convert that phase to a conserved material population? | Yes. The one-pair report scores **over 64.977%**, close to the 65% joint ceiling for this source. |
| Does the alternative need a known old memory? | No. The same rule scores **over 63.677%** against every projected state on the one-pair code, with the coherent example fixed. |
| Can the result be locally classical? | Yes. An unobserved, fully mixed internal label per pair makes the reduced display exactly diagonal. Without it the populations are still fixed, but residual coherence can remain. |
| Can three material parts carry evidence? | Yes, with old correlations. The primary scores **over 64.92%**, each secondary **over 58.95%**, and their majority **over 63.71%**. They are correlated witnesses, so majority need not beat the primary. |
| Does the stored answer ever change in the ideal model? | The disagreement probability is **zero** anywhere on the locked component. That holds for arbitrary states. |
| How long does that component extend? | An infalling device has finite remaining proper length up to the singularity. A second device outside the black hole keeps the bit over unbounded proper length. |
| What if the contact has no mathematically perfect edge? | In one analytic smoothing the loss of success is at most **0.006 percentage points**, with ideal two-query disagreement at most **3.6 × 10⁻⁹** across any two formerly locked exterior sections. Exact repeatability is lost. |

### Why there is also a no-go theorem

Let $P_s$ denote the same sharp yes/no report at each geometric section, transported to one space of solutions. For a state $\rho$ the probability of disagreement under two ideal projection queries is
$$
D_\rho(s,t)=\operatorname{Tr}\rho(P_s-P_t)^2 .
$$
It is symmetric. Neither section needs to be called earlier. If this function is analytic on a connected branch and vanishes on a band, it vanishes throughout the branch for the same state and fixed reference section. A bit that was initially equally distributed in both hypotheses cannot acquire new information and then become perfectly repeatable that way. This result works even for rank-deficient states. A separate compact-return argument rules out a uniform new advantage on all sufficiently late recurrences when the same finite unitary is repeated.

The contact is an explicit exception to the analytic premise. Its energy and force are continuous, but an exact mechanical stop has a nonanalytic threshold. We also analyzed a rounded version precisely because microscopic contacts might have no exact threshold. The approximation is uniform over unbounded proper length for this growing ring. It is not a guarantee against noise supplied at a constant rate per unit proper length.

### How a permanent record can become inaccessible

For the expanding solution, denote the radius by $R$. For $R\ge43$ in curvature-radius units the contact has reached its final form. The material length out to $R$ is at least $\log(R/43)/130$. It grows without bound. Yet the energy splitting falls as $\hbar/R$. The fixed total mass limits the amount of additional interaction available on the rest of this trajectory.

For an internal reader whose report has identical statistics under both hypotheses at $R$, the best success it can acquire anywhere farther out obeys
$$
P_{\rm new}\le\min(1,\tfrac12+63000/R)
$$
under the spectral and coupling assumptions in the [access calculation](contact/README.md). For instance at $R=1{,}260{,}000$ that is at most 55%. This applies to **new** acquisition. It leaves the already written sign intact. Declaring that an ideal projector exists is weaker than showing that the system can perform unlimited fresh physical readouts.

## What the construction uses up or assumes

- **Old information.** The source memory already predicts a marker sign with 80% reliability. The signal consumes a different joint correlation. The three-sign example encodes that old marker record collectively and adds two mixed agreements, each originally 80% reliable. Every displayed sign is individually random at the source. With unrelated maximally mixed secondary signs their individual scores fall to 50%. Perfect independent duplicates cannot be created reversibly from a full-rank finite state when the disagreement sectors exist.
- **Physical structure.** Two rotor modes, an occupation cost, an exchange energy, reciprocal gravitational stress, and ideal algebraic stops are specified. There is no fluctuation model for finite-mass contact parts. The mixed labels that make the displayed state exactly classical hide coherence in correlations. The whole state can remain reversible.
- **Geometry.** The source and report are distinguished by physical sections. Changing the sign of the radial branch reverses phases and preserves the tested probabilities. The data placement is a real boundary condition. Neither the matching nor the material response selects a future direction. Lorentzian geometry and light cones remain inputs. The unbounded end is an exterior solution, with no reflecting wall or external signal. It is not a way to carry information outward from inside a black hole.
- **What is being detected.** The two alternatives differ by an unread projection of a material superposition sign at the source. Matching reduced states can also result from an unobserved interaction. The experiment cannot determine whether fundamental collapse occurred. It does not test projection of absolute geometric time.

## Mathematical files

| Study | Main contribution |
|---|---|
| [Contact and gravitational solution](contact/README.md) | Material energy from constrained minimization, changed pressure, finite-difference phases, permanent population, proper-length proof, late-reader bound and analytic smoothing |
| [Redundant reports](copies/README.md) | Three simultaneous displays, exact diagonality, entropy cost, limits on copying from full-rank memories |
| [Obstruction for the old observer](rigidity/README.md) | Analytic and recurrence theorems, measured disagreement and its relation to discrimination advantage |
| [Independent boundary construction](boundary/README.md) | Modified JT boundary with a second coupling, at least 57.36% on finite energy packets, with a finite proper-length guarantee only |

The [verification log](verification.txt) records **107 theorems across ten Lean files** and four exact calculation scripts. [verify.py](verify.py) uses the existing [audit helpers](../clock-emergence/verify.py), checks the manifest, pins Lean 4.24.0, treats warnings as errors and checks printed axiom dependencies. With the repository Mathlib cache available and Lean on the path or assigned to LEAN, run from the repository root

~~~sh
python3 -B pending/jt-classical/verify.py
~~~

Lean verifies parts of the arguments, including the analytic obstruction, the elastic minimum and stress estimates, the proper-length integral, record and entropy inequalities, and parts of the spectral and perturbation bounds. Exact rational scripts enclose the calibrated phases. The physical embedding, reduction choices, operator calculus and some continuum and perturbation arguments remain written mathematics. The numbers are conditional theoretical bounds, without experimental validation or a claim of priority.
