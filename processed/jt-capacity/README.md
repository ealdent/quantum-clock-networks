# How much can an observer ever record through gravity?

25 December 2026 · Research results in a reduced model · Unreviewed

**A record can remain perfectly stable while the best fresh reader’s advantage approaches zero.** The observer in this model can have infinite proper length along one end of a solution, with an exactly conserved classical sign. A reader with no prior information about the sign gets arbitrarily close to 50% accuracy if its only coupling to that sign is through gravity. We can compute the optimal accuracy for **every old memory spectrum** and construct passive devices approaching it. The answer is conditional on a particular reduction of gravity. It does not establish that measurement creates time or that actual black holes realize these devices.

The [previous calculation](../jt-classical/README.md) found one calibrated recorder and a coarse upper bound on fresh access. The more consequential issue is whether a larger, more complicated observer could defeat that bound. Here we optimize over arbitrarily large finite readers. The result depends on how information can travel between the parts of the observer.

## 1. The strongest result for an old memory

Take a marker holding either of two equally probable values. The entire reader, including all internal labels, has the same old state for both values. No blank register is supplied. The two material energies add. Solving the gravitational constraint produces a nonlinear phase that couples the marker to the reader. Allow any fixed internal readout. On a complete ordinary exterior branch with the stated pressure condition, even optimizing the masses of the internal levels and the passive lock,
$$
\boxed{P_{\rm best}=\frac12+\frac12\,\Gamma(\rho)
       \sin\!\big(\min\{\mathcal B(R),\pi/2\}\big).}
$$
This is a supremum for a sharp report whose populations are conserved indefinitely. Two independent quantities determine it.

- **Memory.** Sort the eigenvalues of the old density matrix. Subtract the sum of the smaller half from the sum of the larger half, ignoring an unpaired middle value. That is $\Gamma$. A fully mixed joint reader scores exactly 50% even with unlimited coupling. Two registers with individually random answers can still work if they carry old correlations.
- **Gravity.** $\mathcal B$ is the integrated change of the memory phase attributable to the marker, divided by two, maximized over the allowed energies. All local motion drops out of the upper bound. On the distant part of the solution $\mathcal B(R)\sim(\sqrt3-1)\Delta/(4\epsilon R)$, where $R$ is the ring radius, $\Delta$ the difference in vacuum mass parameters and $\epsilon=4G_3\hbar$.

For example, two old systems whose signs agree with 80% probability in the simple unbiased correlated state have $\Gamma=0.6$. Even optimal gravity can give them at most 80% success at acquiring a new binary value in this experiment. When the integrated angle is 0.1 radians the ceiling is about 53%. This illustration assumes a reader independent of the marker.

[The exact spectrum theorem](gravity/Spectrum.md) proves the bound for any old state and constructs matching permanent recorders for a specified eigenbasis on one radial branch. A hidden mixed label with the specified correlations permits a diagonal visible state. [The transfer calculation](gravity/Transfer.md) derives the optimal subtraction of local motion. A direct joint matter interaction lies outside the theorem.

## 2. Can the earlier quantum signal itself be made classical?

**Yes, losslessly for the tested family.** Here the hypotheses differ in an old joint correlation. Each part alone starts completely random. The combined state is full rank. The observer compares a coherent source to an unread projection of a marker sign. It cannot tell an objective projection from a process giving the same density matrix.

The device has a fixed material response to the local circumference. One memory splitting closes while accumulating a relative phase. A different splitting opens along the axis that now carries the sign. Gravity is the only coupling **between marker and memory**. The internal material response is specified. There is no pulse, external duration, feedback rule or initialized clock value.

The exact statement is an equality of observables pulled to the same solution space,
$$
 \text{locked memory sign}=\text{source marker sign}\times\text{source memory sign}.
$$
The equality holds for every input state and both choices of radial orientation. On the tested family the right-hand side contains every likelihood ratio. The final diagonal bit therefore retains all the evidence a joint measurement could have used. At the original bias the optimum is **65%**. The hypothesis test is noisy. Ideal rechecks of the stored answer have **zero disagreement** everywhere on the unbounded locked end. Every projected alternative gives a fair sign even with unknown old memory.

[Record.md](gravity/Record.md) proves existence of exact material constants, provides rational error bounds for rounded values, and distinguishes statistical sufficiency, local diagonality and physical permanence.

## 3. How many different answers can one observer hold?

Consider the nonrotating circular reduction to Jackiw–Teitelboim (JT) gravity. The two vacuum masses are $a^2>c^2\ge0$ with $\Delta=a^2-c^2$. For comparison define $\Delta S=2\pi(a-c)/\epsilon$, the difference of the corresponding vacuum black hole entropies. Either comparison horizon can be absent from the actual exterior patch. These fixed numbers do not assert a thermodynamic change.

Take $R>a$ a fixed multiple of $a$. The two distinct questions below have **matching upper and lower orders of growth** as $\Delta S$ becomes large. Success is held fixed away from zero, for instance at 90%.

| Question | Proven scale in this model |
|---|---|
| How many geometric sections can one fixed internal clock measurement distinguish? | Order $\Delta S$ distinct readings |
| How many scalar marker values can be written into a permanent, locally diagonal classical display? | Order $\Delta S$ alternative messages |
| How many bits does either alphabet represent? | $\log_2(\Delta S)+O(1)$ bits |
| How many fresh independent measurements can the observer perform? | No count follows from these results |

The pressure-restricted state length obeys $L\le(\log 2)\Delta S/(4\pi)$, with optimal uniform coefficient for length. Even without the pressure restriction a finite binary-entropy expression bounds a monotone exterior passage. For the permanent alphabet, $Np\le1+\Delta/(4\epsilon R)$ at mean success $p$. A constructive lower bound gives $1+\lfloor\Delta/(2048\epsilon R)\rfloor$ messages at worst-case success at least $147/160$. At the worked parameters this guarantees **71** messages. The constants in the upper and lower counts are far apart. A large spectrum, carefully designed display and substantial old correlations are resources of the lower construction.

[Geometric bound](gravity/README.md) · [Clock constructions and information cost](gravity/Clock.md) · [Permanent alphabet](gravity/Record.md)

## 4. A result that does not depend on gravity

Suppose a continuous family of signals has a common pure-state representation of angular length at most $L$, and all information accessible to the reader comes from one fixed channel applied to that family. For $N\ge2$ equally likely labels, a single decoder's exact optimum over all such families is
$$
 \sup P_{\rm correct}=
 \frac{1+(N-1)\sin(\min\{\pi/2,L/(N-1)\})}{N}.
$$
One decoder can attain all the adjacent binary bounds simultaneously. In the interior regime a full-rank classical family attains the optimum, and its decoded probabilities are forced by equality. This is a statement about possible families of states. It does not supply a physical preparation mechanism.

For any prior the directly readable information is at most $L^2/2$ nats. For $L\le1/16$ the exact maximum of the Holevo quantity, the quantum information upper bound on any one read, is
$$
 \sup \chi=h\big(\sin^2(L/2)\big),
$$
where $h$ is binary entropy in natural units. Two equally likely endpoints suffice. Additional dimensions cannot improve this maximum. The short-curve result also gives exact limiting quantum capacities on a sufficiently distant exterior end. [Proofs and related literature](ticks/README.md) include the known logarithmic bound of [Górecki and colleagues](https://arxiv.org/abs/2403.10248). The scalar estimates are machine checked. The quantum entropy proof is a written argument. No priority claim is made.

## 5. Attempts to break the result

| Escape route | Outcome |
|---|---|
| Slow the observer arbitrarily close to a turning point | The derivative of the momentum can diverge. The finite phase difference is still integrable. Ordinary pressure excludes an infinite bounded-radius stall in the black hole case. |
| Return through the same experiment indefinitely | At most one exterior turn under the pressure cap for nonnegative mean mass. Sufficiently negative interior mass admits a causal oscillating ring with a regular center and no interior black hole. |
| Make the material respond directly to its expansion | A local derivative interaction can make a sign oscillate forever. A direct joint term can repeatedly bring a stored distinction in and out of view. This evades the additive-mass premise. The example reuses old information. |
| Resolve an ever smaller splitting | The pressure restriction forces the sum of the minimum scaled gaps of fixed-contrast excursions to be finite in a finite-dimensional observer. A fixed-resolution energy meter has finite variation. |
| Assume every old component is maximally mixed | This does not remove correlations. For an independent reader the resource includes its total departure from the maximally mixed joint state. The large codes can expose a nearly pure relative variable by a change of joint basis. |

[Stalls, turns and sharp small-gap asymptotics](stalls/README.md) · [Expansion coupling and finite resolution](connection/README.md)

## 6. What this says about the origin of time

A geometric section identifies a value of the physical radius. Section comparisons are reversible. One can reverse the interpretation of the same correlations. No direction, elapsed external time, sequence of measurements or blank state is required. But the model already assumes Lorentzian geometry, a material worldline, a monotone branch, and data on one section. The laws do not explain why the old correlations are available. A calibrated dependence on radius is a physical design choice. It does not emerge from pure gravity.

The record can exist in a fully reversible solution without inserting a physical collapse. Inside the model an unbounded proper length also fails to guarantee unbounded operational timing information. These are reasons to separate the existence of spacetime, the ability to distinguish positions along a solution, and the ability to keep a record. The results neither establish nor exclude an origin of time in a theory that starts without causal geometry.

The most consequential remaining test is to keep the same material observables while quantizing the unsolved gravitational constraint, retaining both radial branches and any gravitational record of the different momenta. If tracing out those extra degrees of freedom removes the relative phase, the constructive results need revision. The bounds and constructions here apply to quantization **after** reduction.

## Verification

[verification.txt](verification.txt) records **110 audited theorems across 14 Lean files** and **four calculation scripts**. The [runner](verify.py) uses [the repository's existing verification helpers](../clock-emergence/verify.py), Lean 4.24.0 and the local Mathlib build. From the repository root, with that Lean binary on the path or assigned to LEAN, run

~~~sh
python3 -B pending/jt-capacity/verify.py
~~~

The runner checks the manifest, disallows proof admissions, treats warnings as errors, and checks theorem dependencies against the standard axioms. The scripts include exact rational enclosures and a separate floating-point comparison of the winding asymptotics. Lean verifies components of the proofs. The gravitational embedding, choice of quantization, quantum operator estimates, decoding constructions, quantum entropy argument and continuum limits are not fully formalized. No experimental validation or independent review has been performed.
