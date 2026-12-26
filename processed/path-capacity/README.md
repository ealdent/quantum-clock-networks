# How many signals belong on an optimal quantum path?

**Independent mathematical research draft · 25 December 2026**

I get an exact implicit characterization at every finite length. The strongest conclusion is that **every optimum uses finitely many distinct signals**, even if the sender can draw from a continuum of labels and the receiver has an infinite-dimensional quantum system. The first change away from binary signaling has a genuine kink. The exact location of that change and a complete table of later winning alphabet sizes remain open.

[Full derivation](Proof.md) · [Lean and rational verification](verification.txt) · [Numerical branches](candidates.txt) · [Example encoding](probe.txt)

## What is being optimized?

Imagine a transmitter whose knob selects a quantum state. The entire track the knob can follow has a fixed length $L$ measured in angles between states. Two perfectly distinguishable states are $\pi/2$ apart. The sender may design the track and choose which positions to use and how often. The quantity optimized is Holevo information, the communication rate in the memoryless classical-to-quantum model with coding and collective decoding. A single measurement may reveal less. A fixed optical device, a cap on dimension, an imposed prior or a bound only on the separation of the endpoints changes the problem.

The [earlier curve study](../../processed/curve-information/Curves.md) provided a finite approximation with a decreasing error. Here the finite description has zero truncation error under the hypotheses of the proof. Its worst-case size is prohibitively large.

## Why the answer is discrete

For a pure code, average the signal projectors using their transmission probabilities. Its eigenvalues form a probability distribution. Sample an eigenvalue with that distribution and take its negative logarithm. The variance of this number is called varentropy.

At an optimum the left and right endpoints have equal probabilities. Each interior signal contributes exactly the same positive amount to the varentropy, and each endpoint contributes half that much. The total is bounded. The proof starts with an arbitrary probability measure and shows why it must advance from one isolated mass to the next until it runs out of path. This excludes a continuous distribution and an infinite sequence accumulating at a point.

The proof also relates geometry to probability. If an endpoint has probability $a$ and the path changes direction by angle $\phi$ at an interior signal, that signal must have probability $a(1-\cos\phi)$. A point on a straight stretch receives zero weight.

## The all-length rule

For $L=0$ the answer is zero. Through $L_*=1.22426894856\ldots$ the earlier spectral bound gives $h_2(\sin^2(L/2))$ bits. Choose equal endpoint weights. The comparison here excludes any additional optimal alphabet at $L_*$.

For longer lengths, [equations (1)](Proof.md) specify a tridiagonal matrix from probabilities, edge lengths and one scalar. Exponentiate its negative and normalize by the trace. Retain solutions whose diagonal and first off-diagonal reproduce the probabilities and neighboring overlaps. The largest normalizing trace wins. Its base-two logarithm gives the answer in bits. The square root of the resulting matrix gives the signal vectors after column normalization.

The search has finitely many possible values at each length. The size of a winning alphabet grows at least and at most linearly for long paths. The proved upper bound of $1+4\times10^{10}L$ is useful for finiteness and far too loose for exhaustive calculation. The proof does not give an efficient certified root finder.

## What changes as length increases?

There is a single final departure from binary optimality at
$$
L_*< L_c <1.44036603428 .
$$
At the change, two distinct designs tie. The larger design already gives positive probability to interior signals. Immediately beyond it, information grows strictly faster than the two-state formula. No binary code can subsequently win. The proof uses a positive integral kernel for the top eigenvector and a comparison of slopes. A separate rational certificate verifies the upper limit using an explicit triple.

These are intersections of **numerical stationary branches**, in radians. They are predictions for comparison with a future global calculation. Other roots or alphabet sizes could preempt them.

| Sizes compared | Intersection | Marginal gain on the two branches, nats/radian |
|---|---:|---:|
| 2 and 3 | 1.440366034278 | 0.12969 and 0.35823 |
| 3 and 4 | 2.645291245950 | 0.16201 and 0.28594 |
| 4 and 5 | 3.789970171900 | 0.14924 and 0.21965 |
| 5 and 6 | 4.914775147952 | 0.13225 and 0.17706 |

At the first numerical intersection the symmetric triple has probabilities about $(0.43035,0.13930,0.43035)$ and equal steps. At the second intersection the four-signal branch already has unequal steps $(0.94217,0.76094,0.94217)$. Reflection symmetry follows from the equations through size four. For larger alphabets the search does not impose it.

## Verification and limits

Run from this directory with Lean 4.24.0 and the existing Mathlib cache under the cycle-obstruction project. Set the LEAN environment variable to the executable if needed.

~~~sh
python3 -B verify.py
~~~

The [runner](verify.py) invokes Lean with trust level zero and warnings as errors, checks the reported dependencies against standard axioms, then runs [certificate.py](certificate.py) using exact rational inequalities. The [verification log](verification.txt) covers 17 declarations across four files.

| File | What is checked |
|---|---|
| [Flux.lean](Flux.lean) | Endpoint and interior jump identities, forced contact, reflection across an arc, turn cost and summation |
| [Bound.lean](Bound.lean) | Scalar clipping, length multiplier and count inequalities, edge energy cancellation |
| [Crossing.lean](Crossing.lean) | Half-angle inequality and strict slope comparison given the spectral and kernel estimates |
| [Green.lean](Green.lean) | Finite weighted Rayleigh comparison using a positive eigenvector and the averaged kernel bound |

The variational argument, operator and measure limits, spectral estimates, recoverability, definability and global comparison are written proofs. Lean does not certify the whole result. No peer review or priority determination has been performed.

For floating-point exploration, use Python with NumPy and SciPy. The second command runs six starts per tested size, including asymmetric initial conditions, and returns an explicit real encoding. The size cutoff and initial guesses affect the results. Missing roots and ill-conditioned solutions are possible. Recovered codes are checked against the spectral, tangent, length and entropy identities. The numerical search is separate from the proof.

~~~sh
python3 -B search.py
python3 -B search.py 1.44036603428 --max-n 5 --starts 6
~~~

The next unresolved comparison is whether a four-or-more-signal branch can tie binary signaling before the symmetric triple does. The no-return result reduces a proposed lower bound on the first transition to proving global binary optimality at a single test length. Even a proof that the triple is optimal within three signals would leave the larger-alphabet comparison necessary.
