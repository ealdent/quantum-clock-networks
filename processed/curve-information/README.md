# How much classical information can quantum signals encode?

**Independent research notes · 25 December 2026 · candidate results, pending independent review**

A sensor turns nearby physical inputs into nearby quantum states. Suppose we know only how much these states can differ. Can a clever choice of signal, dimension or noise encode more information than the geometry seems to allow?

Three questions gave especially useful answers. The first is a general theorem about mixed signals. The second is about how many messages are worth using. The third gives a mathematical design limit for sensors. **The exact changeover between two and more messages on a freely designed path remains open.** The notes give certified bounds on both sides.

The quantity optimized here is usually **Holevo information** (/ˈhoʊləvoʊ/), written $\chi$. It bounds the classical information obtainable from a single measurement. For a memoryless classical-to-quantum channel it also governs achievable classical communication rates with long codewords and joint decoding. The best amount learned in one readout is a different optimization, also studied below. All formulas use natural logarithms unless marked in bits. Divide nats by $\log 2$ for bits.

## 1. The broadest result

**For any finite number of labels, knowing how similar specified pairs of signals must be is enough to compute a sharp upper limit on their information.** Fix the label probabilities. Specify any collection of lower bounds on root fidelity, a similarity ranging from zero to one. The collection can contain loops, missing pairs and unequal thresholds. Even if the original states are noisy or infinite dimensional, the best achievable information equals the maximum entropy of one real matrix with a row and column for every label. The maximizing signals can be chosen pure and real.

In plain terms, one can replace the signals with a collection that is **at least as similar on every pair while encoding at least as much information overall** for the specified prior. This is an existence statement about alternative signal designs. A device with an unknown input state need not be able to perform this replacement.

[Theorem, equality conditions and proof](Fidelity.md) · [Numerical solver](graph_solver.py) · [Continuum version](Sensors.md)

The proof combines a block matrix holding all the signals, a separately chosen alignment for each pair, a bound on the exponential of a matrix of operators, and a matching construction. It resolves the compatibility problem that appears when pairwise alignments disagree around a loop. It does not assume the states share a common optimal measurement.

## 2. The original short-path problem

Measure path length $L$ by adding angles between successive quantum states along the path, using arbitrarily fine subdivisions. A quarter-turn, $\pi/2$, suffices to pass between two perfectly distinguishable signals. Allow the path, dimension and prior to be designed freely.

| Criterion | Result |
|---|---|
| Maximum encoded information | Two equally likely pure endpoints give exactly $h_2(\sin^2(L/2))$ bits through $L=1.22426894856\ldots$. The previous sufficient cutoff was $0.0625$. |
| Maximum information in one measurement | Two endpoints also give the exact readout optimum $1-h_2((1-\sin L)/2)$ bits through $1.1852508$ radians. |
| When binary fails for encoded information | An explicit three-signal code wins for every $L\ge1.44037$. |
| Any length | Using at most $m$ messages loses at most $h_2(\sin^2(L/(2m)))$ bits whenever $L/m$ is in the proven short interval. This gives a convergent finite search with a quantified error. |
| Other entropy measures | For the Rényi entropy of a pure-state average, an interval of exact two-message optimality exists exactly for orders above $1/2$. The supremum is finite at positive finite length exactly for orders above $1/3$. |

Here $h_2$ is binary entropy in bits. The first two intervals are sufficient. Neither endpoint is asserted to be the true threshold.

[Length, counterexample and finite approximation](Curves.md) · [Spectral proof](local/README.md) · [Single measurement](readout/README.md) · [Rényi classification](Orders.md)

## 3. The optical prediction that can be checked without a tiny subtraction

Fix a particular signal family instead of designing the path. Send a single optical mode, varying the real amplitude between two opposite extremes. The receiver shares the phase reference. Assume pure coherent outputs and a hard limit on the mean photon number of **each** signal. An average power limit, excess thermal noise or arbitrary phase modulation would change the problem.

* At every positive peak the unique optimal probability distribution uses infinitely many amplitudes. It places positive mass at both endpoints and gives full probability to a set of Hausdorff dimension zero. Whether it consists entirely of atoms is unresolved.
* For a fixed peak let $C$ be the optimum in nats and $A_N$ the best with $N$ amplitudes, freely positioned and weighted. The gap is positive for every finite $N$, yet $\log\log(1/(C-A_N))=N\log N+O_t(N)$. The approximation becomes extremely accurate very quickly. This asymptotic allows arbitrarily precise probabilities and amplitudes.
* At a peak of **0.05 photons per signal**, two amplitudes already encode **0.2760322 bits per use**. All other amplitudes together add only **between 3.53900 and 3.53902 times $10^{-50}$ bits** at the optimum. This is a finite bound under the model. No experimentally resolvable improvement is predicted at that power.
* At large peak amplitude a uniform distribution becomes asymptotically optimal despite the exact optimizer remaining singular at each finite peak.

The apparent tension with Section 2 has a precise cause. The best freely chosen short path is a shortest arc. The coherent optical family is curved and fixed. A third amplitude can add a previously unused direction. At low power, the probability worth assigning to it is extraordinarily small.

[Alphabet-size theorem](readout/Alphabet.md) · [Finite-power bound](FinitePower.md) · [Low-power expansion and endpoint atoms](Optics.md) · [Singularity and analytic families](readout/OpticalSupport.md) · [High-power regime and translations](Translations.md)

## 4. Sensing and a correction to an existing calculation

For a normally distributed input, fixing its variance and the average quantum Fisher information fixes an exact design ceiling for both encoded and individually readable information. A Gaussian wave packet shifted in proportion to the input attains both. When the variance times the allowed Fisher information is one, the answers are about **0.798 bits encoded** and **0.500 bits in one readout**. The result extends to correlated, multidimensional Gaussian inputs. For a uniform unknown phase the spectrum of the optimal encoding is a discrete Gaussian. A heat kernel gives the corresponding solution on compact homogeneous parameter manifolds.

A separate result concerns [Lu et al., Eq. (20)](https://arxiv.org/pdf/2403.17345). Their manuscript labels an intermediate Fourier entropy inequality as numerically suggested. A three-point distribution violates it and can arise from their Fourier construction. Their main periodic measurement bound survives. The heat-flow proof in these notes gives a strictly stronger bound under the stated regularity assumptions.

[Gaussian and geometric sensor bounds](Sensors.md) · [Counterexample and periodic measurement bound](Phase.md) · [Lean counterexample](Fourier.lean)

## 5. What to submit for scrutiny

I would send [the finite fidelity theorem](Fidelity.md) and [the optical alphabet theorem](readout/Alphabet.md) for separate independent checks first. The former is the most reusable statement. The latter makes a precise prediction for a concrete channel that is hard to detect by numerical optimization. The original short-path proof and Gaussian comparison can each stand separately.

[Prior work and search limits](Literature.md) distinguish these claims from known purification bounds, graph heat-kernel estimates, weak-signal expansions, the classical information inequalities and existing optical channel models. No matching general proof was identified in the material checked. This does not establish scientific priority. No result has undergone independent peer review or experimental testing. No claim about emergent time is involved.

## Reproduction

[Verification log](verification.txt) · [Runner](verify.py)

Run from this directory with Lean 4.24.0 on the path or set the environment variable LEAN to its executable. The runner uses the repository's existing Mathlib package cache in the cycle-obstruction project, with no imports from its physics or from previous research. Use Python 3.12 with NumPy and SciPy for the numerical solver. The other Python checks use only the standard library.

~~~sh
python3 -B verify.py
~~~

The replay checks nine standalone Lean files at trust level zero with warnings as errors and audits **56 theorem declarations** for standard axioms only. It also runs four exact rational suites and one numerical suite. The latter tests 41 examples including 24 random quantum ensembles and independently known optima. A numerical primal–dual gap is a diagnostic, not an interval certificate.

| Lean files | Coverage |
|---|---|
| [Domination](Domination.lean) and [Gibbs](Gibbs.lean) | Powers and exponentials of block matrices, scalar Gibbs comparison from spectral data, dual bound given trace accounting and partition bound |
| [Chart](local/Chart.lean) and [Split](local/Split.lean) | Real Hilbert geometry, finite contraction argument, spectral entropy comparison through $2\arctan(0.7)$ |
| [Endpoint](readout/Endpoint.lean) | Moment inequality and multiplier bound from stationarity for a single readout |
| [Gaussian](Gaussian.lean) and [Fourier](Fourier.lean) | Oscillator and entropy comparisons, monotonicity of the scalar gap, discrete counterexample |
| [Optics](Optics.lean) and [Alphabet](readout/Alphabet.lean) | Three-state spectral loss, stability, rare-symbol information and clipping bounds |

The formal proofs cover components. In particular the operator reductions, infinite-dimensional limits, optimization arguments, optical interpolation, heat flow and physical interpretation are written proofs. The full theorems have not been checked end to end by Lean.
