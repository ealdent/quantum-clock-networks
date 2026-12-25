# Can an observer inside a JT clock detect collapse?

24 December 2026 · AI-assisted research notes · Unreviewed

**A clock reading alone gives the observer no evidence of clock collapse. An internal interference experiment can distinguish some coherent and projected states. Even then, it cannot establish that fundamental collapse caused the difference.** A reversible interaction with an unobserved, already mixed bit can reproduce the entire projected state available to the observer.

There is an important limit in the proposed Jackiw–Teitelboim (JT) gravitational clock. If the dilaton gain is fixed exactly, projecting the absolute clock reading does not stay in that theory. One can still project a **relative reading** and test its consequences within the same gravitational sector. A literal comparison between different absolute readings requires a theory admitting more than one value of the gain.

## The shortest example

Put a two-state marker and one memory bit in the region. The qubits are internal material degrees of freedom. The marker's phase is compared with geometry. The memory bit is exactly 50–50. It already predicts the result of that comparison with 80% accuracy, so it is neither empty nor unrelated to the signal.

Compare the joint state with the state obtained by resolving the relative reading and retaining both outcomes at their quantum probabilities. The two candidates give exactly the same records of the reading. But they differ in a complementary property of the marker. An exchange of the marker and the memory transfers that property into the existing bit. The old contents go into the marker. No spare slot is supplied.

| Quantity | Coherence retained | Relative reading projected |
|---|---:|---:|
| Probability the old bit says yes | 50% | 50% |
| Probability the old bit agrees with the relative reading | 80% | 80% |
| Probability the interference report says yes | 80% | 50% |

Given equal prior odds, guess coherent on yes and projected on no. That gives $(0.80+0.50)/2=$ **65% success**. No possible measurement on this particular pair of states can improve it. These are predictions of two specified models, not observations from an experiment. The entries describe different possible tests, not a chronology of events.

[The relative-clock derivation](exchange/Relative.md) works in one exact gain sector with an assumed two-level boost representation. [The separate two-bin derivation](exchange/README.md) uses the same four-dimensional algebra to test projection of **geometry itself**, at the price of a stronger detector and normalizable packets spanning gains. [Swap.lean](exchange/Swap.lean) checks the actual exchange matrix, the existing memory marginal, the report probabilities, the full-rank example's positive blocks, and the hidden-bit equivalence.

## What the model assumes

The [previous derivation](../jt-clock-review/README.md) motivates a geometric clock $s=\log(u_*/L)$, where $u_*$ measures the affine extent of one light ray and $L$ is the curvature scale. The dilaton is the gravitational field playing the role of area. Its gain $G$ is the sum of corner values minus twice the common tip value. We adopt the proposed identification of $G$ with the negative momentum conjugate to $s$ in a particular corner frame and fractional matter coordinates. This choice is further input to [Chandrasekaran's null-cone construction, §2](https://arxiv.org/pdf/2611.34924#page=7). In particular, that construction supplies an interval of possible readings and an operator algebra for the matter. It does not require the additional sharp-gain assumption.

In fractional variables $G=i\hbar\partial_s$. In the affine representation $G=i\hbar\partial_s+K$ when the matter boost with generator $K$ is unitarily implemented. The observer contributes to matter. In a single generalized sector the affine description has the form
$$
\Psi_g(s)=e^{i(K-g)s/\hbar}\psi .
$$
We always transform the detector along with the state. This is particularly important when “the same instrument” might mean fixed proper distance, fixed affine distance, or a fixed fraction along the ray.

The construction uses light rays, a tip and corners, a matter algebra and specified observable relations. It supplies no external time variable for the measurement, waiting period, initial state of memory, reset, or earlier and later ends of a record. A proposed unitary comparator states a relation between a joint effect and a material display. Its inverse is equally defined. It is an **access assumption**. The free action has not been shown to build such a detector, switch it on, or choose an outcome.

## Four answers under different access assumptions

| What is allowed? | What can be inferred? |
|---|---|
| Clock reading and all matter and memory statistics within each reading | **Exactly 50%** for geometric dephasing with equal priors. Arbitrary existing correlations and extra memory do not help. For Gaussian clock dephasing this is precisely the full algebra of universally blind effects. |
| One exact gain, with access to matter components that can interfere | Absolute reading collapse fails the constraint. Relative or material projection is allowed. The example above achieves **65%**. An independent scalar-current construction guarantees **at least 62.5%** under stated calibration bounds. |
| Packets of gains, two interior dilaton samples, a gain-conserving comparator and two individually random but correlated bits | For parity bias $1/2$, the optimum with one displayed bit is **57.96%** for one literal bin projection example and **75%** for one smooth finite-resolution alternative. These are different source states and instruments. |
| Packets of gains and coherent access to both reading and conjugate quantity | An entirely mixed memory suffices. The two-bin example reaches **65%** with a full-rank joint state and **75%** in the ideal coherent limit. The comparison generally mixes gains. |

The numerical examples are not an ordering of detector quality. Each row specifies a different class of alternatives and physical abilities. If all the observer can do is inspect the same record on which projection was postulated, it cannot see any difference.

## Three further results

**What a clock projection costs.** For loss of coherence that depends only on log-reading separation $a$, let $V$ denote the remaining fractional interference magnitude there. The extra variance of the gravitational gain satisfies the sharp bound
$$
\Delta\operatorname{Var}G\ \ge\ \hbar^2\arccos^2(V)/a^2.
$$
Equal opposite gain shifts attain it. Erasing one specified separation requires positive spread. A separate bound for a memory following fractional labels gives $\sigma_G\epsilon\ge\hbar/2$ when estimating the absolute log reading with root mean square error $\epsilon$. This holds with arbitrary old correlations. Neither inequality postulates a measurement rate.

**How much calibration is necessary.** With only an upper bound $V_0$ on the undisturbed second moment of gain relative to a known center, a symmetric kick of variance $v$ can be detected uniformly across independently unknown source classes exactly when $V_0<v$ in the specified four-mode benchmark. For sharp bins of width $d$ the analogous threshold is $d^2V_0<\pi^2\hbar^2$. If the two hypotheses must use the same unknown input, the smooth-case conclusion changes. A favorable known pair cannot stand in for a universal test.

**Many material records.** With many simultaneous noisy memory–matter pairs, a joint comparison can approach perfect discrimination of word dephasing while the worst probability of changing a sharp calibration word approaches zero. Exactly zero error on every sharp word at any finite size forbids a signal. This asymptotic construction needs common phase structure and collective access. It does not preserve arbitrary quantum superpositions or describe repeated clock ticks.

## What the observer still cannot infer

For binary projectors $P,Q$ with $P+Q=I$ let $Z=P-Q$. The state after disregarding the projected outcome satisfies
$$
P\rho P+Q\rho Q=\tfrac12\rho+\tfrac12 Z\rho Z .
$$
A hidden fair bit controlling identity or $Z$ implements exactly the right side using a reversible unitary on the larger system. No empty environment is needed. The identity holds with arbitrary additional observed systems included in $\rho$. If the purportedly hidden degree of freedom becomes accessible, the two candidate models and the available tests must be enlarged. The proof concerns the displayed alternatives and inaccessible controls. It does not rule out every possible objective collapse theory.

There is also a direct negative control for the original time hypothesis. Set the marker's boost splitting to zero. The relative projector ceases to depend on $s$, yet the discrimination probabilities are unchanged. Conversely, a nonconstant conditional matter orbit can be visible while clock dephasing remains invisible to every test diagonal in the reading. **Detecting lost coherence and detecting the emergence of time are independent questions in these models.**

## Proofs and reproducibility

| Study | Main results |
|---|---|
| [Geometry and access](geometry/README.md) | Blind effects, exact gain obstruction, affine frame consistency, interior dilaton response and cap qualifications |
| [Packet exchange](exchange/README.md) and [relative comparison](exchange/Relative.md) | Mixed memory, matching 65% examples, complementarity and cost of replacing old information |
| [Four-mode observer](record/README.md) and [bin threshold](record/Threshold.md) | Scalar stress contribution, optimum for arbitrary old correlations, sharp source-class thresholds |
| [Gain and record costs](gain/README.md) | Gain spread, estimation, Fisher information and calibrated smooth measurements |
| [Local scalar test](local/README.md) and [smooth memory](local/Smooth.md) | Field algebra of one ray, current limits, two-register witness and smooth controlled comparison |
| [Collective material records](pointer/README.md) | One-bit tradeoff, noisy full-string discrimination and calibration errors |

The [verification log](verification.txt) records seven Lean files, 66 audited declarations and five exact-arithmetic scripts. The [runner](verify.py) reuses the repository's local [audit helpers](../clock-emergence/verify.py) and checks the file manifest, Lean version, warning-free compilation, standard axioms and script results. From the repository root, with Python 3.10 or newer, Lean 4.24.0 on the path or in the LEAN variable, and the existing Mathlib cache under papers/cycle-obstruction/formal/.lake/packages, run

~~~sh
python3 -B pending/jt-observer/verify.py
~~~

Lean verifies the stated finite calculations and selected general reductions. The Hilbert-space constructions, gravitational interpretation, asymptotic proof and continuum field assumptions remain written arguments. This is independent work on the supplied model, not a rebuild of the previous proof archive. There is no claim of novelty or empirical confirmation.

The most consequential remaining gap is whether the gravitational theory actually permits an observer confined to the region to implement the coherent geometric comparison under its boundary conditions. The material witnesses and the clock-diagonal impossibility result do not require that extra access.
