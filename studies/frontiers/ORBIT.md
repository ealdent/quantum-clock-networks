# How much time can a single Hamiltonian encode?

**Three readings of one fixed clock can carry more than a bit, even before a two-level clock could carry a full bit at the same angular cost.** The margin above a bit is small, but the comparison is strict. A two-level carrier cannot match it with any number of readings. Nor can two readings on a carrier of any finite dimension.

[Run the three-date clock](../../explainer/index.html#case/path-capacity/11) · [Exact interval](../../explainer/index.html#proof/PathClock.Dial.interval) · [Full comparison](../../explainer/index.html#proof/PathClock.Dial.separation).

This answers a question left by the [adjustable paths](PATHS.md). A sender could be switching the dynamics between readings and supplying part of the timing information that way. Here the same Hamiltonian generates the whole signal. The choice of date and the rule linking change to time are still given. Learning about that choice does not explain why time passes.

**Could reading one part of a stationary pair give the same signals?** [It cannot if every reading counts.](STATIONARY_ORBIT.md) At a fixed reduced state there is an exact [threshold for discarding failures](../../explainer/index.html#case/path-capacity/20).

## What the experiment measures

Prepare the same state in every run. Let it evolve for a chosen duration. Give the receiver just the resulting state, without a label telling them which duration was used. The score is the Holevo information of this ensemble. In ordinary memoryless communication it describes an asymptotic coding rate with collective decoding. It need not be the number of bits obtained from a single reading. The comparison assumes access to the phases of the signals and puts no conservation restriction on the decoder.

Use units with $\hbar=1$. In an energy basis take

$$
 H=\operatorname{diag}(-2,0,2),\qquad
 |\psi(t)\rangle=\sqrt{9/32}\,e^{2it}|-\rangle
 +\sqrt{7/16}\,|0\rangle+\sqrt{9/32}\,e^{-2it}|+\rangle .
$$

The overall origin of energy makes no difference to the density matrices. There are two distributions to keep separate.

| What varies | First | Middle | Last |
| --- | ---: | ---: | ---: |
| Energy | $-2$ | $0$ | $2$ |
| State populations | $9/32$ | $7/16$ | $9/32$ |
| Chosen date | $0$ | $1/2$ | $1$ |
| Date probabilities | $7/16$ | $1/8$ | $7/16$ |

For this state $\langle H\rangle=0$ and $\langle H^2\rangle=9/4$. The entire orbit from zero to one therefore costs $3/2$ radians, counting even the unread positions. The [qubit ceiling](QUBIT.md) at this length is $h_2((1-\cos(3/2))/2)$ in bits. A qubit first reaches one bit at $\pi/2$ radians.

[Unitary propagator](../../explainer/index.html#proof/PathClock.Clock.unitary) · [Group law](../../explainer/index.html#proof/PathClock.Clock.group) · [Time evolution](../../explainer/index.html#proof/PathClock.Clock.advance) · [State samples](../../explainer/index.html#proof/PathClock.Clock.samples) · [Full orbit cost](../../explainer/index.html#proof/PathClock.Dial.full_cost).

## Why the cost is the energy spread times the duration

For any pure finite clock, write the populations as $p_i$ and the energies as $E_i$. Define $F(s)=\sum_i p_i e^{-iE_i s}$. The angle between dates separated by $s$ is $\alpha(s)=\arccos|F(s)|$. Exact trigonometry gives

$$
 \sin^2\alpha(s)=2\sum_{ij}p_i p_j\sin^2((E_j-E_i)s/2).
$$

For $b\ge0$, multiply by $n^2$ and set $s=b/n$. Each term converges and the resulting sum is $b^2\operatorname{Var}(H)$. Since $\alpha(s)$ tends to zero, $n\alpha(b/n)$ tends to $b\Delta H$ with $\Delta H=\sqrt{\operatorname{Var}(H)}$. This includes zero variance. Subdivide each interval in any proposed partition and apply the triangle inequality. Its cost is at most the duration times $\Delta H$. Uniform partitions of the whole window approach the bound. Lean proves the exact equivalence between passing every partition test on the unit window and $L\ge\Delta H$. Scaling the energies by $T$ describes a window of duration $T$.

[Overlap formula](../../explainer/index.html#proof/PathClock.Clock.dot) · [Sine identity](../../explainer/index.html#proof/PathClock.Clock.sine_squared) · [Variance limit](../../explainer/index.html#proof/PathClock.Clock.second_order) · [Subdivision](../../explainer/index.html#proof/PathClock.orbit_length) · [Full length](../../explainer/index.html#proof/PathClock.Clock.length_iff).

## Where the extra information comes from

For this particular clock $F(s)=(7+9\cos(2s))/16$. Set $u=F(1/2)$ and $v=F(1)$. With $a=7/16$ and $m=1/8$, the weighted Gram matrix is

$$
 G=\begin{pmatrix}
 a &\sqrt{am}\,u & av\\
 \sqrt{am}\,u &m &\sqrt{am}\,u\\
 av &\sqrt{am}\,u &a
 \end{pmatrix}.
$$

The antisymmetric combination of first and last gives eigenvalue $a(1-v)$. The other two eigenvalues have sum $1-a(1-v)$ and product $am(1+v-2u^2)$. All three are positive. The smallest is about $0.008851$, enough to matter for the entropy. Since the signals are pure, their information in bits is $-\sum_i\lambda_i\log_2\lambda_i$.

| Quantity | Certified range |
| --- | ---: |
| Odd eigenvalue | 0.3485048855 to 0.3485048856 |
| Smaller even eigenvalue | 0.008851008 to 0.008851010 |
| Larger even eigenvalue | 0.642644105 to 0.642644106 |
| Information in bits | **1.0002996 to 1.0002999** |

Lean relates this matrix to the evolved states, factors its characteristic polynomial, encloses $\cos 1$ with the alternating series and bounds each logarithm with an explicit remainder. The separation exceeds $0.0002076$ nats even against a full bit. The example is feasible at every larger budget, by keeping the original window. Letting the same clock run longer while moving the readings can reduce information. After a complete period the first and last states coincide.

[Actual Gram matrix](../../explainer/index.html#proof/PathClock.Dial.data) · [Eigenvalues](../../explainer/index.html#proof/PathClock.Dial.basic) · [Log bounds](../../explainer/index.html#proof/PathClock.Dial.bits) · [Holevo information](../../explainer/index.html#proof/PathClock.Dial.exact) · [Margin](../../explainer/index.html#proof/PathClock.Dial.gain).

## What is established and what could be new?

[Anandan and Aharonov](https://doi.org/10.1103/PhysRevLett.65.1697) relate pure-state distance along a path to integrated energy uncertainty. We use the angle convention in which orthogonal states are $\pi/2$ apart. [Bužek, Derka and Massar](https://arxiv.org/abs/quant-ph/9808042) already compared dimension, resolution and information in clock design. [Janzing and Steudel, Definition 1](https://arxiv.org/pdf/quant-ph/0609162#page=6) use a long-time average along a unitary orbit. Here a specific finite window and a freely chosen discrete prior matter. A whole-period average would give a different entropy. The general information bound in [Górecki and colleagues, Theorem 3](https://arxiv.org/pdf/2403.10248#page=4) is another comparison for a length budget.

The specific candidate contribution is the certified finite-window separation at $T\Delta H=3/2$ combined with the [exact qubit result](QUBIT.md), including arbitrary distributions over the interval. The underlying geometry, the capacity of a qubit and the use of clock states to encode information are established. This check does not establish priority. We have no proof that this Hamiltonian, this prior or this alphabet is globally optimal. The smaller sufficient budget of $1.44036603428$ for a path one can design freely cannot be assigned to this fixed Hamiltonian.
