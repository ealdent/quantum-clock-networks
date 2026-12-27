# Which reading was in the middle?

Three records have lost their dates. A, B and C are labels we gave the records after shuffling them. We know that two physical systems interacted in the same way throughout. For each pair of records we can reconstruct how the joint system was transformed, up to a separate choice of basis for each part at each reading.

**What can we tell?** In a sufficiently short interval, the transformation with the largest interaction score joins the endpoints. The other record is the middle one. This works without a marked starting point. Reversing the whole list gives the same pair scores. [Try three readings](../../explainer/index.html#case/time-gauge/1).

**What does it cost in assumptions?** We fixed the split into two parts, the family of possible histories and the availability of the pair transformations. A single string of clock outcomes does not give those transformations. An exactly stationary description can contain this information. Finding that B lies between A and C does not imply a measurement caused a transition from A to B.

## Three different amounts of information

| Given to the observer | What can be inferred |
|---|---|
| One stationary vector, a dial and arbitrary separate choices of a joint basis at each reading | The reading weights survive. Equal weights allow all conditional vectors to be made identical by a change of coordinates. [Proof](../../explainer/index.html#proof/DialFreedom.still) |
| The pair transformations, with the same two parts identified at every reading | Local changes of basis leave an interaction score invariant. On a short part of a common interacting orbit, the score orders separations. [Proof](../../explainer/index.html#proof/Emerge.order_iff_interaction) |
| The **whole** additive constraint, including its action away from the solution space, and a fixed connected finite dial | If the new description is also additive, all basis changes agree up to scalars. For unitaries these are phases. The system energy changes only by a common conjugation and a shift of the zero. [Alignment](../../explainer/index.html#proof/DialRigidity.rigid) and [energy](../../explainer/index.html#proof/DialRigidity.law) |

Without a dial, the splitting itself can vary. [Riakhovskiy, Proposition 1](https://zenodo.org/records/24421506) counts the free parameters when the two local spectra are fixed. The [formal classification](../../explainer/index.html#proof/Divisions.classification) also handles blocks of zero weight. The parameter count $\sum_e\min(m_e,n_{-e})-1$ uses the multiplicities of the two opposite energies. It measures the dimension of the label space. It does not say there are only finitely many labellings.

## How order survives a change of coordinates

The model assumes $V_i=\exp(-\mathrm i t_i X)$ for a fixed Hermitian interaction generator $X$ on two finite systems. A reading has an unknown real parameter $t_i$. Given a block $U=V_i V_j^\dagger$, reshape its entries into $R_{aa',bb'}=U_{ab,a'b'}$. Separate changes of basis on the two parts at either end act by left and right unitaries on $R$. The sum $d_{ij}$ of squared absolute values of its two-by-two minors, over ordered row and column pairs, survives all these changes.

A product unitary has score zero. The [local invariance proof](../../explainer/index.html#proof/Emerge.gap_local) and [separation identity](../../explainer/index.html#proof/Emerge.gap_law) reduce the scores to one function $f(|t_i-t_j|)$. For a genuine interaction, meaning $X$ cannot be written as $A\otimes I+I\otimes B$, this function is analytic, nonnegative, zero at zero and not locally constant. The first nonzero term makes it strictly increasing on some $[0,T]$. [Proof of the increasing interval](../../explainer/index.html#proof/Emerge.gap_grows). For three different labels with distinct times in this interval,

$$
j\text{ lies between }i\text{ and }k
\quad\Longleftrightarrow\quad
\max(d_{ij},d_{jk})<d_{ik}.
$$

The archived result identifies an order up to reversal. The direction of the change is a different problem. [An additional two-qubit invariant](../../explainer/index.html#proof/Arrow.direction_iff) can fix the direction for a restricted family. Its hypothesis fails for the single-axis example below.

## What the new error analysis adds

Suppose the observed table $q$ satisfies $|q_{ij}-d_{ij}|\le\epsilon$ for every pair. Errors may be correlated and adversarial. They need not even be symmetric.

* **An unknown finite schedule.** A finite list has a smallest positive gap between distinct scores when any are distinct. Choose $2\epsilon$ strictly smaller than this gap. The two shorter sides can tie, but each is strictly shorter than the longest side. The preceding rule therefore recovers every middle label and the entire ordering up to reversal. It needs no calibration of $X$ or of the dates. [Finite margin](../../explainer/index.html#proof/ReadingOrder.finite_margin), [recovery](../../explainer/index.html#proof/ReadingOrder.robust_order) and [uniqueness](../../explainer/index.html#proof/Order.chronology).
* **A known schedule shuffled arbitrarily.** An exact criterion exists even for irregular spacings. For each permutation that changes the true betweenness relation, some predicted pair score must change by **more than** $2\epsilon$. If that fails, the entrywise midpoint of the two score tables fits both. Conversely, every permutation consistent with the data gives the same answers when the criterion holds. [Necessary and sufficient condition](../../explainer/index.html#proof/ReadingOrder.recoverable_iff). This potentially exhaustive decoder is a mathematical existence result.
* **Three equally spaced readings.** Write $s=f(\tau)$ and $l=f(2\tau)$ with $s\le l$. Perfect identification of the middle label for all admissible errors is possible exactly when $l-s>2\epsilon$. Otherwise a table with all off-diagonal entries $(s+l)/2$ fits every middle label. The endpoint is included in failure. [Sharp cutoff](../../explainer/index.html#proof/ReadingOrder.sharp) and [realization by every labelling](../../explainer/index.html#proof/ReadingOrder.middle_realized).
* **No uniform tolerance.** For each fixed interacting generator, $f(2\tau)-f(\tau)$ approaches zero as $\tau$ approaches zero. Even if a decoder knows the spacing, every positive error defeats it for some arbitrarily short three-reading schedule. [Proof](../../explainer/index.html#proof/ReadingOrder.no_uniform_tolerance).

## The best spacing in the two-qubit example

Set $X=c Z\otimes Z$, with $c>0$ and $Z=\mathrm{diag}(1,-1)$. The two phases are $\exp(\pm\mathrm i ct)$. After reshaping, only a two-by-two block remains. Its determinant is a difference of the squared phases. Counting both orders of each row and column pair gives [the exact score](../../explainer/index.html#proof/ReadingOrder.profile_zz)

$$
 f(t)=16\sin^2(2ct).
$$

Take $0<4c\tau\le\pi/2$ so that both separations lie on the first increasing branch. With $x=\sin^2(2c\tau)$, the short and long scores divided by 16 are $x$ and $4x(1-x)$. Their difference is maximized at $x=3/8$ because

$$
 f(2\tau)-f(\tau)=9-(8x-3)^2.
$$

This spacing [exists on the stated branch](../../explainer/index.html#proof/ReadingOrder.best_spacing). The normalized scores are $3/8$ and $15/16$. A guaranteed answer at some such spacing exists **exactly below** $9/32$ normalized error per pair, or 28.125 percentage points. The [Lean theorem](../../explainer/index.html#proof/ReadingOrder.zz_tolerance) uses the unnormalized threshold $9/2$. It optimizes this scalar three-reading experiment. Access to whole matrices, another Hamiltonian, later branches or more copies defines another problem. A score error is also different from the statistical error of a raw quantum measurement.

## Credit and limits

[Höhn, Smith and Lock, Lemma 2](https://arxiv.org/pdf/1912.00033#page=20) give a constraint trivialization. [Stoica](https://arxiv.org/abs/2604.21805) analyzes the ambiguity of ideal clocks. Their assumptions clarify why one must specify the dial and the full operator when invoking the finite rigidity result. [Zanardi](https://arxiv.org/abs/quant-ph/0010074) studies entanglement of unitary operators. The score above is a rescaling of the linear entropy of the normalized reshaped operator. [The trace identity](../../explainer/index.html#proof/Emerge.joint_trace) gives the normalization.

The error-ball argument is elementary. The contribution here is its exact application to the clock model, including the sharp spacing and failure boundary for the specified two-qubit observable. The [archived comparison](../../explainer/index.html#note/time-gauge/prior/README.md) lists related work. Independent priority review remains open.

The gravity models later in this collection ask conditional questions. In particular [the local spacetime classification](../../explainer/index.html#case/time-gauge/10) assumes a relation of later, and the [expanding model](../../explainer/index.html#case/time-gauge/13) makes a specific choice of dynamics. Neither supplies the missing demonstration that measuring an isolated clock creates the passage of time.
