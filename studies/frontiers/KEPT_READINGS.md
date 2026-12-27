# Can missing readings explain an 80% score?

Imagine running the [start-or-end game](DATE_BIT.md) again. You see one quantum system and guess one of two equally common labels. This time the person preparing the signal may report a failure. They must do so **before you guess**. A failed attempt appears in the log but contributes no guess.

Keep the same motion budget, $\pi/4$. Someone tells you they get **80% of their guesses right**. Now ask how often they get to guess.

* **Every attempt.** A stationary pair cannot do it. The limit is 75%, even for mixed signals in arbitrarily large finite dimensions.
* **Four attempts out of five, on average.** A stationary pair **can** do it with a mixed two-level signal. Under the calibration below no pure clock can, however many levels it has.
* **Only half the attempts.** Both can reach the unrestricted sender's full 85.36%.

[Move the fraction kept](../../explainer/index.html#case/path-capacity/31) · [Pure limit](../../explainer/index.html#proof/ChosenDate.maximum) · [Mixed qubit limit](../../explainer/index.html#proof/MixedDate.Fit.maximum).

These are probabilities. An 80% success rate conditional on being offered a guess, at 80% retention, gives a correct answer on **64% of all attempts**. Discarding readings can improve the fraction correct in a log while producing fewer correct answers overall. A finite sample needs confidence bounds for both rates and for the motion calibration.

## What must be held fixed?

1. **One clock.** On successful trials the signal at date $t$ is $\rho_t=e^{-iHt}\rho_0 e^{iHt}$ for a single Hamiltonian $H$. Normalize the time window to $[0,1]$. Energies include duration divided by $\hbar$. The limit $L$ is on the actual Bures angular length of this entire path. Orthogonal states are $\pi/2$ apart.
2. **One stationary source.** The joint signal and partner state commutes with the sum of their energies. Only the partner is measured. Its measurement can use a phase reference. No outcome authorizes a correction on the signal.
3. **One calibration rule.** The signal state before filtering is the initial signal with coherence between different energies removed. Equivalently, $M=\sum_e \Pi_e \rho_0 \Pi_e$. Populations cannot be redistributed between energy levels to pay for failures. Each clock has its own $H,\rho_0$ and hence its own $M$. The comparison keeps the rule fixed across designs. It does not require identical hardware.
4. **Two separate probabilities.** A fraction $r\ge q>0$ of attempts succeeds. The two labels are equally likely among successes. Each can have any probability distribution over dates, including continuous or randomized assignments. At any given date the signal is independent of the label. The receiver gets only the successful signal and always answers. Every guess counts.

One can describe the experiment by the conditional date laws $\mu,\nu$ and their average $\tau=(\mu+\nu)/2$. The partner produces the corresponding unnormalized signal $r\int_S\rho_t\,d\tau(t)$ on every date event $S$. An endpoint protocol just reports one of two dates or a failure. The decision is about a bit associated with the date. The receiver never sees the reported date.

[Success and failure effects](../../explainer/index.html#proof/RemoteTime.filter_iff) · [Mixed residual](../../explainer/index.html#proof/MixedDate.remainder) · [Exact all-attempt baseline](../../explainer/index.html#proof/DateBit.angular_maximum).

## How much difference does one discarded reading make?

At $L=\pi/4$ the maximum conditional accuracy depends on the required fraction kept.

| Minimum kept | Pure, any finite dimension | Qubit, mixing allowed |
| ---: | ---: | ---: |
| 100% | 75.00% | 75.00% |
| 80% | 78.85% | 80.71% |
| $8/11$ | 80.68% | **82.48%** |
| $2/3$ | **82.48%** | 83.80% |
| $2-\sqrt 2$ or less | 85.36% | 85.36% |

The matching bold entries are exactly $1/2+3\sqrt3/16$. The mixed qubit can give the same chance of a correct guess on more trials. The decimal entries are rounded evaluations. The inequalities separating the models do not depend on rounding.

[Exact pure example](../../explainer/index.html#proof/ChosenDate.quarter) · [Exact mixed example](../../explainer/index.html#proof/MixedDate.quarter) · [Strict comparison throughout the interval](../../explainer/index.html#proof/MixedDate.strict).

## One formula, two choices of energy gap

For $0<L\le\pi/2$, put the occupied energies $2x$ apart. For either optimum the correct-guess probability is

$$
 B(L,x)=\frac12+\frac{L}{2x}\sin x.
$$

Choose the **smallest** $x$ between $L$ and $\pi/2$ that satisfies the relevant inequality.

* **Pure signal, arbitrary finite dimension.** Require $q(1+\cos x)\le1$. Equivalently, use $x=L$ if possible, otherwise $x=\arccos(1/q-1)$. Use two levels with population product $(L/(2x))^2$.
* **Qubit, mixing allowed.** Require $q(1+(L/x)\cos x)\le1$. Use $x=L$ if possible, otherwise solve at equality. The left side decreases strictly. Give the two levels equal populations and off-diagonal magnitude $L/(2x)$.

Both designs use the endpoints with equal probability. For initial real positive coherence, measure along $(1,\pm i e^{-ix})/\sqrt2$. The exact mixed bound holds even if the competing qubit source has a different stationary marginal. Its optimizer satisfies the calibration above.

Both reach the sender limit when $q\le 1/(1+\cos L)$. Both reach $1/2+L/\pi$ for $q=1$. At **every** intervening fraction the mixed qubit strictly beats all calibrated pure clocks. The mixed design can use a strictly smaller $x$, and $\sin x/x$ decreases. With zero motion the best score is $1/2$. At $L\ge\pi/2$ orthogonal signals give a perfect score without discarding anything. Zero retention has no conditional score.

[Pure threshold](../../explainer/index.html#proof/ChosenDate.threshold) · [Mixed angle exists](../../explainer/index.html#proof/MixedDate.exists_fit) · [Uniqueness](../../explainer/index.html#proof/MixedDate.Fit.unique) · [Boundary cases](../../explainer/index.html#proof/MixedDate.edge).

## Where the pure limit comes from

The [general selection criterion](STATIONARY_ORBIT.md) gives a way to test an arbitrary pure orbit. Index the occupied energy blocks by $e$ and form the matrix

$$
 K_{ef}=\int e^{i(e-f)t}\,d\tau(t).
$$

Success at rate $r$ is possible exactly when $I-rK$ is positive semidefinite. To see why a very small gap is expensive, keep just two rows and columns. The diagonal entries of $K$ are one. Rotate the off-diagonal entry to center the arc at $t=1/2$. If the gap $g$ has magnitude less than $2x\le\pi$, its real part is at least $\cos(|g|/2)>\cos x$. Testing the two equal amplitudes therefore gives

$$
 1\ge r(1+\cos(|g|/2)).
$$

When the fraction constraint binds, $q(1+\cos x)=1$. Since $r\ge q$, no such pair exists. Every nonzero occupied gap has magnitude at least $2x$. This conclusion uses the prescribed marginal. An arbitrary stationary marginal need not give the matrix $I-rK$.

To go from spacing to accuracy, draw two energies $E_i,E_j$ independently from the populations $p_i,p_j$ and let $Y=(E_j-E_i)/2$. For any date difference $s\in[-1,1]$ and the angle $d_s$ between the two pure signals,

$$
 \sin^2 d_s=2\,\mathbb E[\sin^2(Ys)],
 \qquad (\Delta H)^2=2\,\mathbb E[Y^2].
$$

For each nonzero pair, $|\sin(Ys)|\le |Y|\sin x/x$. Up to a quarter turn this follows from monotonicity of the sine and decreasing $\sin y/y$. For larger $|Y|$ use $|\sin(Ys)|\le1$. Thus $\sin d_s\le L\sin x/x$. The [binary effect bound](../../explainer/index.html#proof/DateBit.fidelity) controls the difference between the detector's probabilities on any two dates by $\sin d_s$. Averaging cannot increase it. This proves $B(L,x)$. If $x=L$ is already feasible, the unrestricted sender bound gives the same answer directly.

For the two-level construction $K$ has eigenvalues $1\pm\cos x$ at the balanced endpoints. The full operator test passes. The given population product sets $\Delta H=L$ exactly, and the two-outcome measurement attains $B(L,x)$.

[Pair test](../../explainer/index.html#proof/ChosenDate.pair) · [Gap](../../explainer/index.html#proof/ChosenDate.separation) · [Sine bound](../../explainer/index.html#proof/ChosenDate.cap) · [Variance sum](../../explainer/index.html#proof/ChosenDate.whole) · [Realization](../../explainer/index.html#proof/ChosenDate.prepare).

### Could a complicated pure clock tie?

**Exactly two energies must be occupied.** In the binding range, a larger gap makes the sine bound strict. Equality requires every distinct occupied pair to be exactly $2x$ apart. Only two points on the energy line can do this, and the full interval must be used.

In the sender range we cannot assume a gap. Center the energies at their mean. For $0<L\le\pi/2$ the function

$$
 y\longmapsto \cos y + \frac{\sin L}{2L}y^2
$$

has its only minima at $\pm L$. Apply this inequality to each centered energy times the elapsed fraction of the window. Reaching the sender bound forces equality in the real part of the centered return amplitude. The whole interval is needed and the two occupied offsets are exactly $\pm L$.

In both cases every maximizing pair of dates consists of opposite endpoints. Equality after averaging forces each conditional date law to be a point mass at its own endpoint. The two total energy populations sum to one and have product $(L/(2x))^2$. The actual retained fraction must lie between $q$ and $1/(1+\cos x)$. Where the rate binds, it is exactly $q$.

These tests are also sufficient on the **given** clock. Normalize the initial vector inside each occupied energy block, map a two-level system into those two orthogonal directions, lift the detector, and put the unused subspace into one answer. Degeneracy and empty levels are harmless. The conclusion concerns existence of an optimal preparation and detector, with no claim that these devices are unique.

[Unrestricted equality](../../explainer/index.html#proof/ChosenDate.fastest) · [Constrained equality](../../explainer/index.html#proof/ChosenDate.limited) · [Original date laws](../../explainer/index.html#proof/ChosenDate.distribution) · [Full equivalence](../../explainer/index.html#proof/ChosenDate.classification).

## Why a mixed qubit can do better

Write $2y$ for the absolute gap and $a=2|(\rho_0)_{01}|$ for the strength of the coherence. Label the levels so the higher one picks up phase $e^{-2iyt}$. All the following bounds apply to any physical initial qubit. Its energy populations can be unequal. The qubit fidelity formula gives

$$
 \sin d_s=a|\sin(ys)|,\qquad
 \text{length}=ay.
$$

The second identity follows by taking the small-step limit and bounding all finite partitions. The equal-population mixed example has energy spread $y$, which can exceed its length $ay$. **The advantage uses a limit on actual motion.** Replacing it by an energy-spread limit changes the comparison.

The matrix $D=M-r\int \rho_t\,d\tau(t)$ of the failures is positive and has trace $1-r$. For positive two-by-two matrices, twice the off-diagonal magnitude cannot exceed the trace. The unfiltered $M$ is diagonal when $y>0$. Apply the same centered arc estimate as above. For $0<y\le\pi/2$ it gives

$$
 r a\cos y\le 1-r.
$$

For $y\ge x$ the speed limit $ay\le L$ together with the sine bound gives $\sin d_s\le L\sin x/x$. For $0<y<x$, the loss bound forces $a\le L/x$ when the rate binds. When $x=L$ use $a\le1$ instead. Again $\sin d_s\le L\sin x/x$. A zero gap carries no information.

**Construction.** Take $a=L/x$, use a qubit with both diagonal entries $1/2$ and initial off-diagonal entry $a/2$. Pair it with a partner of opposite energies in $(|00\rangle+|11\rangle)/\sqrt2$. For each endpoint $t=0,1$, let the partner effect be $q\rho_t^{\mathsf T}$. The third effect is the remainder. The largest eigenvalue of the sum of the first two is $q(1+a\cos x)$, so the remainder is positive. Each success occurs with probability $q/2$ and supplies exactly $\rho_t$. The entire source is stationary and the unconditional signal is $I/2$.

[Mixed length](../../explainer/index.html#proof/MixedDate.motion) · [Trace limit](../../explainer/index.html#proof/MixedDate.loss) · [Both regimes](../../explainer/index.html#proof/MixedDate.Fit.upper) · [Partner effects](../../explainer/index.html#proof/MixedDate.from_bell) · [Fixed marginal](../../explainer/index.html#proof/MixedDate.supplied).

### Check 80% without a numerical solver

At $L=\pi/4$ require $q=4/5$. A pure optimal clock has $\cos x\le1/4$. But $\cos(5\pi/12)=\sin(\pi/12)>1/4$ by strict concavity between $0$ and $\pi/6$. So $x>5\pi/12$ and even replacing $\sin x$ by one gives $B(L,x)<4/5$.

For a mixed qubit take $x=19\pi/50$ and $a=25/38$. These give exactly $ax=\pi/4$. Since $\cos x=\sin(3\pi/25)<19/50$, the rate satisfies $q(1+a\cos x)<1$ and $\sin x>23/25$. Hence $1/2+(a/2)\sin x>4/5$. This witness already separates the models. The optimal mixed qubit does a little better.

[Pure impossibility](../../explainer/index.html#proof/MixedDate.pure_eighty) · [Mixed construction](../../explainer/index.html#proof/MixedDate.mixed_eighty).

## What might be new?

* [Halvorson, Theorem 1](https://arxiv.org/pdf/quant-ph/0310001#page=4) generalizes the Hughston–Jozsa–Wootters preparation theorem to arbitrary ensembles. Counting the failure branch as another ensemble member is a direct application of that principle.
* [Bagan and colleagues](https://arxiv.org/pdf/1206.4145#page=2) optimize discrimination with an inconclusive outcome in the receiver's measurement. [Gendra and colleagues](https://arxiv.org/pdf/1209.5736#page=1) quantify improvements in estimation when a readout may abstain. Here the **preparation** can fail. Every signal handed to the receiver gets a binary decision. The stationary marginal has to include successes and failures together.
* [Marvian, Spekkens and Zanardi](https://arxiv.org/pdf/1510.06474#page=1) relate speed limits to time-translation asymmetry. [Volkoff and Whaley, Proposition 1](https://arxiv.org/pdf/1508.04181#page=4) already connect qubit distinguishability and speed along a unitary orbit. The qubit geometry and the general value of conditioning on success are established ideas.

The **candidate contributions** are the sharp retained-fraction laws under these physical restrictions, the pure equality classification on the original clock, and the strict mixed-qubit advantage over every calibrated finite pure orbit. These comparisons do not establish publication priority. The proof index separates the general ingredients from the specific conclusions.

## What can the record establish?

Ask for a count of **all** attempts, an independent motion calibration, and evidence that the date is the only way the hidden label reaches the signal. The record can rule out a specified preparation under those assumptions. An 80% score can also come from a stationary system if some readings are missing. The result still presupposes a time window, an evolution law and an order for preparing and reading the system. It leaves open whether a measurement creates the passage of time.

The [pure replacement theorem](MIXED.md) lets a sender redesign a signal ensemble while respecting bounds on pairwise similarity. It need not preserve the clock's motion or the preparation probabilities. It also compares encoded information, whereas the receiver here must make one binary guess.

The exact optimum for **mixed signals of arbitrary finite dimension** with intermediate losses remains open here. The pure classification cannot be applied to a mixed clock by simply adding a purification. A purification may move farther or make a system available to the receiver that they never had.
