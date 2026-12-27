# Prior work and the scope of the clock results

## 1. What appears new about these clock results?

**[How long can a quantum clock hide the direction of time?](../../explainer/index.html#direction)** The [extremal classification](../../explainer/index.html#emergence/710), [signal law](../../explainer/index.html#emergence/717) and [minimum of five distinct dates for improvement](../../explainer/index.html#emergence/738) are candidates for original results in the [paper draft](../../explainer/index.html#page/direction/1). An [algebra bound](../../explainer/index.html#literature/39) already yields the cutoff, and a [recent real gate plus one phase](../../explainer/index.html#literature/40) supplies a sharp example. Compare [phase calibration](../../explainer/index.html#literature/41), [cyclic measurements](../../explainer/index.html#literature/42) and [continuous delays](../../explainer/index.html#literature/43).

Three other questions share a physical theme. A clock can encode information that a particular observer cannot read. The obstacle may be a conservation law, a restriction on correlations in a stationary state, or the separation of the laboratories. The three costs cannot be substituted for one another.

### 1 · How much reference space?

For a sharp binary measurement the [visible gap theorem](../../explainer/index.html#emergence/265) gives the exact **exponent** of the minimum independent dimension. The [lamp has rank 18](../../explainer/index.html#emergence/271). Even [two genuinely mixed inputs](../../explainer/index.html#emergence/282) cost the inverse ninth power of the error. The most promising contributions are the direct classification by visible gaps, a matching conserving construction, and the fixed-pair test under lotteries. The half-parameter rule has substantial precedent.

[Measurement results and prior work](../../explainer/index.html#literature/2) · [The reduction to programming](../../explainer/index.html#literature/3) · [A sharper packing argument](../../explainer/index.html#literature/4)

### 2 · Can a third observer know a shared tick?

At six ticks, requiring the first two readings to agree at least 99% of the time caps three-way agreement at about 30.95%. The [entire boundary](../../explainer/index.html#emergence/105) holds for any finite memory with the stipulated additive stationarity. Three physical banks attain it. Earlier results explain the perfect endpoint and the unrestricted ceiling. A [phase-cloning theorem](../../explainer/index.html#emergence/299) gives the same boundary and fixes [how often the cloner can succeed](../../explainer/index.html#emergence/293).

[Copying, privacy and stationarity](../../explainer/index.html#literature/5) · [The phase-cloning comparison](../../explainer/index.html#literature/6)

### 3 · Can separated observers reach a joint measurement?

With one split sensing probe per edge, the [ring proof](../../explainer/index.html#ring/1) determines the additional Bell budget for three through six stations. At six, a [positive gap](../../explainer/index.html#proof/RingResult.six_gap) excludes every three-pair layout even in the randomized closure. Related nonlocality tests, optical estimation and binary record tasks use different scores and resource accounting.

[Distributed readout and its precedents](../../explainer/index.html#literature/7)

### A further test for a time direction

The [event-timing comparison](../../explainer/index.html#literature/8) asks whether two settings can agree over a whole earlier interval before a later record changes. [Rare selection](../../explainer/index.html#time?lab=onset) can create a sharp conditional difference in a limit.

The [phase readout comparison](../../explainer/index.html#literature/9) asks how much information a clock label can unlock. It separates standard discrimination and matrix results from a restricted measurement construction.

The [orientation comparison](../../explainer/index.html#literature/10) asks what an observer can learn about direction without a calendar, and which part of the answer is supplied by calibration. The [general test](../../explainer/index.html#literature/11) connects this question to simultaneous approximation and torus invariants. A [two-frequency example](../../explainer/index.html#literature/12) gives quantitative bounds on measurement errors and trial counts. The [separable-source comparison](../../explainer/index.html#literature/13) distinguishes clock correlations from evidence for entanglement. The [two-copy test](../../explainer/index.html#literature/14) uses a baseline preparation in place of a calibrated source phase. [Allowing an inconclusive answer](../../explainer/index.html#literature/15) connects that test to programmable quantum measurements. The [number of preparations](../../explainer/index.html#literature/16) brings in rank witnesses and antisymmetric measurements.

The [symmetry comparison](../../explainer/index.html#literature/17) explains why a single unknown origin can preserve more information than unknown level phases. The [clock design comparison](../../explainer/index.html#literature/18) credits the counting arguments from additive combinatorics. The [calibration window](../../explainer/index.html#literature/19) separates finite-time accuracy from the guarantee over every start date.

The [polygon comparison](../../explainer/index.html#literature/21) connects a classical distance problem to direction detection. The [population constraint](../../explainer/index.html#literature/22) limits how many dates can be separated. The [discrimination comparison](../../explainer/index.html#literature/23) explains which error bounds follow from earlier work.

For nearly orthogonal dates, the [sharp error comparison](../../explainer/index.html#literature/24) separates the two sides of the bound. The [pyramid examples](../../explainer/index.html#literature/25) explain how equal binary scores can hide different global errors. A [three-port measurement](../../explainer/index.html#literature/26) also tests orientation. The [spectral comparison](../../explainer/index.html#literature/27) identifies the extra constraint that all three points must come from one clock.

For pure clocks with one unknown common basis, [choosing labels](../../explainer/index.html#literature/28) relates unitary identification to discrimination. [Word length and waiting time](../../explainer/index.html#literature/29) distinguish two sharp bounds. The [collective phase](../../explainer/index.html#literature/30) comparison explains why repeated samples at the wrong dates cannot repair a missing observation.

Three close readings connect [geometric phases and energy cumulants](../../explainer/index.html#literature/31). A [classical moment problem](../../explainer/index.html#literature/32) fixes the strongest leading signal. With an [unknown preparation](../../explainer/index.html#literature/33), learning the sign is a question of distinguishing two families of records.

How many freshly prepared clock pairs are needed to recognize a sign? [Polynomial observables and query bounds](../../explainer/index.html#literature/34) explain the role of degree. [Coin constructions](../../explainer/index.html#literature/35) clarify why the cost depends on the kind of success required and how inputs are counted.

### Does any of this establish the emergence of time?

[Relational dynamics, measurement and intervention](../../explainer/index.html#literature/20) separates three questions that one stationary-state experiment can easily conflate. What changes conditional on the clock? What can an observer record? What determines which action can influence which later record?

### How to read this assessment

This is a targeted comparison of papers checked in December 2026. The links open the cited papers online. The explanations, equations and local proof links work offline. The comparisons include preprints, whose claims and numbering can change. A search can miss independent results or different terminology. There is no claim of priority or independent peer review.

**Lean results** are identified by links to theorems or derivations. **Deductions** apply the cited results or give separate arguments. Their scope is stated where they are used. **Open questions** include how suitable clocks, inputs, readout resources and a direction of intervention might arise together. None of these bounds proves that time itself emerges.

## 2. Reference dimension under exact energy conservation

The [general theorem](../../explainer/index.html#proof/ClockNetwork.RankCost.half) asks for a **single prescribed** yes projector $P$ on a finite system with Hamiltonian $H$. Let $r$ be the rational rank of the differences $x-y$ with $\Pi_xP\Pi_y\ne0$. Charge the independent reference dimension, allow arbitrary finite spectra, require a conserved joint effect, and bound the additive probability error on every input. The least dimension scales as $\Theta(\varepsilon^{-r/2})$ for this fixed problem.

### What conservation and reference frames already imply

* [Marvian and Spekkens · 1212.3378](https://arxiv.org/pdf/1212.3378 "An information-theoretic account of the Wigner-Araki-Yanase theorem") connect the Wigner–Araki–Yanase obstruction to programming symmetric copies of a measurement. Their exact no-programming perspective is the starting point for the [approximate reduction](../../explainer/index.html#literature/3).
* [Navascués and Popescu · 1211.2101](https://arxiv.org/abs/1211.2101 "How energy conservation limits our measurements") characterize energy-constrained measurements and explicitly discuss state discrimination. For a qubit, Eq. (33) gives the worst measurement-set distance with $D$ available battery levels as $[1-\cos(\pi/(D+1))]/2$. This already exhibits the inverse-square error and hence the inverse-square-root dimension law in the one-gap setting. The purification and compression argument at Eq. (54) already explains why the battery can be taken pure in their treatment. The [finite proof here](../../explainer/index.html#emergence/287) allows arbitrary degeneracies and keeps exactly one amplitude per occupied energy.
* [Miyadera, Loveridge and Busch · 1510.02063](https://arxiv.org/abs/1510.02063 "Approximating relational observables by absolute quantities: A quantum accuracy-size trade-off"), Theorem 2, relate the error of an invariant joint approximation to the commutator, unsharpness and number spread. Spread and dimension are different resources. A two-level reference can have arbitrarily large spread while missing a required energy difference.
* [Gendra and colleagues · 1406.2218](https://arxiv.org/abs/1406.2218 "Probabilistic Metrology Attains Macroscopic Cloning of Quantum Clocks") use integer coordinates in rationally independent energy units for clock estimation and cloning. Their copy number plays a different role from the dimension of a conserved reader. The lattice technique has clear precedent.
* [Castellano and colleagues · 2509.01515](https://arxiv.org/abs/2509.01515 "The entropic coherence is a necessary resource for non-energy preserving gates"), Eqs. (7)–(8), bound entropic coherence in a battery implementing a gate under energy conservation. Their $r_2$ uses energies reachable by a gate and its adjoint on an enlarged system (Definition 13). They use worst-case infidelity and strengthen their bound for proportionate batteries. The visible-block rank here is defined directly on a measurement.

### Programming results narrow the claim

[D’Ariano and Perinotti · quant-ph/0410169](https://arxiv.org/abs/quant-ph/0410169 "Efficient universal programmable quantum measurements") construct efficient universal programmable measurements. [Pérez-García · quant-ph/0602084](https://arxiv.org/abs/quant-ph/0602084 "Optimality of programmable quantum measurements") gives packing lower bounds for universal measurements, including linear growth in inverse error for a qubit. [Yoshida, Soeda and Murao · 2401.10137](https://arxiv.org/abs/2401.10137 "Universal adjointation of isometry operations using conversion of quantum supermaps"), Corollary 15, give a universal rank-$k$ binary projective programming upper bound with log-cost coefficient $k(d-k)$ in dimension $d$. The full family of rank-$k$ projectors has $2k(d-k)$ real parameters. A fixed projector translated by time can explore a much smaller family.

[Yang, Renner and Chiribella · 2007.10363](https://arxiv.org/abs/2007.10363 "Optimal universal programming of unitary gates") prove the leading universal unitary programming law and conjecture the general half-parameter coefficient in Eq. (11). [Hashimoto, Yoshida and Murao · 2611.02441](https://arxiv.org/abs/2611.02441 "Barycentric programming: Classical realization of programs for universal quantum processors"), Theorem 1, establish that leading coefficient for smooth compact families of unitary channels. The connection here is close enough to [derive a lower bound directly](../../explainer/index.html#literature/3).

### What the local proof adds

The [spectral block criterion](../../explainer/index.html#proof/ClockNetwork.RankCost.criterion) handles degeneracies. A [direct displacement proof](../../explainer/index.html#emergence/266) gives a constant-factor bound. A [commuting split](../../explainer/index.html#emergence/267) and [compression by exact energy](../../explainer/index.html#emergence/268) achieve it with a conserving device. A generic processor need not respect this conservation law. The [zero-rank case](../../explainer/index.html#proof/ClockNetwork.RankCost.perfect_iff) characterizes exact finite readout.

[Even with arbitrary mixed references](../../explainer/index.html#proof/ClockNetwork.MixedReference.minimum), the least number of occupied energies and the least dimension are equal at every feasible tolerance. The [average occupied count](../../explainer/index.html#emergence/289) already satisfies the lower bound for lotteries. The proof uses the compression principle above. The count alone does not determine the performance of a particular reference, as the [dephasing experiment](../../explainer/index.html#emergence/290) illustrates.

The [clock calculation](../../explainer/index.html#proof/ClockNetwork.RankCost.complete) connects that statement to 18 explicitly certified independent transitions. [Two fixed states](../../explainer/index.html#proof/ClockNetwork.BinaryPurity.clock) retain the exponent even with a random reference dimension and equal priors. Approximating the statistics on just two inputs need not approximate the full translated measurement, so the programming comparison alone does not give this last result.

**Open.** What is the optimal leading constant? What changes when the allowed spectra, the work of preparing the inputs, or the physical implementation of the joint effect are restricted?

## 3. From a conserved reader to a programmable reflection

**Deduction.** The leading dimension lower bound has a second explanation. A conserved reader contains a processor for a whole family of reflections. The argument below uses the hypotheses of [the rank theorem](../../explainer/index.html#emergence/265). Its channel and manifold steps are separate from the Lean proof by energy shifts.

### How many parameters are really programmed?

Let $U_t=e^{-itH}$ and $V_t=e^{-itG}$ rotate the system and its reference. Exact conservation means that the joint effect $T$ commutes with $U_t\otimes V_t$. If reference $a$ gives an effect $E$ within $\varepsilon$ of $P$ in operator norm, reference $V_ta$ gives $U_tEU_t^\dagger$ within the same error of $P_t=U_tPU_t^\dagger$. The norm bound follows by testing every unit vector against the Hermitian difference.

In energy blocks each visible entry acquires the phase $e^{-it(x-y)}$. Choose a rational basis of the visible differences and clear denominators. Every gap has an integer vector $k$ in $r$ independent units. The time trajectory is dense in the resulting phase torus by simultaneous approximation. See the [local phase-density lemma](../../explainer/index.html#proof/ClockNetwork.Density.uniform). The visible vectors span $r$ directions, so the common kernel of their characters is finite. Indeed, $r$ independent rows already give a nonsingular integer matrix.

The orbit closure of the projector is a smooth compact homogeneous space of dimension $r$. Passing from a projector to the **channel** of its reflection $R=I-2P$ identifies at most a projector and its complement. Two Hermitian unitaries differing by a phase can only differ by sign. Equivalently, take the torus orbit in the projective unitary group. Its stabilizer is still finite. For each limit point choose a convergent subsequence of reference states in finite dimension. Continuity gives a program there too. No continuous choice of program is required.

### Why the channel error stays linear

For the joint effect put $B=\sqrt{T(I-T)}$ and use the fixed auxiliary qubit to form
$$
 Q=\begin{pmatrix}T&B\\B&I-T\end{pmatrix},
 \qquad W=I-2Q.
$$
Because $B$ commutes with $T$ we have $Q^2=Q=Q^\dagger$. The processor applies the fixed unitary $W$. Its initialized qubit is part of the processor. Only the $D$-dimensional reference varies.

Write $J$ for adjoining that program and the zero qubit. For one target let $A=J^\dagger WJ=I-2E$. Then $\|A-R\|\le 2\varepsilon$ and $\|A\|\le1$. Split $WJ=JA+L$ with $J^\dagger L=0$. The leakage satisfies
$$
 \|L\|^2=\|I-A^\dagger A\|\le4\varepsilon .
$$
Tracing out the program and qubit kills both cross terms. Even with an untouched ancillary system, replacing the branch $A$ by $R$ changes the output by at most $2\|A-R\|$ in trace norm. The discarded branch contributes at most $\|L\|^2$. Thus the channel error in **half** diamond norm is at most $4\varepsilon$. A square-root loss at this step would give the wrong exponent. For a mixed program the same reasoning adjoins an untouched purification only for the analysis, leaving the processor input dimension unchanged.

### Exactly what the cited theorem gives

[Hashimoto, Yoshida and Murao · 2611.02441](https://arxiv.org/abs/2611.02441 "Barycentric programming: Classical realization of programs for universal quantum processors"), Theorem 1, Eq. (2), assume a compact boundaryless $C^3$ family in $PU(d)$ with $\nu\ge1$ parameters. For small half-diamond error $\eta$, put $h=\log_2(1/\eta)$. Their lower and upper bounds on optimal program bits are
$$
 \tfrac{\nu}{2}h-\tfrac{3\nu}{2}\log_2 h-O(1)
$$
and $(\nu/2)h+O(1)$, respectively. Apply the lower bound with $\nu=r>0$ and $\eta=4\varepsilon$. This already forces the leading coefficient $r/2$. Its logarithmic correction still permits a smaller dimension by a power of the logarithm. Their unrestricted upper bound does not construct a conserving reader.

[The next argument](../../explainer/index.html#literature/4) addresses that correction. The formal [lower](../../explainer/index.html#proof/ClockNetwork.RankCost.lower) and [upper](../../explainer/index.html#proof/ClockNetwork.RankCost.upper) bounds in this repository use neither programming theorem.

## 4. Can a finite packing remove the logarithmic gap?

**Separate deduction from prior methods.** A constant probability of identifying one of many equally likely programs suffices for a dimension bound. The argument uses a different final decoding estimate from the communication bound in the cited proof. No improvement in the physical recycling error is assumed.

### A one-use dimension test

Suppose $N$ equiprobable messages arrive as density matrices $\sigma_i$ in dimension $D$. Every fixed decoder followed by a guess induces effects $F_i$ on that register with $\sum_i F_i\le I$. Since $0\le\sigma_i\le I$,
$$
 p_{\mathrm{hit}}=\frac1N\sum_i\operatorname{tr}(F_i\sigma_i)
 \le\frac{D}{N}.
$$
Fixed work space independent of the sender can be absorbed into the decoder. The bound concerns a single transmitted register with no pre-shared side information. The [trace argument](../../explainer/index.html#emergence/283) includes arbitrary mixed programs.

### Use the two estimates already in the supplement

[Hashimoto, Yoshida and Murao · supplement S7](https://arxiv.org/pdf/2611.02441 "Barycentric programming: Classical realization of programs for universal quantum processors") use the following two lemmas for a fixed positive-dimensional patch of their family. Their subsequent step uses [Yang, Chiribella and Hayashi · 2002.06840](https://arxiv.org/abs/2002.06840 "Communication Cost of Quantum Processes"), Theorem 1. We can instead test a finite grid.

1. **Lemma S16.** In a fixed $\nu$-dimensional coordinate box a parallel $m$-query estimator has uniform mean squared Euclidean error at most $C/m^2$ for large $m$. Take a grid of spacing $K/m$ in a smaller box. It contains $N=\Omega(m^\nu)$ points. Nearest-grid decoding is correct within half that spacing. Markov's inequality bounds the failure probability by $4C/K^2$. Fix $K$ large enough that this is at most $1/4$.
2. **Lemma S17.** One program of half-diamond error $\eta$ can simulate the parallel channel with full diamond error at most $4\sqrt2\,m\sqrt\eta$. This recycling lemma is based on [Yang, Renner and Chiribella](https://arxiv.org/abs/2007.10363 "Optimal universal programming of unitary gates"). Take $m=\lfloor a/\sqrt\eta\rfloor$ with $a>0$ fixed small enough for that bound to be at most $1/4$. The probability of a correct guess falls by at most $1/4$, conservatively.

The resulting single decoder identifies a grid point with probability at least $1/2$. Thus $D\ge N/2=\Omega(\eta^{-\nu/2})$. Combining this deduction with the cited upper bound gives program cost $(\nu/2)\log_2(1/\eta)+O(1)$ throughout the stated smooth-family setting. The constant success test avoids demanding an error tending to zero **in the decoded message**. The simulated channel still starts from a processor whose error tends to zero.

**Proof status.** Lean verifies [the grid and success estimates](../../explainer/index.html#emergence/284) and the [sharp conditional bound](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.sharp), including [integer rounding and exact impossibility](../../explainer/index.html#emergence/285). The formal hypotheses are uniform mean squared error for a finite estimator and the simulation bound on the probability of every event for one common decoder. The published lemmas and their translation from channel distance to these event probabilities remain external. The removal of the logarithmic correction is our deduction from the estimates, separate from the authors’ Theorem 1.

### A check specific to the clock reflection

There is also a direct reuse calculation for the [dilated measurement](../../explainer/index.html#literature/3). On any input, including a spectator, the squared operator distance between the real and ideal initialized isometries is
$$
 \|WJ-JR\|^2
 =\|2I-R^\dagger A-A^\dagger R\|
 \le4\varepsilon .
$$
Reuse the same reference and auxiliary qubit. In a telescoping comparison let the earlier calls be ideal, so the program entering the differing call is still initialized. Each replacement costs at most $2\sqrt\varepsilon$ in vector norm. Later unitaries preserve the bound. Purifying the controls and stored outcomes covers adaptive queries. After $m$ uses any event probability changes by at most $2m\sqrt\varepsilon$.

[Haah, Kothari, O’Donnell and Tang · 2302.14066](https://arxiv.org/abs/2302.14066 "Query-optimal estimation of unitary channels in diamond distance"), Theorem 1.1, estimate a fixed-dimension unitary channel to full diamond distance $3s$ with probability at least $2/3$ using $O(1/s)$ forward queries. In a small smooth chart of the reflection orbit, coordinate and channel distances are locally comparable. The derivative is injective there, and all norms on the finite-dimensional channel space are equivalent. A packing at separation greater than $6s$ has order $s^{-r}$ points. Set $s=K\sqrt\varepsilon$ with $K$ sufficiently large. The total replacement cost is at most $1/6$, so the same dimension test again yields order $\varepsilon^{-r/2}$.

The deductions here concern readers that approximate a full sharp measurement or processors satisfying the cited hypotheses. They do not assume that the reference survives indefinitely. These arguments are reasoned comparisons awaiting independent review, separate from the [Lean proof of the two-state bound](../../explainer/index.html#proof/ClockNetwork.BinaryStates.every_rank).

## 5. Who can know a shared clock reading?

Two stationary clocks can match exactly and still leave a third observer unable to predict their common label. The [local result](../../explainer/index.html#emergence/102) goes further. It determines the largest **unconditional** three-way agreement at every allowed error in matching the first two clocks.

Let $S=\Pr(A=B)$ and $T=\Pr(A=B=C)$. Each bank has $d\ge2$ Fourier labels and nonzero energy spacing. Its detector produces an independent uniform fallback outside the designated subspace. The Hamiltonians of the two banks and an arbitrary finite memory add. The joint state is stationary, and the memory measurement is arbitrary but cannot see either reported label.

### Earlier timing and privacy questions

[Janzing and Beth · quant-ph/0112138](https://arxiv.org/abs/quant-ph/0112138 "Quasi-order of clocks and synchronism and quantum bounds for copying timing information") order clocks by their timing resources and bound copying through Fisher timing information. [Marvian and Spekkens · 1812.08766](https://arxiv.org/abs/1812.08766 "A no-broadcasting theorem for quantum asymmetry and coherence and a trade-off relation for approximate broadcasting") prove a no-broadcasting theorem for asymmetry in finite systems, including an approximate tradeoff for symmetric dynamics. Those are restrictions on transformations. Here the optimization runs over stationary joint states and final measurements.

[Svozil · Entropy 28, 307](https://doi.org/10.3390/e28030307 "Certified Private Relational Time from Entanglement") studies a coincidence clock made from entangled pairs and proposes a Bell-based privacy test using multiple settings. Its synchronization statistic and adversary assumptions differ from the additive Hamiltonian and fixed detectors here. The broad idea of private relational time has precedent.

### A second route to the perfect endpoint

**Deduction using [Zhu · 2003.02103](https://arxiv.org/abs/2003.02103 "Zero Uncertainty States in the Presence of Quantum Memory"), Theorem 1.** Perfect agreement eliminates the uniform fallback. Each bank is then supported on its $d$ clock levels. The reduced state of the two banks is stationary, since tracing out the memory removes its simultaneous unitary rotation. They agree perfectly in the chosen basis and also in a common time translate of the two bases.

Take a rotation by half the interval between two neighboring Fourier ticks. In the overlap of the original and rotated bases the geometric sum has a nonzero numerator and no vanishing denominator. Every entry is nonzero. The transition graph on the first bank is therefore connected. The second bank predicts either basis perfectly when told which one to use. Zhu's irreducibility criterion yields maximal entanglement. With equal support dimensions the two-bank state must be pure, hence factors from any observer. Its labels are uniform. This gives $T=1/d$. The [direct clock proof](../../explainer/index.html#emergence/98) additionally identifies the synchronized state using the two possible ordinary energy differences of each residue.

### What is tight away from perfection?

[Lean proves attainment and optimality](../../explainer/index.html#proof/ClockNetwork.Witness.best_exists) for the whole constraint $S\ge b$. With six labels the [certificates](../../explainer/index.html#proof/ClockNetwork.Witness.six_certificates) give

| Minimum pair agreement | Optimal three-way probability |
|---|---|
| None | $3/4$ |
| $99/100$ | $[0.30946712,0.30946713]$ |
| $1$ | $1/6$ |

A fixed minimum $S$ does not mean that disputed trials are discarded. The conditional score among agreeing trials would be $T/S$. Guessing a single clock without requiring the other to agree is a third objective. A [relative offset](../../explainer/index.html#emergence/88) can still be recorded.

The strongest candidate contribution is the tight frontier for **arbitrary finite observer memory**, including leakage outside the clock subspaces and [attainment by three ordinary banks](../../explainer/index.html#emergence/106). The [cloning comparison](../../explainer/index.html#literature/6) narrows the novelty of the formula alone. A stationary record also does not specify a physical process that wrote it.

[Move the agreement threshold](../../explainer/index.html#time?lab=triple) · [Energy cost of a readable record](../../explainer/index.html#emergence/99)

## 6. A phase-cloning problem with the same frontier

**Lean theorem with two operational interpretations.** For the usual one-parameter phase states, probabilistic cloning from one copy to two gives the same boundary between one designated output fidelity and joint fidelity. The clock experiment itself does not herald or discard trials.

### Which cloning problem?

Use $|\theta\rangle=d^{-1/2}\sum_{j=0}^{d-1}e^{ij\theta}|j\rangle$, with the phase uniform on the circle. Allow a successful branch of a quantum operation, with positive average success and no lower requirement on that probability. Average the unnormalized fidelities and divide by the average success. Score the first clone alone, or both together against the product of two target states. The task has one continuous phase. It differs from copying an arbitrary qudit or a family with independently variable phases.

[Fiurášek · quant-ph/0403165](https://arxiv.org/abs/quant-ph/0403165 "Optimal probabilistic cloning and purification of quantum states"), Eq. (14), optimizes a probabilistic fidelity by the largest generalized eigenvalue of the target and success matrices. [Chiribella, Yang and Yao · 1304.2910](https://arxiv.org/abs/1304.2910 "Quantum replication at the Heisenberg limit") describe energy filtering and shifting for replicating quantum clocks. Here is the specialization and the extension to two scores.

### The normalized Choi state

Take the unnormalized Choi matrix $J$ of the successful branch, with input leg first. The average success is $\operatorname{tr}J/d$. Use $\rho=J/\operatorname{tr}J$. Conversely any density matrix on these three $d$-dimensional spaces can be scaled to a trace-nonincreasing operation, since a sufficiently small multiple has output partial trace bounded by identity. There is no trace-preserving constraint on the successful branch.

Let $P_\theta=|\theta\rangle\langle\theta|$. In this convention the two fidelities are the expectations in $\rho$ of
$$
 \begin{aligned}
 S_{\mathrm{op}}&=d\int P_\theta^{\mathsf T}\otimes P_\theta\otimes I\,d\mu,\\
 T_{\mathrm{op}}&=d\int P_\theta^{\mathsf T}\otimes P_\theta\otimes P_\theta\,d\mu ,
 \end{aligned}
$$
where $\mu$ is normalized uniform phase measure. The transpose is important. It supplies the negative sign on the input energy. Phase averaging keeps exactly the blocks with constant $\ell=j+k-i$ for input index $i$ and outputs $j,k$. Twirling $\rho$ into those blocks preserves both scores and gives phase-independent success. On a stationary state in these ladders, the $d$ equally spaced Fourier samples give the same averages as the integral, since all simultaneous rotations give the same probability. Thus the scores coincide with $S,T$ on the three sharp clock subspaces.

### The unrestricted ceiling

In each block $T_{\mathrm{op}}$ is an all-ones matrix divided by $d^2$. Its top eigenvalue is the number of triples divided by $d^2$. The multiplicities of the two output energies $j+k$ form the triangle $1,2,\ldots,d,\ldots,2,1$. Each block selects a window of $d$ consecutive weights, padded with zeros. A central window maximizes the sum. This gives $3/4$ at even $d$ and $3/4+1/(4d^2)$ at odd $d$. This endpoint already follows from the cited optimization. It should carry little weight in a priority argument.

### Why the whole curve also appears

At fixed $\ell,k$ the group size is $m_k=\max(0,d-|\ell-k|)$. On that group $S_{\mathrm{op}}$ is the all-ones matrix divided by $d$. Both score operators annihilate components perpendicular to the group sums. In the normalized uniform group basis put $\alpha_k=m_k/d$ and $v_k=\sqrt{\alpha_k}$. The two matrices reduce to
$$
 S_{\mathrm{op}}=\operatorname{diag}(\alpha_k),\qquad
 T_{\mathrm{op}}=vv^\dagger/d .
$$
For every nonnegative weight multiplying $S_{\mathrm{op}}$, a largest eigenvector of the weighted sum can be taken nonnegative by replacing amplitudes by their magnitudes. The central block has the $d$ largest multiplicities, hence dominates any other block after sorting. Zero-size groups can be omitted.

For normalized amplitudes $x_k$ there set $r_k=\sqrt{\alpha_k}x_k$. Then
$$
 \sum_k r_k^2/\alpha_k=1,\qquad S=\sum_k r_k^2 ,
$$
$$
 T=\frac1d\left(\sum_k r_k\right)^2 .
$$
The multiset of central group sizes equals the list $\max(q,d-q)$ from [the stationary proof](../../explainer/index.html#emergence/103). The same [supporting lines](../../explainer/index.html#emergence/105) and [attaining amplitudes](../../explainer/index.html#emergence/106) therefore give the full boundary. The two-score calculation here goes beyond the single fidelity optimized in Eq. (14).

### What is the cost of heralding?

Fiurášek’s Eqs. (15)–(17) also specify how to optimize the success probability on the leading eigenspace. Our [two-score calculation](../../explainer/index.html#emergence/291) evaluates that remaining optimization in closed form. The sum of the loads on the two central input levels fixes an upper bound. [Two filters](../../explainer/index.html#emergence/293) attain it, including the tie at even dimension. Among joint-optimal operations at $d=6$, success can reach $9/11$ without a first-output constraint and [between 98.81923858% and 98.81923859%](../../explainer/index.html#emergence/294) with the first fidelity at least 99%. This distinction has no postselection counterpart in the three-clock question. Lean checks the [uniform phase integral for arbitrary finite Kraus families](../../explainer/index.html#emergence/297), the [physical attaining operators](../../explainer/index.html#emergence/298) and [equality of the optimal scores for every threshold](../../explainer/index.html#proof/ClockNetwork.Cloning.Operational.common). Even success that varies with phase obeys the bound. A [direct Choi calculation](../../explainer/index.html#emergence/295) provides an independent numerical check. Evaluating the success probability along the curve is a candidate contribution. The general optimization principle is established prior work.

### Is the successful map unique?

At each finite point, maximizing success after the fidelity optimization [fixes the entire successful map](../../explainer/index.html#emergence/300). Its [minimum Kraus count](../../explainer/index.html#emergence/302) alternates between one at odd dimension and two at even dimension. We also give a [sharp acceptance rate with one successful operator](../../explainer/index.html#emergence/303), including coherent mixtures of the two middle shifts. At six levels and 99% first fidelity this restriction costs about 0.152 percentage points of acceptance. These are further candidate contributions, specific to a single phase, the ordered fidelity objectives and maximum acceptance.

The earlier term *economical cloning* concerns implementation without an ancillary system. [Buscemi, D’Ariano and Macchiavello · quant-ph/0407103](https://arxiv.org/abs/quant-ph/0407103 "Economical Phase-Covariant Cloning of Qudits") study $d-1$ independent phases and output counts $M=N+kd$. [Durt, Fiurášek and Cerf · quant-ph/0412201](https://arxiv.org/abs/quant-ph/0412201 "Economical quantum cloning in any dimension") discuss optimal one-to-two cloning of all uniform superpositions under a stated ansatz. Our clock family locks every phase to one angle. A single Kraus operator on the success event can still require a failure outcome. These results answer different questions.

**Scope.** The Choi comparison concerns three sharp $d$-level ladders. The stationary Lean bound additionally handles arbitrary finite memory spectra and measurements, mixtures, and the specified fallback of the physical bank detectors. Identifying a normalized Choi state with a stationary state proves an equality of scores. It does not turn the clock experiment into a cloning machine or make the heralded operation deterministic.

## 7. What does a distributed ring receiver cost?

The [ring study](../../explainer/index.html#cost) counts **additional** ideal Bell pairs needed to match the performance of a joint receiver on every edge. The single-excitation probes already distributed for sensing are part of the input. Counting them again would change the question.

### The experiment being compared

Each edge has one balanced probe split between its endpoints. Each station encodes one independent uniform phase. The Bell resources are assigned before readout and carry no unknown phase. The stations then use local operations and classical communication (LOCC). They report one angle per edge. Score the cosine of the angular error, averaged over the prior and **all** trials. Simultaneously reaching the joint optimum requires every edge to reach
$$
 M_N=\tfrac12+(\sqrt2-1)2^{1-N}.
$$
[One joint measurement](../../explainer/index.html#proof/RingResult.greatest) does this. A local protocol is free to use a different measurement with the same scores.

### What earlier experiments and theorems cover

* [Bandyopadhyay, Brassard, Kimmel and Wootters · 0809.2264](https://arxiv.org/abs/0809.2264 "Entanglement Cost of Nonlocal Measurements") price exact nonlocal measurements on separated particles. Implementing a prescribed measurement on arbitrary inputs can be more restrictive than optimizing a simultaneous score on this ensemble.
* [Abiuso and colleagues · 2108.01726](https://arxiv.org/abs/2108.01726 "Single-photon nonlocality in quantum networks") show network nonlocality with single-photon entanglement in a triangle. That experiment tests correlations. Here the parties may exchange classical messages and are scored on inferred continuous phases.
* [Cohen · 1912.02330](https://arxiv.org/abs/1912.02330 "Local approximation of multipartite quantum measurements") gives a geometric necessary condition for local approximation of a multipartite measurement. The [ring argument](../../explainer/index.html#ring/13) takes a closure in the finite vector of scores, allowing the measurements, outcome sets and protocols to vary. Excluding a single candidate POVM would be insufficient.
* [Zhang and Jennewein · 2501.16670](https://arxiv.org/abs/2501.16670 "Criteria for optimal entanglement-assisted long baseline telescopy") analyze entanglement-assisted telescopy under superselection rules using quantum Fisher information. That local estimation metric differs from an unconditional mean cosine under a global prior.
* [Miao · 2611.14695](https://arxiv.org/abs/2611.14695 "Faithful filtering of constrained quantum records: Local limits and collective advantage from loops") finds a loop advantage for heralded filtering of binary parity records with zero false positives. [Miao · 2611.14295](https://arxiv.org/abs/2611.14295 "Reading long-range information from a separable quantum record requires entangled measurements") studies binary inference from separable bond records on a square lattice. Both address collective readout advantages. The present task uses split coherent probes and prices the entanglement needed to attain a vector of continuous estimation scores.

### What is established here

[The physical reduction](../../explainer/index.html#ring/3) starts with the local apparatus. [The continuous-outcome replacement](../../explainer/index.html#ring/4) preserves scores. The budget applies on each run, including in a random mixture of layouts. [The cutoff](../../explainer/index.html#ring/13) assigns zero to unfinished runs. [The record theorem](../../explainer/index.html#ring/14) also treats measurable reports on a full record with the specified finite-prefix realizations.

[Lean gives both thresholds](../../explainer/index.html#proof/RingResult.through_six) for each ring of three through six stations. The costs are respectively one, two, three and four pairs. For six stations, [every allocation of at most three pairs](../../explainer/index.html#proof/RingResult.six_physical_gap) has a uniform positive mean deficit. The [randomized closure](../../explainer/index.html#proof/RingResult.six_gap) still has a positive deficit. The [finite construction](../../explainer/index.html#ring/12) reaches the joint value with four. [Explore all 680 three-pair multisets](../../explainer/index.html#ring/15).

**Candidate contribution.** The precise extra Bell cost for this simultaneous task, including the six-site obstruction under limits. The proof gives existence of a positive deficit, without estimating its size. [The general bounds](../../explainer/index.html#proof/RingResult.interval) still leave four or five pairs at seven stations. There is no conclusion that every ring needs $N-2$. Postselection, different priors, different probes and a budget imposed only in expectation require separate analysis.

## 8. Can a finite clock resolve the beginning of an event?

**What is being tested?** Choose two preparations or settings, fix a record effect and ask whether its probability is identical on a whole interval and different at a later clock value. The [finite-orbit calculation](../../explainer/index.html#emergence/305) is about distinguishability of records. A claim of causal influence requires a physical way of changing the setting, the same earlier preparation conditions, and a specified record that survives the comparison.

### Conditional time and measurements

[Giovannetti, Lloyd and Maccone · 1504.04215](https://arxiv.org/abs/1504.04215 "Quantum Time") give a Page–Wootters description of several measurements with ancillary records and recover sequential probabilities. The model here reads one label and one outcome per trial. Its conditional curve alone supplies no sequence of measurements within a trial.

[Hausmann, Schmidhuber and Castro-Ruiz · 2308.10967](https://arxiv.org/abs/2308.10967 "Measurement events relative to temporal quantum reference frames") compare two models of measurement, derive a time-nonlocal equation for a nonideal clock in Eq. (16), and separately address discrete times. Their analysis already identifies a tension between finite clock resources and localized measurement events. A sharp test applied to the family of finite spectral orbits here need not describe every interacting-clock model in that paper.

### Continuation and quantitative error

[Hegerfeldt · quant-ph/9809030](https://arxiv.org/abs/quant-ph/9809030 "Instantaneous Spreading and Einstein Causality in Quantum Theory"), Theorem 2, gives a stronger spectral setting for a related positivity result. For a semibounded generator, a bounded positive expectation either vanishes identically or is nonzero almost everywhere. A signed difference of probabilities does not meet its positivity hypothesis. With finite spectral support, elementary Fourier arguments suffice for signed differences and for cross products of conditional probabilities.

The basic extrapolation principle has a substantial history in Turán-type inequalities. For example, [Zhang · 2607.10501](https://arxiv.org/abs/2607.10501 "Optimal Extrapolation Bounds for Sparse Fourier Sums"), Theorem 1.1, controls the value outside an interval from the mean square inside it, without a separation bound. The [elementary grid estimate](../../explainer/index.html#emergence/306) here uses finitely many readings and can be very loose.

### What the clock calculation adds

We specify [one complete finite schedule](../../explainer/index.html#emergence/308) including a prescribed target, and prove the [conserved measurement statement](../../explainer/index.html#proof/ClockNetwork.Onset.probe) for all allowed preparations. The hidden bit provides [an explicit instance](../../explainer/index.html#emergence/309). The [limiting tests](../../explainer/index.html#emergence/310) separate growth of frequency support from [loss of selection probability](../../explainer/index.html#emergence/311). The candidate contributions are the operational combination and explicit resource bounds. Analytic continuation, finite-frequency reconstruction and the general concern about the timing of finite-clock events are established background.

## 9. Can phase measurements attain the discrimination bound?

The two marked states of the [hidden bit](../../explainer/index.html#emergence/332) have identical local states. Compare just the time label and the binary completion light. A **phase row** assigns a complex number of modulus one to every occupied frequency. A complete pattern averages their pair products to the identity. A clock schedule further requires all phases in one row to come from the same real time.

### The familiar part of the bound

[Barnett and Croke · 0810.1970](https://arxiv.org/abs/0810.1970 "Quantum state discrimination") review the Helstrom minimum-error formula for two pure states in Eq. (12). For two lamp amplitude vectors $u,v$ of squared length $W>0$ and overlap $L$, normalize each by $\sqrt W$. The unrestricted optimum for these normalized vectors with fair priors is
$$
 \tfrac12 + \frac{\sqrt{W^2-|L|^2}}{2W}.
$$
The [weighted intensity bound](../../explainer/index.html#emergence/329) applies the same geometry directly. The factor in the physical score comes from keeping both lamp results. The bright column has mass $W$, and the other column gives the opposite signed difference at each time. The full fair score is bounded by $1/2+\sqrt{W^2-|L|^2}$. This expression is specific to the reporting law. The two normalized amplitude vectors are auxiliary vectors, distinct from the full stationary preparations.

### Decomposing three phase coordinates

[Girard, Leung, Levick, Li, Paulsen, Poon and Watrous · 2003.14405](https://arxiv.org/abs/2003.14405 "On the mixed-unitary rank of quantum channels") call a correlation matrix **toroidal** when it is a convex combination of outer products of vectors with unit-modulus entries. Proposition 13 says that in dimension two or three, every correlation matrix is toroidal, with the minimum number of terms equal to its rank.

For three coordinates with equal input magnitudes, put $M=uu^\ast-vv^\ast$. Its nonzero eigenvalues, when present, are $\pm\mu$ with $\mu=\sqrt{W^2-|L|^2}$. Thus $I\pm\overline M/\mu$ are correlation matrices of rank two. **Deduction from prior work** — Proposition 13 supplies two rows per sign. A fair mixture gives a complete measurement and the conditional signed means attain the absolute-value bound. The [explicit chord proof](../../explainer/index.html#emergence/334) implements this special decomposition in Lean without invoking the general matrix theorem.

### Contribution and limits

The [phase grouping construction](../../explainer/index.html#emergence/335) allows arbitrarily many coefficients when the change between preparations has at most three distinct phases. It preserves both amplitudes on each row and restores all orthogonality conditions. The [16-row example](../../explainer/index.html#emergence/336) applies this to the physical five-band coefficients. These extensions and the [loss for a perfect target](../../explainer/index.html#emergence/332) are the more specific results to compare with future work. The Helstrom bound and the three-coordinate existence theorem are established background. A free phase decomposition by itself supplies no real time labels. The [physical transfer theorem](../../explainer/index.html#emergence/340) uses the particular 28-band relations, approximate recurrence, an exact finite repair and a reduction to at most 745 distinct times. The result is a supremum at every earlier cutoff.

## 10. Can direction survive an unknown date?

The [experiment](../../explainer/index.html#time?lab=direction) presents two stationary preparations at 14 settings of a conserved detector. The observer knows how much the setting changes at each step and the relative phases of the inputs. Which way do the readings run?

### Why a date can be hard to recover

[Hall · 0803.3721](https://arxiv.org/abs/0803.3721 "Almost-periodic time observables for bound quantum systems") develops canonical time observables for discrete spectra using almost-periodic probability measures. In our finite setting, the probabilities are sums of finitely many oscillations. Their approximate returns are familiar. Our [unbounded date test](../../explainer/index.html#emergence/364) gives a consequence for decision making. With a bounded number of fresh binary tests, feedback and freedom to change the detector, the worst-case guarantee remains blind guessing among equally likely candidates whose locations can be chosen arbitrarily far apart. This concerns a uniform guarantee over candidate lists.

### Why a sign can survive

[Bendory, Boumal, Ma, Zhao and Singer · 1705.00641](https://arxiv.org/abs/1705.00641 "Bispectrum Inversion with Application to Multireference Alignment") recover signals from noisy circular translations using shift-invariant features including the bispectrum. Multiplying three Fourier coefficients at frequencies that add to zero cancels a common shift. Conjugation reverses the sign of their imaginary product component.

[Hinich and Rothman · 1998](https://doi.org/10.1017/S136510059800604X "Frequency-Domain Test of Time Reversibility") use the imaginary part of the bispectrum to test time reversibility. Their proposition on p. 74 gives a necessary condition for a reversible stationary stochastic process under their regularity assumptions. Our stationary **quantum state** supplies a deterministic curve of probabilities indexed by the detector setting. The [three coefficients](../../explainer/index.html#emergence/367) refer to this curve. Neither bispectral shift cancellation nor the use of the imaginary part to test reversal originates here.

### Which arrow is being tested?

[Dressel, Chantasri, Jordan and Korotkov · 1610.03818](https://arxiv.org/abs/1610.03818 "Arrow of Time for Continuous Quantum Measurement") compare likelihoods of forward and backward hypotheses for monitoring a quantum system. The record of interventions on one evolving system matters there. In our experiment every trial can use a fresh copy. The 14 settings can be visited in any laboratory order provided their indices are retained.

**Contribution in this collection.** For the five occupied bands of a specified stationary pair, the [exact data](../../explainer/index.html#emergence/365) identify both origin and direction. The [certified tolerance](../../explainer/index.html#emergence/370) for direction is independent of the origin. The phase of the calibrated preparation fixes the sign. Mirroring the phase together with the date and direction leaves all the measured probabilities unchanged. This test gives no preferred future in the absence of such a convention.

### How many trials?

[Hoeffding · 1963](https://doi.org/10.1080/01621459.1963.10500830 "Probability Inequalities for Sums of Bounded Random Variables") gives the tail bound for two independent sample means in the corollary to Theorem 2, Eq. (2.7). For equal sample counts $n$ and outcomes in $[0,1]$, one tail at error $\delta$ costs at most $e^{-n\delta^2}$. The [Bernoulli proof](../../explainer/index.html#emergence/382) verifies this special case directly in Lean. Applying it twice at each of 14 settings gives the [trial guarantee](../../explainer/index.html#emergence/381). It does not establish the minimum cost.

The more specific contribution is the [classification of answerable questions](../../explainer/index.html#emergence/377) when neither column is named and the phase convention is unknown. The two curves nearly exchange under a common shift and reversal. Even an adaptive procedure that aims only to exceed chance separately on every allowed input can recover just functions of [one invariant bit](../../explainer/index.html#emergence/371). A fixed list of settings attains arbitrary confidence for that bit. The hypotheses exclude interventions that change the response law between trials.

## 11. How general is the test for direction?

The [finite-spectrum result](../../explainer/index.html#emergence/388) covers any collection of real finite Fourier curves with known labels, common unknown origin and common unknown direction. It gives exact and stable criteria in a single experiment. Two older results explain the algebra.

### Simultaneous phase approximation

[Banchi, Coutinho, Godsil and Severini · 1608.04722](https://arxiv.org/abs/1608.04722 "Pretty Good State Transfer in Qubit Chains - The Heisenberg Hamiltonian") use the real-parameter version of Kronecker's theorem in Theorem 4. A target phase vector can be approached along a one-parameter flow exactly when its angles respect all integer relations among the frequencies modulo $2\pi$. They apply this to approximate state transfer. Our [finite-average proof](../../explainer/index.html#emergence/390) applies it to reflecting the readings. It gives a finite interval length that works from **any** starting point at fixed tolerance.

### Why a product test is complete

[Bürgisser, Doğan, Makam, Walter and Wigderson · 2102.07727](https://arxiv.org/abs/2102.07727 "Polynomial time algorithms in invariant theory for torus actions") treat orbit equality on fixed support via invariant Laurent monomials in Proposition 4.1 and Corollary 5.2. Proposition 8.1 relates the compact case to the complex one plus equal magnitudes.

**Deduction for clocks.** Express the finite frequency list using rationally independent generators and clear denominators, as in the [visible gap construction](../../explainer/index.html#emergence/265). The integer coordinates are the torus weights. The closure of the real shifts acts by that compact torus. Compare $c$ with $\bar c$, which have identical magnitudes and support. Their orbits differ exactly when some invariant Laurent monomial $c^{m-n}$ differs from its conjugate. Multiplying this monomial by the positive factor $\prod_i |c_i|^{2n_i}$ gives the product in the [sampling proof](../../explainer/index.html#emergence/389). In particular, given exact integer weights, checking a lattice basis of relations suffices. Inferring those relations from approximate experimental frequencies is a separate problem.

### Scope of the clock result

The theorem in this collection is an application of these principles. The [direct Lean proof](../../explainer/index.html#proof/ClockNetwork.SpectralDirection.classification) needs neither an oracle for the integer weights nor an orbit algorithm. It compares a finite grid in any short window with unrestricted access to the curves, even when the frequencies have exact resonances. It distinguishes a genuine reflection center from a sequence of approximate centers. The [five-band detector](../../explainer/index.html#emergence/383) adds quantitative, physically calibrated margins. Direction throughout refers to an ordered offset coordinate fixed by the observation model. The existence of a readable sign does not explain the origin of that coordinate.

## 12. When does a two-frequency clock retrace its path?

### The classical geometry

For the [two-channel experiment](../../explainer/index.html#emergence/396), subtract the baseline and rescale each coordinate to $[-1,1]$. When $r=p/q$, use $s=qv$. The plotted point is
$$
 (\cos(qv),\cos(pv+\beta)).
$$
This is a Lissajous curve. [Dencker and Erb · 1511.04564](https://arxiv.org/abs/1511.04564 "Multivariate polynomial interpolation on Lissajous-Chebyshev nodes") define degeneracy by shifting the parameter to make all the coordinates cosines up to signs, Eqs. (1.6)–(1.7). Their Theorem 1.1 distinguishes how often the curve is traversed.

For a quarter cycle $\beta=\pi/2$, take their $\boldsymbol n=(p,q)$, phase indices $\boldsymbol\kappa=(0,-q)$ and factor two in the definition preceding Proposition 1.2. The two frequencies are $q,p$. By Corollary 1.3(a), degeneracy means the two phase indices have the same parity, exactly **even** $q$. The qualitative retracing test is established geometry. For arbitrary phase, their definition also directly yields the common-center equations in our [mismatch argument](../../explainer/index.html#emergence/397).

### Distinguishing nearby probability laws

[Fuchs and van de Graaf · quant-ph/9712042](https://arxiv.org/abs/quant-ph/9712042 "Cryptographic Distinguishability Measures for Quantum Mechanical States"), Proposition 5, Eq. (43), give the classical inequalities between total variation distance and the Bhattacharyya coefficient. Our [two-outcome proof](../../explainer/index.html#proof/ClockNetwork.DualTone.tradeoff) uses the upper inequality for the final report. The [upper trial count](../../explainer/index.html#emergence/400) uses the familiar [Hoeffding method](../../explainer/index.html#literature/10).

### The quantitative question here

The observer compares two indexed probability functions at a common but unknown origin. The adversary can use different origins under the two signs. We measure the largest absolute probability difference across all channels and offsets after finding the closest opposite pair. This differs from comparing two unparameterized sets of points in the plane. Merely reversing the parameter preserves the set of points of every curve.

The results to compare with future work are the exact [noise threshold](../../explainer/index.html#emergence/398) at arbitrary phase, the [gap between four exact readings and any adaptive advantage](../../explainer/index.html#emergence/399) at irrational ratio, and the [uniform two-sided trial law](../../explainer/index.html#emergence/402) for a fixed binary instrument. The geometric classification, phase recurrence and statistical inequalities each have precedents. We make no priority claim for their combination.

## 13. Which timing signals certify entanglement?

### Correlations in a stationary mixture

A separable clock can carry relative timing information. [Janzing and Beth · quant-ph/0306023](https://arxiv.org/abs/quant-ph/0306023 "Synchronizing quantum clocks with classical one-way communication: Bounds on the generated entropy") give a two-level example in Section 2. Average two equal phase states over their common time. The result is separable, has no absolute phase at either site and still has correlations. They study synchronization and the entropy cost of certain preparation protocols.

[Mendes and Soares-Pinto · 1806.09669](https://arxiv.org/abs/1806.09669 "Time as a Consequence of Internal Coherence") study Bell-diagonal two-qubit states after averaging over time. The discussion of the $c_3=0$ family on page 4 shows how useful clock correlations survive without entanglement. Their conditional probabilities and internal coherence have a different operational role from the absolute counts of a joint detector.

[Rijavec · 2204.11740](https://arxiv.org/abs/2204.11740 "Robustness of the Page-Wootters construction across different pictures, states of the universe and system-clock interactions") explicitly gives separable stationary mixed states in the noninteracting Page–Wootters setting. In Eqs. (30)–(31), removing coherence in the ideal time basis can preserve the conditional information available to the system. The paper also studies how interactions change the conclusion. A test that accesses both systems can see coherences that the conditional system description ignores.

### Fixing one total energy changes the question

[Macieszczak et al. · 1805.00079](https://arxiv.org/abs/1805.00079 "Coherence, entanglement and quantumness in closed and open systems with conserved charge, with an application to many-body localisation") distinguish fixed charge from conservation. Their Eq. (28) implies that a separable state confined to one total-charge eigenspace commutes with both local charges. This includes degenerate eigenspaces. With energy as charge, shifting one half by its own Hamiltonian then leaves the input unchanged. One can have a stationary mixture involving several total energies without satisfying this stronger assumption.

### What the two-frequency calculation adds

The [common-scale theorem](../../explainer/index.html#emergence/414) compares the same two **joint**, energy-conserving tests on different sources, counting all attempts. The [exact separable region](../../explainer/index.html#emergence/412) and [quantum region](../../explainer/index.html#emergence/413) keep both phases, two contrasts and the common baseline. Both regions remain attainable with stationary states and maximally mixed halves. A positive direction signal is possible with a separable source. Its absolute size can nevertheless rule out every separable explanation.

The candidates for further comparison are this full region for the specified detector, its finite preparation and the quantitative transfer of the sign decoder. The existence of separable clock correlations has clear precedents. An entanglement claim here requires trusted settings, absolute probability calibration and assumptions about which measurements were performed.

### Energy leakage and calibrated phase probes

The fixed-charge block argument in [Macieszczak et al. · Eq. (28)](https://arxiv.org/abs/1805.00079 "Coherence, entanglement and quantumness in closed and open systems with conserved charge, with an application to many-body localisation") gives the sharp-energy obstruction. Their Eq. (29) also displays a coherent separable mixture after averaging. Decomposing a block diagonal state when each matching block has a one-dimensional factor, and constructing a Bell pair inside any doubly degenerate block, are elementary consequences of this picture. [The formal criterion](../../explainer/index.html#emergence/425) makes the quantifier over all states on one shell explicit.

The [joint event leakage curve](../../explainer/index.html#emergence/415) addresses imperfect energy confinement quantitatively. The [five-setting test](../../explainer/index.html#emergence/422) connects any moving coherence of a stationary state to a noise-tolerant direction decision. The two rank-one projections are familiar ways of reading matrix entries. The relative phase convention of the apparatus and the ability to request offsets both matter. The detector may depend on which transition is present.

## 14. Can a pair of preparations reveal the sign of a delay?

### What a swap already measures

[Ekert et al. · quant-ph/0203016](https://arxiv.org/abs/quant-ph/0203016 "Direct estimations of linear and non-linear functionals of a quantum state") give the controlled-SWAP overlap measurement in Eq. (2). For inputs $\rho$ and a phase-shifted copy, the overlap is a sum of squared coherence magnitudes multiplied by cosines. Reversing the delay leaves that sum unchanged.

[Gärttner, Hauke and Rey · 1706.01616](https://arxiv.org/abs/1706.01616 "Relating out-of-time-order correlations to entanglement via multiple-quantum coherences") group these weights by eigenvalue difference. Equation (1) expresses a rotated overlap as a Fourier series in the angle, with the multiple-quantum intensities as coefficients. Their protocol uses reverse evolution to access an overlap. One should distinguish a reversal of the preparation dynamics from deciding which sign an unknown offset had.

### How to remove a shared phase

[Bartlett, Rudolph and Spekkens · quant-ph/0310009](https://arxiv.org/abs/quant-ph/0310009 "Optimal measurements for relative quantum information") study relative parameters under collective rotations. On page 2 they explain how averaging over a common orientation lets one restrict attention to invariant measurements. Their examples concern angular momenta and a rotational average. Here independent diagonal phases act identically on the two copies.

[Barnett and Croke · 0810.1970](https://arxiv.org/abs/0810.1970 "Quantum state discrimination") describe the binary minimum-error rule for mixed states on page 7. Use the positive and negative spectral subspaces of the prior-weighted density difference. After the [finite phase average](../../explainer/index.html#emergence/429) each active two-dimensional block has just an imaginary off-diagonal difference. Applying that standard rule gives the signed exchange. The formal proof bounds the entries of every competing effect directly.

### What the calculation establishes

The [specific detector](../../explainer/index.html#emergence/427) works for every stationary mixed or pure input at fixed spectra. It respects each copy's energy separately. Under arbitrary common diagonal rephasing, [the exact minimax law](../../explainer/index.html#emergence/430) simultaneously covers unknown coherences, all origins, either sign and finite lotteries of settings. One short delay detects every moving source. Both copies must share the same phase convention, and the two ports have distinct roles.

This particular combination of a sign decision, the absolute sine sum, a state-independent test and a matching worst-phase converse is the candidate contribution. The overlap identity, symmetry reduction and binary discrimination principle are established tools. The phase uncertainty used for the converse deserves particular care. A single unknown time can impose fewer independent phases.

## 15. Which conclusive reports have a precedent?

### A familiar decision within each pair

[Barnett and Croke · 0810.1970](https://arxiv.org/abs/0810.1970 "Quantum state discrimination") give the Ivanovic–Dieks–Peres limit and its measurement at Eq. (40). For two pure states with equal priors, the smallest inconclusive probability compatible with no error is their absolute overlap. In a [saturated pair block](../../explainer/index.html#emergence/440) of nonzero mass, normalizing gives exactly two pure states of overlap magnitude $|\cos a_{ij}|$. In a full-rank block both hypotheses have the same full support, so a conclusive effect must vanish.

### The two-level example is a quantum multimeter

[Fiurášek and Dušek · quant-ph/0308111](https://arxiv.org/abs/quant-ph/0308111 "Probabilistic quantum multimeters") analyze programmable qubit measurements, including the phase-covariant case with one or more copies of the program. They optimize the tradeoff between mistakes and inconclusive results. [Soubusta et al. · quant-ph/0401166](https://arxiv.org/abs/quant-ph/0401166 "Experimental realization of a programmable quantum-state discriminator and a phase-covariant quantum multimeter") give the one-qubit program measurement in Eqs. (11)–(12) and both theoretical endpoints on page 6. They also report an optical realization of the unambiguous version.

To see the equivalence, let the baseline qubit have equatorial phase $t$. For the [quarter-turn example](../../explainer/index.html#emergence/443) the other qubit has phase $t\pm\pi/2$. Apply a known phase of $-\pi/2$ to that second port. The two alternatives are the baseline and its orthogonal equatorial partner. The baseline serves as the program. The forced-choice success of $3/4$ and the error-free report rate of $1/2$ are both precedented. A common diagonal phase on a qubit just changes the unknown equatorial angle up to a global phase.

### What goes beyond this example

The [general formula](../../explainer/index.html#emergence/439) works with an arbitrary finite stationary density matrix of known populations and coherence magnitudes, a fixed delay and unrestricted unknown joint basis phases common to two copies. The [matching measurement](../../explainer/index.html#emergence/442) conserves each copy's total energy. The [absolute one-half bound](../../explainer/index.html#proof/ClockNetwork.Abstain.half) holds in every dimension for that uncertainty model. The [noise comparison](../../explainer/index.html#emergence/444) separates small forced-choice error changes from loss of the exact guarantee.

These are the specific results for comparison. The scalar discrimination principles and the qubit special case are established. The one-half ceiling concerns a single pair under common arbitrary phases. More inputs, a calibrated source with only the time unknown, or approximate correctness can change the optimum.

## 16. How many preparations are needed for certainty?

### What support and antisymmetry already give

[Zhang, Feng and Ying · quant-ph/0410073](https://arxiv.org/abs/quant-ph/0410073 "Unambiguous discrimination of mixed quantum states") reduce mixed-state discrimination to pure-state sets constructed from the parts of the density matrices they call cores, in Theorem 1. The simpler support fact used here is that the probability of a positive effect is zero precisely when it annihilates the entire input range. An arbitrary ensemble decomposition cannot evade this condition.

[Chefles, Andersson and Jex · quant-ph/0402125](https://arxiv.org/abs/quant-ph/0402125 "Unambiguous comparison of the states of multiple quantum systems") use the antisymmetric projection to detect that pure inputs are all different. Their Eqs. (5.7)–(5.10) give the projector and the signed permutation sum. For vectors in a $k$-dimensional space, projection of their $k$-fold product onto the alternating line tests a determinant. The [clock amplitude](../../explainer/index.html#emergence/452) uses this familiar operation after restricting labels and correcting one delay.

[Zhang, Wang and Ying · quant-ph/0611122](https://arxiv.org/abs/quant-ph/0611122 "Discrimination between pure states and mixed states") give a one-sided rank certificate on identical copies in Section III, Eq. (17). An observed number of rows of the Young diagram lower-bounds the input rank. In particular the fully antisymmetric outcome is impossible on $k$ copies supported on fewer than $k$ dimensions.

### Why a mixed clock can still work

[Pang and Wu · 1003.5145](https://arxiv.org/abs/1003.5145 "Comparison of mixed quantum states") prove in Theorem 1 that universal comparison of arbitrary unknown mixed states is impossible. Here the candidates have a prescribed relation. The clock state and the generator are known. A single unknown rephasing acts on all slots and the observer controls the delays. After correcting the unwanted direction, all inputs in that case have identical restricted support. Correcting the other direction can move one support outside the common space.

**Candidate contribution.** The [exact minimum](../../explainer/index.html#emergence/451) is the size of the smallest minimally dependent row set that crosses local energies. The [lower bound](../../explainer/index.html#emergence/447) applies to any list of delays and even to one unrestricted conclusive effect. A [single delayed slot](../../explainer/index.html#emergence/453) suffices at that minimum for two uniform, separately conserving reports. This combines an exact finite test on the original density matrix with a matching physical construction. It does not assert priority for the antisymmetric projection, the zero-probability support test or rank certification.

**Scope.** A common arbitrary diagonal rephasing is stronger uncertainty than a single unknown time. Equal sums of generator eigenvalues may allow other measurements in the latter model. The minimum here concerns positive probability with no mistakes. It need not optimize how often an answer is given.

## 17. Which phases actually go missing?

### One time and many phases

[Bartlett, Rudolph and Spekkens · quant-ph/0610030](https://arxiv.org/abs/quant-ph/0610030 "Reference frames, superselection rules, and quantum information") show in Eqs. (2.6)–(2.8) how averaging over an unknown optical phase keeps the blocks of fixed total photon number. [Marvian and Spekkens · 1312.0680](https://arxiv.org/abs/1312.0680 "Modes of asymmetry: the application of harmonic analysis to symmetric quantum dynamics and quantum reference frames") decompose operators into modes indexed by charge differences in Eqs. (2.1)–(2.5), keeping multiplicity labels. In this language the phase average, often called a twirl, retains the zero mode.

On a batch, let $i_j$ be the level occupying input $j$. Two words can carry the same phase for all start times precisely when their **sums** of generator eigenvalues agree. With arbitrary common diagonal phases the corresponding test is equality of all **occupation counts**. For example, the words $(0,2)$ and $(1,1)$ acquire the same phase on a regular ladder. They have different occupations. Two copies subjected to unrelated phase changes constitute a third experiment.

### What can still be read

For two hypotheses start with the [standard discrimination rule](../../explainer/index.html#literature/14). The [all-time sign optimum](../../explainer/index.html#emergence/435) uses the positive spectral subspace of the difference after removing entries of unequal sum. A half-weight on the kernel makes the two signs equally successful. For a finite grid of spacing $1/D$, a [finite average in one period](../../explainer/index.html#emergence/507) enforces this optimum. The upper bound survives a [lottery of waits and delays](../../explainer/index.html#emergence/508). These are worst-case statements about a common origin. No probability law on the entire real line is needed.

For an error-free flag, the [sum-sector rank test](../../explainer/index.html#emergence/482) asks whether the possible inputs span different subspaces. Even a single delayed slot suffices whenever any schedule within budget can work. On the regular rank-$r$ Fourier mixture, [two input slots suffice exactly when](../../explainer/index.html#emergence/498) $d\ge 2r$. Under arbitrary common diagonal phases the [same state costs](../../explainer/index.html#emergence/457) $r+1$. These exact preparation counts and the matching conserving tests are the results to compare. The symmetry reduction and the rank principle have established precedents.

## 18. When is clock design an additive-combinatorics problem?

### Repetitions make a difference

[O’Bryant · 2308.12406](https://arxiv.org/abs/2308.12406 "Constructing Thick B_h-sets") describes $B_h$ sets, in which a sum of $h$ members determines its multiset of terms, and studies small-diameter constructions. [Nathanson · 2104.12711](https://arxiv.org/abs/2104.12711 "The Bose-Chowla argument for Sidon sets") reviews the Bose–Chowla construction and representation functions. At order two, allowing a repeated term gives the usual Sidon condition. [Ma and Tang · 2602.23282](https://arxiv.org/abs/2602.23282 "Largest Sidon subsets in weak Sidon sets") distinguish this from **weak Sidon** sets, where only pairs of different members have to be unique.

The three marks $0,1,2$ illustrate the distinction. The three sums using different marks are $1,2,3$. But $0+2=1+1$. Such a collision need not create the row dependence required by a direction measurement. At rank two, with more than two labels, [weak Sidon is exactly the condition](../../explainer/index.html#emergence/501) for the minimum to be three inputs.

### Counting gaps has precedent

[Balogh, Füredi and Roy · 2103.15850](https://arxiv.org/abs/2103.15850 "An upper bound on the size of Sidon sets") use the repeated-distance argument in Section 5.1. A distance can repeat only along a three-term progression. Each interior mark centers at most one such progression. That is the combinatorial step in the [grid lower bound](../../explainer/index.html#emergence/504).

### The extra constraints in the clock

Here the levels are ordered, the endpoints are fixed, every original label has a strict tolerance, and the complementary ladder must use the same grid. The [general precision bounds](../../explainer/index.html#emergence/489) concern the smallest denominator forcing the full preparation cost on this mixed state. The [small-tolerance formula](../../explainer/index.html#emergence/492) uses a discrete optimization with matrix ranks. A $B_r$ construction suffices. Necessity of distinct sums for [subsets without repetitions](../../explainer/index.html#emergence/495) is weaker. The two conditions should not be identified at higher rank.

The [eight-level calculation](../../explainer/index.html#emergence/506) handles every tolerance, including the exceptional grid of fourths. It is an exact result about this anchored clock design. Unconstrained minimum ruler length, unique sums and the classical difference count are separate questions.

## 19. Precision, equilibration and the calibration window

### The geometry of an imperfect shift

[Acín · quant-ph/0102064](https://arxiv.org/abs/quant-ph/0102064 "Statistical distinguishability between unitary operations") uses the shortest arc containing the eigenvalues of the relative unitary to quantify distinguishability in Section III, Eqs. (28)–(29). For arc length $2\Delta\le\pi$, the least overlap magnitude is $\cos\Delta$. [Fuchs and Caves · quant-ph/9604001](https://arxiv.org/abs/quant-ph/9604001 "Mathematical Techniques for Quantum Communication Theory") optimize the statistical angle of the outcome distributions in Eqs. (5)–(6). These explain the geometry behind the [probability bounds](../../explainer/index.html#emergence/472). For a binary event that originally had zero probability, the shifted probability is at most $\sin^2\Delta$. The [two-level example](../../explainer/index.html#emergence/473) reaches the boundary.

### A bound on an average and a decision at the worst date

[Short and Farrelly · 1110.5759](https://arxiv.org/abs/1110.5759 "Quantum equilibration in finite time") bound the time-averaged squared deviation of an expectation value from its infinite-time average. Their Theorem 1, Eq. (4), contains the number of energy gaps in a small interval and a correction inversely proportional to the product of interval width and time. This is important precedent for the joint role of spectral resolution and observation time.

The [clock window](../../explainer/index.html#emergence/512) measures uncertainty about when two inputs were prepared. It asks how wide that uncertainty can be while a *single* delay and measurement retain a specified sign advantage at **every** date. There is no assertion of thermalization or of a fraction of bad times. For the specified quadratic shifts at fixed eligible rank, the window grows inversely with the largest level displacement. A short-window detector conserves each input’s total energy and still [responds to the relative origin](../../explainer/index.html#emergence/511).

**Candidate contribution.** The [two guarantees on the same clock](../../explainer/index.html#emergence/513) separate near-perfect short-window accuracy from near-chance all-date accuracy as the rank grows. The same family also loses the possibility of an [exact conclusive report](../../explainer/index.html#emergence/509) with two inputs on any nontrivial interval. The inverse-time scale by itself is familiar. The operational comparison, its two converse statements and the conserving construction are the specific results here.

## 20. Does relational motion establish an arrow of time?

**The current answer is partial.** A stationary quantum system can contain a working clock and records of change relative to it. Some models even admit reliable tests of the sign of a relative shift. To infer an intrinsic order of interventions from those observations we would need to identify which controls, records and orientations the model itself supplies.

### 1 · Motion relative to a reading

[Page and Wootters · 1983](https://doi.org/10.1103/PhysRevD.27.2885 "Evolution without evolution: Dynamics described by stationary observables") describe dynamics as dependence on an internal clock reading in a stationary description. [Höhn, Smith and Lock · 1912.00033](https://arxiv.org/abs/1912.00033 "The Trinity of Relational Quantum Dynamics") establish, in their constrained setting, an equivalence involving relational observables, the conditional Schrödinger picture and a reduced Heisenberg picture. Conditional evolution has substantial precedent.

In the finite [six-tick construction](../../explainer/index.html#emergence/87), conditioning recovers an equation of motion. In a separate example, [a dephased imitation](../../explainer/index.html#emergence/71) reproduces every conditional state at the chosen wall readings. An additional energy test distinguishes the sources. The lesson is to specify what data certify the mechanism.

### 2 · A record an observer can use

[Kuypers and Rijavec · 2406.14642](https://arxiv.org/abs/2406.14642 "Measuring time in a timeless universe") model a timer with qubits and, in Section 4.2, synchronize two ideal clocks using an interaction. [Giovannetti, Lloyd and Maccone · 1504.04215](https://arxiv.org/abs/1504.04215 "Quantum Time") derive sequential measurement statistics using ancillary memories. [Hausmann, Schmidhuber and Castro-Ruiz · 2308.10967](https://arxiv.org/abs/2308.10967 "Measurement events relative to temporal quantum reference frames") explain why changing the constraint to model a measurement and using an invariant observable can have different operational meanings for finite clocks.

The [three-clock tradeoff](../../explainer/index.html#emergence/105) concerns simultaneous agreement in a stationary state for an additive law. A protocol that couples in a timer has different physical assumptions. A reader that can report [a relative offset](../../explainer/index.html#emergence/88) may have no good record of a shared tick. In the [calibration experiment](../../explainer/index.html#emergence/513), the ability to apply one relative delay and the identities of the two input ports are given.

### 3 · What could identify an order?

A [relative orientation test](../../explainer/index.html#literature/37) can compare two signs that cannot be read individually. That evidence still relies on a correspondence between the two sets of supplied readings.

The [internal intervention example](../../explainer/index.html#emergence/111) specifies exactly which preparation term may be replaced while holding everything else fixed. For a nonzero branch the new ground state agrees with the normalized selected branch. A zero-weight branch still permits a replacement even though conditioning is undefined. This illustrates how a family of laws contains information unavailable in one table of observations.

A useful next test is to compare two independently controllable operations using the same preparations and records, hide the proposed order, and ask whether any reversed implementation can reproduce **all** the interventional probabilities. The allowed control operations, detector symmetries and memory resources must stay fixed in this comparison. A result in such a model would establish an operational distinction under its stated assumptions. The location of the controls and the source of any asymmetric boundary conditions would still need a physical explanation.

## 21. Why a regular polygon enters the direction problem

For an angle $a$, the chord between 1 and $e^{2ia}$ has length $2|\sin a|$. Under arbitrary common phase uncertainty the [two-input clock](../../explainer/index.html#emergence/427) pays for exactly this chord, with weight $|\rho_{ij}|^2$ on the ordered pair $(i,j)$. The half-angle matters. It is why *twice* the direction test's delay reappears in the calibrated dates.

### The classical polygon comparison

[Cohn and Kumar · math/0607446](https://arxiv.org/abs/math/0607446 "Universally optimal distribution of points on spheres") prove universal optimality for sharp configurations in Theorem 1.2. On a circle a regular $m$-gon for $m\ge 2$ has $\lfloor m/2\rfloor$ distinct inner products between different points and averages every nonconstant Fourier mode below $m$ to zero. This makes it sharp. Apply their result to the completely monotone potential $2-\sqrt{x}$ on squared chord lengths $0<x\le4$. Minimizing this energy maximizes the total chord length for equally weighted points. Summing the regular chords and dividing by $2m^2$ gives
$$
 c_m=\cot(\pi/(2m))/m.
$$

[Borodachov, Boyvalenkov, Dragnev, Hardin, Saff and Stoyanova · 2403.07457](https://arxiv.org/abs/2403.07457 "Energy bounds for weighted spherical codes and designs via linear programming") formulate the linear programming bound for weighted point sets in Theorem 2.1. Their pair weights are products $w_i w_j$. The proof uses the sign of the polynomial coefficients, nonnegative moments and a term for the diagonal weight. Those ingredients already explain why a bound can survive beyond equal point weights.

### What the clock requires

A mixed state's squared entries need not factor. The [formal circle lemma](../../explainer/index.html#emergence/517) works directly with a list of angles and nonnegative masses. It needs only the first $m-1$ nonconstant cosine moments of the doubled angles to be nonnegative, and at least $1/m$ of the mass on zero chords. The latter includes all coincidences. If $P$ is total mass, the result is
$$
 \sum_i w_i|\sin a_i|\le P c_m.
$$
The [polynomial proof](../../explainer/index.html#emergence/518) and [equality analysis](../../explainer/index.html#emergence/519) are a specific implementation of that method. For the clock, the moments are [overlaps of positive states](../../explainer/index.html#emergence/521) and the mass is the purity.

**Candidate contribution.** At the stated diagonal threshold, extremal two-input direction accuracy is [equivalent to perfect separation of the doubled-delay dates](../../explainer/index.html#emergence/523). The [stability bounds](../../explainer/index.html#emergence/536) compare the loss in direction contrast with the sum of their overlaps. It is the operational identification and quantitative comparison that bear on time readout. The optimality of a regular polygon has classical precedent.

## 22. Can a fixed spectrum carry that many distinguishable times?

### A constraint already known for mixed states

[Korzekwa, Czachórski, Puchała and Życzkowski · 1812.09083](https://arxiv.org/abs/1812.09083 "Distinguishing classically indistinguishable states and channels") study states with the same diagonal $p$. Proposition 4 gives the necessary condition
$$
 n\max_x p_x\le1
$$
for perfect discrimination, and the text immediately applies it to distinguishing times by an energy distribution. It holds for mixed states as well. Proposition 7 gives sufficiency for two labels or as many labels as basis elements when the states can be chosen freely with that diagonal.

### Three different freedoms

1. Choose any distinguishable states with the specified diagonal.
2. Keep one density matrix and vary calibrated diagonal phases. Eigenvalues and entry magnitudes are then fixed too.
3. Use time translations generated by one specified Hamiltonian. Every phase must now come from the same time.

The [row bound](../../explainer/index.html#emergence/526) for the second problem is
$$
 n p_x^2\le(\rho^2)_{xx}.
$$
For a pure state this recovers the population constraint. For a mixed state, $\rho^2\le\rho$ gives the population constraint back after division by $p_x>0$. A diagonal uniform mixture can have tiny populations, yet its phases do nothing. Summing the row bounds gives $nD\le P$, with $D=\sum_x p_x^2$ and $P=\mathrm{Tr}(\rho^2)$. This scalar test also follows directly for a common diagonal by dropping the off-diagonal squares of the sum of orthogonal states.

For a pure state the reciprocal $1/D$ is the effective dimension familiar from [Short and Farrelly · 1110.5759](https://arxiv.org/abs/1110.5759 "Quantum equilibration in finite time") when these are populations of distinct energies. Degenerate levels must be grouped for that interpretation. An effective dimension alone cannot specify an exactly readable calendar.

### What a missing phase can cost

The [regular band](../../explainer/index.html#emergence/527) realizes the full count on one time orbit. The [quadratic obstruction](../../explainer/index.html#emergence/539) keeps the populations, purity and available independent phases the same while changing their one-parameter relation. No choice of irregular dates then restores the full count on that grid. The [sixteen-date example](../../explainer/index.html#emergence/548) shows how close an imperfect list can still get.

## 23. From pair overlap to a probability of reading the wrong date

Let $P_i$ be rank-$r$ projections, $\rho_i=P_i/r$, and let $S$ sum $\mathrm{Tr}(\rho_i\rho_j)$ over **ordered distinct** pairs. The sum of conditional errors is $E$. For equal priors the error probability is $E/m$ for $m$ dates.

### How much already follows from discrimination theory?

[Li · 1508.06624](https://arxiv.org/abs/1508.06624 "Discriminating quantum states: the multiple Chernoff distance") uses a spectral overlap in Theorem 2 and Eqs. (4)–(5). Take the unnormalized hypotheses $A_i=\rho_i$. Only their positive eigenvalue $1/r$ contributes. The sum over unordered pairs becomes $rS/2$. For $m\ge2$ Eq. (5) gives $E\ge rS/[4(m-1)]$. The [direct lower bound](../../explainer/index.html#emergence/544) gives $E\ge rS/(2m)$.

[Lee and Lami · 2609.28440](https://arxiv.org/abs/2609.28440 "Sharp pairwise reduction for quantum hypothesis testing") prove a sharp reduction to binary errors in Theorem 1. **Their Theorem 4 already implies the total upper bound used here.** Set the Chernoff powers to $1/2$ in Eq. (22). The coefficient on unordered pairs is then two, and
$$
 \mathrm{Tr}\sqrt{\rho_i}\sqrt{\rho_j}
 =r\,\mathrm{Tr}(\rho_i\rho_j).
$$
This gives $E_{\mathrm{PGM}}\le rS$ for the pretty good measurement. Multiplying all hypotheses by $1/m$ divides the error and the right side by $m$.

### Why keep the inverse reader?

The [simple construction in Lean](../../explainer/index.html#emergence/543) needs one ordinary inverse. Put $A=\sum_i P_i$ and $F=2(I+A)^{-1}$. The effects $F P_i F$ leave a positive remainder which can go to any one label. This works without choosing a basis for the kernel. It preserves every Hamiltonian commuting with the inputs' support projections. Each conditional error is at most
$$
 L_i=\sum_{j\ne i}\mathrm{Tr}(P_j\rho_i).
$$
For comparison [Hayashi and Nagaoka · quant-ph/0206186](https://arxiv.org/abs/quant-ph/0206186 "General formulas for capacity of classical-quantum channels") give a general operator inequality in Lemma 2, Eq. (15). Substituting $S=P_i$, $T=A-P_i$ there and taking expectation in $\rho_i$ gives $4L_i$ at parameter one. That application leaves slack when the correct projector fixes the input.

### The factor one has another short derivation

For the square-root reader write $B=A^{-1/2}$ on the range, zero on the kernel. Every input is supported in the range. Positivity of $(B-I)P_i(B-I)$ gives success at least $2\,\mathrm{Tr}(B\rho_i)-1$. Apply the scalar tangent $x^{-1/2}\ge(3-x)/2$ to positive eigenvalues. This gives success at least $1-L_i$. Thus the coefficient alone is a deduction by familiar methods. The explicit resolvent and conservation proof give another route.

[Montanaro · 1908.08312](https://arxiv.org/abs/1908.08312 "Pretty simple bounds on quantum state discrimination") treats worst-case mixed-state error using fidelities in Lemma 3. [Escobar and Pechan · 2508.19085](https://arxiv.org/abs/2508.19085 "Pretty Good Bounds on the worst-case Pretty Good Measurement") obtain quadratic loss at small maximum amplitude overlap for pure states in Theorem 3.1. Those fidelities differ from the mixed-state trace overlaps here. The clock application also optimizes the date list. It has to show that [every such list on the specified quadratic grid](../../explainer/index.html#emergence/545) pays a positive cost.

## 24. Which side of the date error already follows from earlier estimates?

For $m$ uniformly likely labels and inputs $\rho_i=P_i/r$, put $A=\sum_i P_i$, $N=mr$ and $t=\mathrm{Tr}(A^2)-N$. The cost $C=rE$ equals $N$ times the average error. Count the positive eigenvalues of $A$ with multiplicity and pad with zeros to make a list $\lambda$ of length $N$. The rank cannot exceed $N$. Then
$$
 \sum_j \lambda_j=N,
 \qquad \sum_j(\lambda_j-1)^2=t .
$$

### A known upper bound

[Tyson · 0907.2094](https://arxiv.org/abs/0907.2094 "Two-sided estimates of minimum-error distinguishability of mixed quantum states via generalized Holevo-Curlander bounds") gives two sides for general mixed ensembles in Theorem 10, Eqs. (27)–(28). With $Z=\mathrm{Tr}\sqrt A$ the parameter there is $\Gamma=1-Z/N$, since
$$
 \sum_i (\rho_i/m)^2=A/N^2 .
$$
Thus the optimum cost and the cost of his quadratically weighted measurement obey
$$
 N-Z\le C_*\le C_{\mathrm{pg}}
 \le N-Z^2/N .
$$
The weights here reduce to those of the pretty good measurement. Its completion can [respect energy conservation](../../explainer/index.html#emergence/551). The upper end is at most
$$
 2(N-Z)=\sum_j(1-\sqrt{\lambda_j})^2 .
$$
With $\eta=\sqrt t\le1$ use $\lambda_j\ge 1-\eta$ and rationalize the squares. This gives the [upper edge](../../explainer/index.html#emergence/554) directly. The leading terms of Tyson's lower and upper estimates at small positive $t$ are $t/8$ and $t/4$. The [positive square argument](../../explainer/index.html#emergence/552) raises the lower coefficient to $1/4$, uniformly in the number of labels and the rank. This is the part that needs a separate converse.

### A finite-size deduction

For $N\ge2$ the probability vector $p=\lambda/N$ has fixed purity $(N+t)/N^2$. The right side $N-Z^2/N$ is largest when $\sum_j\sqrt{p_j}$ is smallest. [Sakai and Iwata · 1605.00019](https://arxiv.org/abs/1605.00019 "Sharp Bounds Between Two Rényi Entropies of Distinct Positive Orders") give precisely this extremum in Theorem 1, Eq. (246), with orders 2 and 1/2. See also [Berry and Sanders · quant-ph/0305059](https://arxiv.org/abs/quant-ph/0305059 "Bounds on general entropy measures"), Theorem 1.

The minimizing list has equal large entries, at most one smaller positive entry and zeros elsewhere. For $0\le t\le1$ this means $N-1$ equal entries and one lighter entry, allowing a tie at zero overlap. This is exactly the [negative branch](../../explainer/index.html#emergence/557) with $d=N$ and $x=-\sqrt t$. It saturates the upper cost at this **finite** $N$ when rank and label count can vary at fixed product. The example uses $N$ pure states. Prescribing the two factors separately can rule out this example.

The finite-size comparison is a deduction from the cited bounds and the clock construction. The [formal limiting statement](../../explainer/index.html#emergence/553) has its own proof and does not use an entropy extremum.

## 25. Why equal binary scores can hide a different calendar

The [two calendars](../../explainer/index.html#emergence/558) are familiar pure ensembles. After choosing the phase of each vector, every off-diagonal Gram entry has the same real value $g$. Positive and negative choices give acute and obtuse quantum pyramids. The binary test sees only $g^2$.

[Englert and Řeháček · 0905.0510](https://arxiv.org/abs/0905.0510 "How well can you know the edge of a quantum pyramid?") give the minimum-error projectors and success in Eqs. (21)–(22). Set their $N=d$ and their two weights to
$$
 r_0=v^2/d,\qquad r_1=u^2/d .
$$
Their success is exactly $(v+(d-1)u)^2/d^2$, the [calibrated clock value](../../explainer/index.html#emergence/556). Theorem 4 of [Eldar and Forney · quant-ph/0005132](https://arxiv.org/abs/quant-ph/0005132 "On Quantum Detection and the Square-Root Measurement") also gives optimality of the square-root measurement for these pure cyclic ensembles.

### What the comparison adds

Here one stationary source per calendar, shifted locally, supplies all dates. One sharp energy-conserving reader handles the whole family. For the two signs, the cyclic triple product $g^3$ [recovers the missing sign](../../explainer/index.html#emergence/559). The distinction between overlaps and higher invariants has precedent. [Oszmaniec, Brod and Galvão · 2109.10006](https://arxiv.org/abs/2109.10006 "Measuring relational information between quantum states, and applications") give triples of Pauli eigenstates with equal pair data on page 3 and give cycle tests in Fig. 1.

The [sharp factor](../../explainer/index.html#emergence/560) compares optimal **errors** at fixed positive ordered projector overlap at most one. The ratio can approach $3+2\sqrt2$ even when every binary optimal score agrees. The pyramid formula already supplies the limiting examples. The upper bound on this ratio for arbitrary flat ensembles uses the [uniform converse](../../explainer/index.html#emergence/552). The individual average errors of the examples vanish.

## 26. A three-port decision without shared axes

The [sign test](../../explainer/index.html#emergence/570) asks which of two equally likely directions led to a labelled triple of independent preparations. A single unknown change of basis acts on all three ports. Two earlier results explain much of the answer.

* [Bartlett, Rudolph and Spekkens · quant-ph/0310009](https://arxiv.org/abs/quant-ph/0310009 "Optimal measurements for relative quantum information") use collective averaging to optimize the readout of relative quantities. Here taking a worst basis and allowing a common unitary of arbitrary dimension lead to a [finite averaging proof](../../explainer/index.html#emergence/563).
* [Eggeling and Werner · quant-ph/0010096](https://arxiv.org/abs/quant-ph/0010096 "Separability properties of tripartite states with UxUxU-symmetry") give exactly the invariant algebra needed in Eqs. (5a)–(5f). There are two scalar parts and a two-dimensional matrix part, omitting any absent sectors. Their $R_3$ is the difference of the two nontrivial cycle projections up to sign. The [six-permutation reduction](../../explainer/index.html#emergence/565) is an independent Lean proof of established structure.

### How the decision rule follows

Take the difference of the two states. Its trace is zero. If all three swap expectations agree, the scalar symmetric and antisymmetric differences are equal by Eq. (5). They are safe to group together. The other two Pauli coordinates $R_1,R_2$ of the difference vanish, so on the remaining part only the identity and $R_3$ matter. The best invariant effect can be chosen diagonal in the cycle sectors.

For three classical outcomes whose signed differences sum to zero, the total positive difference is the largest absolute difference. One yes-or-no sector question suffices. This gives the [exact decision rule](../../explainer/index.html#emergence/567) as a deduction from familiar symmetry theory. The formal proof covers correlated inputs with matching swaps and shows that the selected projection conserves any common additive energy.

For equal steps the cyclic trace $z$ is conjugated under reversal. The two nontrivial sectors have probability differences of opposite signs and magnitude $2|\operatorname{Im}z|/\sqrt3$. Thus the optimal advantage is $|\operatorname{Im}z|/\sqrt3$. The ancilla circuit of [Oszmaniec, Brod and Galvão · 2109.10006, Fig. 1](https://arxiv.org/abs/2109.10006 "Measuring relational information between quantum states, and applications") can also test the imaginary part directly. Its single binary fringe gives advantage $|\operatorname{Im}z|/2$ with the sign chosen appropriately. Access to the invariant and optimal use in a single trial are separate questions.

## 27. Which part of the spectral optimum is specific to clocks?

### The one-quarter bound is known

[Li, Wagner and Zhang · 2507.14878](https://arxiv.org/abs/2507.14878 "Multi-state imaginarity and coherence in qubit systems") express the imaginary part for qubits as one quarter of the determinant of the three Bloch vectors near Corollary III.7. The absolute determinant is at most one. [Xu · 2506.13266](https://arxiv.org/abs/2506.13266 "Numerical ranges of Bargmann invariants"), Theorem 1, reduces the unrestricted range to qubits. [Pratapsi, Gouveia, Novo and Galvão · 2506.17132](https://arxiv.org/abs/2506.17132 "An Elementary Characterization of Bargmann Invariants") give a polygon description via roots of the invariant, including Theorems 1 and 5. The value $(1+\mathrm{i})/4$ already occurs in the [Pauli example](../../explainer/index.html#literature/25).

### A route to the full spectrum bound

[Massey, Stojanoff and Zárate · 2012.08471](https://arxiv.org/abs/2012.08471 "The spectral spread of Hermitian matrices") study differences between opposite ends of a spectrum. Their [operator paper · 2106.09092](https://arxiv.org/abs/2106.09092 "Norm inequalities for the spectral spread of Hermitian operators"), Theorem 4.4, Eq. (24), bounds the largest eigenvalue sums of
$$
 H=\mathrm{i}(AB-BA).
$$
For matrices $A,B$ let $a_i,b_i$ be the decreasing lists of those opposite-end differences. **Before** extending by zeros on an infinite space, subtract a median eigenvalue from each matrix. This leaves the commutator unchanged. At most half of each centered spectrum lies strictly on either side of zero. Its operator spread after extension is consequently the same list with zero padding. Section 5.3 of the operator paper explains why padding an uncentered matrix needs care.

For a rank $k$ projection $P$, Theorem 4.4 and the variational principle give
$$
 |\mathrm{Tr}(PH)|
 \le \tfrac12\sum_{i=1}^k a_i b_i .
$$
Exchange $A,B$ to cover both signs. Since $H$ has trace zero, using $I-P$ in the original matrix space replaces $k$ by $d-k$. Expand $C$ into weighted prefix projections as in the [layer proof](../../explainer/index.html#emergence/572). The weights on ranks from $i$ to $d-i$ telescope to the opposite-end difference $c_i$. Using $|\mathrm{Tr}(CH)|=2|\operatorname{Im}\mathrm{Tr}(ABC)|$ yields
$$
 4|\operatorname{Im}\mathrm{Tr}(ABC)|
 \le\sum_i a_i b_i c_i .
$$
This makes the [general inequality](../../explainer/index.html#emergence/571) a consequence of earlier work. The local formal proof starts directly from two reflections and positivity.

### What the clock construction contributes

Three independent matrices with arbitrary eigenvectors have more freedom than three points on the same orbit. The [opposite-end pairing](../../explainer/index.html#emergence/574) nevertheless attains the cubic bound for **every prescribed state spectrum**, using the same binary generator and step for all pairs. The [stationary realization](../../explainer/index.html#emergence/578) keeps both local states fixed at the source and allows a completely unknown shared unitary on the energy sector. These are the clock-specific conclusions. The observer still receives labelled samples and a specified translation experiment. Neither the derivation nor the literature check establishes historical priority or the emergence of time.

## 28. Reading pure records in a common unknown frame

The same unknown unitary acts on every labelled preparation. A successful binary measurement must have equal-prior success above one half in **every** frame. Two lists related by one change of basis cannot meet this target, even when a different unitary is needed to align them than to rotate the detector. The [worst-frame proof](../../explainer/index.html#emergence/581) uses a minimum of the detector response on a compact orbit.

### Established invariants

[Chien and Waldron · 1312.5393](https://arxiv.org/abs/1312.5393 "A characterisation of projective unitary equivalence of finite frames") give a characterization by cyclic products of inner products. In their Theorems 3.2 and 4.3, equality of the squared overlaps and of products around a cycle basis decides projective unitary equivalence. Neither vanishing overlaps nor disconnected pieces require dividing by a zero entry. The phase-correction problem on each connected piece is related to the exact case of [Singer · 0905.3174](https://arxiv.org/abs/0905.3174 "Angular Synchronization by Eigenvectors and Semidefinite Programming"). The noisy recovery problem there is separate.

[Oszmaniec, Brod and Galvão · 2109.10006](https://arxiv.org/abs/2109.10006 "Measuring relational information between quantum states, and applications") explain how spanning trees fix phases and how controlled cycles measure products, including their real and imaginary parts. A permutation of identical ports preserves the sum of their identical energy laws. The [Lean equivalence](../../explainer/index.html#emergence/580) combines the known invariants with [an explicit conserving test](../../explainer/index.html#emergence/583) using one specimen at each chosen port. A [Laplacian proof](../../explainer/index.html#emergence/582) recovers compatible phases in the zero-pattern cases.

### Selecting the same labels against many alternatives

[Mayer and Knill · 1805.04491](https://arxiv.org/abs/1805.04491 "Quantum Process Fidelity Bounds from Sets of Input States") characterize pure inputs that identify a unitary by connectedness of the nonorthogonality graph and spanning the space (Theorem 1). Applied on each component this directly suggests the [selection proof](../../explainer/index.html#emergence/599). Add an independent overlapping ray until a component is spanned. Different components have orthogonal spans, so at most the rank $r$ of the first list is used.

The [one-extra-label result](../../explainer/index.html#emergence/600) follows by comparing the possible aligning unitaries on that set. Against any other pure list, a discrepancy on the entire family is equivalent to a discrepancy on the selected labels plus one. The labels used as references depend only on the first list. No tomography of either list is promised from a single successful test.

## 29. How many factors and how long a wait?

[Wang and Guo · 2612.22054](https://arxiv.org/abs/2612.22054 "Sufficiency and Limits of Bargmann-Invariant Tests for Set Imaginarity") prove in Theorem 2 that products of length through $d+1$ suffice to decide simultaneous reality for pure states in dimension $d\ge2$, and that this order is optimal. The comparison with the reverse orbit uses [conjugate Gram matrices](../../explainer/index.html#emergence/587). For pure states, the relevant distinction is exactly the presence of a nonreal cyclic product. A closed walk with repetitions can be split into shorter cycles. If all factors are real then so is the product. Their results for mixed states also warn against treating the same word criterion as a universal real-basis test.

### The very same extremizing example

In Supplement Eq. (22), $m=d+1$ projectors have Gram matrix $I+R A_m$. The weighted cycle $A_m$ has unit edges and a single oriented phase $\mathrm i$. A diagonal rephasing spreads this angle evenly. The spectrum of the rephased cycle gives
$$
 R=\frac{1}{2\cos(\pi/(2m))}.
$$
This is also the [Fourier clock](../../explainer/index.html#emergence/595). Its weights are the translated eigenvalues, in reversed frequency order if necessary. Normalization gives $R=-1/\min h_j$. The closed form here uses the paper's eigenvalue evaluation. The local proof directly establishes [positivity, normalization and a score bound](../../explainer/index.html#emergence/596) without needing that evaluation. Credit for the matrix and the pure-state word bound belongs to Wang and Guo.

### What a word length does not specify

A word may use a few widely separated dates. The [joint theorem](../../explainer/index.html#emergence/598) bounds both the number of labels and their **span in consecutive integer steps**. With two arbitrary pure orbits one common comparison set of size at most $d$ can be chosen among the first $2d-1$ dates before choosing the alternative. For genuine unitary reversals the [latest possible first detection](../../explainer/index.html#emergence/588) occurs at step $2d-2$. With neighboring overlap the latest step [is $d$](../../explainer/index.html#emergence/592). Neither wait follows just by counting factors. The [algebra-chain argument](../../explainer/index.html#literature/39) and an [additional phase on an existing example](../../explainer/index.html#literature/40) explain why the cutoff and the basic example have strong precedents. See also [Toeplitz calibration and periodicity](../../explainer/index.html#literature/41).

## 30. A collective phase can disappear when one date is missing

[Shchesnovich and Bezerra · 1707.03893](https://arxiv.org/abs/1707.03893 "Collective phases of identical particles interfering on linear multiports") call a closely related effect circle-dance interference. In Theorem 2 and Eq. (11) each particle's internal vector overlaps only its two neighbors in a ring. The long oriented permutation and its inverse carry information absent from shorter cycles of length at least three. Their result uses linearly independent internal states and a linear multiport. [Wu and Sanders · 2205.09780](https://arxiv.org/abs/2205.09780 "Sparse interferometry for measuring multiphoton collective phase") develop a sparse optical scheme for measuring multiphoton collective phases.

### What the clock question changes

The [periodic example](../../explainer/index.html#emergence/595) has $m=d+1$ labels in dimension $d$. Dependence of the states is essential for the rank count. Each input is prepared by a power of one diagonal unitary or its inverse. The [exact criterion](../../explainer/index.html#emergence/597) applies to arbitrary finite selections and all two-outcome joint effects with a common unknown frame. Even unlimited repetitions of the other residues cannot make up for one omitted residue. This is a statement about discrimination under a symmetry, with no required optical implementation.

The [network ring](../../explainer/index.html#ring/15) is a different experiment. Its stations are separated, its probes are distributed, and its cost counts additional Bell pairs. The cycle here occurs in the overlap graph of internal states, and the observer may operate jointly on all ports.

## 31. What do three close readings measure?

A nonzero imaginary part of a cyclic product can reveal the sign of a clock displacement. There are two related precedents, one geometric and one statistical.

### Geometric phases and energy moments

[Hetényi and Yahyavi · 1309.2962](https://arxiv.org/abs/1309.2962 "Cumulants associated with geometric phases") study a discretized closed path of states and its continuum limit. Their expansion of an overlap product includes a skew term. Their spin example relates the higher cumulants to those of a generator. [Laba and Tkachuk · 1006.4447](https://arxiv.org/abs/1006.4447 "Geometric characteristics of quantum evolution: curvature and torsion") use three nearby states. Their torsion coefficient in Eq. (4.6) contains the **square** of the third centered energy moment, so changing its sign leaves that coefficient unchanged.

In the [three-reading experiment](../../explainer/index.html#emergence/611), the trajectory need never close. We close the triangle by taking the overlap of its last state with its first. The sign of the imaginary part matters operationally. If the first surviving odd moment has order $m$, the [leading signal](../../explainer/index.html#emergence/609) is proportional to that signed moment and scales as the $m$th power of the spacing. The [midpoint result](../../explainer/index.html#emergence/614) optimizes the actual probability over all placements in a sufficiently short interval, including placements approaching either endpoint.

### Why the full complex value is informative

The test measures one diagonal slice of a [bispectrum](../../explainer/index.html#literature/10). With $A$ the characteristic function of the energy distribution, $A(t)^2 A(-2t)$ is the characteristic function of $Y=X_1+X_2-2X_3$ for three independent draws from that distribution. By the classical rules for [scaling and summing cumulants · p. 3](https://galton.uchicago.edu/~pmcc/courses/stat306/2017/cumulants.pdf "Cumulants, University of Chicago statistics notes"),
$$
 \kappa_n(Y)=(2+(-2)^n)\kappa_n(X_1).
$$
Only the mean is lost. For finite support the remaining cumulants determine the centered law, since they determine its moments and polynomial interpolation isolates every mass. Thus exact identifiability by the whole curve has an elementary precedent in probability theory.

**What the clock argument adds.** The [first-difference calculation](../../explainer/index.html#emergence/623) works directly with moments. It certifies separation at **each** sufficiently small positive step for a fixed pair. The [physical detectors](../../explainer/index.html#emergence/624) implement both components by conserved binary effects on fresh stationary pairs. The [unknown-source criterion](../../explainer/index.html#literature/33) addresses calibration across a family of preparations.

## 32. Chebyshev approximation and the largest delayed signal

For a centered law supported in $[-1,1]$ let the odd moments below odd $m\ge3$ vanish. Compare the law with its reflection. Their even moments agree automatically, hence all moments through degree $m-1$ agree. Their order-$m$ moment gap is twice the original odd moment, up to sign.

### Established extremal problem

[Wu and Yang · 1407.0381](https://arxiv.org/abs/1407.0381 "Minimax rates of entropy estimation on large alphabets via best polynomial approximation") give in Appendix E the duality between matching moments and best uniform approximation. Take their target function to be $x^m$. Among pairs matching through degree $m-1$, the largest gap is twice the least uniform norm of a monic polynomial of degree $m$. The [NIST Digital Library of Mathematical Functions · 18.38(i)](https://dlmf.nist.gov/18.38 "Classical orthogonal polynomials in numerical analysis, approximation theory") records the monic Chebyshev minimizer $2^{1-m}T_m(x)$. Thus the [clock ceiling](../../explainer/index.html#emergence/620) follows immediately, including its scale factor $R^m$ for a radius $R$.

### Why the optimizer looks like a polygon

The two signs of the approximation error alternate at $\cos(j\pi/m)$ for $0\le j\le m$. For odd $m$ reflection interchanges the even and odd index sets. The alternating interpolation weights in Appendix E are proportional in magnitude to the reciprocals of the absolute derivatives of the node polynomial. Up to a constant the polynomial is
$$
 (x^2-1)T'_m(x).
$$
At an interior extremum the derivative has magnitude $m^2$ by the cosine formula. Its endpoint magnitude is $2m^2$. Normalizing the even set gives mass $1/m$ at one endpoint and $2/m$ at each interior node. These are precisely the [projected polygon weights](../../explainer/index.html#emergence/621). The odd set gives the reflected distribution.

**Scope.** The bound and optimizing weights are consequences of classical approximation theory. The [formal proof of uniqueness](../../explainer/index.html#emergence/622) works through harmonics and the occupied energies. The clock interpretation identifies which physical spectra realize the largest possible leading response at a prescribed odd order. The radius is measured from the occupied mean. A fixed total bandwidth or a fixed nonzero delay is a different optimization.

## 33. A time direction with an unknown preparation

A source is selected once from a known family. Each fresh copy has that same preparation. There are two possible signs of every relative delay. This is a **composite** discrimination problem because each answer permits many physical states.

### Established statistical ideas

[Mosonyi, Szilágyi and Weiner · 2011.04645](https://arxiv.org/abs/2011.04645 "On the error exponents of binary state discrimination with composite hypotheses") distinguish worst-case error constraints over sets of states from requirements that hold individually. [Berta, Brandão and Hirche · 1709.07268](https://arxiv.org/abs/1709.07268 "On Composite Quantum Hypothesis Testing") treat an asymmetric error exponent for convex combinations of tensor powers. A whole fixed block of dates can serve as a single repeated system in this language. Holding the preparation fixed through a run differs from redrawing it independently at each port.

For finite sets of separated binary probabilities, classical [concentration and a union bound](../../explainer/index.html#literature/10) already give a route to high confidence. On compact sets, continuous separating measurements admit a finite subcollection with a uniform margin. Neither observation supplies a physical separating measurement by itself.

### What determines separation here?

For the stationary pure-source model, [a reflected pair](../../explainer/index.html#emergence/616) of centered occupied distributions can exchange the two signs under one common change of basis conserving total energy. It aligns the full trajectories. Even a pair occurring only in the preparation closure [precludes a uniform advantage](../../explainer/index.html#emergence/627) on any finite list.

Conversely the absence of such a pair suffices. Two types of conserved tests on triples permit a finite schedule using any allowed set of positive steps accumulating at zero. At a fixed repetition count the [compiled joint measurement](../../explainer/index.html#emergence/629) uses exactly three clock pairs per call. The criterion covers the existence of a uniform gap and of arbitrarily high confidence. It leaves the optimal error exponent open.

**Interpretation.** The observer is given labelled delays, a repeatable source and a specified family of possible preparations. An external origin and shared energy basis can be absent. The experiment tests the orientation of that pattern. It leaves open the physical origin of the delay labels and the direction of causal influence.

## 34. When does polynomial degree count physical inputs?

### Measuring polynomials

[Brun · quant-ph/0401067](https://arxiv.org/abs/quant-ph/0401067 "Measuring polynomial functions of states") constructs observables for the real and imaginary parts of a polynomial of degree $m$ in the entries of a density matrix using $m$ copies. In finite dimension a bounded Hermitian observable $B$ can always be turned into a binary effect by using $I/2+cB$ with $c>0$ small enough. The sign of its expectation then determines which answer beats chance. [Measurements of relative information](../../explainer/index.html#literature/26) by permutations give important examples that also respect a joint change of basis.

### Why the threshold of one half matters

[Montanaro, Nishimura and Raymond · 0712.1446](https://arxiv.org/abs/0712.1446 "Unbounded Error Quantum Query Complexity") address Boolean functions on a promise set. In Theorem 3.5 the minimum number of quantum oracle queries with success strictly above half is the ceiling of half the unbounded-error polynomial degree. Their upper bound uses a random choice of a term with a sign-dependent decision. The factor two there comes from how an oracle call acts on amplitudes. Our inputs are separately prepared states. Query access to a preparation unitary or its inverse would change the problem.

### Where the clock cost comes from

For the [two-level clock](../../explainer/index.html#emergence/630) the observer needs one decision for both signs, every possible population and every hidden origin and shared frame. The [known-step count](../../explainer/index.html#emergence/635) reduces to a real sign polynomial after a forced cubic factor. A list with $k$ changes of majority level in order of smaller population needs exactly $3+2k$ ports, provided no balanced population, single occupied level or reflected pair obstructs the decision.

If the spacing is hidden, counting the total degree alone loses information. The [physical reduction](../../explainer/index.html#emergence/649) forces a relation between the exponent of the overlap $r$ and the exponent of the cosine deficit $u$. With an independent draw of the layout the [exact space](../../explainer/index.html#emergence/654) after removing the signed triple is the span of
$$
 r^a u^e,\quad a\le e\le2a,\quad 2a+3\le n
$$
for a cap of $n$ ports, up to scaling for sign decisions. Averaging all layouts in the same frame is essential to the lower bound.

**Scope of the contribution.** Measuring polynomials and optimizing the degree needed for a sign are established ideas. The clock-specific results are the restricted powers, their conserved realization, and the [exact change in cost](../../explainer/index.html#emergence/650) when calibration is withheld. They quantify the resources for one strict decision. They do not set a fixed confidence target.

## 35. Is the calibration test a quantum Bernoulli factory?

The tests share a useful operation. From independent binary outcomes with unknown probabilities one can synthesize a decision with a polynomial bias. The input promises, output requirement and cost must be specified before comparing the degrees.

### Earlier coin constructions

[Nacu and Peres · math/0309222](https://arxiv.org/abs/math/0309222 "Fast simulation of new coins from old") describe simulation of a prescribed probability from repeated tosses of a coin of unknown bias. Proposition 3 uses sequences of polynomial bounds. At a fixed horizon the probability of an event is a polynomial because a string with $j$ successes in $n$ tosses has probability $p^j(1-p)^{n-j}$.

[Dale, Jennings and Rudolph · 1509.06183](https://arxiv.org/abs/1509.06183 "Provable Quantum Advantage in Randomness Processing") supply coherent qubits with computational-basis probabilities $p$ and $1-p$ and a specified phase in Eq. (2). Their first theorem characterizes classical output functions obtainable with a finite set of single-qubit operations. [Roy · 2602.06193](https://arxiv.org/abs/2602.06193 "Experimental Quantum Bernoulli Factories via Bell-Basis Measurements") implements a related construction. Eq. (9) obtains $4p(1-p)$ as a conditional probability of a Bell measurement, with four qubits consumed on average per output. This is four times the overlap parameter of the clock model.

For **quantum output**, [Hoch and coauthors · 2512.10810](https://arxiv.org/abs/2512.10810 "Complexity and multi-functional variants of the Quantum-to-Quantum Bernoulli Factories") derive a qubit-count lower bound from the degree of a rational function of the input amplitude ratio, Eq. (8). Their target specifies the transformed qubit. An arbitrarily small positive bias would not specify that target.

### Two different questions about costs

The clock supplies fresh stationary pairs at three prescribed labels with a shared unknown basis. A near swap and a far swap have antisymmetric probabilities $a=ru$ and $b=2ru(2-u)$. Their signed combination $2a-b/2=ru^2$ cancels one calibration term. The reader can include all outcomes by [attenuating its bias](../../explainer/index.html#emergence/659). The [finite-list construction](../../explainer/index.html#emergence/655) uses interpolation on possible spacings. It needs the correct sign after scaling, with no demand to produce a particular bias.

The [exact cost curve](../../explainer/index.html#emergence/658) charges the largest request made by any ticket. An expected budget would be degenerate for a strict advantage if zero-input guessing is free. With probability $q>0$ run the successful procedure and otherwise guess. Expected cost and excess success both shrink by the factor $q$, leaving a strict advantage. This last observation is a direct deduction. A quantitative constraint on success would prevent this dilution.

## 36. When is separate discrimination optimal for comparison?

### Known states

[Hayashi, Hashimoto and Horibe · 1803.09030](https://arxiv.org/abs/1803.09030 "Quantum-state comparison and discrimination") analyze two independent draws from the same binary ensemble. Equation (8) factors the decision operator into a tensor square of the prior-weighted difference. This includes mixed states and unequal prior probabilities. In their minimum-error problem, deciding separately and comparing the decisions is optimal. This conclusion has limits with larger alphabets or other error criteria.

### Independently hidden bases

The [two-experiment theorem](../../explainer/index.html#emergence/673) allows two different binary ensembles under independent compact groups of basis changes and uses independent fair labels. Average the two state differences separately. Tensor factorization then gives a ceiling against arbitrary collective effects. The individual invariant rules attain it for every frame. If the individual minimax biases are $a,b$, the exact comparison probability is $(1+ab)/2$. This is a consequence of the established discrimination argument and symmetry averaging. A common nuisance shared across the banks need not average independently.

**Clock contribution.** For stationary pairs the local scores depend on imaginary cyclic traces. The comparison [attains its optimum for each sign pair](../../explainer/index.html#emergence/676) even if the two permutations are hidden but have the same parity. The [13/24 ceiling](../../explainer/index.html#emergence/680), the [mismatch threshold](../../explainer/index.html#emergence/678) and the [six-input minimum under finite lotteries](../../explainer/index.html#emergence/681) concern this specified clock experiment.

## 37. Can clocks compare their arrows without naming a future?

### Earlier notions of a relative orientation

[Diósi · quant-ph/0007046](https://arxiv.org/abs/quant-ph/0007046 "Calibration of Local Chiralities and Time-Arrows Based on Quantum Nonlocality") explicitly considers relative calibration of local time arrows. The proposed diagnostic uses a shared entangled state and the impossibility of a positive density matrix under a mistaken local convention. [Collins and coauthors · quant-ph/0409221](https://arxiv.org/abs/quant-ph/0409221 "Quantum Gloves") study spatial chirality using rotation-invariant quantum encodings. Their distinction between handedness and a full frame is helpful here. Spatial parity and a permutation of clock inputs are different physical operations.

[Liu, Chen and Dahlsten · 2311.07086](https://arxiv.org/abs/2311.07086 "Inferring the arrow of time in quantum spatiotemporal correlations") use two-time measurement data to test the consistency of a forward channel and a proposed reverse map. They ask about the order of an experiment. Here each offset can use an independent preparation. There need be no sequence of measurements on one system.

### What information remains?

In the [two-bank experiment](../../explainer/index.html#time?lab=relative) the banks can be independent conditioned on the chosen source and signs. Both detectors use the same comparison convention. Simultaneously exchanging the endpoints and reversing both orientations leaves exactly the same state at centered triples. Reversing the wiring of just one bank can erase the comparison itself.

The [uniform separation](../../explainer/index.html#emergence/690) sharpens this distinction. With a shared unknown source, comparison can survive a pair of opposite centered energy laws. A single self-reflected law in the closure rules it out. This is a result about relative orientation of supplied records under specified hidden bases. Explaining the physical origin of the records and their correspondence requires additional work.

## 38. Why a short grid identifies a finite energy distribution

### Recovering phases and then frequencies

[Bendory and coauthors · 1705.00641](https://arxiv.org/abs/1705.00641 "Bispectrum Inversion with Application to Multireference Alignment") describe frequency marching in Section IV.A. A known first phase and previously recovered phases determine the next through the bispectrum. They also discuss error propagation. The [adjacent clock triples](../../explainer/index.html#emergence/686) use one such recurrence. The unknown first phase leaves a continuous common rotation because our frequencies can be off the discrete Fourier grid.

[Yang and Xie · 1605.02431](https://arxiv.org/abs/1605.02431 "Frequency-Selective Vandermonde Decomposition of Toeplitz Matrices with Applications") recall in Theorem 1 the classical uniqueness of the Vandermonde decomposition for a rank-deficient positive semidefinite Toeplitz matrix. With at most $d$ occupied nodes the moment matrix of size $d+1$ has this property. The [formal argument](../../explainer/index.html#emergence/687) instead interpolates on the union of two supports and allows unequal sizes. The [numerical check](../../explainer/index.html#emergence/691) estimates the nodes by a shift of a signal subspace. For a related ESPRIT construction with Hankel matrices see [Fannjiang · 1607.01827](https://arxiv.org/abs/1607.01827 "Compressive Spectral Estimation with Single-Snapshot ESPRIT: Stability and Resolution"), Theorems 1 and 2.

### A finite test of symmetry

[Iglói and Terdik · 1307.4625](https://arxiv.org/abs/1307.4625 "When the bispectrum is real-valued") prove reversibility in Theorem 1 for a linear time series with finite third absolute moment, almost everywhere positive spectrum and real bispectrum that is nonzero on a set of positive measure. The clock distribution is a discrete measure of energy. The argument here uses neither linear stochastic dynamics nor that spectral assumption.

The [clock result](../../explainer/index.html#emergence/685) combines these ideas with two conserved tests and a bound on energy differences that makes phase unwrapping exact. With at most $d$ modes, only $d-1$ imaginary coordinates are needed to detect asymmetry on the same calendar for every preparation. The [six-input lottery](../../explainer/index.html#emergence/688) uses this fact without having to reconstruct the spectrum statistically.

## 39. A short route from algebra chains to the clock cutoff

**Established.** [Sam Jaques and Mizanur Rahaman · 1710.00427](https://arxiv.org/abs/1710.00427 "Spectral Properties of Tensor Products of Channels"), Lemma 3.5, bound the length of a strict descending chain of unital star-subalgebras of $M_d$ by $2d-1$ algebras. One may append the scalars if necessary. Their Theorem 3.6 gives a multiplicative index at most $2d-2$ for a unital quantum channel. [Rahaman · 1807.06872](https://arxiv.org/abs/1807.06872 "A new bound on quantum Wielandt inequality"), Remark 3.15, records that sharpness was open at that time. The multiplicative index tracks stabilization of multiplicative domains. The primitivity index asks when all nonzero positive inputs become positive definite.

### Deduction for two orbit lists

Let $P_j=U^jP_0U^{-j}$. Write $C_n$ for the matrices commuting with the first $n$ projectors, counting from date zero. Then
$$
 C_0=M_d,\qquad
 C_{n+1}=C_1\cap U C_n U^\dagger .
$$
One equality forces all later equalities. Because the chain begins at $C_0$, there can be at most $2d-2$ strict inclusions. Thus $C_{2d-2}$ already commutes with every future projector.

Suppose a unitary matches the first $N$ rays of two orbits. Change coordinates on the second orbit to make them literally agree. If its new step is $V$, the two steps send each of the first $N-1$ projectors to the same next projector. Hence $V^\dagger U\in C_{N-1}$. For $N=2d-1$ this forces agreement forever, by induction. The [decision criterion](../../explainer/index.html#emergence/580) converts the conclusion to a bound on the wait.

This clock argument is a deduction from the chain lemma. The [local Lean proof](../../explainer/index.html#emergence/584) instead propagates Gram phases and also gives a [shorter wait from any active lag](../../explainer/index.html#proof/ClockNetwork.SignWindow.active). The numerical cutoff by itself is weak evidence for priority.

## 40. The sharp channel example and a phase that reveals direction

### What comes from the preprint

[Aditya Reddy Pullagurla · Zenodo 24914421](https://doi.org/10.5281/zenodo.24914421 "Quantum Wielandt Bounds, Multiplicative-Index Sharpness, and Exact Primitivity Indices in Low Dimensions"), Theorem 3 and Section 3.3, presents a pinching channel followed by $S_d H_{01}$ with multiplicative index $2d-2$. The cited version is a preprint dated 7 December 2026. Its external Lean verification claims have not been independently audited here.

Its real orbit gives [our balanced splitter](../../explainer/index.html#emergence/727) at $a=b=1/\sqrt2,\ z=-1$ after a change of coordinates. The step acting on projectors is the adjoint of the post-pinching unitary. The [start-preserving map](../../explainer/index.html#proof/ClockNetwork.ReturnTwist.comparison) for $d=2$ needs a different sign matrix. This real clock is permanently blind to reversal.

### Extra deduction from the last strict inclusion

Use the real coordinates $W=S_d^\dagger H_{01}$ and $x=|d-1\rangle$. For $Q=|1\rangle\langle1|$, the displayed orbit in Section 3.3 gives $Q\in C_{2d-3}$ and $C_{2d-2}=\mathbb C I$, in the [preceding notation](../../explainer/index.html#literature/39). For $d=2$ check the two projectors directly.

Set $D=I+(\mathrm i-1)Q$. The steps $WD$ and $W\bar D$ give the same projectors as $W$ through date $2d-3$, since every source projector through $2d-4$ commutes with $D$. On the next step their outputs differ. Equality would imply that $D^2=I-2Q$ commutes with $P_{2d-3}$. The only common alignments of all previous projectors are scalars. So the new discrepancy cannot be repaired.

The second list is the complex conjugate of the first. By the unitary orbit law its Gram matrix also equals that of the inverse-step list. Equality of Grams extends to unitary equivalence. This proves sign-specific sharpness by adding a phase to the earlier construction. The [separate Lean computation](../../explainer/index.html#emergence/728) derives the resulting triangle for **every** phase.

The real example and its extremal chain belong to the preprint. Stronger candidates for a clock paper are the [full equality cases](../../explainer/index.html#emergence/710), [two complete invariants](../../explainer/index.html#emergence/721) and [optimal signal](../../explainer/index.html#emergence/717).

## 41. Calibration, periods and the forced unitary form

### Where an adjacent overlap matters

[Eldar, Liao and Tang · 1707.03378](https://arxiv.org/abs/1707.03378 "Sensor Calibration for Off-the-Grid Spectral Estimation") study diagonal calibration of a low-rank Toeplitz covariance. Section 2, Theorem 1 requires $|f_1|>0$, $N\ge s+1$ and A1–A5. Page 9 describes the more general condition $\operatorname{rank}(\Phi_\Lambda)=N-2$. Comparing two orbit Grams also introduces a diagonal phase ambiguity. An active first lag fixes the successive phase ratios. The [adjacent-overlap bound](../../explainer/index.html#emergence/592) uses this mechanism for a binary decision. The covariance assumptions and observation model differ.

[Verdeil and Deville · 2306.07867](https://arxiv.org/abs/2306.07867 "Unitary quantum process tomography with unreliable pure input states"), Fig. 4 and Eq. (17), give a single-input, $d+1$-step tomography design under an identification condition. Compare the connected spanning criterion in [Mayer and Knill](../../explainer/index.html#literature/28). Inferring a calibrated unitary and deciding a sign up to an unknown common basis require different data.

### Why the same length arises in words

For aligning phases $c_j$, the adjacent ratios $c_{j+1}/c_j$ inherit period $p$ whenever the lag $p$ is active. The classical Fine–Wilf theorem, reviewed by [Rankin · 0906.1780](https://arxiv.org/abs/0906.1780 "Fine-Wilf graphs and the generalized Fine-Wilf theorem"), makes the gcd a period after $p+q-\gcd(p,q)$ symbols. At $p=d-1,q=d$ this is $2d-2$ ratios, hence $2d-1$ readings. This explains the length in that two-period case. A word alone supplies neither a physical unitary nor an example attaining a late sign change.

### Where the gate form comes from

Successive orthogonalization of a cyclic orbit gives a unitary Hessenberg matrix. See [Killip and Nenciu · math/0410034](https://arxiv.org/abs/math/0410034 "Matrix models for circular ensembles"), Section 3, including Lemma 3.2 on the spectral measure. With the early returns zero, only a two-column block remains to determine. The [clock classification](../../explainer/index.html#emergence/720) derives that block and identifies the exact quotient by common basis and scalar step phase.

## 42. Three, four and five dates under one hidden basis

### Established ingredients

[Fernandes, Wagner, Novo and Galvão · 2403.15066](https://arxiv.org/abs/2403.15066 "Unitary-invariant witnesses of quantum imaginarity") develop basis-independent witnesses for sets of states. [Guo, Pan, Wang and Du · 2608.28985](https://arxiv.org/abs/2608.28985 "Measure of set imaginarity") use three-state subsets in a resource theory of qubit sets. A nonreal cyclic product can witness the lack of a simultaneous real form. In the present sign experiment the reverse list has the conjugate Gram matrix, so this fact admits a direct operational test.

[Wang and Guo · 2612.22054](https://arxiv.org/abs/2612.22054 "Sufficiency and Limits of Bargmann-Invariant Tests for Set Imaginarity"), Theorem 2 and Supplement Eq. (22), already give the optimal $d+1$ word order and the phase-weighted cycle example. [Word order](../../explainer/index.html#literature/29) counts factors. A three-factor product may first become informative only at dates $0,5,10$. In that case the consecutive window length is eleven.

The [pure-frame criterion](../../explainer/index.html#literature/28) follows from Chien and Waldron, with cycle tests as in Oszmaniec, Brod and Galvão. The [three-port score](../../explainer/index.html#literature/26) is a deduction using established averaging and the Eggeling–Werner algebra. The permutation description of the unitary commutant is classical Schur–Weyl duality, recalled for example by [Gross, Nezami and Walter · 1712.08628](https://arxiv.org/abs/1712.08628 "Schur-Weyl duality for the Clifford group with applications: Property testing, a robust Hudson theorem, and de Finetti representations") at the start of Section 4.1. Only that ordinary unitary statement is used here. The [direct Lean argument](../../explainer/index.html#emergence/730) proves the needed commutations by polarization. Sparse optical phase examples are covered in the [collective phase comparison](../../explainer/index.html#literature/30).

### What the clock conditions add

An arbitrary maximally delayed unitary orbit has enough forced zero overlaps to determine the [exact value for every four-date subset](../../explainer/index.html#emergence/734). A fifth input permits [a second cycle after a neutral outcome](../../explainer/index.html#emergence/724). In dimension at least three, [five is the minimum](../../explainer/index.html#proof/ClockNetwork.DateLimit.minimum) to improve on the best triple using one copy per distinct date. This result combines a specific sampling constraint, a worst-case common basis, an unrestricted converse and a conserving witness. The five-port construction supplies a lower bound on optimal success.

A [fourth, independently prepared copy](../../explainer/index.html#emergence/741) of any one member of the informative triangle raises the optimal advantage from $S/\sqrt3$ to $S/\sqrt2$, where $S$ is the absolute imaginary part of its product. This is the best possible four-input score when repetitions are allowed. It changes the count of copies without adding a date. Compare the [paper's extra-input results](../../explainer/index.html#page/direction/17) and [six-level experiment](../../explainer/index.html#direction?lab=delay). The search provides no priority guarantee.

## 43. Discrete waiting and continuous asymmetry

The integer grid measures powers of one step. A continuous clock also specifies a real generator. Different logarithms of the step can change the intermediate readings. A long discrete wait is compatible with a sign detectable at arbitrarily small positive delays.

### Earlier analytic mechanisms

[Jaming and Kolountzakis · math/0207051](https://arxiv.org/abs/math/0207051 "Reconstruction of functions from their triple correlations"), Theorem 2.2, recover a compactly supported real integrable function up to translation from its triple correlation. The corresponding Fourier product has the form $F(u)F(v)\overline{F(u+v)}$. A finite spectral measure is atomic, outside that stated function hypothesis. One can smooth it by a Gaussian, apply their exponential-tail case to the two smoothed densities, then divide the Fourier transforms by the nonvanishing Gaussian factor. That yields uniqueness up to translation from the **whole** product function. For reflection, the mean fixes the translation.

[Lachaume · astro-ph/0304259](https://arxiv.org/abs/astro-ph/0304259 "On marginally resolved objects in optical interferometry"), Eq. (15), relates small-baseline closure phase to third-order asymmetry. In the [finite clock calculation](../../explainer/index.html#emergence/609), the skewness can vanish. The first nonzero odd centered moment determines the order of the signal. The [moment test](../../explainer/index.html#emergence/607) gives a dimension-dependent stopping rule, and a [short triple](../../explainer/index.html#emergence/610) suffices for an asymmetric occupied law.

### What is being inferred

[Liu, Chen and Dahlsten · 2311.07086](https://arxiv.org/abs/2311.07086 "Inferring the arrow of time in quantum spatiotemporal correlations") consider order in two-time process correlations. Our reader is given independently prepared, labelled offsets. Its decision concerns the sign of a specified step under a common unknown basis. The [stationary implementation](../../explainer/index.html#emergence/602) makes the relative phase accessible without a preferred external origin. It still assumes sampling labels, a generator or step, a sign convention and an input law. Whether a physical process supplies these conditions internally is a further question.

## 44. Can a clock record make order irreversible?

The [two-tick experiment](../../explainer/index.html#emergence/743) combines a published order test with reversible records, a challenge to the clock and explicit competing models. The results here are theoretical predictions. No physical run or priority claim is implied.

### What came before

[Van der Lugt, Barrett and Chiribella · 2023](https://doi.org/10.1038/s41467-023-40162-8 "Device-independent certification of indefinite causal order in the quantum switch"), Theorem 1, Eq. (6) and Fig. 3, supply the four-party test, the bound $7/4$ and the ideal score $3/2+\sqrt2/4$. The [Lean proof](../../explainer/index.html#proof/ClockNetwork.OrderBound.definite_order) works with the marginals used by that inequality. Exceeding it rejects the conjunction of definite order, relativistic restrictions and free interventions. It does not independently certify those restrictions.

[Rubino et al. · 1608.01683](https://arxiv.org/abs/1608.01683 "Experimental verification of an indefinite causal order") used coherent coupling to auxiliary systems in a quantum switch to avoid exposing the order. Destruction and recovery of interference through access to records have precedent. [Guo et al. · 2506.20516](https://arxiv.org/abs/2506.20516 "Experimental violation of a Bell-like inequality for causal order") report a photonic order test and explain why excluding two-way signalling in their implementation requires information about the devices.

### What this proposal tests

We add a clock read at lab 1 and a second copy of the bit. The [random tick challenge](../../explainer/index.html#emergence/746) can expose a tag that only copies the routing control. We give a [full-table classical simulation](../../explainer/index.html#proof/ClockNetwork.OrderModel.reproduce) up to a sharp boundary in this visibility family and a detector choice for every positive real visibility. A hidden phase lottery and irreversible pinching are indistinguishable on the accessible registers. An observed loss cannot identify a new physical law by itself.

[Vilasini and Renner · 2408.13387](https://arxiv.org/abs/2408.13387 "Fundamental limits for realising quantum processes in spacetime") show how a finer description can restore acyclic order under their spacetime assumptions. A different issue is whether any succession of acts is needed to encode the observations. [Bausch and Crosson · 1609.08571](https://arxiv.org/abs/1609.08571 "Analysis and limitations of modified circuit-to-Hamiltonian constructions") give weighted history constructions. Our [two-sector counterexample](../../explainer/index.html#emergence/747) allows a global coupling containing the entire program. It illustrates why certifying an order inequality and explaining the origin of time are distinct problems.

## 45. Can the observer operate the clock locally?

The [local experiment](../../explainer/index.html#emergence/748) asks whether a resident can operate the [reversible record test](../../explainer/index.html#literature/44) with fixed couplings. Several earlier ideas help distinguish this question from the origin of time.

[Childs · 0806.1972](https://arxiv.org/abs/0806.1972 "Universal computation by quantum walk") shows how a low-degree graph can carry a computation under a time-independent Hamiltonian. Here the neighbouring links carry reversible contacts and a common one-way exit collects the result. The port symbols, layout and launch state still supply the protocol.

[Baumann, Krumm, Guérin and Brukner · 2105.02304](https://arxiv.org/abs/2105.02304 "Noncausal Page-Wootters circuits") study several agents with local quantum clocks in a history-state framework. [Felce et al. · 2107.08076](https://arxiv.org/abs/2107.08076 "Indefinite Causal Orders from Superpositions in Time") use uncertain event times to implement a quantum switch. These are precedents for combining clocks and coherent order. They do not supply the ready-state and independent-replacement assumptions used in the [command test](../../explainer/index.html#emergence/750).

The [stationary comparison](../../explainer/index.html#emergence/752) specializes the weighted histories discussed by [Bausch and Crosson · 1609.08571](https://arxiv.org/abs/1609.08571 "Analysis and limitations of modified circuit-to-Hamiltonian constructions"). Keeping the same local operations and adding idle sites suffices to approximate the output tables. Preparing those histories is a different physical task from changing one private bit. The comparison concerns what a proposed experiment could distinguish. It makes no priority claim.

## 46. Can the clock statistics be entirely stationary?

The [nine-qubit example](../../explainer/index.html#emergence/754) belongs to an established family. [Rossi, Huber, Bruß and Macchiavello · 1211.5554](https://arxiv.org/abs/1211.5554 "Quantum Hypergraph States") associate qubit states with hypergraphs using controlled phases. [Qu, Wang, Li and Bao · 1211.3911](https://arxiv.org/abs/1211.3911 "Encoding Hypergraphs into Quantum States") relate this representation to equal-weight real amplitudes. Expanding the two negated bits modulo two gives exactly that form here. A phase polynomial describes the common solution of all nine rules.

[Zhu and Hayashi · 1806.05565](https://arxiv.org/abs/1806.05565 "Efficient Verification of Hypergraph States") study verification with local measurements. Our [second test](../../explainer/index.html#emergence/755) uses a single signed flip. It probes coherence of the prediction bit. Passing this one test cannot certify the whole state.

The choices specific to this comparison are the restricted route flip that keeps the largest support at five, the exact match to the earlier detector table and the [sharp error when the recorded questions become independent settings](../../explainer/index.html#emergence/757). They give a counterexample to inferring temporal passage from these correlations alone. Establishing priority for this combination would require a wider review.

## 47. Could a resident remember a history it never lived?

The [notebook experiment](../../explainer/index.html#emergence/758) asks what evidence one internal observer could have for having learned something. Several parts of this question have close precedents.

### Which structures are already familiar?

[Anderson · 0709.1892](https://arxiv.org/abs/0709.1892 "Records Theory") studies how localized information and correlations within one configuration could support an account of history. The distinction between finding a record and establishing its origin is central here.

[Marletto and Vedral · 1610.04773](https://arxiv.org/abs/1610.04773 "Evolution without evolution, and without ambiguities") discuss an observer's memory in a stationary universe. Their example on pp. 10–11 includes an initially blank memory. [Dias · 2007.00513](https://arxiv.org/abs/2007.00513 "A quantum formalism for events and how time can emerge from its foundations") relates the apparent flow of time to a sequence of events with growing memory, particularly on pp. 14–16. Here the local rule has no designated starting notebook. It still pays for memory space through parity constraints on the dark cells.

[Caha, Landau and Nagaj · 1712.07395](https://arxiv.org/abs/1712.07395 "The Feynman-Kitaev computer's clock: bias, gaps, idling and pulse tuning") give a particularly close clock construction. Figure 5 and Eqs. (106)–(111) describe a qutrit cycle with a special bond, two orientations of a domain wall and a uniform ground state. Our [ring](../../explainer/index.html#emergence/759) uses binary flags, one unavoidable fault, and conditional flips that preserve the fault count. The geometry of the clock alone is no claim of priority.

### What can interference certify?

[Englert · 1996](https://doi.org/10.1103/PhysRevLett.77.2154 "Fringe Visibility and Which-Way Information: An Inequality") bounds interference in terms of information available about two alternatives. In our [witness calculation](../../explainer/index.html#emergence/765) the alternatives are two adjacent reports. The factor of two in front of the squared detector contrast comes from the parity readout. A complete copy of the poorer report can be common to both alternatives. It cannot by itself tell them apart.

[Wolpert and Kipper · 2309.10927](https://arxiv.org/abs/2309.10927 "Memory Systems, the Epistemic Arrow of Time, and the Second Law") distinguish kinds of physical memory using what a present system tells us about another time. The [test of acquisition](../../explainer/index.html#emergence/766) asks which predecessor, if any, is identified before such a relation is given.

### Scope of this comparison

The particular calculations here combine the [order recovered from possible data words](../../explainer/index.html#emergence/760), a [local source substitution](../../explainer/index.html#emergence/762), and a [notebook-only interference measurement](../../explainer/index.html#emergence/763). [A second sign](../../explainer/index.html#emergence/771) resolves an exact ambiguity with a phase control and bounds the weight of wrong answers. The model also gives [opposite assignments of succession](../../explainer/index.html#emergence/766) with identical state and energy operator, and a [stationary reconstruction of the complete receipt](../../explainer/index.html#emergence/767). These are mathematical comparisons in a specified model. A prior publication search cannot establish originality or decide what an observer experiences.

## 48. What can anonymous local matches establish?

The [two-bank experiment](../../explainer/index.html#emergence/780) separates three questions. Can neighbouring alternatives be matched? Can the matches be named consistently around a loop? Can a resident infer that it occupied a particular matched record? The first two have standard mathematical precedents.

### From local comparisons to a global bit

Doubling the vertices of a graph and using straight or crossed pairs of edges gives a *2-lift*. [Bilu and Linial · math/0312022](https://arxiv.org/abs/math/0312022 "Constructing expander graphs by 2-lifts and discrepancy vs. spectral gap") study such graphs in an expander construction. Our [two alternatives](../../explainer/index.html#emergence/781) give the elementary cycle case. The sign of the product counts whether its lift has one component or two.

[Bandeira, Singer and Spielman · 1204.3873](https://arxiv.org/abs/1204.3873 "A Cheeger Inequality for the Graph Connection Laplacian") relate agreement of local orthogonal transformations to a graph operator. The [minus channel](../../explainer/index.html#emergence/793) here uses just the two real signs. The [seven-ring calculation](../../explainer/index.html#emergence/784) asks an inverse question. Given the required output, which *relations* between two hidden binary symbols can realize it?

### What access does an observer have?

[Moudgalya and Motrunich · 2108.10324](https://arxiv.org/abs/2108.10324 "Hilbert Space Fragmentation and Commutant Algebras") study operators that commute with every interaction term and the sectors these distinguish. We [calculate this algebra](../../explainer/index.html#emergence/786) for the constrained notebook and then restrict the readable registers. The restriction matters even when all comparisons are local.

[Bartlett, Rudolph and Spekkens · quant-ph/0302111](https://arxiv.org/abs/quant-ph/0302111 "Classical and quantum communication without a shared reference frame") study information accessible without a common reference frame. [Bandeira et al. · 1712.10163](https://arxiv.org/abs/1712.10163 "Estimation under group actions: recovering orbits from invariants") study estimating an orbit from noisy transformed data. Our [two-copy calculation](../../explainer/index.html#emergence/792) uses the simpler group with only identity and bank exchange. It assumes exact matrix data for the completeness statement. It gives no sample complexity for estimating those entries.

### Limits of the comparison

An [undated record](../../explainer/index.html#literature/47) can constrain other possible records. The [full two-bank example](../../explainer/index.html#emergence/788) keeps a measurable relative alignment and all the present quantum data fixed while changing the proposed predecessor of the pair. Even when a [line of banks](../../explainer/index.html#emergence/796) fixes every lamp answer, [the distance between distinct layouts](../../explainer/index.html#emergence/798) limits the interference a local measurement can detect. These are results in one model. Neither the graph terminology nor the detector turns consistency into a test of personal continuity. We make no claim that the mathematical constructions above originated here.
