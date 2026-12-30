# Can a clock reading establish that something happened?

**A stationary quantum state can give the right predictions for a moving clock, for repeated measurements and even for several observers comparing notes.** All three ideas predate this project. The most promising local advance is to say exactly when *one specified stationary preparation* can survive a family of independently chosen tests. One must say where in the experiment it must be stationary, which connections an observer can reach, and which operations the observer can vary. [Page and Wootters, §§II–III](https://harvest.aps.org/v2/journals/articles/10.1103/PhysRevD.27.2885/fulltext#page=5) · [Giovannetti, Lloyd and Maccone, Eqs. (35)–(46)](https://arxiv.org/pdf/1504.04215#page=5) · [Local two-delivery test](../frontiers/VISIBILITY.md)

Consider a notebook containing “the lamp was dark” and “the lamp is bright.” The words can be accurate descriptions of two different configurations. They can also be printed together in one preparation. Reading the ink more precisely will never distinguish two accounts that assign the same state to every accessible register. A useful experiment asks the writer a question it could not know when the first record was made. That improvement depends on a physical guarantee about when the writer can access the question. Kuchař and Page articulated the underlying problem in their [1993 exchange, p. 14](https://arxiv.org/pdf/gr-qc/9303020#page=14). The [local notebook models, §§766, 779 and 810](../formal/EMERGENCE.md) make it concrete.

| Question | What the evidence can settle | What is still supplied |
|---|---|---|
| Can a conditional state obey a dynamical law? | Yes, exactly for matched energy sectors. | The split into clock and system, a generator and a reading rule. |
| Do the readings fix a unique history? | Some common features can be bounded. Even covariant readouts can erase a macroscopic contrast. | The observables to compare, and extra geometry if order is inferred. |
| Can the model give sequential probabilities? | Yes, through invariant observables or explicit measuring devices. The prescriptions can differ for imperfect clocks. | Operator ordering or the interactions and initial memories. |
| Can one exclude a stationary source? | Yes for some protected handoffs. A common dephasing can explain other entire families of experiments. | Independent choices, trusted connections and a specified symmetry. |
| Was a record first blank and then filled? | The answer can be forced *within* a specified dynamical model. Coexisting records alone need not select that model. | A law connecting the configurations or a test that excludes every competing account under stated restrictions. |

This review compares [the main studies](../README.md) at `b658ca5` with primary papers and the separate local branch `codex/clock-flow` at `496c679`. Paths beginning `clock-flow/` below are relative to `studies/` **on that branch**. For example, `git show 496c679:studies/clock-flow/Distance.md` reads the cited version from the main checkout. Searches included 2026 preprints available on 29 December 2026. A close precedent can settle a priority claim. Failure to find one in this targeted search cannot establish priority. The algebraic comparisons here are written arguments. I inspected local sources and proof maps without rebuilding Lean or independently auditing every proof.

## 1. What the original construction already gives

Page and Wootters make **two distinct claims**. First, under restrictions to stationary observables, averaging a state over global time translations leaves the observable predictions unchanged. Second, when the clock and remaining system have an additive uncoupled Hamiltonian, conditioning a stationary state on a translated clock state gives the usual Heisenberg evolution of the relative expectation values. Their derivation allows mixed states. They also observe that actually reading the clock requires an interaction. [Original paper, pp. 2889–2890, Eqs. (23)–(29)](https://harvest.aps.org/v2/journals/articles/10.1103/PhysRevD.27.2885/fulltext#page=6)

The [local finite-shell comparison, §2b](../relational-time/equivalence.tex) makes the second claim particularly transparent. If the clock energy labels are $k=0,\ldots,d-1$, the fixed total number is $Q$, and $P_j$ projects onto system number $j$, then the encoding and clock ket are

$$
V\psi=\sum_k |k\rangle P_{Q-k}\psi,\qquad
|t\rangle=\sum_k e^{-ik\omega t}|k\rangle.
$$

On the allowed system subspace, $(\langle t|\otimes I)V=e^{iQ\omega t}e^{-i\omega tN_S}$. Every density operator on that subspace corresponds to exactly one density operator supported in this shell. Every single-reading experiment has the same likelihood as the corresponding externally timed experiment, including across independent runs. Dephasing the clock's energy preserves both marginal states and the uniform distribution of clock readings while erasing the conditional motion. This is a useful finite version with a converse and a control. It does not separate the two explanations or classify all states commuting with the Hamiltonian. Several total-energy shells can contribute to a stationary mixture.

The underlying distinction is familiar in constrained dynamics. A clock reading and a position can each be observed, while the gauge-invariant prediction relates them. [Rovelli, *Partial observables*, §§I–II](https://arxiv.org/pdf/gr-qc/0110035) and [Dittrich, §§2–3](https://arxiv.org/pdf/gr-qc/0411013#page=4) develop this distinction. [Höhn, Smith and Lock, §§III–V, Theorems 3–6](https://arxiv.org/pdf/1912.00033#page=16) construct equivalences between relational Dirac observables, the conditional Schrödinger picture and the reduced Heisenberg picture for their constraints and physical subspaces. These are alternative descriptions of the same predictions under their assumptions.

Two restrictions are especially pertinent here.

* **Finite and periodic clocks.** [Favalli and Smerzi, §§3–4](https://arxiv.org/pdf/2003.09042#page=4) already treat finite clocks with equally spaced or commensurate levels. [Chataignier, Höhn, Lock and Mele, Theorems 1–3 and Lemma 10](https://arxiv.org/pdf/2409.06479#page=19) establish the periodic case, including the need for periodicity of physical quantities and the failure of the naive conditional inner product for a noncompact constraint group with a periodic clock. A dial supplies a phase within a cycle. Inferring a winding number needs additional structure. The divergence in their noncompact case does not invalidate the finite-shell calculation.
* **Interactions and other starting points.** [Kuypers and Rijavec, §§4–5, Eqs. (18)–(20)](https://arxiv.org/pdf/2406.14642#page=8) exhibit an ideal clock with an interacting timer and unitary conditional dynamics. [Ludescher et al., 2026 preprint, Example 29](https://arxiv.org/pdf/2607.24976#page=26) allow a clock defined by a joint instrument, using a center-of-mass reading for interacting particles. Their continuous example sets normalization aside. Conversely, [Oreshkov and Bouvy, 2026 preprint, §§II–III](https://arxiv.org/pdf/2608.08065#page=3) propose reparametrization-invariant global trajectories without a prescribed speed. That proposal takes a trajectory law as input. The absence of an external clock is insufficient on its own to single out stationarity.

## 2. Four different freedoms in choosing a clock

**Choose which system is the clock.** [Albrecht and Iglesias, §II](https://arxiv.org/pdf/0708.2743#page=2) show that refactorizing a state permits radically different histories. [Marletto and Vedral, §3](https://arxiv.org/pdf/1610.04773#page=7) argue for the importance of noninteraction in removing ambiguity. [Stoica, 2026 preprint, Theorem 1 and §VI](https://arxiv.org/pdf/2604.21805#page=7) constructs unitary equivalences between finite cyclic clock models of matching dimensions with $U_R^n=I$. An equivalence that also moves the meaning of the laboratory observables need not preserve the predictions for *fixed* laboratories. The dispute cannot be resolved merely by changing a tensor-product basis in the equations.

The branch's `clock-flow/StaticChoice.md` asks whether one commuting pair $(H,\rho)$ selects even a finite nonempty list of concrete proper tensor factors by a rule respecting all symmetries of the pair. The negative answer follows quickly from earlier symmetry arguments. Simultaneous diagonalization preserves the entire connected torus of diagonal phases. Its action on a finite invariant list fixes each member. The normalizer of a factor $M_a\otimes I_b$ with $a,b>1$ has torus rank $a+b-1<ab$. It cannot contain that torus. This is the two-factor argument of [Soulas, Franzmann and Di Biagio, Proposition 2.10](https://arxiv.org/pdf/2512.07468#page=5), extended to commuting data and finite lists. Their positive [Theorem 3.9 and Eq. (18)](https://arxiv.org/pdf/2512.07468#page=12) uses a simple spectrum and a vector supported on **every** eigenvector. A stationary pure state fails that condition. See also [Stoica, Theorem 1](https://arxiv.org/pdf/2401.01793) and [Cotler, Penington and Ranard, Theorems 1–2](https://arxiv.org/pdf/1702.06142#page=16) on the different question of identifying classes of local Hamiltonians from spectral data.

**Keep the clock but change the observable.** [Boette and Rossignoli, §II.A and §IV](https://arxiv.org/pdf/1806.00956#page=2) already find a clock basis giving a constant generator for a given seed. [Stoica, *The preferred-time problem*, §2, Eqs. (11)–(13) and p. 5](https://arxiv.org/pdf/2608.16732#page=4) treats changes even with an ideal clock Hamiltonian fixed. The [local clock-choice study, §§1–2](../clock-choice/What_Survives_a_Clock_Change.tex) offers a stronger *specific consequence*. Two covariant phase measurements have identical overlap functions, the same translation convention and uniform outcomes. The second inserts energy phases $d_k=(-1)^{\lfloor k/2\rfloor}$, which cannot be absorbed into a time shift. In the same ordered branch, the entropy difference per cell between opposite readings tends to zero, while every observable commuting with the data Hamiltonian retains its statistics. In the example a record becomes broad instead of sharp. The result concerns opposite readings, with the stated concentration and encoding assumptions. An entropy profile at other phases can remain.

**Change which conditional operations are displayed.** The [four-outcome experiment](../frontiers/CLOCK_PRIORITY.md) holds the encoding, physical probes and stationary law fixed. Two measurement bases display either the cyclic group $C_4$ or the Klein group $C_2\times C_2$, each with uniform probabilities for every probe input. This is an exact illustration of why a reader can supply the apparent repeated step. The two readers do not share a specified generator of clock translations. Both decompose the same dephasing channel. Indeed [Uola et al., Eq. (6)](https://arxiv.org/pdf/1707.09237#page=3) already show that every family of instruments with a common total channel is obtained by measuring the environment of a single dilation. For an isometry $W$, assigning $I-WW^\dagger$ as the Hamiltonian immediately makes the image stationary. [Gregoratti and Werner, Theorem 1](https://arxiv.org/pdf/quant-ph/0209025#page=4) and [Piani, Theorem 8](https://arxiv.org/pdf/1411.0397#page=4) give related environment and channel-steering results. The general existence of such a static realization carries little novelty. The [coherent comparison and its phase control](../frontiers/PASSAGE.md) specify additional observables that a decomposition into channels alone does not fix.

**Keep the clock algebra and ask which relabelings preserve the history.** [Churilov, 2026 preprint, §§V–VII, Eqs. (50)–(55)](https://arxiv.org/pdf/2608.05748#page=6) distinguishes preservation of predictions from preservation of a successor. In his cyclic code the permutation freedom shrinks from all permutations to rotations or dihedral symmetries if the corresponding oriented or unoriented adjacency is required. This differs from changing the measurement basis in the four-outcome example. It also exposes an input to any argument that reconstructs order from agreement.

### Which records can survive a change of reader?

Take two positive decompositions $\rho=\sum_i F_i=\sum_j G_j$ of the same physical record state. A purification and suitable measurements can realize both ensembles. This is the [Hughston–Jozsa–Wootters construction](https://www.sciencedirect.com/science/article/pii/0375960193908809) in its [bipartite steering form, Rossi, Hoban and Sainz, Theorem 9](https://arxiv.org/pdf/2202.05553#page=11). It does not say the two resulting sets of records agree.

The [local matching inequality, §3](../clock-choice/What_Survives_a_Clock_Change.tex) asks what follows if the same list of physical quantities is sharp in both accounts. Write $x_i,y_j$ for vectors of conditional means and $V_F,V_G$ for the corresponding sums of average conditional variances. Inverting only on the support gives one coupling for *every* such list, even with noncommuting observables.

$$
\pi_{ij}=\operatorname{Tr}(F_i\rho^{-1/2}G_j\rho^{-1/2}),\qquad
\left(\sum_{ij}\pi_{ij}\|x_i-y_j\|^2\right)^{1/2}\le\sqrt{V_F}+\sqrt{V_G}.
$$

The weights themselves have a familiar interpretation. Measure the effects $\rho^{-1/2}G_j\rho^{-1/2}$ on the ensemble $F_i$. The joint probabilities are exactly $\pi_{ij}$. This is a mathematical pairing of two descriptions. It gives no joint sharp measurement of the original clocks. The quantitative simultaneous estimate is the candidate claim to compare, beyond ensemble realization. The [finite Lean proof map](../formal/README.md#a-common-distribution-for-two-descriptions) separates that result from the manuscript's limiting arguments.

**Can all the records be sharp at once?** [Yu, Eq. (4)](https://arxiv.org/pdf/1302.5311) identifies the least average variance of one observable over pure decompositions with one quarter of the quantum Fisher information. For a list, [Tóth and Pitrik, Eqs. (78) and (127)](https://www.gtoth.eu/Publications/Quantum2023_Wasserstein.pdf#page=11) identify the *same minimum of the sum* studied here with a squared quantum transport distance from the state to itself, computed with separable couplings. Allowing mixed components leaves that minimum unchanged because further pure refinement can only lower the average variance.

The [local candidate in §§4–4b](../clock-choice/What_Survives_a_Clock_Change.tex) is a criterion and rate for this quantity. For a fixed number $d$ of Hermitian contractions $O_i$, put $b=\max_i\|[O_i,\sqrt\rho]\|_2$ and $c=\max_{ij}\|[O_i,O_j]\sqrt\rho\|_2$, using the Hilbert–Schmidt norm. If $V_*$ is the minimum, the local arguments give

$$
\max\{b/\sqrt 2,c/\sqrt 8\}\le\sqrt{V_*}\le O_d(\sqrt c+b^{1/3}).
$$

The $b$ lower bound also follows from [Tóth and Pitrik, 2026 preprint, Eqs. (4)–(5) and Theorem 2](https://arxiv.org/pdf/2605.03027#page=4) by restricting the allowed couplings. For the $c$ bound, in each component state subtract the two means inside the commutator. Its weighted norm is at most twice the sum of the two standard deviations. Square and average. A maximally mixed qubit with Pauli $X,Z$ has $b=0$, yet every ensemble has average total variance at least one since the squared Bloch components sum to at most one. Separate optimal ensembles need not be compatible.

Thus the minimum tends to zero exactly when both $b,c\to0$. The upper bound uses sequential Gaussian windows, independent of system dimension. It allows the ensemble to be chosen freely. A real clock may have fewer options. [Ogata, Theorem 1.1](https://arxiv.org/pdf/1111.5933) approximates spatial means in a quantum spin system by exactly commuting matrices in operator norm. That is a different assertion with extra spatial structure.

If the variances vanish, the limiting distributions agree under the stated convergence assumptions. Recovering cyclic order up to reversal also needs continuous injective paths on a circle and fully supported readings. Without injectivity, going around twice can give the same distribution. Without specified geometry, even a disk or a branching set supports sharp records. The [finite estimate in §5](../clock-choice/What_Survives_a_Clock_Change.tex) controls the distance between Lipschitz images. Two paths can pass close together several times, so this leaves their pointwise alignment open.

A stronger result in [§5b](../clock-choice/What_Survives_a_Clock_Change.tex) uses a **shared phase reference**. Suppose the two initial states have the same time average under a common integer-spectrum $H$. Both must make the real and imaginary parts of a bounded $L$ with $[H,L]=L$ increasingly sharp, with its mean staying bounded away from zero. Then one shift $\tau$ aligns the predictions for *all* uniformly bounded observables with a fixed finite set of harmonics. Indeed $A_k(L^\dagger)^k$ is invariant for $[H,A_k]=kA_k$ and $k\ge0$. Sharpness lets one replace each $L^\dagger$ in its expectation by the conjugate mean, yielding $\langle A_k\rangle_2=e^{ik\tau}\langle A_k\rangle_1+o(1)$. Negative frequencies follow by adjoints. This argument assumes $H$ and does not control growing bandwidth.

[Boette et al., 2026 preprint, Propositions 2–3](https://arxiv.org/pdf/2611.23784#page=5) study how much *distinguishable subsystem variation* a given basis captures. Their mutual-information quantity answers a different question from matching two ensembles or inferring a successor.

## 3. What a two-time probability means

Kuchař's objection to naively projecting the same clock twice is immediate for orthogonal time labels. $P_{t_2}P_{t_1}=0$ for $t_1\ne t_2$. An experiment in which the first result changes the state and leaves a record has more structure. Page replied that we can inspect a present record of the putative earlier outcome and compare other records for consistency. That is exactly the problem the local observer studies take up. [Their exchange, p. 14](https://arxiv.org/pdf/gr-qc/9303020#page=14)

| Prescription | How the second event enters | What this establishes |
|---|---|---|
| Evolving constants | [Gambini, Porto, Pullin and Torterolo, pp. 2–4](https://arxiv.org/pdf/0809.4235#page=2) use relational observables and integrate over unobserved parameters. | In their particle example an appropriately peaked clock recovers the usual propagator to leading order. |
| Gauge-invariant conditional probabilities | [Höhn, Smith and Lock, Eqs. (76)–(78)](https://arxiv.org/pdf/1912.00033#page=34) compose relational observables on the physical Hilbert space. | The reduced expression contains the usual propagator exactly under their hypotheses. No new apparatus degree of freedom is required per conditioning. The product still specifies which question is conditioned on which. |
| Apparatus records | [Hellmann et al., §4.3, Eq. (45)](https://arxiv.org/pdf/gr-qc/0610140#page=12) incorporate the recording interaction into the dynamics. [Giovannetti, Lloyd and Maccone, Eqs. (38)–(46)](https://arxiv.org/pdf/1504.04215#page=6) couple ready memories at ordered clock readings. | One final joint reading recovers sequential probabilities. The triggers and memory boundary conditions already contain the relevant order. |
| Timeless histories and detectors | [Halliwell, Eqs. (2.18)–(2.25), §3C](https://arxiv.org/pdf/gr-qc/0008046#page=12) sums detector encounter orders with boundary conditions. [Halliwell and Thorwart, §§3–6](https://arxiv.org/pdf/gr-qc/0201070#page=15) investigate histories through regions at fixed energy. | A crossing probability needs a class of histories and sufficient decoherence. A pair of excited detectors alone need not reveal which was encountered first. |

The distinction has consequences for real clocks. [Hausmann, Schmidhuber and Castro-Ruiz, §§4.2.2–4.2.4, Eqs. (15)–(16) and (23)](https://arxiv.org/pdf/2308.10967#page=6) compare explicitly coupled measuring devices with operations built by averaging observables over the constraint symmetry. In the finite-bandwidth continuous model the interaction term involves an integral over other clock readings weighted by their overlaps. The externally selected invariant operators can still compose in a prescribed order. Agreement in ideal limits does not let us infer that one finite clock physically performs both protocols. A discrete circuit with a different constraint is a further model.

**Experiments already exist.** [Moreva et al., Fig. 2 and pp. 2–4](https://arxiv.org/pdf/1310.4691#page=2) implement a two-reading optical example. [Their later experiment, §II, Table I and Fig. 4](https://arxiv.org/pdf/1710.00707#page=2) uses photon position as a clock, measures two-time correlations and reports a Leggett–Garg violation. These are demonstrations of the prescribed dynamics and correlations. The external preparation, optics and sampling procedures remain part of the experiments. [Seidel et al., 2026 preprint, §§IV–V](https://arxiv.org/pdf/2611.26371#page=5) propose a circuit that interferes two measurement schedules and checks memory parity. They explicitly give an ordinary circuit description of the predictions. This is a proposal.

## 4. From reading a setting to making an intervention

A simple local example captures the difference. In [*Internal Interventions*, Proposition 1](../internal-interventions/Internal_Interventions.tex), every member of a family of constraints has exactly the same natural state. At the completed clock reading the switch and target agree perfectly. Replacing the source by the value $x$ instead gives

$$
P(\text{target}=1\mid\text{clock}=1,\operatorname{do}(x))
=\tfrac12[1-(-1)^x\cos\theta].
$$

For $\theta=0$ the switch transmits perfectly. For $\theta=\pi/2$ its replacement has no effect. Even exact tomography of the original state misses the difference, because the two laws disagree on other inputs. [Ried et al., Figs. 1–2 and Table I](https://arxiv.org/pdf/1406.5036#page=2) had already distinguished passive and randomized quantum causal inference and shown that some *calibrated* passive data suffice. The example above isolates why passive information can still fail in a specified stationary model.

The stronger local candidate is [Theorem 2 and its counterexamples](../internal-interventions/Internal_Interventions.pdf#page=4). Each private setting must have positive initial weight. Select any combination of the settings that a common Hamiltonian term touches. That term must annihilate the retained component of the reference solution. Every source-ready projector must compress to a positive multiple of the identity on the common kernel. The dimension of that kernel cannot exceed the product of the setting dimensions. The last two checks are global. These conditions yield a single isometric encoding of arbitrary pure source choices, product weights for partial settings, and equality between masking and the corresponding physical source replacement. The model still supplies the private registers and the terms that can be replaced. [Formal and written proof boundaries](../internal-interventions/README.md)

Three adjacent results narrow the claim further.

* [Baumann et al., §IV.A, postulate U.3 and Eq. (15)](https://arxiv.org/pdf/2105.02304#page=9) put independently chosen operations into multi-clock histories, with times of action and input and output roles. [Baumann and Lock, 2026 preprint, §§V.B–VI](https://arxiv.org/pdf/2603.08845#page=10) show why switching entire solutions can fail to preserve subsystem locality across clock frames even when probabilities agree. Encoding the intervention into the constraint can address this at the cost of temporal delocalization in their setting. Neither comparison grants a resident the ability to edit just one register of an existing history.
* In `clock-flow/Records.md` the stationary code is $Wu=\sum_v\sqrt{p_v}|v\rangle G_vu$, with unitary $G_v$ and every $p_v>0$. One untouched position fixes the entire input vector of a legal history. For an attempted local edit, align the output amplitudes by undoing $G_v$ and dividing by $\sqrt{p_v}$. If these agree outside a region of mass $q$ at $a$ and have mean $b$ inside, the squared distance from the code is at least $q(1-q)\|a-b\|^2$. This is the variance decomposition. It quantifies why comparing two legal preparations is easier than performing a local edit that stays in the same sector.
* A sequence is compatible with an input-output table only if every prefix is independent of future settings. [Hoffmann et al., Theorem 1](https://arxiv.org/pdf/1712.01234#page=3) give a realization for temporal probability distributions with ample dimension. [Chiribella, D’Ariano and Perinotti, Theorem 3, Eq. (25)](https://arxiv.org/pdf/0904.4483#page=7) give the network realization behind the operator version. In `clock-flow/Schedules.md` the tests are equalities of the **effects** of partial records for every input. The construction preserves complete final branch matrices, including phases, with neutral ready pointers and operations commuting with the specified charges. These extra details and the minimum simultaneous setting width are worth distinguishing from the established realization principle. When no settings vary, every proposed order passes.

## 5. Exactly which stationary hypotheses can an observer exclude?

### The reference law and the boundary matter

Fix a Hamiltonian $H$. Write $C$ for deletion of matrix entries between different energies. If $C(\rho)$ is an admissible preparation, each outcome map $B$ satisfies $CB=CBC$, and the final tests use only equal-energy blocks, then **one** stationary source $C(\rho)$ fits the entire adaptive experiment. Free waits can be removed. The argument iterates the original averaging observation at each branch, including the outcome records. It preserves the order in which operations become available. [Page and Wootters, p. 2889](https://harvest.aps.org/v2/journals/articles/10.1103/PhysRevD.27.2885/fulltext#page=5) · [Local adaptive extension](../frontiers/CONTACT.md#could-a-longer-conversation-always-settle-it)

There are two important qualifications. First, common dephasing can correlate independently supplied systems. Independent preparation can therefore exclude this construction. Second, a state steady under the free Hamiltonian may change under a particular contact. The [two-rail example](../frontiers/CONTACT.md#one-experiment-two-meanings-of-stationary) achieves perfect parity guessing in one additive energy sector, yet forcing the input to be fixed by that very balanced exchange limits guessing to chance. A bare claim of having excluded “stationarity” would conflate different null hypotheses.

### A concrete operational advance to check for priority

The [two-delivery protocol](../frontiers/VISIBILITY.md) gives each of two observers a clock, then a meter. At the handoff each can apply an energy phase to their own clock and **every connecting system at their site**. The subsequent local binary measurements preserve that site's clock-plus-meter energy. The target clock pair $\rho$ and meter pair $\tau$ are independent. The rival may retain arbitrary finite correlated links, but fresh resources must be independent, the delivery machine cannot reach back into the clocks, and there is no bypass for phase information. The same rival must fit every setting.

Write $(a,b)$ for the two local energy changes of an entry $\rho_{ij}$ and $(c,d)$ for those of $\tau_{rs}$. The proposed target excludes every stationary handoff in this class exactly when some entries satisfy

$$
\rho_{ij}\tau_{rs}\ne0,\quad a+c=b+d=0,\quad a+b\ne0.
$$

The middle condition makes the entry accessible to both local readers. The last makes it sensitive to a common phase turn of the clocks. Turning both switches together cannot change a stationary handoff, since the turn acts on its entire energy. On the target, calibrated comparisons change agreement by at least $2|\rho_{ij}\tau_{rs}|$. If no entry qualifies, dephasing each source separately by its own total energy preserves every accessible entry and gives a common stationary fit. [Classification proof](../formal/ClockInterveneClassification.lean) · [Local witness](../formal/ClockInterveneModesTest.lean)

Frequency selection itself is established work. [Marvian and Spekkens, §II](https://arxiv.org/pdf/1312.0680#page=5) decompose asymmetry into modes and give the tensor-product rule. [Carmo and Soares-Pinto, §§III–IV](https://arxiv.org/pdf/2007.15592#page=2) treat shared asymmetry and the role of energy gaps in relational clocks. [Shiraishi and Takagi, Definition S.6](https://arxiv.org/pdf/2308.12338#page=11) use integer combinations of coherent gaps. The distinctive combination here is a necessity **and** sufficiency statement against one common stationary handoff, local binary access with a guaranteed margin, and an explicit admissible alternative whenever the test fails.

Three refinements make the claim experimentally sharper.

1. **Several copies.** The [finite-batch criterion](../frontiers/COPIES.md) intersects the rational spans of the two lists of local change vectors, requiring a common vector off the line $a+b=0$. This follows by clearing denominators, reversing entries and padding with diagonal terms. For the specified two-level entangled pairs with gap ratio $p/q$ in lowest terms, the first useful batch has $\max(p,q)$ copies of each pair. No finite batch works for an irrational ratio with exact conservation. These are joint measurements within each lab. Pooling separate trial results cannot implement them.
2. **A statistical test.** With $m$ independent uniform settings per observer and $n$ repetitions of four fixed comparisons, [the decision rule](../frontiers/DECISION.md) gives a stationary pass bound $(2m-1)/m^2$, even with correlations across the batch. There are only $2m-1$ possible differences and the distribution must be identical within each difference class. The proposed source passes with probability at least $1-(m-1)r^n$, where $r<1$ is the largest overlap of distinct one-round distributions within a class. This latter bound uses independent target copies. Increasing $n$ alone leaves the stated stationary ceiling fixed.
3. **Unread link records.** A [different protocol](../frontiers/LINK_RECORDS.md) writes a private deterministic energy label on each link before the meters arrive and turns the clocks afterward. For the chosen gap $\Delta$, the rule $\lfloor2e/\Delta\rfloor\bmod4$ prevents the two links from jointly hiding that gap. Four symbols per side suffice and three per side fail on a ten-level example for fixed deterministic rules with the same alphabet size. The independent target gives 75% versus 25% agreement, whereas a stationary handoff gives equal rates. The [coherence estimate](https://arxiv.org/pdf/1707.05282#page=6) is related to Ringbauer et al., Eq. (9). The [ten-level obstruction](../formal/ClockInterveneTenRungs.lean) is the more specific candidate. A [reversible phase test](../frontiers/PULSES.md) can give the separation without writing a record. That control directly limits any interpretation in which the act of measurement is essential.

The ideal result establishes coherence and rules out a specified source at an already ordered handoff. It leaves open whether any physical implementation satisfies the isolation and calibration premises. A hidden common reference or an unmonitored path can change the answer. [Boundary analysis](../frontiers/OUTSIDE.md)

### What changes when two suppliers work independently?

Now fix the hardware and omit the intermediate turn. Let $V(R)$ retain only entries of the input $R$ that preserve energy separately at each site. For each lab, $\sum_e d_e^2$ calibrated binary questions suffice, where $d_e$ is the dimension at local energy $e$. The agreement rates for all pairs of questions recover $V(R)$. Thus a single allowed stationary state $S$ fits every finite adaptive transcript exactly when one can find it with $V(S)=V(R)$. This uses branch maps commuting with local energy deletion and invariant final effects. It concerns true probabilities. A finite list of settings still needs enough trials to estimate their probabilities. [Finite criterion and error bounds](../frontiers/QUESTIONS.md)

Suppose one supplier prepares $a^{-1/2}\sum_i|i,i\rangle$ on the clocks and the other independently prepares the analogous pair on $b$ meter levels. Compare against products of separately stationary pairs, including mixtures of such products. Each pair can be entangled across the labs. Assume distinct levels within each individual device and let $m_s$ count the local configurations $(i,j)$ with $h_i+k_j=s$. At false-positive limit $\alpha$, the [optimal detection probability](../frontiers/FRONTIER.md) is

$$
B(\alpha)=\frac1{ab}\sum_s m_s\min(1,\alpha m_s).
$$

Every definite configuration is an allowed rival. Hence each diagonal acceptance probability is at most $\alpha$, and positivity bounds every matrix entry in magnitude by $\alpha$. This proves the upper bound in each group of $m_s$ matched configurations even for a conserving joint detector. A single pair of local Fourier measurements in conjugate bases within each group reaches the whole curve by changing only the scoring rule. The nontrivial check is that coherent stationary pairs cannot beat the false-positive budget. Positivity after transposing the entire meter pair bounds each contributing term by two crossed diagonal probabilities. Nondegeneracy ensures each diagonal is counted at most once in each sum. [Matching energy spacings maximize the curve](../frontiers/DESIGN.md) at every budget. For equal priors and $a=b=d$, the optimal worst-case success is $29/36$ at $d=6$, and the error is asymptotic to $(9/32)^{1/3}d^{-2/3}$.

[Heaney, Lee and Jaksch, §§II–III](https://arxiv.org/pdf/1006.2759#page=2) use two systems to perform local tests under a particle-number restriction. [Zhu and Hayashi, Eq. (43)](https://arxiv.org/pdf/1901.09772#page=5) give the conjugate-basis test. [Regula et al., Proposition 2](https://arxiv.org/pdf/1711.10512#page=4) relate coherence distillation to hypothesis testing with diagonal constraints. The candidate advance is the exact optimum against the stated suppliers, attained locally for every budget with the same apparatus. It tests a property of the preparation. No intermediate reading is needed.

Allow both suppliers a common random time shift and discard its value. The resulting mixture is stationary and all conserving tests give the target probabilities. Two distinct local results quantify what must be hidden.

* For the [repeated Bell-pair experiment with $m$ phase settings](../frontiers/PHASE_COST.md), after sufficiently many repetitions the minimum uncontrolled quantum dimension is $m$. The matching construction also uses freely chosen accessible memory levels and gives the meter source joint access to that memory and the hidden system.
* For a [different experiment with $m$ levels and reversed meter energies](../frontiers/SHARED.md), exactly $2m-1$ forgotten classical values are needed. Each value allows a product preparation whose factors may have coherence. Only the mixture must be stationary. Keeping the value in an accessible energy-neutral register forces stationarity in each branch and removes this explanation.

## 6. How far coherent records can take the argument

**The calibration of the observer matters.** Applying the same Pauli question twice to a maximally mixed qubit through an identity channel yields perfect agreement for $X,Y,Z$. A single common two-qubit state with the same calibrated axes cannot do this, since $X\otimes X+Y\otimes Y+Z\otimes Z=2\,\mathrm{Swap}-I$ has largest eigenvalue 1. Allow the first question to be transposed and a Bell pair gives the full table instead. [Ried et al., Table I](https://arxiv.org/pdf/1406.5036#page=6) · [Costa et al., Eqs. (2)–(7)](https://arxiv.org/pdf/1710.01776#page=2) · [Tolotti, Blank-Matthews and Parzygnat, 2026 preprint, Proposition III.5](https://arxiv.org/pdf/2610.10004#page=9). For depolarizing visibility $v$ and maximally mixed input, the threshold $v=1/3$ in `clock-flow/ObserverSources.md` follows from that last proposition with $\lambda=1-v$.

**A coherent witness can exclude a restricted rival.** In `clock-flow/Remote.md` a hidden-side reader can reproduce every retained block $K_{si}R K_{tj}^\dagger$ of a fixed input $R$ exactly when the unconditioned visible marginal $\sum_i K_{si}R K_{si}^\dagger$ is independent of the setting $s$, if that marginal is free. Purifying the common marginal and matching Gram matrices gives the result. Matching off-diagonal blocks between different commands and conserving each specified charge demand more than reproducing ordinary steering data. For the conserving construction, the source and each resolved matrix must commute with every specified charge. Distinct charges need not commute with each other.

Now require two hidden unitaries to be reused in both individual commands and their product. Transposition reverses products. For the branch's particular anticommuting visible pair, let $a,b,c$ denote rejection rates for the two individual tests and the product. With $p=1-2a,q=1-2b,r=1-2c$, `clock-flow/MirrorRegion.md` gives the exact region

$$
p^2,q^2\le1,\qquad (r+pq)^2\le(1-p^2)(1-q^2).
$$

Necessity is the Gram determinant for three real unit vectors. The proposed compensating-charge construction attains the region. Individual rejection rates at most 1% force product rejection at least 96.04%. This is a candidate sharp discrimination result under coherent controls, with reuse and reference phase held fixed. Independent hidden controls for each whole command remove the obstruction.

**Order witnesses have different targets.** [Van der Lugt, Barrett and Chiribella, Theorem 1, Eq. (6)](https://arxiv.org/pdf/2208.00719#page=3) supply the sharp $7/4$ bound under definite order, relativistic causality and free interventions. The [local reversal experiment, §§743–747](../formal/EMERGENCE.md) predicts a score changing from approximately 1.6768 with a copy kept to 1.8536 after coherent reversal. Its useful additions include the independent tick challenge, the whole-table simulator for its specified family, and a stationary counterexample. The reversal trials use reversible premeasurement with no uncontrolled copy. A causal inequality violation tests its precise hypotheses. It cannot identify the origin of the two intervention slots. [Proof map and boundaries](../formal/README.md#reversing-a-clock-record)

**The remaining inference is about occurrence.** In [§766](../formal/EMERGENCE.md) the same notebook marked `111000` is compatible with a predecessor `110000`, a predecessor `111100`, or no change. Opposite assignments extend to inverse local permutations. The stationary state, law and present evidence stay fixed. [§810](../formal/ClockOverlapPadUniversal.lean) goes further in a specified comparison by allowing a unique neighbor that already answers every lamp question the present record settles. In `clock-flow/GroundMap.md` the reflection $2G-I$ can encode a channel through its action on a postulated blank while acting identically on every occupied ground vector. The blank is identified by an explicit structural rule. Its previous occupation is a separate hypothesis.

There is a precise alternative if the aim is an actual trajectory. Supply a law for histories and test what it adds. For instance [Dürr, Goldstein, Tumulka and Zanghì, Eqs. (109)–(114)](https://arxiv.org/pdf/quant-ph/0407116#page=39) distinguish matching a probability current from selecting minimal jump rates. Equal opposing flows can be added while preserving the same net current. A zero current can describe a frozen configuration or symmetric jumps. The additional law would need to include the detector for any claim about observed transitions.

### Can a circulating current settle the question?

Here the branch gives a particularly direct counterexample. For $[H,\rho]=0$ let $E_i,p_i$ be their simultaneous energy and population labels. For orthogonal rank-one projectors define the current $J(P,Q)=2\operatorname{Im}\operatorname{tr}(PHQ\rho)$. Ask whether the forward pair probability minus the reverse pair probability equals $\tau J(P,Q)$ with one fixed $\tau\ne0$.

* **Two sharp readings.** Use a Lüders first measurement, one fixed channel $\Phi$ seeing only the resulting state, then the same measurement again. The predicted difference is $\operatorname{tr}(\rho P)\operatorname{tr}[\Phi(P)Q]-\operatorname{tr}(\rho Q)\operatorname{tr}[\Phi(Q)P]$. In `clock-flow/SharpCurrent.md` six bases on a suitable triple of levels rule out every such channel whenever $J$ is nonzero somewhere. A device learning the basis separately need not obey these equations.
* **Two coexisting records.** Instead measure a bipartite state $\Omega$ with both marginals $\rho$. The [quantum coupling problem](https://arxiv.org/pdf/2105.06922#page=3) now has extra linear constraints. In `clock-flow/JointCurrent.md` a single $\Omega$ giving $\operatorname{tr}\Omega(P\otimes Q-Q\otimes P)=\tau J(P,Q)$ for all these projectors exists exactly when there are real $g_i$ with
  $$
  \sum_j|\tau(p_i E_j-p_j E_i)+g_i-g_j|\le2p_i\qquad\text{for every }i.
  $$
  One can make $\Omega$ stationary under the sum of the two Hamiltonians. For $p=(4,7,9)/20$, $E=(0,-1,5)$ and $\tau=1$, mix $(|ij\rangle-i|ji\rangle)/\sqrt2$ on the ordered pairs $(0,1),(1,2),(2,0)$ with weights $0.1,0.6,0.3$. This stationary state passes every comparison. The specified sequential model fails.

The signed differences alone carry no proof of a jump. The comparison also differs from [Song and Parzygnat, Eqs. (2)–(4) and Theorem III.1](https://arxiv.org/pdf/2507.14278), where the data include expectations of products of Pauli outcomes. Replacing the sharp first reading or the measured statistics changes the compatibility problem.

## 7. Which next results would change the assessment?

| Priority | Test or theorem | A convincing result |
|---|---|---|
| 1 | **Allow an imperfectly isolated handoff.** Bound the dependence of incoming fresh systems on the retained links and allow a measured error in each phase operation. | Find the smallest worst-setting distance between the target and the enlarged stationary class. Exhibit a rival that attains it, including the point where an unmonitored reference restores a perfect fit. |
| 2 | **Keep both readers covariant and sharp.** Require the same clock translations, fixed physical record observables, uniformly low conditional variances and a bound on near-recurrences. Omit the shared frequency-one reference of §5b. | Derive a finite-error bound on alignment up to origin and reversal, or give two incompatible orderings satisfying all these tests. The known rephasing example loses sharpness. |
| 3 | **Test control reuse without granting it.** Permit an imperfect common implementation of the two individual settings and their product, with an independently measured calibration error. | Bound how the 96.04% floor degrades. Include an explicit setting-dependent rival as a control. A discrepancy that disappears when the rival learns the whole command would locate the useful resource. |
| 4 | **Infer a history from near-extremal static data.** Use endpoints whose probabilities nearly saturate the graph bound below and add independently measurable local observables. | Control the recovered intermediate operations on a specified input space, up to quantified coordinate freedom, or construct near-extremizers with nearly identical weights and inequivalent observable dynamics. A bound on layer weights alone leaves the operations undetermined. |

These are proposed research tests. The strongest claim currently supported here concerns **the power and limits of a specified observer to reject explanations**. Any claim that a measurement causes time to start needs two physical accounts making different predictions under the same controls, including how the controls become available.

## Appendix. An earlier graph theorem gives the scalar clock gap bound

This comparison affects what can be claimed for [*Relational Time*, §§8b–8d](../relational-time/histories.tex) and `clock-flow/Distance.md`. The following reduction is a written derivation for this review. It makes the relation stronger than a shared use of Chebyshev polynomials.

### What was known

A history of an ordered circuit can be the ground state of a propagation Hamiltonian. Local versions can use separate clocks. [Breuckmann and Terhal, §§1.2–1.5](https://arxiv.org/pdf/1311.6101#page=5) · [Bausch and Crosson, §6.3](https://arxiv.org/pdf/1609.08571#page=27). The latter use graph distance and Chebyshev filtering for arbitrary Hermitian clock matrices. Other known constraints concern [exact GHZ states and few-body terms](https://arxiv.org/pdf/1105.0587#page=2), [separated macroscopic branches](https://arxiv.org/pdf/1606.07712#page=2), [spectral cuts, Crosson and Bowen, Theorem 1](https://arxiv.org/pdf/1703.10133#page=2), and [families of circuit encodings, González-Guillén and Cubitt, Theorem 7](https://arxiv.org/pdf/1810.06528#page=8). Bounds on families of long computations need different hypotheses from one finite set of agreeing registers.

The closest scalar result is [Chung, Grigor’yan and Yau, *Eigenvalues and diameters for manifolds and graphs*, §4, Theorem 4.3 and Eqs. (4.12)–(4.13)](https://www.math.uni-bielefeld.de/~grigor/eigenbig.pdf#page=20). It generalizes the diameter argument of [Chung, Faber and Manteuffel, Theorem 5.3](https://fanchung.ucsd.edu/mypaps/fanpap/126diamlaplacian.pdf#page=5). Use the normalized Laplacian of a connected finite weighted graph. Write $\gamma,\Lambda$ for its first positive and largest eigenvalues, $0<\gamma<\Lambda$. Let two sets at distance at least $d\ge2$ have fractions $a,b$ of the total degree measure. Put

$$
m=d-1,\qquad t=\frac{\Lambda+\gamma}{\Lambda-\gamma},\qquad
\kappa=T_m(t)=\cosh(m\,\operatorname{arcosh}t).
$$

Theorem 4.3 says precisely

$$
ab\kappa^2\le(1-a)(1-b).
\tag{1}
$$

Indeed subtract one from the distance bound, multiply by $\operatorname{arcosh}t$ and take the hyperbolic cosine. The ground vector of the symmetric normalized Laplacian has components proportional to square roots of degrees, so $a,b$ are the ground probabilities of these regions. The graph result is a special case of the local scalar assertion.

### Why the graph theorem also implies the finite Hermitian scalar assertion

Let $H\ge0$ be finite Hermitian with positive spectrum in $[\gamma,\Lambda]$. Write $W$ for an isometry onto its entire kernel. Suppose $A,B$ are orthogonal projections with $BH^jA=0$ for $0\le j<d$ and $W^\dagger AW=aI$. For a unit input $u$ set $b=\|BWu\|^2$. The cases $a=0,1$ or $b=0$ are immediate. Assume otherwise.

1. **Reduce to a path.** Start with $e_0=AWu/\sqrt a$. Orthogonalize $e_0,He_0,H^2e_0,\ldots$ up to the first dependence. Their span is invariant. The projection of $e_0$ onto the kernel is $\sqrt a\,Wu$, since $WW^\dagger AWu=aWu$. This projection belongs to the span by finite spectral interpolation. It spans the entire kernel there. Hermiticity gives a tridiagonal restriction $J$, and phases of the basis vectors can make every neighboring entry strictly negative. The ground vector $h$ in this basis can be chosen strictly positive, by applying Perron–Frobenius to a sufficiently large scalar shift of $-J$. In particular $h_0^2=a$. The first $d$ basis vectors are killed by $B$, hence $b\le b'=\sum_{i\ge d}h_i^2$. If the path ends earlier, $b=0$.
2. **Represent the path by a loop-free graph.** Pick
   $$
   \Lambda^{-1}<s<\min\{1/\gamma,\,1/\max_i J_{ii}\}.
   $$
   Such a choice exists because a basis vector of this irreducible path cannot be a top eigenvector, so each $J_{ii}<\Lambda$. Set $D=I-sJ$. It is entrywise nonnegative and $Dh=h$. Replace each position $i$ by $q\ge2$ vertices, with $1+1/(q-1)\le s\Lambda$. Connect every pair in distinct neighboring cells $i,j$ with weight $D_{ij}h_i h_j/q^2$. Between distinct vertices within cell $i$ use weight $D_{ii}h_i^2/[q(q-1)]$.
3. **Check spectrum, measure and distance.** Each vertex in cell $i$ has degree $h_i^2/q$. On normalized cell indicators the symmetric normalized Laplacian is $I-D=sJ$. On the zero-sum subspace of cell $i$ its eigenvalue is $1+D_{ii}/(q-1)$, in $[s\gamma,s\Lambda]$. Thus all positive eigenvalues lie in this band. The first cell and the tail from cell $d$ have weights $a,b'$ and distance $d$. Apply the graph theorem. A narrower actual spectral band only increases $\kappa$, and decreasing $b'$ to $b$ preserves (1).

The argument applies to arbitrary complex $H$, ground degeneracy and separation by cancellations of matrix powers. This establishes two-way implication for the **scalar bound**. No physical graph interpretation of the transformed path is required.

### The multi-tick bound follows as well

Use the hypotheses of [§8c](../relational-time/histories.tex). There are $r$ registers, at most $k<r$ readings change per matrix element, disagreement has probability $\epsilon<1$, and no unanimous reading has conditional weight above $1/2$. Shift the ground energy to zero. A degenerate ground space already gives zero gap when eigenvalues are counted with multiplicity. For a unique ground vector $\psi$, write $g$ for its normalized unanimous projection. Rephase the unanimous components to obtain $v\perp g,\psi$ using the polygon condition on their weights. The two unit vectors have equal moments of $H$ through $n=\lfloor(r-1)/k\rfloor$ since these powers cannot connect distinct unanimous sectors.

On the direct sum $H'=H\oplus H|_{\psi^\perp}$ use the endpoint vectors $(g\oplus v)/\sqrt2$ and $(g\oplus(-v))/\sqrt2$. They are orthogonal and their cross moments vanish through $n$. Both have ground weight $(1-\epsilon)/2$ on $\psi\oplus0$. Equation (1) with $d=n+1$ gives $\kappa\le(1+\epsilon)/(1-\epsilon)$, hence

$$
\frac{\Delta}{E_{\max}-E_0}\le
\tanh^2\!\left(\frac{\operatorname{arctanh}\sqrt{\epsilon}}{n}\right).
$$

If all positive energies coincide, the ground projection is affine in $H'$ and the cross-moment condition already gives a contradiction. Applying the same reasoning to $(H-EI)^2$ changes $k$ to $2k$ and yields the manuscript's interior-energy bound when $r>2k$. This reduces the inequalities to earlier spectral mathematics. The [attaining examples in §8d](../relational-time/histories.tex) address a separate sharpness question, with restrictions on how many readings change and unrestricted controls on the remaining registers.

### What is left to evaluate on the branch?

* **Necessity of the operator bound is close to the same proof.** For $M=W^\dagger AW$ and $N=W^\dagger BW$, define $X=AW$, $Y=BW$ as maps into the respective ranges. The same Chebyshev filter acts as $\kappa$ on the kernel and has norm at most one on its complement. Its cross block vanishes. Cauchy–Schwarz on the complement gives positivity of
  $$
  \begin{pmatrix} I-XX^\dagger & \kappa XY^\dagger\\
  \kappa YX^\dagger & I-YY^\dagger\end{pmatrix}.
  $$
  Taking the Schur complement gives $Y[I+\kappa^2 M(I-M)^{-1}]Y^\dagger\le I$, equivalently $N\le (I-M)[I+(\kappa^2-1)M]^{-1}$. To handle eigenvalue one of $M$, first replace $X$ by $\alpha X$ for $0<\alpha<1$. The block stays positive by congruence and adding $(1-\alpha^2)I$ in its upper corner. Then pass to the continuous limit.
* **More promising candidates are sufficiency and reconstruction.** In `clock-flow/Distance.md` §§2–5, every feasible pair of effects can be realized with extra states. Equality with scalar left weight forces a path on the occupied layers when separation comes from graph distance. The note also bounds the error of each intermediate cut by a square root of the endpoint deficit, with a matching obstruction to a linear estimate. The derivation leaves extra modes and arbitrary layer-dependent input rotations free. Consequently even a forced path carries no unique gate sequence or preferred future. The note identifies the graph interpretation, general dilation and tensor-product assembly as written arguments.

**Numerical check of the reduction.** I separately constructed 144 loop-free weighted graphs from the path recipe of `clock-flow/checks/distance.py`, using $d=2,\ldots,7$, $t\in\{1.1,1.3,1.6,2\}$ and $a\in\{0.15,0.5,0.7\}$. For each, I compared the equality path to a rotation of its first two excited spectral amplitudes by $-0.13$ radians. I took $J=tI-T$, $\gamma=t-1$, $\Lambda=t+1$, $s$ the midpoint of the displayed interval and $q=1+\lceil1/(s\Lambda-1)\rceil$. NumPy 2.3.5 confirmed the degrees, extremal eigenvalues and (1) on all instances up to numerical precision. The largest absolute residual in the 72 equality cases was $1.44\times10^{-14}$. All 72 perturbed cases gave strict inequality. This finite check covers the graph construction. The reduction for arbitrary matrices is the mathematical argument above.
