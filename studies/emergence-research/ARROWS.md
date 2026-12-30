# What can a record establish about the direction of time?

A resident can have a reliable record and still be unable to say how it got there. In the [six-cell notebook](../formal/ClockOverlapReading.lean#L75), the same physical data support two accounts of whether a resident acquired an answer. In the [branch model](../arrow-of-time/Arrow_of_Time.tex#L242), a joint measurement can detect a reversal even after the clock is removed. These conclusions coexist because the second experiment asks which branch is present.

Two quantitative deductions follow from this comparison.

* [A copy outside the experiment](#how-much-can-a-copy-weaken-an-order-test) limits how decisively the complete record can reject exchanging two neighboring tests. If that copy is right 99% of the time and the original order fits perfectly, the swapped order must still score at least **97.03%**. The bound is sharp. With a [nearly perfect fit](#why-an-initially-perfect-copy-is-insufficient-for-a-noisy-list), the swapped score can approach **25%** even with a perfect initial copy. [Checking the copy during the experiment](#if-the-first-order-is-only-approximately-correct) restores a quantitative prediction.
* [A clock calibrated by its own average state](#a-limit-when-the-average-signal-sets-the-clock-rate) has a stricter limit than a freely prepared signal. Over one thermal time a reader can guess a fair bit about the date with at most **69.93%** success, even with arbitrary finite dimension. This assumes every trial counts and the average state generates the signal's modular flow.

These are written mathematical deductions in a private research note. The nearby formal results are linked where used. Neither calculation demonstrates that reading a clock starts time. The literature search was targeted through 29 December 2026 and cannot establish priority. Recent preprints are identified by specific results in the linked versions.

## Four different tests for an arrow

| Question | Evidence | What must already be specified |
| --- | --- | --- |
| Can one distinguish a state from its reversal? | A reversal-odd observable has a nonzero expectation in one branch. | Which operation reverses the system, which branch is sampled and which observables are accessible. |
| Can one guess which way a process ran? | A forward record and a reversed record have different likelihoods. | How the two experiments are prepared and how to reverse the controls, outcomes and ordering. |
| Can several observers read the same fact? | Disjoint fragments independently permit accurate decisions about that fact. | Which fragment each observer receives and which measurement each can perform. Their errors may be correlated. |
| Can a reader estimate duration? | A change in state, a count, or a sequence of record probabilities has a calibrated distribution. | A choice of generator or record process, the readout, and a scale for comparison. |

### Symmetry and the missing boundary condition

[Gell-Mann and Hartle, §III, Eq. (3.1)](https://arxiv.org/pdf/gr-qc/9304023#page=7) weight a candidate history with a positive operator at each end. Interchanging the two and reversing the product leaves the trace expression unchanged. Taking the final operator proportional to the identity recovers the familiar asymmetry. Their class operators already contain a sequence. [Al-Khalili and Chen, §§2–3](https://arxiv.org/pdf/2405.03418#page=6) distinguish low thermodynamic entropy relative to macrostates from low entanglement relative to a specified tensor decomposition. Establishing one calls for different evidence from establishing the other.

A second subtlety appears in [Guff et al., Eqs. (31), (54)–(55) and (63)](https://arxiv.org/pdf/2311.08486#page=9). Under their bath and weak-memory assumptions, the dissipative term has opposite signs on opposite sides of the preparation time. Relaxation can occur away from that time in either direction. This is a two-sided description relative to a selected origin. It supplies no general inverse dissipative channel on arbitrary later states.

[Susskind, §4.2, Eq. (4.7) and following discussion](https://arxiv.org/pdf/2601.01666#page=25) uses a correlation of two time-reversal-odd quantities in a de Sitter argument. Its persistence over large separations is an assumption there. The repository's [finite network and ordered limit, §§1–8](../arrow-of-time/Arrow_of_Time.tex#L25) use a different mechanism. Reversal preserves the finite state and exchanges its branches. The ordered many-body law supplies the alignment. With frequencies 1, 1 and 2 the three-cell observable commutes with the data energy because $1+1-2=0$. Its limiting mean within a branch is $\pm m^3/4$ for order parameter $m$. Changing the time origin cannot change it. The [Lean scope, §17](../arrow-of-time/Arrow_of_Time.tex#L369) separates the resonance identities from the limiting many-body argument.

The [clock-change counterexample, §1](../clock-choice/What_Survives_a_Clock_Change.tex#L21) keeps that sign and suppresses the entropy contrast per cell between opposite readings. The modified reader mixes macroscopically distinct records, which can be detected in its within-reading variance. Compare a physical reversal, a shift of origin, a different clock measurement and a different tensor split separately. A branch sign by itself fixes no permanent increase in entropy around a recurrent orbit.

### A statistical direction requires two experiments

[Feng and Crooks, Eqs. (1)–(2)](https://arxiv.org/pdf/0809.0025#page=2) use the Jensen–Shannon divergence between a trajectory distribution and the reversed trajectories from a conjugate protocol. With equal prior odds this measures information about the protocol label. The conjugate experiment starts in its own equilibrium preparation. [Dressel et al., Eqs. (2)–(3)](https://arxiv.org/pdf/1610.03818#page=3) instead compute a forward/backward likelihood ratio for continuous quantum measurement. In their example the detector signal changes sign under reversal. [Harrington et al., Fig. 1 and the trajectory analysis](https://arxiv.org/pdf/1811.07708#page=2) implemented such a comparison on a superconducting qubit.

This suggests a control for the [clock-return experiment](../frontiers/PASSAGE.md#how-much-extra-loss-could-the-return-test-hide). Specify both preparations, the reversed apparatus and the treatment of missing reports before collecting records. A classifier that recognizes different initial labels or different losses can predict the protocol even if the intervening dynamics are reversible. A return probability alone cannot locate a dissipative process in the reader, its surroundings or the source.

## When a record gives evidence about the past

[Mlodinow and Brun, §§II–III](https://arxiv.org/pdf/1310.1095#page=3) require a memory to work across changes in the recorded system without separately tuning its preparation. Their argument assumes a robust thermodynamic arrow and even permits reversible memories. [Wolpert and Kipper, Definitions 1–3](https://arxiv.org/pdf/2309.10927#page=11) distinguish an informative correlation from a memory for which an initialized condition at another time can itself be inferred. Their Type-3 argument draws on the physical processes that prepare that condition. The definition alone supplies no universal sign of time.

The [local reversible writer](../frontiers/MEMORIES.md) makes this distinction operational. An unknown memory position that is classical even jointly with the source can preserve the independence test. A coherent uniform superposition is unchanged by the writer's shifts. The prescribed final statistics also agree whether the recorded positions are read early or late. Testing the memory's marginal alone misses correlations that invalidate a preparation claim. See the formal [deferred-read calculation](../formal/ClockInterveneFreshDeferred.lean) and [coherent control](../formal/ClockInterveneFreshTransparent.lean).

[Martellini, Assumption II.1, Theorem III.2 and Theorem IV.1](https://arxiv.org/pdf/2607.25307v3#page=4) takes persistent, nested record algebras as an input. If a duration increment depends only on conditional Born probability, adds under sequential refinement of the same recorded fact, and satisfies regularity and nontriviality, it is $-\lambda\log p$ for a positive scale $\lambda$. The mean total is $\lambda$ times joint Shannon entropy in nats. A certain copy adds zero. A fresh fair coin adds $\lambda\log 2$ even if it says nothing about the clock. Moreover the final sum is $-\lambda\log P(x_1,\ldots,x_n)$ under **every** ordering of the factors of the same joint law, by the probability chain rule. Intermediate values can differ. The total cannot select a permutation of an undated notebook. Different physical instruments can change the joint law, which is a different test.

### Decoherence, redundancy and accessibility

1. **A formal record.** [Hartle, Eq. (3.12)](https://arxiv.org/pdf/1608.04145#page=9) equates a record projection acting on the state with the branch vector for a specified history. [Riedel, Zurek and Zwolak, §IV, Eq. (51)](https://arxiv.org/pdf/1312.0331#page=10) tie the partial-trace consistency condition to the distinguishability of histories in a fragment. A local record is sufficient, with a converse for pure global states. These results take a candidate history family as given.
2. **Information another person can read.** [Brandão, Piani and Horodecki, Theorem 1 and §C](https://arxiv.org/pdf/1310.8640#page=5) approximate most single-output channels by measuring a common observable and preparing output-specific states. Those output states might carry almost no information about the result. For stronger independence assumptions with more than two fragments, see [Le and Olaya-Castro's correction to Eq. (9)](https://arxiv.org/pdf/2101.10756). Pairwise conditional independence can miss joint correlations.
3. **Information about a past event.** [Strasberg, §§III and V, Eqs. (32)–(34), (49)](https://arxiv.org/pdf/2610.09845#page=12) bounds conditional entropy using overlaps of classical record distributions and treats several events with assigned times and propagators. [Strasberg, Schindler, Wang and Winter, §IV](https://arxiv.org/pdf/2601.19703#page=5) separate near-orthogonality for each pair from identifying a member of a large set. Their asymptotic discrimination calculation uses a random-state model. A simple check is that $N$ equally likely states in dimension $d$ have success at most $d/N$, since $\rho_i\le I$ and the decision effects sum to $I$.
4. **A mechanism that creates records.** [Gu, Theorems 1–2](https://arxiv.org/pdf/2608.00365#page=3) gives sufficient conditions for strong quantum Darwinism under nondemolition product monitoring. The observed fragment must distinguish pointer labels while the omitted part suppresses residual coherence. For Abelian phase monitoring the available local asymmetry also bounds the information. The [two-qubit memory control](../frontiers/CLOCK_PRIORITY.md#4-does-damage-to-a-clock-prove-that-a-record-exists) holds the entire reduced clock channel fixed while varying the memory's trace distance from zero to a positive value. Loss of interference alone fails as a test for a readable memory.
5. **A choice of histories from dynamics.** [Ormrod et al., Theorems 3.2 and 6.1, Eqs. (53)–(54)](https://arxiv.org/pdf/2605.07090#page=26) obtain a probability law using algebras selected by a unitary circuit and its reverse. The circuit, subsystem choices and connections are supplied. In a spatially organized state, [Riedel's compatibility condition](https://arxiv.org/pdf/1608.05377#page=3) instead restricts how record regions can cover each other. Both approaches give useful restrictions to test before inferring a unique history from agreement.

## How much can a copy weaken an order test?

The [repository's history score, Eq. (1)](../../processed/observer-arrow/history/README.md#1-what-an-order-is-supposed-to-explain) compares permutations of a fixed bank of binary projective tests. For a proposed list $\pi$, let $C_z^\pi$ apply the tested projectors $E_i^{z_i}$ in that order. Let $F_z$ be the product of the mutually commuting report projectors $F_i^{z_i}$. The score is

$$
 S(\pi)=\sum_z\|F_z C_z^\pi\sqrt{\rho}\|_2^2 ,
$$

where $\|\cdot\|_2$ here denotes Hilbert–Schmidt norm. The [exact-order argument](../../processed/observer-arrow/history/Exact.md) proves that $S=1$ forces $C_z^\pi\sqrt\rho=F_z\sqrt\rho$, also on every sublist by summing omitted outcomes. It shows that sufficiently many perfect copies outside the tests can make every permutation exact. The [algebraic identities](../../processed/observer-arrow/history/Records.lean) are separate from the following quantitative extension.

**Sharp bound for one swap.** Suppose $\pi$ scores one. Exchange adjacent tests $i,j$ to obtain $\pi'$. A binary measurement $W$ guesses the report of $j$ with error $\epsilon$ on the original state. Assume its projections commute with every test and every report. A separate fragment with a binary positive-operator-valued measurement also qualifies by adding a local ancilla to realize the measurement projectively. Then

$$
 \boxed{1-S(\pi')\ \le\ 3\epsilon(1-\epsilon).}
$$

No independence of the copy's errors is required. The result concerns the probability of matching **all** reports in one specific score. It does not estimate an actual probability that one event happened first.

**Proof.** Write $D=E_i^+-F_i^+$. It is a Hermitian contraction. Fix a prefix report string $t$ before the pair and a guess $w$. In Hilbert–Schmidt space set $x=W_wF_t\sqrt\rho$ and $q=\|x\|_2^2$. Omit zero weights. Exactness on sublists implies $Dx=0$ and $E_j^s x=F_j^s x$ for each sign $s$. Put $y=F_j^s x$ and $p=\|y\|_2^2/q$. Then

$$
 \|Dy\|_2^2=\|D(y-px)\|_2^2\le q p(1-p).
$$

Group all remaining branches for fixed $t,w,s$ into one vector with a coordinate for each outcome of $i$ and the suffix. The ideal branches start from $(F_i^r y)_r$. The swapped branches start from $(E_i^r y)_r$. In both vectors apply the same suffix tests. This preserves inner products because a complete projective split is an isometry into the direct sum of its outcomes. The first vector is ideal by exactness of the original list and the commutation of $W$. Both squared norms are $qp$. The squared distance is $2\|Dy\|_2^2$, so the real inner product is at least $qp^2$. The ideal vector lies entirely inside the correct-report subspace. Cauchy–Schwarz therefore gives at least $qp^3$ accepted weight for the swapped vector, including zero by continuity.

Sum over $s$. If $e$ is the conditional error of the guess in this group before resolving $s$, its contribution is at least $q[(1-e)^3+e^3]$. The weights $q$ sum to one and their mean error is $\epsilon$. Convexity gives the bound.

**A weaker isolation assumption for a local check.** Let $\sigma$ be the state after dephasing only the prefix reports, $R=F_j^+-F_j^-$ and $W=W_+-W_-$. For the [neighboring defect](../../processed/observer-arrow/history/Exact.md#3-price-of-rejecting-adjacent-swaps) it suffices that $W$ commutes with $D$ and the reports. Since $D\sqrt\sigma=0$ and $\operatorname{tr}(\sigma RW)=1-2\epsilon$,

$$
 d^*=\tfrac12\|DR\sqrt\sigma\|_2^2
 \le \tfrac12\|(R-(1-2\epsilon)W)\sqrt\sigma\|_2^2
 =2\epsilon(1-\epsilon).
$$

If the pre-swap defect is instead $a=\|D\sqrt\sigma\|_2^2$, the post-swap defect is at most
$\tfrac12[a+\min\{1,(|1-2\epsilon|\sqrt a+2\sqrt{\epsilon(1-\epsilon)})^2\}]$
by the triangle inequality. This last estimate requires no exact order. It bounds a local defect only.

**Both exact-order constants are attained.** Put a fair classical bit $w$ in a control and an outside copy. Use an independent fair report qubit $i$. Prepare report qubit $j$ in $|\psi_w\rangle=\sqrt{1-\epsilon}|w\rangle+\sqrt{\epsilon}|1-w\rangle$. Both reports read the computational basis. Test $j$ reads its own report. Conditional on the control, test $i$ has sign $Z_i\otimes(2|\psi_w\rangle\langle\psi_w|-I)$. The order $i,j$ is exact. In reverse, outcome $s$ of $j$ has probability $p_s=|\langle s|\psi_w\rangle|^2$. Matching $i$ projects $j$ back onto $\psi_w$, then matching the final report of $j$ costs the factor $p_s$ again. The total is $\sum_s p_s^3$. The local defect is $1-\sum_s p_s^2$. The control inside the test and the isolated copy are distinct registers.

**What to try.** Add noise only to the relation between the outside guess and the report, record the actual error, and independently check isolation. The sharp example tunes the preparation and its matched test together. For a fixed apparatus the bound is an upper limit on the penalty, with no prediction of saturation. A large penalty despite a good copy challenges exactness, isolation, projectivity or the proposed report bank. Improving a record can make the *order of its acquisition* harder to infer from this experiment.

### If the first order is only approximately correct

A nearly perfect fit to the full list does not automatically certify every sublist. There is a version with **no factor growing with the number of tests** if we measure two more probabilities. Keep the outside measurement isolated. On fresh copies, evaluate each proposed list as a sequence of projective tests, including the outside guess, and retain every trial. Write

* $\eta=1-S(\pi)$ and $\eta'=1-S(\pi')$ for the two full-list failure rates.
* $d$ and $e$ for the probabilities that the **test outcome** of $j$ disagrees with the outside guess, in $\pi$ and $\pi'$ respectively. Neither rate is defined by comparing the guess to the original stored report.

Then

$$
 \boxed{\sqrt{\eta'}\le
 \max(d,1-d)\sqrt\eta+
 \sqrt{3d(1-d)+(1-2d)(e-d)}.}
$$

For example, $d=e=0.01$ and an original failure rate of $0.001$ imply a swapped failure rate of at most $0.0415$. If only $d$ is measured, a weaker inequality is $\sqrt{\eta'}\le\sqrt\eta+2\sqrt{d(1-d)}$. Both rates can be estimated from counts without knowing the microscopic state. In an experiment use simultaneous confidence regions for the probabilities and maximize the right side over that region.

**Proof.** Stack the actual prefix vectors, split by outside guess, into a unit vector $x$ in a direct sum. Let $P_+,P_-$ be the projectors of test $i$ and let $Q_1$ be the projector for disagreement with the guess at test $j$, choosing the appropriate sign in each guess sector. Put $Q_0=I-Q_1$ and $A=\sum_r P_r Q_1 P_r$. For $g=0,1$ the original and swapped vectors just after the pair are

$$
 U_g=(Q_g P_r x)_r,\qquad V_g=(P_r Q_g x)_r.
$$

Their squared norms are respectively $p_g$ and $q_g$, with $p_1=d=\langle A\rangle_x$ and $q_1=e=\langle Q_1\rangle_x$. Subsequent splits preserve norms and inner products. Direct block multiplication in the two $P$ sectors gives
$(Q_1-A)^2=A-A^2$. Each of the two commutators $[Q_g,P_r]$ has squared norm on $x$ equal to $\langle A-A^2\rangle_x$. Consequently

$$
 \|U_g-V_g\|^2=2\langle A-A^2\rangle_x\le2d(1-d).
$$

Summing over both groups and projecting onto failed reports gives the weaker bound by the triangle inequality. For the stronger bound use the same comparison with the original vector rescaled **within each group**. In the direct sum,

$$
 \sum_g\|V_g-p_g U_g\|^2
 =\sum_g\left[(1-p_g)(q_g-p_g^2)+p_g\|V_g-U_g\|^2\right]
 \le 3d(1-d)+(1-2d)(e-d).
$$

The projection onto failed reports acts separately in each group. The rescaled original vector has failed norm at most $\max_g p_g\sqrt\eta$. Another triangle inequality proves the result. For an exact original order, the sublist equations and isolation give $d=e=\epsilon$, recovering the sharp bound. In the noisy case, assuming this equality from the original copy error alone would bypass the experimental check.

### Why an initially perfect copy is insufficient for a noisy list

With no control over the other tests, a sequence can approach perfect agreement while exchanging its final two tests reduces the limiting score to **one quarter**. This holds even when the outside observer knows the original report of $j$ with certainty.

**A universal limit.** The two commutator estimates above give $\|U-V\|^2\le4d(1-d)\le1$ for the full branch vectors. They have norm one, so their real inner product is at least $1/2$. Projecting onto successful and failed reports yields
$$
 \frac12\le\sqrt{S(\pi)S(\pi')}+\sqrt{(1-S(\pi))(1-S(\pi'))}.
$$
As $S(\pi)\to1$, the lower limit of $S(\pi')$ is at least $1/4$.

**A family reaching that limit.** Let $m$ binary prefix reports be computational bits of a register with $N=2^m$ values and uniform quantum state $|u\rangle=N^{-1/2}\sum_k|k\rangle$. Put a fair bit $w$ in a control, in the isolated copy and in report $j$ as $|w\rangle$. Report $i$ is a separate fair classical bit. The prefix tests read the usual binary projections conjugated by

$$
 V_w=(I-|u\rangle\langle u|)\otimes I+
 |u\rangle\langle u|\otimes X^w H ,
$$

where $H$ is the Hadamard on $j$. These prefix tests commute with one another and can access the control, the full prefix register and $j$. The outside copy is untouched. Finish with signs $A_i=Z_i X_j$ and $A_j=Z_j$. All reports are computational.

Since $V_w^\dagger|u,w\rangle=|u,+\rangle$, each prefix outcome $k$ has probability $1/N$ and leaves the normalized state
$$
 |k,+\rangle+|u\rangle(|w\rangle-|+\rangle)/\sqrt N .
$$
The remaining tests leave the prefix register alone. Requiring its reports to match $k$ thus selects the unnormalized vector $h=(1-1/N)|+\rangle+|w\rangle/N$ on $j$. Testing $i$ first matches its report exactly on the plus component of $h$. Testing $j$ first gives a computational outcome, then matching $i$ and retaining that $j$ report costs two factors of $1/2$. Hence, for $b=1-1/\sqrt2$,

$$
 S(\pi)=|\langle+|h\rangle|^2=(1-b/N)^2,\qquad
 S(\pi')=\|h\|^2/4=[1-2b(1/N-1/N^2)]/4 .
$$

At $N=128$ the scores are $99.54\%$ and $24.89\%$. The earlier tests have changed the relation between the stored report and the outcome. These particular tests need collective access. A different example below needs only two qubits per test.

### How many of the tests can disturb this report?

Let $k$ count just the tests whose projectors fail to commute with $R_j$. For an initial copy error of $\epsilon$ one has

$$
 d\le\eta+\left(\sqrt{\epsilon}+\sqrt{(2^k-1)\eta}\right)^2.
$$

For a perfect initial copy this gives $d\le2^k\eta$, hence $\eta'\le(1+2\sqrt{2^k})^2\eta$. With a fixed bound on $k$, the penalty goes to zero with the original failure probability even if the full list grows. In the preceding family $k=m+1$ and $\eta'/\eta$ grows proportionally to $2^k$. The order of growth is sharp. The upper bound's numerical prefactor may admit improvement.

**Proof.** Fix guess $w$ and put $v=W_w\sqrt\rho$. Separate a full outcome string $z$ into the $k$ disturbing outcomes and the remaining string $b$. Summing $C_z^\pi$ over the disturbing outcomes gives the sublist operator $C_b$, which commutes with $R_j$. Hence for each $z$ whose $j$ entry disagrees with $w$,

$$
 F_z C_z^\pi v=F_z C_b v-\sum_{t\ne z:\,t|_b=b}F_z C_t^\pi v ,
$$

where the sum ranges over the other strings retaining that same $b$. Stack the equations over such $z$ and both guesses. The first terms on the right have total squared norm at most $\epsilon$ by orthogonality of reports, commutation with $R_j$ and completeness of the sublist measurement. The second terms have total squared norm at most $(2^k-1)\eta$ by Cauchy–Schwarz, since every summand is a failed branch. The squared norm on the left counts disagreement with successful reports. Taking the triangle inequality and allowing up to $\eta$ more disagreement on failed reports proves the estimate.

**A calibration that tolerates imperfect isolation of the report.** Omit any chosen $k$ tests, run the remaining sublist on fresh identically prepared systems, and measure the final disagreement $\epsilon_B$ between the stored $R_j$ and the same detached guess, averaging over all sublist outcomes. The displayed bound holds with $\epsilon_B$ replacing $\epsilon$, even if the retained tests disturb $R_j$. The squared norm of the first terms above is bounded by exactly this sublist experiment. This uses the same fixed projectors in the retained list, with no control dependent on an omitted outcome. It still assumes the outside witness is isolated.

If direct calibration of the sublist is unavailable, set $Q=F_j^+$ and $\delta_\ell=\|[Q,E_\ell^+]\|$ in operator norm. One conservative substitute is
$\sqrt{\epsilon_B}\le\sqrt\epsilon+\sqrt2\sum_{\ell\ {\rm retained}}\delta_\ell$.
Indeed, passing $Q$ through the isometric binary split $v\mapsto(E_\ell^+v,E_\ell^-v)$ costs at most $\sqrt2\,\delta_\ell\|v\|$ in norm. The same holds for $I-Q$. Move the disagreement projector through all retained splits and use the triangle inequality.

An additional check is $|e-d|\le 2\sqrt{\eta\min(d,1-d)}$. Indeed, omitting $i$ from the original list gives the same disagreement probability as testing $j$ before $i$. Summing the two $i$ branches coherently changes $d$ by $\langle U_1,J U_1\rangle$, where $J$ interchanges their outcome labels. The accepted component of $U_1$ has zero such inner product by orthogonality of the two report sectors. Removing the failed component from the two factors separately costs at most $2\sqrt{\eta d}$. Apply the same reasoning to group zero. Thus for fixed $k$ and small original failure the sharp copy bound is stable even without separately measuring both disagreement rates.

**Two-qubit tests can still cause trouble.** Make every prefix report qubit carry the same fair bit $w$ as the original $j$ report and the isolated copy. Prefix test $r$ uses just its own report qubit and $j$. Conditional on its own bit it returns that bit on the rank-one projector onto

$$
 |\psi_r(w)\rangle=\cos(r\theta)|w\rangle+\sin(r\theta)|1-w\rangle,\qquad
 \theta=\pi/(4m),
$$

and its opposite on the complementary projector. This describes one binary projective test, diagonal on its own register. On the branch matching every prefix report, successive projections rotate $j$ to $|+\rangle$ with weight $\cos^{2m}\theta$. All other branches already fail a prefix report. Finish with the same $A_i,A_j$ as above. The two full scores are exactly $\cos^{2m}\theta$ and $\cos^{2m}\theta/4$. Each test touches at most two qubits but the number touching $j$ grows. The steering mechanism is a discrete quantum Zeno construction. Compare the continuous measurement experiment of [Hacohen-Gourgy et al., Figs. 1–2](https://arxiv.org/pdf/1706.08577#page=2). Here the score includes all trials and the angle schedule is built into the tests.

## A limit when the average signal sets the clock rate

**What thermal time supplies.** [Connes and Rovelli, §3.1 and Eqs. (42)–(44)](https://arxiv.org/pdf/gr-qc/9406019#page=18) propose to identify a state's modular automorphism group with physical time. In a full finite matrix algebra a strictly positive density matrix $\sigma$ defines $K=-\log\sigma$. In the state convention used here the flow is $\rho_u=e^{-iuK}\rho_0e^{iuK}$. It fixes $\sigma$. The maximally mixed reference gives no motion at all. For $\sigma=e^{-\beta H}/Z$ and $\beta=1/(k_B T)>0$, the physical duration corresponding to parameter width $s$ is $\hbar\beta s$. Converting this to seconds requires a calibration. [Menicucci, Olson and Milburn, Eqs. (3)–(4) and (12)](https://arxiv.org/pdf/1108.0883#page=2) explicitly discuss this scale and a relational protocol with a clock subsystem.

[Araki and Zsidó, Theorem 2.1](https://arxiv.org/pdf/math/0412061#page=7) obtain positive translations from two modular operators with a **half-sided inclusion** of observable algebras. This means one sign of modular time maps the smaller algebra into itself. That oriented inclusion is a hypothesis. In finite dimensions an invertible unitary image of a subalgebra has its original dimension, so containment in itself is equality. A strict inclusion of this kind cannot be imported into a finite clock by changing its units.

**Closest quantitative precedent.** [Cadoni, Sanna and Tuveri, §§II–III, Eq. (4), December 2026](https://arxiv.org/pdf/2612.36988v1#page=2) consider a probe $\rho_0$ moving under the modular generator of a reference $\sigma$. Its endpoint Bures angle is bounded by the path length $s\sqrt{F_Q(\rho_0,K)}/2$, in turn bounded by $s\Delta_{\rho_0}K$. The reference need not be the average of the actual probes. Their speed limit uses fluctuations, with no entropy production required. [Taddei et al., Eq. (4)](https://arxiv.org/pdf/1209.0362#page=2) give the geometric bound and [Volkoff and Whaley, Proposition 1](https://arxiv.org/pdf/1508.04181#page=4) analyze qubit discrimination at finite error.

**The additional restriction.** Keep one finite signal, one fixed orbit, and an equiprobable bit. The two conditional distributions of the date are arbitrary probability laws on $[0,s]$, $s>0$, and yield signal averages $P,N$. The receiver gets only the signal. A stationary partner supplies the dates, all outcomes count, no signal correction is allowed, and the reader can use a phase reference. Impose

$$
 \sigma=(P+N)/2>0,\qquad K=-\log\sigma .
$$

The [existing date-bit result](../frontiers/DATE_BIT.md) requires only stationarity of the mean for its upper bound. Identifying the mean with the very reference that sets the gaps makes the model smaller. In particular it is a condition on the ensemble before anyone selects successful reports. There is no requirement that each conditional state be thermal.

**Sharp result.** Optimize over finite dimensions, faithful mean states, mixed or pure seeds, date laws and readers. If $L\ge 0$ bounds the Bures path length over the full window, the best success probability is

$$
 \boxed{P_{\rm guess}^{\max}=\frac12+
 \min\left\{\frac L\pi,\frac{1}{2\cosh(\pi/(2s))}\right\}.}
$$

At $s=1$, even without a length constraint the score is at most $0.6992684\ldots$. At $L=\pi/4$ the broader stationary model achieves $0.75$ and a freely choosing sender achieves $0.853553\ldots$. A result between the first two values would only exclude the added modular calibration under the common experimental assumptions. A separate readout restricted to commute with the partner energy is more restrictive still. See [the invariant-reader criterion](../frontiers/STATIONARY_ORBIT.md).

**Proof of the cap.** The $L/\pi$ term is the [existing angular bound](../frontiers/path-capacity/AngularDecision.lean#L35). For the other term diagonalize $\sigma$ with eigenvalues $p_i$. Write $C=(P-N)/2$ and $X=\sigma^{-1/2} C \sigma^{-1/2}$. Since $\sigma\pm C$ are states, $-I\le X\le I$. With $Y=\operatorname{sign}(C)$, optimal binary success is $1/2+\operatorname{tr}(YC)/2$. Indeed the positive spectral subspace maximizes the expectation of $C$ over effects, and $C$ has trace zero.

If $C_{ij}\ne0$ then $s|\log(p_i/p_j)|\ge\pi$. On a nonzero gap the unconditional phase average must vanish. An arc shorter than a semicircle has strictly positive real part after recentering. A zero gap contributes equally to both answers. This is the [phase-arc test](../frontiers/path-capacity/DateArc.lean#L47) with a modular spectrum. Consequently on every contributing pair

$$
 \sqrt{p_i p_j}\le \frac{p_i+p_j}{2\cosh(\pi/(2s))}.
$$

Each row and column of $B_{ij}=|Y_{ji}X_{ij}|$ sums to at most one by Cauchy–Schwarz and contractivity. Applying the last inequality in $\operatorname{tr}(YC)$ gives
$\|C\|_1\le\sum_{ij}\sqrt{p_i p_j}\,B_{ij}\le 1/\cosh(\pi/(2s))$.

**Attainment.** Choose $p/(1-p)=e^{\pi/s}$ and $\sigma=\operatorname{diag}(p,1-p)$. Let $\rho_0$ have those diagonal entries and real off-diagonal $c=\min(L/\pi,\sqrt{p(1-p)})$. The endpoint at $s$ changes $c$ to $-c$. Both states are positive and their mean is $\sigma$. The best measurement reads the Pauli $X$ sign and wins with probability $1/2+c$. The squared root fidelity for a parameter shift $du$ is $1-4c^2\sin^2(\pi du/(2s))$, from the trace and determinant of the qubit product. Thus the Bures speed is $\pi c/s$ and the length is $\pi c$.

For any two such endpoints $\sigma\pm C$, a partner realizes the ensemble. Prepare $\sum_i\sqrt{p_i}|i,i\rangle$ with opposite generators $K$ and $-K^\top$, and measure the partner using effects $(I\pm X^\top)/2$, with $X$ the normalized contrast above. The joint state is stationary and the unnormalized outputs are $(\sigma\pm C)/2$. The opposite generator can be shifted by a scalar. This argument permits a nonconserving measurement on the partner. No later operation on the signal is needed.

### What if the energy levels are fixed?

For a prescribed $\sigma$ and exactly two equally likely dates $0,s$, with no additional length constraint, join indices $i,j$ precisely when $s\log(p_i/p_j)$ is an odd multiple of $\pi$. Give this edge weight $\sqrt{p_i p_j}$. Then

$$
 P_{\rm guess}^{\max}=\frac12+
 \max_{\text{disjoint pairs }M}\ \sum_{ij\in M}\sqrt{p_i p_j}.
$$

The signal must have $\rho_s-\sigma=-(\rho_0-\sigma)$, hence only edges joining opposite phases can carry contrast. Each connected component with edges consists of two sets of indices carrying antipodal phases, with every cross-pair allowed. On the two sides sort the square roots of the populations in decreasing order as $a_i,b_j$. The trace-norm upper bound above reduces on this component to $\sum_{ij} a_i b_j B_{ij}$ for the guessing advantage. Here $B$ is symmetric, so the factor $1/2$ cancels double counting. The sum over the first $r$ rows and $t$ columns of $B$ is at most $\min(r,t)$. Expanding $a_i$ and $b_j$ into successive nonnegative differences, padding by zeros, gives an upper bound $\sum_i a_i b_i$. Matching by rank attains it. Take $X$ to exchange the matched basis vectors and vanish on the unmatched ones. The partner construction then applies.

In particular a generic fixed pair of dates with no antipodal phases yields chance performance **for exact endpoint ensembles**. This conclusion need not survive imperfect mean calibration or extra dates. See [the modular study](MODULAR.md) for the further analysis and its verification limits.

## What a running clock costs

A single signal's guessing accuracy, a stream of ticks, the information stored by a reader and heat dumped into a reservoir are different observables. The experiments below make those distinctions testable.

| Primary result | What is measured or calculated | Assumption to check before transferring it |
| --- | --- | --- |
| [Erker et al., Eqs. (4)–(5), (8)–(10)](https://arxiv.org/pdf/1609.06704#page=4) | The tick rate is $1/\mu$ and the accuracy is $\mu^2/v$ for waiting-time mean $\mu$ and variance $v$. In their large-ladder approximation accuracy approaches half the entropy produced per tick in natural units. | Weak coupling, reset after emission, independent intervals, a thermal bias and a specified readout. |
| [Meier et al., Eqs. (3), (6), Fig. 3](https://arxiv.org/pdf/2407.07948#page=5) | A coherent ring with a dissipative link is predicted to achieve polynomial growth of count precision with ring size while the required entropy per tick grows logarithmically. | This is a model and scaling argument with numerical support. The control of the finite-bias correction uses finite-size numerics. A universal linear entropy ceiling would require additional hypotheses. |
| [Meier et al., 2026, Eq. (8) and §V](https://arxiv.org/pdf/2601.10785#page=4) | Correlated ticks give logarithmic growth of count variance in the ideal long-chain, perfect-transmission limit. | Finite size, imperfect transmission and temperature introduce a crossover to diffusion. Independent-interval estimates miss the covariance terms. |
| [Domínguez, Chubb and Woods, Fig. 2 and Theorems III.1–III.3](https://arxiv.org/pdf/2609.31837#page=4) | Several clocks estimate precision by count dispersion. Two equal clocks can use how long their ticks alternate and which one breaks alternation. | The two-clock bounds assume independent ticking with moment control. Event order, counting and the stopping rule are already available. |
| [Same authors, single-clock protocol, Theorem III.1 and §IV](https://arxiv.org/pdf/2609.31832#page=3) | A splitter, delayed trigger and repeated counts estimate precision with a correction for delay variance. They report an electronic implementation. | The trigger supplies physical delay and the counter can distinguish arrivals. Absence of a superior time standard still allows this timing apparatus. |
| [Yunoki and Hasegawa, Eq. (14), Proposition 1, December 2026](https://arxiv.org/pdf/2612.25951#page=4) | A Hamiltonian term commuting with the other Hamiltonian and jump operators can increase joint Fisher information without changing the available continuous record, under the stated input condition. | The bound concerns information accessible through an environmental measurement. An observer with direct access to the system has a different experiment. |

[Wadhia et al., Fig. 2](https://arxiv.org/pdf/2502.00096#page=4) report charge transport and sensor dissipation separately in a double quantum dot. The sensor bill varies dramatically with readout mode. [Gong's 2026 Comment, part II](https://arxiv.org/pdf/2605.21833#page=2) disputes interpreting the combined accounting as a fundamental cost. The apparatus-specific power measurements are useful without settling that interpretation. For erasure, [Reeb and Wolf, Theorem 3, Eq. (22)](https://arxiv.org/pdf/1306.4352#page=9) obtain $\beta Q=\Delta S+I(S':R')+D(\rho_R'\Vert\rho_R)$ for a product input with an initially thermal reservoir and joint unitary evolution. Here $\Delta S$ means the system's entropy **decrease** and $Q$ the reservoir's heat gain. That formula cannot turn the [entropy deficit of an exact ordering](../../processed/observer-arrow/history/Exact.md#3-price-of-rejecting-adjacent-swaps) into a heat-per-tick bill without a physical reset model.

The [local autonomous walk](../formal/README.md#operating-the-clock-from-inside) already provides a useful comparison. A fixed command changes a correlation using local contacts, a prepared carrier, blank registers and a drain. Its [absorption calculation](../formal/ClockLocalAbsorb.lean) concerns the time to a terminal event. Repetition requires a prescription for restoring the device and collecting fresh settings. A useful next experiment would count every interval including failed attempts, compare $\operatorname{Var}(\sum_i T_i)$ with $\sum_i\operatorname{Var}(T_i)$, and separately log readout and reset costs. A discrepancy isolates net covariance. It cannot by itself identify a quantum mechanism.

## What was checked

The comparison used the local study sources at revision `b658ca5` and primary papers linked above. The separate `codex/clock-flow` branch at `496c679` contains a related calibration question in `studies/clock-flow/Calibration.md`. It imposes an independent-spectator condition on an orthogonal fluctuation chain to restrict reparameterizations to a logarithm. The modular date test here takes that logarithm as given and adds an ensemble constraint. No branch merge or fresh Lean build is implied by this note.

Numerical spot checks used NumPy 2.3.5 and SciPy 1.17.0. They corroborate the written derivations. The checks ran transiently with seeds 29001 for the random report tests and 20261229 for modular time. This note contains the mathematical constructions, without an archived check script or physical data.

* For the copy bounds, a direct four-test calculation summed all 16 outcome strings. It checked 202 values across the two guess sectors and $\epsilon=0,0.005,\ldots,0.5$, plus 200 random exact-order cases with freely chosen action on the unused subspaces. The noisy estimate was also tested on 250 random pairs of guess sectors and 150 small perturbations of the sharp examples, each with four tests. Saturation residuals and violations were below $10^{-12}$.
* Direct prefix projections for both values of the outside guess and $N=1,2,4,\ldots,128$ gave both full-list scores to within $1.4\times10^{-14}$ of the formulas. No time evolution was simulated in this check.
* Another 400 random four-test examples varied the number of disturbing tests from zero through four. For 75 further random banks, both guess sectors and every sublist gave 2,400 checks of the omitted-test and commutator bounds. Eighteen products of steering projections, up to 1,000 steps, agreed with the two-qubit formulas within $3\times10^{-14}$.
* For modular time, the checks covered 42 qubit choices, 648 fixed spectra in dimensions 2–10, 1,401 random normalized contrasts on allowed edges, and 648 ensembles on three to seven evenly spaced dates. The matching check compared exhaustive pair selection to the score of an assignment-based construction. Extra dates used vanishing averages of roots of unity and randomized fair binary questions. The largest observed residual or upper-bound violation was below $10^{-12}$.

The open physical question is how to certify that omitting a test leaves the remaining instruments and preparation unchanged. An experimental comparison could randomize which contacts are disabled and audit the unchanged ones on separate inputs. The mathematical score takes the instrument family as fixed.
