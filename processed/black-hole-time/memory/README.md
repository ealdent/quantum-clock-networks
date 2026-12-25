# Can a silent observer keep a record without a blank memory?

**Silence and zero net emission are very different.** In a closed model with just one two-level radiation mode and a finite detector in a positive-temperature Gibbs state, a strictly nonemitting detector cannot absorb that quantum or store its occupation in the detector alone using an energy-conserving coupling. Yet an equally warm detector can hold a perfect record with **zero net energy exchange**. Its old random bit goes into the field. No blank register is supplied.

The two statements concern a precise benchmark. The more general test in §2 allows arbitrary old correlations. A record can be present with or without collapse. The correlations alone leave open whether it was written or erased.

## 1. Two undated contacts

Use a two-level exterior mode $X$ of energy gap $\Delta>0$, a hidden binary tag $K$, and an observer's full memory $M$. The tag names orthogonal hole states whose energies differ by $-\Delta$ from label zero to one. The matching of $K$ with the occupation of $X$ in one configuration is a possible pure state

$$
\sqrt{1-p}\,|0,0\rangle_{KX}+e^{i\theta}\sqrt p\,|1,1\rangle_{KX},\qquad 0<p<1.
$$

Each term has the same total energy. This represents a single fermionic occupation or a two-level approximation. It does not derive the Hawking spectrum. An unrestricted photon mode has more levels. If there are other charges, the allowed exchanges must respect them too. The examples can use detector pairs carrying the same energy and charge difference as the mode.

Take two orthogonal configurations $A,B$ and an energy-conserving unitary $U$ on $XM$, tensored with identity on $K$. Define

$$
V_\pm\psi=(|A\rangle\psi\pm |B\rangle U\psi)/\sqrt 2,\qquad
\Pi_\pm=V_\pm V_\pm^\dagger .
$$

The physical condition $\Pi_-\Psi=0$ says that the two amplitudes obey a reversible relation. The positive link energy $\Pi_-$ treats the two configurations symmetrically. It commutes with the sum of the bare energies. A density matrix $V_+\rho V_+^\dagger$ is in this sector for **any** $\rho$, including arbitrary memory states previously correlated with the field or the hole. If $\rho$ also commutes with the bare energy, the encoded state is stationary under the sum of the bare and link energies. Otherwise only the link constraint is asserted.

No clock, interaction duration, occurrence probability per second, choice of earlier side, or reset operation is specified. This is an allowed pattern of correlations. It does not explain activation of $U$. Exchanging $A,B$, replacing $U$ by $U^\dagger$ and $\rho$ by $U\rho U^\dagger$ describes the very same relation and state, in reversed coordinates. The scalar $p$ is a weight in one selected mode. It is not a waiting time.

## 2. A sharp record-change test with arbitrary memory

Let $P$ be the observer's binary pointer projector for guessing tag zero. Use the **same** readout on both sides. Put

$$
D=|0\rangle\langle0|_K\otimes P+|1\rangle\langle1|_K\otimes(I-P),\qquad
S_A=\operatorname{tr}(\rho D),\quad S_B=\operatorname{tr}(\rho U^\dagger D U).
$$

An identity on $X$ is implicit. The score is a hypothetical joint comparison with the hidden tag. An exterior observer alone need not be able to verify it. Write $g=S_B-S_A$. This signed comparison of two records still makes sense with a dirty memory, a faulty one, a completely correlated one, or a coherent one.

Compare the encoded state to its nonselective projective collapse in the **memory pointer**. In density-matrix language this removes only the cross terms between $P$ and $I-P$, keeping both outcomes and their Born weights. Let $\ell$ be the probability of falling outside the original coherent link condition in the resulting state. Then

$$
\boxed{
2\ell=\operatorname{tr}\rho\,(P-U^\dagger P U)^2,\qquad
|g|^2\le 2\ell,\qquad
|g|\le 2\ell\ \text{if }[\rho,P]=0\ \text{or }[U\rho U^\dagger,P]=0 .}
\tag{1}
$$

Both lower bounds on $\ell$ are sharp. For example, increasing tag agreement from $1/2$ to $1$ needs loss at least $1/8$ in general, or $1/4$ when one side has a classical pointer. This measures inconsistency with the particular **coherent** constraint. It is not heat, elapsed time, a universal prohibition on collapse, or the loss of the record itself.

**Proof.** The part of the $P$ operation carrying the plus sector to the minus sector is $V_-^\dagger P V_+=(P-U^\dagger PU)/2$. Its complement gives the opposite amplitude. Adding the two squared norms gives the first identity. Since $U$ fixes $K$, the score difference operator is the same pointer difference up to a commuting sign on $K$. Its second moment is therefore $2\ell$. Nonnegative variance proves the squared bound.

For the stronger bound, dephase the tag for the calculation, which changes neither moment. If $[\rho,P]=0$, each tag block splits into pointer eigenspaces. In each block and pointer eigenspace the signed first moment of the projector difference equals its second moment up to a sign. Indeed for $P\phi=0$ one has $\|(P-Q)\phi\|^2=\langle Q\rangle_\phi$, and for $P\phi=\phi$ it equals $1-\langle Q\rangle_\phi$, with $Q=U^\dagger PU$. The triangle inequality yields the linear bound. Exchanging the two sector names proves the alternative hypothesis.

**Attainment.** Take a two-dimensional degenerate pointer and rotate its two axes through an angle $\alpha$. The difference of the zero-answer projectors has eigenvalues $\pm\sin\alpha$ for $0\le\alpha\le\pi/2$. Use the eigenstate giving the desired sign for each tag, so $|g|=\sin\alpha$ and $2\ell=\sin^2\alpha$. This allows old correlations. The thermal construction below attains the stronger classical bound. As in the other sections, optimizing a bound does not require every observer to have that state.

**Reversing the sign.** The loss in (1) is unchanged under exchange of $A$ and $B$. The gain changes sign. The higher-agreement side is observable in principle to someone with access to both tags. The assertion that it is the later side needs an additional rule. Calling it later by definition would assume the arrow.

## 3. Three inequivalent collapse claims

| Statistical rule | Prediction about the link and records |
|---|---|
| Keep the coherent state | Zero link loss. $S_A,S_B$ can differ. |
| Project on the hole tag, average all outcomes | Zero link loss since tag projectors commute with $U$. Every exterior statistic, including contact interference, is identical after tracing out $K$. |
| Project on the observer's pointer across the full state, average outcomes | $S_A,S_B$ still agree with their coherent values, but (1) forces a nonzero link loss when the scores differ. |

The last equality of scores holds because the recorded test commutes with the pointer. A physical projection on the exterior mode is another choice. Its loss is given by the same first identity with the mode projector replacing $P$. It need not coincide with the pointer cost. In the swap example below the two costs coincide.

If the observer has no coherent access to both contact configurations, the link projector need not be a possible test. Alternatively, a memory coupled to an extra system can reproduce the same nonselective projection on accessible data by entanglement and discarding the extra system. A measured loss would therefore test the link and accessible coherence. It would not by itself certify fundamental collapse. A rule that applies a collapse *at a first sighting* would still need to specify what selects such a sighting. These comparisons do not introduce that rule.

## 4. Exact thermal benchmark including absorption

We specialize **one named contact** to the pure $KX$ state in §1 tensored with a Gibbs memory $\tau=e^{-\beta H_M}/Z$. The same results on conditional record scores hold for its tag-dephased mixture. This independence condition tests a possible explanation of records. It is extra structure, interchangeable with its reverse, not a deduction from stationarity. At finite temperature every memory eigenstate has positive probability. The pointer is never initialized to a fixed value.

Let $r=\exp(-\beta\Delta)$ with $0<r\le1$ including the uniform limit. Let $a$ be the probability that the field is vacant in $B$ conditioned on tag one, and $f$ that the field is occupied in $B$ conditioned on tag zero. These are called absorption and emission for the chosen reading of the two contacts. Denote the detector's two conditional states at $B$ by $\sigma_0,\sigma_1$ and their trace distance by $V$. A balanced binary guess is correct with optimal probability $(1+V)/2$. Balanced testing prevents a rare quantum from being hidden behind always guessing vacuum.

**Reciprocity.** Energy conservation and full thermal support give

$$
\boxed{f=r a,\qquad \sigma_0+r\sigma_1=(1+r)\tau,\qquad V\le (1+r)a.}
\tag{2}
$$

The two equalities also follow from invariance of the product thermal state of mode and detector. The last inequality follows from the block analysis below. Thus **requiring $f=0$ enforces $a=V=0$**. A closed, fully thermal observer that is completely silent on the vacuum alternative cannot identify the occupied one from the detector at $B$ alone, under these conditions. At $r=0$ that implication fails. An exactly ground-state two-level detector would supply a blank in its occupation, an assumption deliberately avoided here.

The mean difference of detector energies between the two sides is $\Delta[pa-(1-p)f]$. At $p=r/(1+r)$ it is zero for every coupling, even when both exchange probabilities are nonzero.

### A sharp detector capacity for arbitrary degeneracies

Group memory energy levels into chains separated by $\Delta$, allowing gaps. In one chain let $g_i$ denote the degeneracy of level $i$ and $q_i$ the Gibbs weight of *each individual state* there. Thus $q_{i+1}=r q_i$. The sums below include all chains. The condition $\sum_i g_iq_i=1$ is global.

A matching is a disjoint pairing of some detector eigenstates one energy gap apart. Write $k_i$ for the number of pairs from level $i$ to $i+1$. At missing or outer links take $k_i=0$. Define the maximum matched probability

$$
W=\max_{k_i\in\mathbb N,\ k_{i-1}+k_i\le g_i}\ \sum_i(q_i+q_{i+1})k_i .
$$

For any budget $0\le F\le1$ on emission, the **exact best distinguishability** is

$$
\boxed{\max_{U:\ f\le F}V
=\min\{W,(1+r)F/r\}.}
\tag{3}
$$

In particular a perfect record is possible exactly when every detector eigenstate can be paired one gap apart and $F\ge r/(1+r)$. Equivalently, up to a basis choice its energy levels contain a full gap-$\Delta$ two-level factor tensored with a spectator. The thermal state of that factor is mixed. An equally spaced three-state detector cannot be perfect. For levels $0,\Delta,2\Delta$ its maximum is $(1+r)/(1+r+r^2)$, attained by pairing the two lower levels.

### The actual prior, even for very rare radiation

For a readout guessing zero on a subspace of rank $h_i$ at each level, put

$$
Q_h=\sum_i q_i h_i,\qquad G_h=\sum_i q_{i+1}\min(h_i,g_{i+1}-h_{i+1}).
$$

Then the optimal guessing score for the physical prior $p$, counting all trials, is

$$
\boxed{\max_{0\le h_i\le g_i,\ h_i\text{ integer}}
\left\{(1-p)Q_h+p(1-Q_h)+(1-p+p/r)\min(F,G_h)\right\}.}
\tag{4}
$$

With no budget restriction the answer simplifies to $\max(p,1-p)+\min(p,1-p)W$. On the matched states the observer can answer exactly. On the others it guesses the more frequent alternative.

### Proof of the thermal formulas

The total energy shell mixing a lower level with an upper one has the two blocks $(X=1,M_i)$ and $(X=0,M_{i+1})$. Write its unitary as

$$
U_i=\begin{pmatrix}C_i & B_i\\ A_i & D_i\end{pmatrix}.
$$

Unitarity gives equal cross weights $t_i=\operatorname{tr} A_i A_i^\dagger=\operatorname{tr} B_i B_i^\dagger$ by tracing the first row and column identities. Thus $a=\sum_i q_i t_i$ and $f=\sum_i q_{i+1}t_i=ra$. Unpaired sectors just rotate inside an energy eigenspace. The two conditional states are block diagonal in memory energy because the field is traced out. In level $i$ their blocks are

$$
\begin{aligned}
(\sigma_0)_i&=q_i(I-A_{i-1}A_{i-1}^\dagger)+q_{i+1}B_iB_i^\dagger,\\
(\sigma_1)_i&=q_i(I-B_iB_i^\dagger)+q_{i-1}A_{i-1}A_{i-1}^\dagger.
\end{aligned}
$$

This proves the second identity in (2). A best binary readout is a projector on the positive eigenspaces of $(1-p)\sigma_0-p\sigma_1$, so one can take energy blocks $P_i$ of ranks $h_i$. This follows by diagonalizing the difference and optimizing the diagonal entries of an effect between zero and one.

Let $\delta=\operatorname{tr}P(\sigma_0-\tau)$. Then

$$
\delta=\sum_i q_{i+1}
\left[\operatorname{tr}P_i B_iB_i^\dagger-
\operatorname{tr}P_{i+1} A_iA_i^\dagger\right].
$$

Each bracket is at most $\min(t_i,h_i,g_{i+1}-h_{i+1})$. The first positive term is at most both $t_i$ and $h_i$. Replacing it by $t_i$ leaves at most the trace on the complementary upper projector. Both cross products are positive contractions. Hence $\delta\le\min(F,G_h)$. The gain over guessing on the same detector at $A$ is $(1-p+p/r)\delta$ by (2).

Pair the bottom guess-zero subspace with the upper guess-one subspace at each gap up to the lesser dimension. At a shared level the two roles use orthogonal subspaces. On every paired pair of shell states use a two-by-two rotation with squared off-diagonal amplitude $s=\min(F,G_h)/G_h$, or zero when $G_h=0$. Leave other states unchanged. Then $f=\delta=\min(F,G_h)$, proving (4). These rotations change the memory answer only toward the correct tag. Consequently the linear bound (1) is saturated for every such readout. In particular the record increase has a sharp cost even though no blank bit is used.

The trace distance is the maximum of $\operatorname{tr}P(\sigma_0-\sigma_1)=(1+1/r)\delta$. The counts defining $G_h$ are a feasible matching, and any chosen matching can be implemented by assigning the lower member of each pair to guess zero and the upper to guess one. Thus $\max_h G_h=rW/(1+r)$, proving (3). Every positive level weight implies $W=1$ only for complete coverage. For the unrestricted prior formula, any two commuting conditional states have Bayes error at least $\min(p,1-p)(1-V)$ by summing the smaller probability per outcome. They commute by (2) and energy block diagonality. Full swaps and the common guess on unpaired states attain the claim.


## 5. An example that acquires a record in thermal equilibrium

Use a single detector bit with gap $\Delta$. Choose $r=1/4$, $p=1/5$ and $\theta=0$. The field alone and detector alone in $A$ each have probabilities $(4/5,1/5)$. The unitary exchanges the two bits. In $B$ the field holds the detector's old random value, and the detector is perfectly correlated with $K$. This is an exchange of information. The detector does not leave a duplicate in the field.

| Quantity | Value |
|---|---:|
| Absorption given tag one | $4/5$ |
| Emission given tag zero | $1/5$ |
| Mean energy difference | $0$ |
| Same memory pointer's agreement with $K$ at $A$ | $17/25$ |
| Agreement at $B$ | $1$ |
| Loss from projecting memory, ignoring the outcome | $4/25$ |
| Loss from projecting the hole tag, ignoring the outcome | $0$ |

The marginal on the **whole exterior pair** $XM$ at either separate contact is the same product thermal state. Without comparison to the hidden tag, those data cannot identify which memory bit correlates with it. Interference between contacts is a different observable. Without collapse the detector in $B$ even shares the original entangled state with $K$. With collapse in $K$ it only shares the classical label. No exterior test can distinguish those two possibilities by itself. The old bit's displacement is essential, and directly violates strict silence. The example is illustrative, not an estimate for a particular astrophysical mass.

## 6. Exceptions and a robust test without an independent memory

The thermal bound uses the **complete** accessible memory and an independent tag at one named contact. Let the conditional state on $XM$ given $K=x$ at that contact differ from $|x\rangle\langle x|\otimes\tau$ by trace distance at most $\epsilon_x$. Arbitrary conditional correlations inside those errors are allowed. Unitary invariance, partial trace and the triangle inequality give

$$
|f-ra|\le\epsilon_0+r\epsilon_1,\qquad
V\le\epsilon_0+\epsilon_1+
\min\left(W,\frac{1+r}{r}(f+\epsilon_0)\right).
$$

This quantifies which form of independence matters. Without an independent benchmark a reliable tag prediction may simply be an old correlation. Formula (1) still compares both sides.

A further counterexample uses a degenerate two-bit memory with state $(I+\chi X_1 X_2)/4$, where $X_j$ flips bit $j$ and $0<\chi<1$. Each bit alone is maximally mixed and the joint state has full rank. A phase reversal on the first bit controlled by the field occupation leaves the field occupation unchanged. It changes the sign of the correlation for tag one. The joint pointer $X_1 X_2$ distinguishes the alternatives with trace distance $\chi$ and no emission. The complete memory was not thermal. It carried a pre-existing correlation. This shows why finding that every visible subcomponent is individually thermal is insufficient.

**Does the contact label hide a blank?** The same record bound does not apply to interference measurements on $A,B$ themselves. For example, take $U$ to be the phase $(-1)^X$ on the field and identity on memory. No occupation changes. Conditional on the tag, the contact is the symmetric or antisymmetric combination of the two labels, perfectly informative in that basis. Here the label coherence is already an organized resource in the constraint. Treating it as a free additional part of a thermal detector would be incorrect. Formula (3) concerns the specified thermal memory read at a single contact. Formula (1) uses the link projector as a theoretical coherence check and makes no assumption that the observer controls it.

A truly absorbing observer with additional energy reservoirs, work storage, inaccessible modes, other frequencies or an irreversible sink is outside the closed two-level benchmark unless those degrees are included with the same assumptions. A memory that is exactly at zero temperature also requires a separate analysis. None of these results establishes a ban on actual detectors. In particular the stipulation “emits nothing” could refer only to the absence of spontaneous radiation in a model without this coupling. The strict test here is zero emission conditional on vacuum **under the same coupling**.

## 7. Relation to the hypothesis and checks

H3 can supply an observer-accessible correlate of a hidden physical label. A record of the label does not by itself give elapsed time or a direction. Even the perfect exchange has an inverse with the same weights and undirected relation. Neither collapse prescription forces a first event. Distinguishing a new record from an old one requires a comparison and some physically justified asymmetry between the two contacts.

[Record.lean](Record.lean) proves the moment inequalities, equal cross weights, thermal reciprocity, the block and summed bounds, slot disjointness, attainability by uniform fractional weights, exact coverage, strict silence and zero net shift. The reductions to these scalar statements, quantum block calculations and physical interpretation are written proofs. [check.py](check.py) uses exact fractions for 2,876 energy-preserving permutation and temperature cases, 3,672 readout constructions at different priors and budgets, the full 16-state link example and three exact rotation examples. These are synthetic checks.

The thermal balance relation is standard in the theory of [elementary thermal operations](https://arxiv.org/abs/1607.00394). The distinction between an information-transferring exchange and a complete ideal projective measurement of a retained system matters when comparing these results with [Guryanova, Friis and Huber](https://arxiv.org/abs/1805.11899). The latter also impose conditions on the measured system itself. Here the detector may exchange its old information with the field. No priority claim or empirical validation is intended.

