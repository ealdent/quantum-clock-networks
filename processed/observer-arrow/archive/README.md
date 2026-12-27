# An order of quantum information without an order of events

**Every finite ordering of observers, including ties and incomparable pairs, is realizable by the ground space of a static network of ordinary pairwise spin exchanges.** The comparison is demanding. If Bob ranks above Alice, Bob can reproduce Alice's entire quantum state for every logical input, even when it is entangled with another system. The reverse simulation has a strictly positive error if the rank is strict. Each observer has the same number of spins, each has evidence about every input, and every individual observer spin retains entanglement with an appropriate reference. There is no ordering of readings or imposed channel from Alice to Bob.

There is a catch. **No individual observer can make any nontrivial record of the unknown logical input while keeping the whole ground space intact.** We calculate the exact cost of extracting a binary answer into an independently occupied memory. The cost is linear in weak signal strength for an initially maximally mixed memory, and only quadratic if unused pure memory is granted.

The result distinguishes the *ability to reconstruct* a record from the ability to *write and preserve* it. Even reconstructibility of arbitrary quantum tests can reflect static spatial structure. This rules out one sufficient criterion for temporal order. It does not rule out other routes to it.

## 1. What it means for one archive to contain another

Let $V$ be an isometry parametrizing a fixed stationary sector. For a disjoint physical observer fragment $i$, put

$$
N_i(\rho)=\operatorname{Tr}_{\bar i} V\rho V^\dagger.
$$

The parameter $\rho$ ranges over the entire sector, with arbitrary reference systems allowed. It is a coordinate, with no initial logical preparation followed by an encoding operation. Define $i\preceq j$ if some completely positive trace-preserving map $T$ satisfies $N_i=T N_j$. The map must work on every input without access to the other fragments. This comparison is reflexive and transitive. Mutual simulation is a tie. It concerns the best possible reconstruction in principle, without assuming that a simulator has actually run.

An observer can reproduce any test available to one below it, by composing the test with the simulator. A classical example would be one photo album containing all the pictures in another. The construction below also covers incompatible quantum tests and correlations with an untouched reference. It uses none of the labels of a preferred clock, and could use an arbitrary two-level clock as a logical input.

## 2. Physical exchange network

Take $n\ge2$ visible spins $1,\ldots,n$ and $n-1$ auxiliary spins. All spins are qubits. Choose a positive weight $x_i$ for each visible spin. Define

$$
S=\sum_i x_i,\quad B=\sum_i x_i^2,\quad
g_i=1+S/x_i,\quad G=\sum_i g_i,\qquad
K=\sum_i g_i\sum_a (I-\mathrm{SWAP}_{ia}) .
$$

The index $a$ runs over the auxiliary spins. Use $H=-K$ up to a constant. These are isotropic antiferromagnetic exchanges between the two groups, with no couplings within either group and no field picking a spin direction. A uniformly weak or strong scaling of every coupling in one component does not affect its ground space. The graph, partition and relative exchange strengths are inputs. They are genuine resources.

### Solve the whole ground space

For a one-spin vector $\phi$ let $V_i\phi$ place $\phi$ at visible spin $i$. On the other $n-1$ visible spins and the auxiliary spins put the normalized, separately permutation-symmetric singlet. Explicitly sum over all pairings between the two groups, each factor $(|01\rangle-|10\rangle)/\sqrt2$ ordered visible then auxiliary, and normalize the sum. This is invariant under common spin rotations. The vectors below specify a stationary subspace. They prescribe neither a supply of singlets nor a preparation protocol.

Set $M_i=\sum_a(I-\mathrm{SWAP}_{ia})$. The two identities needed are

$$
M_i V_i=\sum_{j\ne i}V_j,\qquad M_i V_j=nV_j\quad(i\ne j).
$$

For the first, apply twice a singlet projector to the free spin and one auxiliary member of a pair. Direct contraction moves the free spin to the visible partner with coefficient one. Summing over all pairings gives the claim. For the second, use $I-\mathrm{SWAP}_{ia}=(I-\vec\sigma_i\cdot\vec\sigma_a)/2$, where $\vec\sigma$ is the vector of Pauli (/ˈpaʊli/) matrices. On the paired part the total spin vanishes. Replace the sum of auxiliary spin matrices acting on this state by minus the sum over paired visible spins. The dot product with the spin itself contributes three and with each of the $n-2$ other visible spins contributes one by their permutation symmetry.

Consequently the coefficient at $V_j$ in $K\sum_i x_i V_i$ is

$$
[nG-(n+1)g_j]x_j+\sum_i g_i x_i=[nG-(n+1)]x_j .
$$

Write $\Lambda=nG-(n+1)$. The proposed isometry is

$$
V=\frac{\sum_i x_i V_i}{\sqrt{(S^2+B)/2}}.
$$

For normalization and later use, entangle the logical input with a reference $R$ via $\Phi=(|00\rangle+|11\rangle)/\sqrt2$. Denote the vector from $V_j$ by $b_j$. The Bell projection onto $\Phi$ on $R,i$ fixes $b_i$ and sends $b_j$ to $b_i/2$ for $j\ne i$, by the same two-spin contraction. Thus the off-diagonal overlaps are $1/2$. The unnormalized map commutes with common rotations in the sense of intertwining the logical and physical actions. Its squared norm operator commutes with every logical spin rotation, hence is scalar. The Bell calculation fixes that scalar.

**There are exactly two ground dimensions.** Here is a proof to exclude hidden lower energies. In the basis of strings with $n-1$ ones the column $V|0\rangle$ has strictly positive entries after a sign change $(-1)^{\#\text{ auxiliary ones}}$. Every string permits at least one unmatched visible zero and all admissible pairings have the same sign. In that basis $K$ has nonnegative off-diagonal entries, and the graph of positive swaps is connected. Indeed edge swaps on a connected graph generate all permutations by exchanging endpoints of paths. For the positive eigenvector $u$ and a vector with entries $u_i f_i$ the shifted quadratic form equals

$$
\langle uf,(\Lambda I-K)uf\rangle=\tfrac12\sum_{i,j}K_{ij}u_i u_j|f_i-f_j|^2 .
$$

Thus that sector has a simple largest eigenvalue $\Lambda$. Global spin reversal gives the other central sector. To exclude all remaining magnetizations, the total spin lowering and raising operators $J_-,J_+$ commute with $K$. At magnetization $m>0$, $\|J_-\psi\|^2-\|J_+\psi\|^2=2m\|\psi\|^2$, so lowering is injective. An eigenvector at $m>1/2$ can therefore be lowered to $1/2$, with its eigenvalue unchanged. It then lies orthogonal to $V|0\rangle$ since $J_+ V|0\rangle=0$. Its eigenvalue is strictly smaller. The negative case follows by reversal.

### Each fragment is an imperfect quantum copy

Covariance under every spin rotation makes the single-spin reduction a depolarizing channel
$\mathcal D_{\eta_i}(\rho)=\eta_i\rho+(1-\eta_i)I/2$
on states. Indeed the identity is fixed and the real linear map on spin components must commute with every three-dimensional rotation. The Bell overlap above gives

$$
F_i=\frac{(S+x_i)^2}{2(S^2+B)},\qquad
\eta_i=\frac{4F_i-1}{3}.
$$

For binary choices $x_i\in\{1,2\}$, $B\le2S$, so $F_i>1/2$. Also $2(S^2+B)-(S+x_i)^2=(S-x_i)^2+2(B-x_i^2)>0$. Hence $1/3<\eta_i<1$. The Bell overlap of a separable state cannot exceed $1/2$, by the squared overlap with a product vector and convexity. Every visible output therefore retains genuinely quantum information. Each individual spin has a full-rank marginal for every logical state. The auxiliary spins have a common visibility $(1-\sum_i\eta_i)/(n-1)$ by total spin conservation and permutation symmetry, also strictly between $-1$ and $1$.

The most informative observer actually has the **weakest** exchange to each auxiliary spin. In the two-observer example $x=(1,2)$ gives $g=(4,5/2)$ and visibilities $(3/7,6/7)$. In the uniform case $\eta=(n+2)/(3n)$. The copy tradeoffs have close precedent in [Kay, Ramanathan and Kaszlikowski, Optimal Asymmetric Quantum Cloning](https://arxiv.org/abs/1208.5574) and [Optimal Cloning and Singlet Monogamy](https://arxiv.org/abs/0901.3626). No priority claim is made. Here the isometry is selected by an interacting stationary law rather than posited as a procedure for distributing copies.

## 3. Any order and an exact margin against reversal

Make $n$ disjoint exchange components, each with $n$ visible spins, and sum the Hamiltonians. Each observer $i$ owns visible spin $i$ in **every** component. Each has the same dimension and contact graph. The logical inputs can be arbitrarily entangled across components. The reduction is the product channel

$$
N_i=\bigotimes_t \mathcal D_{\eta_{ti}} .
$$

For any desired reflexive, transitive relation $R$ on $n$ observers choose
$x_{ti}=2$ if $t R i$ and $1$ otherwise. Then

$$
i\preceq j \quad\Longleftrightarrow\quad
\eta_{ti}\le\eta_{tj}\ \text{for all }t
\quad\Longleftrightarrow\quad i R j .
$$

The first sufficiency follows by applying extra depolarization with factors $\eta_{ti}/\eta_{tj}$. Necessity follows from trace-distance contraction on two inputs differing only by opposite signs at the offending coordinate. The second equivalence uses strict monotonicity in $x_{ti}$ within a component. Transitivity gives inclusion of the two sets of high coordinates, and testing coordinate $t=i$ gives the converse. The relation is thus **encoded by spatial couplings**. It has not been produced spontaneously.

### Quantitative comparison allowing arbitrary joint quantum simulators

Define the error of simulating observer $i$ from $j$ by

$$
\delta(i\mid j)=\inf_T\tfrac12\|N_i-T N_j\|_\diamond .
$$

The diamond distance tests even input states entangled with a reference. Retain only coordinates $U=\{t:F_{ti}>F_{tj}\}$. Let $P,Q$ be the independent binary product laws with probabilities $F_{ti},F_{tj}$ respectively on these coordinates. Then

$$
\boxed{\delta(i\mid j)=\tfrac12\sum_z |P(z)-Q(z)|.}
$$

In particular the error is zero for empty $U$. A single differing binary strength gives a margin of at least $(2S+3)/(2(S^2+B))$ from that component alone. For $x=(1,2)$ the reverse error is $9/28$.

**Upper bound.** Match the weaker and equal coordinates exactly and leave the stronger ones alone. Each depolarizing channel is a mixture of four Pauli conjugations with probabilities $F,(1-F)/3,(1-F)/3,(1-F)/3$. The triangle inequality gives the classical total variation of the product Pauli distributions as an upper bound. The nonidentity labels are conditionally uniform under both hypotheses, so grouping them loses nothing.

**Lower bound.** Use Bell pairs on the coordinates in $U$ and maximally mixed inputs elsewhere. Discard other outputs. The simulator induces an arbitrary joint channel on the chosen coordinates. In the product Bell measurement its output law is a mixture of shifts of the source Pauli law. Indeed a Pauli applied to one half of a Bell pair can be transferred, transposed, to the reference half, where it commutes with the simulator. It permutes the Bell labels by a shift. The unshifted correction law is whatever the simulator gives on ideal Bell pairs.

Accept the target on the binary strings where $P>Q$. The likelihood ratio increases in every identity indicator, since each target identity probability is higher. A fixed Pauli shift changes the corresponding source identity frequencies either not at all or from $F_{tj}$ down to $(1-F_{tj})/3$. Independence is preserved for each fixed shift, so an increasing event cannot become more probable. Mixing the shifts cannot help. The resulting acceptance difference is at least the stated total variation, for every simulator.

### One law with every order in different sectors

If internal binary tags are allowed, the graph and **operator** can be fixed too. Give each visible spin a commuting tag $x_i=1,2$, and use the single component law $\Lambda I-K$ with coefficients now functions of these tags. All tag patterns have zero minimum energy. The largest term has at most four factors, since $g_i=1+\sum_j x_j/x_i$ involves at most two tags per summand. The shift $\Lambda$ involves at most two tags as well. Each tag sector has exactly the same two logical ground dimensions. The full normalized ground projector therefore has uniform tag statistics. No temporal ordering is assigned to the tags.

With a known tag pattern the channel theorem applies in that sector. With uniformly random hidden tags independent of the logical probes and unavailable to the observers, the averaged visible channels are identical by symmetry. Observing the tags can reveal a strict information order even though observing them cannot have generated the corresponding couplings. These labels are conserved and a controller that can freely set them has **not** been derived.

## 4. The exact price of a local report

Fix the ordinary pairwise model or a known tag sector. Pick any observer and one input component with visibility $\eta$. Encode one fair sign in the corresponding logical $Z$ eigenstates with every other logical spin maximally mixed. Grant the observer all its own physical spins. A separate pointer, initially independent, carries the reported answer. Let $\beta=2\Pr(\text{correct})-1$ and $g=\beta/\eta$, choosing the sign convention so $0\le g\le1$. The largest possible $\beta$ is $\eta$ by binary distinguishability. Let $L$ be the average probability of leaving the original ground space, with the pointer outcome ignored.

| Access for the reader | Minimum $L$ |
|---|---:|
| Any local quantum instrument, granting fresh workspace | $(1-\eta^2)(1-\sqrt{1-g^2})/2$ |
| Closed local unitary with independent, maximally mixed memory, followed by a memory-only report | $(1-\eta^2)(2+g-2\sqrt{1-g})/4$ |

The closed bound holds for every finite memory dimension. A single maximally mixed qubit attains it. Additional uncounted discarded registers would change the resource assumption. These tests are mathematical comparisons of transformations. They give no occasion for a measurement in an undated state.

**Common reduction.** For local operation matrices $M_\ell$, expand each in Pauli strings with coefficients $m_{\ell r}$, orthonormal under normalized trace. The average logical state is maximally mixed. Compressing each operation to the sector gives $V^\dagger M_\ell V=N_i^*(M_\ell)$, which multiplies string $r$ by the product $\eta(r)$ of its nonidentity visibilities. Trace preservation yields $\sum_{\ell r}|m_{\ell r}|^2=1$. Therefore

$$
L=1-\sum_{\ell r}|m_{\ell r}|^2\eta(r)^2
\ge (1-\eta^2)(1-a),
$$

where $a$ is the total squared weight of strings identity on the tested spin. In particular **zero loss forces every local operation matrix to be scalar** since every nonidentity string has attenuation strictly less than one. Such an instrument reports nothing about any logical input. This obstruction is about a single observer with no writable access to the other observers. It does not prohibit a collective read on the entire system.

**Unrestricted instrument.** Write the operation matrices as $I\otimes A_\ell+Z\otimes B_\ell+X\otimes C_\ell+Y\otimes D_\ell$ with report sign attached to $\ell$. Let $a,b,r$ denote normalized squared weights on $I,Z$ and the two remaining terms. They sum to one. Expanding the binary bias gives $g\le2\sqrt{ab}+r$, by Cauchy–Schwarz on the $I,Z$ cross term and twice the product bounded by the sum of squares on $X,Y$. For $a\ge1/2$ this is at most $2\sqrt{a(1-a)}$. Squaring the former bound costs no more than $4a(1-a)$ since $4a-4\sqrt{ab}-r\ge0$. For $a<1/2$ the desired upper bound on $a$ is automatic. Thus $a\le(1+\sqrt{1-g^2})/2$. The two operations $(\sqrt{a}I\pm\sqrt{1-a}Z)/\sqrt2$ attain equality at that $a$.

**Closed reader.** Write its unitary in tested-spin blocks $\begin{pmatrix} A&B\\ C&D\end{pmatrix}$, with all other local spins and the old pointer inside the blocks. Let $\tau$ be normalized trace on this latter space. They are jointly maximally mixed for the chosen binary test. Unitarity implies $\tau(BB^\dagger)=\tau(CC^\dagger)=t$, and both diagonal blocks have squared weight $l=1-t$. The identity weight in the common reduction is $a=\tau((A+D)(A+D)^\dagger)/4$. This follows by using the memory matrix elements divided by the square root of its dimension as operation matrices.

Write $E$ for the effect of a positive guess on the memory, extended trivially on the other slots. Put $p=\tau(EAA^\dagger),q=\tau(EDD^\dagger)$. Block row unitarity gives

$$
g=2\tau(E(CC^\dagger-BB^\dagger))=2(p-q)\le2t .
$$

With $z=\operatorname{Re}\tau(AD^\dagger)$ we have $a=(l+z)/2$. Split the trace by $E,I-E$. Cauchy–Schwarz bounds $z$ in absolute value by $\sqrt{pq}+\sqrt{(l-p)(l-q)}$. Its square plus $(p-q)^2$ is at most $l^2$ by the two-component determinant identity. Hence

$$
z^2\le l^2-g^2/4\le 1-g,\qquad
a\le(1-g/2+\sqrt{1-g})/2 .
$$

To attain this on one maximally mixed memory qubit, fix $|00\rangle,|11\rangle$ and use a real rotation on $|01\rangle,|10\rangle$ with cosine $\sqrt{1-g}$ and sine $\sqrt g$. Read the pointer sign. The bias transmitted is $g$ times the visible bias and $a=(1+\sqrt{1-g})^2/4$.

**Interpretation.** For a weak report the leading cost is $(1-\eta^2)g/2$ with a maximally mixed pointer versus $(1-\eta^2)g^2/4$ with arbitrary fresh workspace. This is not a theorem for all full-rank states. A pointer half polarized along $Z$, for example, can interact by opposite rotations conditioned on the visible sign, and be read along $X$. With polarization $s>0$ and rotation angles $\pm\theta$, $g=s\sin\theta$ and $L=(1-\eta^2)\sin^2(\theta/2)$, quadratic near zero even for $s<1$. The distinction is available polarization, not rank alone.

## Checks and scope

[Exchange.lean](Exchange.lean) proves the finite exchange coefficient equations, ground quadratic identity, Bell and order inequalities, preorder realization from the weights, and the shift comparison and mixture reductions. [Report.lean](Report.lean) verifies the attenuation inequality, both sharp scalar bounds, the row comparison and attainment identities. The spin recoupling and representation arguments, full operator reductions, interpretation of channels and the measurement constructions are written proofs. [check.py](check.py) tests the physical exchange matrix on 60 weighted examples, all 388 labeled preorders on 2 through 4 observers, 340 correction shifts, 624 closed-memory unitary reflections and 21 partial exchanges with exact rationals.

The strongest result here cuts both ways. A static model can encode arbitrarily rich observer order with genuinely quantum evidence. The more ambitious demand of a locally written record that preserves all the allowed states fails in that same model. Neither model comparisons nor a prearranged order of recoverability establish a time of writing.
