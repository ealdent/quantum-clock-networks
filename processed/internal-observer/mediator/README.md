# A stationary exchange with a real memory and a false witness

Unreviewed construction · December 25, 2026

**A physical record can be exact even when the purported action never reached the target.** Below, one stationary pair-interaction law gives both settings of a lever, a coherent controlled flip, a separate memory and a check on separate material. A second law leaves the target completely disconnected. On a family of full-rank material states, **all** statistics obtained by reading the dial and measuring the material at that reading agree for the two laws. A more demanding coherent test distinguishes them. A separate obstruction limits initiation of the choice.

These are claims about the kernel of an explicit positive Hamiltonian. They establish neither an event of writing nor an autonomous observer. We extend the [three-label contact model](../../clock-emergence/activation/trigger/README.md) by allowing more dial labels. Our memory encodes the lever value at specified readings. It does **not** carry a perfect copy of a dial label, so this construction leaves the earlier recorded-label obstruction intact.

## The rule to be enforced

Use five material qubits. $Q$ permits or inhibits a change of lever $O$, $M$ is the memory, $S$ is the target and $R$ is a second physical system. In this order use the following permutations of basis vectors, extended linearly. The symbol $\oplus$ means addition modulo two.

$$
\begin{aligned}
F(q,o,m,s,r)&=(q,o\oplus q,m,s,r),\\
U(q,o,m,s,r)&=(q,m,o,s\oplus o,r\oplus m).
\end{aligned}
$$

Think of two four-position rings of dial readings, joined at a single contact. Write $x_{bj}$ for the material amplitude at position $j$ of ring $b$. At the contact $x_{10}=F x_{00}$. On either ring $x_{b,j+1}=U x_{bj}$ with indices modulo four. Both equalities can be solved in either direction. In particular $F^2=I$, $U^4=I$ and exchanging $S,R$ changes $U$ into $U^{-1}$. Swapping the two rings is a symmetry. Reflecting both rings and swapping the two ports is another symmetry. The contact singles out a *place*, with neither a designated first reading nor an arrow. The tensor decomposition, bases, routing, distinguishable ports and contact are all supplied.

The memory can have **any** value or be entangled. Its complementary information occupies the lever at the neighboring reading. This avoids an irreversible overwrite. With a common reference amplitude $\phi$ the eight amplitudes are $U^jF^b\phi$. Nothing in the law selects $\phi$. For example, with the lever in an equal superposition and the target in a basis state, their coherent comparison correlates the memory and target in an entangled state when the remaining factors are fixed. The amplitude identity also holds with any untouched reference system.

For $q=1$ the two rings differ by the following flips at matching positions, for **every** material input in that sector. For $q=0$ they agree. These statements follow by conjugating $F$ by $U^j$.

| Position | Flips that relate the rings |
|---|---|
| 0 | lever $O$ |
| 1 | memory $M$, target $S$ |
| 2 | lever $O$, target $S$, second port $R$ |
| 3 | memory $M$, second port $R$ |

So one gets the full response to a lever change in the same solution. Calling this an experiment would require the ability to choose the ring, hold other data fixed and compare alternatives. No such ability follows from an amplitude relation.

## The fixed Hamiltonian

The single dial $D$ has 90 levels. Every summand is the squared norm of one residual below, meaning the positive operator $L^\dagger L$ for its row $L$. Each row touches $D$ and at most **one** qubit. We supply finite couplings with no tunable penalty limit. One may divide each row by its operator norm to bound every term by one without changing its kernel. Locality here counts tensor factors. A large multi-level dial and its internal couplings are real resources.

Write $P_T=|1\rangle\langle 1|_T$ and let $X_T,Z_T$ denote the bit and phase flips. Each ring edge with terminals $x,y$ uses five extra positions on each side. On the $x$ side impose

$$
h_x=X_Rx,\qquad a=(I-P_M)x+P_M h_x,\qquad
a_B=B_O a \quad (B=X,Z,XZ).
$$

On the $y$ side use $h_y=X_S y$, $c=(I-P_M)y+P_M h_y$, $c_B=B_O c$. The two remaining equations couple only $D,M$.

$$
\begin{aligned}
2c&=a+X_M a_X+Z_M a_Z-(XZ)_M a_{XZ},\\
2a&=c+X_M c_X+Z_M c_Z-(XZ)_M c_{XZ}.
\end{aligned}
$$

These equations give $c=\Pi a$ and $a=\Pi c$, where $2\Pi=I+X_OX_M+Z_OZ_M-(XZ)_O(XZ)_M$ is twice the operator exchanging $O,M$. Thus $y=C_{M,S}\Pi C_{M,R}x=Ux$, with $C_{M,T}$ the controlled flip of $T$ by $M$. This factorization verifies a simultaneous set of constraints. No gate schedule is part of the Hamiltonian. The symmetric rows make the reflection symmetry hold even away from zero energy.

The bridge uses two extra positions, $g_b=X_O x_{b0}$, with $x_{1-b,0}=(I-P_Q)x_{b0}+P_Q g_b$ for both $b$. This implements $F$. In all there are $8+8\cdot10+2=90$ positions. All helpers are determined uniquely, each by a signed permutation of the reference amplitude. Conversely the stated solutions make every residual vanish. The full zero space has dimension 32, with isometry

$$
W\phi=90^{-1/2}\sum_d |d\rangle V_d\phi,
$$

where each $V_d$ is that position's signed permutation. All label weights are $1/90$ for every normalized input. Positivity excludes further zero modes. No gap estimate uniform in system size is needed or claimed.

## What the record proves

Assign the five helpers on each side to their adjacent terminal, and the two bridge helpers to the corresponding contact terminals. Each helper on a side leaves the terminal memory sign unchanged. For a material observable $A$ write $A[d]=V_d^\dagger A V_d$ for its representation on the common solution coordinates. The two odd terminals of each ring, with their helpers, give 22 positions per ring. The other 46 positions are even. Direct substitution gives

$$
Z_M[d]=\begin{cases}
Z_O Z_Q^b & \text{odd, ring }b,\\
Z_M & \text{even}.
\end{cases}
$$

Thus the *same sharp bit* is accessible at every odd reading of one ring and through all its associated helper readings. Let $K=Z_M Z_S Z_R$. Both $U,F$ preserve $K$. At either odd **terminal** the disjoint check on $S,R$ has representation

$$
(Z_S Z_R)[b,j]=K Z_O Z_Q^b .
$$

The record and check agree with probability $(1+\langle K\rangle)/2$. The product of the two rings' record observables is $Z_Q$, and the product of the two check observables also is $Z_Q$, for **any** input. These products live on the common solution coordinates. A single dial read cannot display both rings. At any one odd terminal the three material signs can be read jointly in the usual measurement model.

Consider the family $\rho_t=(I+tK)/32$ for $0<t<1$, and physical state $W\rho_t W^\dagger$. The material marginal at every terminal is exactly $\rho_t$, full rank with each individual qubit fair. Neither a blank register nor a special terminal is selected. **The check uses a supplied correlation** $t$. Its success is 80% for $t=3/5$, chance for $t=0$. The mass of the odd terminals alone is $4/90$. Conditional success does not imply direct access to a desired terminal.

**Defect test.** Remove the flip of $S$ by setting $h_y=y$ in every ring edge. At $j=1$ the memory is still right, but the check's disagreement bit has acquired the extra sign $(-1)^{o\oplus bq}$. For the same reference $\rho_t$ the check now agrees half the time. With equal priors and a sample conditioned on this terminal, guessing the genuine law on agreement succeeds with probability $1/2+t/4$. The defect is detectable statistically even though the memory itself is perfect.

## A stronger counterfeit and an exact discrimination limit

Instead set $h_y=X_R y$. This **disconnects $S$ entirely** and gives

$$
\widetilde U(q,o,m,s,r)=(q,m,o,s,r\oplus m\oplus o).
$$

It squares to the identity, retains the same $M$ relations, preserves $K$, and gives the same $S,R$ check and both of its ring contrasts. Yet the $Z_S$ contrast at $j=1$ has changed from $Z_Q$ to $I$. No claim that the check certifies the target survives this example.

In fact with the same $\rho_t$ the two physical states have identical blocks at **all 90 positions**. At terminals both preserve $K$. The respective single flips of $S$ or $R$ both negate $K$. Both controlled flips conjugate $K$ into $Z_S Z_R$. The other helper operations on $O$ preserve these expressions. Hence every measurement block diagonal in the dial, allowing arbitrary joint material tests at each reading, has exactly the same statistics for both hypotheses. This comparison keeps the tensor factors and dial identifications fixed while allowing different laws.

Coherent access to distinct dial positions changes the conclusion. Sum $|h_y\rangle\langle y|\otimes X_S$ and its adjoint over all eight ring edges. These are disjoint pairs, so the resulting observable $A$ has norm one. It has expectation $16/90$ for the true law and zero for the counterfeit, since $\operatorname{tr}(\rho_t X_S X_R)=0$. The effects $(I\pm A)/2$ already give success $1/2+4/90$. This test is not assumed available internally.

For an arbitrary global test, the exact optimum follows from the cross Gram matrix. Let $\widetilde W$ be the counterfeit isometry. On a fixed $(q,o,m)$ sector,

$$
W^\dagger\widetilde W=(1-p)I+pX_S X_R,\qquad
90p=8,44,44,44,26,44,26,44
$$

in lexicographic sector order. To obtain the counts, compare the two signed images at each label on every basis word. Each image either agrees or equals the true image of the word with both $s,r$ flipped, with the same phase. The counts are independent of $s,r$. The exact enumeration is in [check.py](check.py).

Choose a common eigenbasis of $Q,O,M$ in the computational basis, $K$ and $X_S X_R$. Each eigenvector's images under the two embeddings span a space orthogonal to all the other such spaces, by the cross Gram identity. The plus eigenspace of $X_S X_R$ gives identical images. In its minus eigenspace the overlap is $1-2p$ and the total probability per fixed $(q,o,m)$ is $1/16$ for every $t$. Two unit vectors of overlap $c$ have a difference of projectors with nonzero eigenvalues $\pm\sqrt{1-|c|^2}$ when distinct as rays, by the trace and determinant on their span. Selecting the positive part of the difference therefore gives, at equal priors,

$$
P_{\rm opt}=\frac12+\frac1{16}\sum_{q,o,m}\sqrt{p(1-p)}
=0.7306536435\ldots .
$$

## What can a local observer change?

Two tests sharpen the difference between coding a bit and controlling it.

**Bare memory.** On a basis payload with $q=o=0,m=1$, the compression $W^\dagger Z_M W$ has eigenvalue $(44-46)/90$. Writing $P=WW^\dagger$, this gives

$$
\|(I-P)Z_M W\phi\|^2=2024/2025.
$$

Thus the physical memory sign is not a conserved observable of the Hamiltonian. Ordinary unread dephasing of this bit gives half that leakage probability on this input, by averaging the identity and $Z_M$ conjugations. This statement concerns the unassisted local read. An apparatus acting elsewhere could in principle repair the disturbance.

**Sharp bound on changing policy.** Start with any definite basis payload and ask a counterfactual question about device access. Can a trace-preserving device keep the dial position and memory intact, force the opposite $Q$, and still satisfy the fixed law? Allow arbitrary operations on all other material, conditioned coherently on position. Assume its operators are block diagonal in position and preserve the memory value in each block. Write $T$ for the opposite-$Q$ zero subspace. Even the probability of projecting the output onto $T$ is at most

$$
\boxed{\left(\frac{46+22\sqrt2}{90}\right)^2=0.7341195370\ldots}.
$$

To prove this, purify the device output with an environment. Each position has norm $1/\sqrt{90}$ and a fixed memory sign inherited from the input. A unit target vector in $T$ tensored with the environment can be written as $(W\otimes I)\chi$. Split $\chi$ according to whether its logical lever is $o$ or $1-o$, with component norms $a,b$ satisfying $a^2+b^2=1$. At the 22 odd locations of ring zero only the first component matches the fixed memory. At the other 22 only the second matches, since $q$ is opposite. At all 46 remaining positions give the target full credit. Cauchy–Schwarz per position bounds the overlap by $(46+22(a+b))/90$. Maximizing over unit target vectors gives the square root of the desired probability, and $a+b\le\sqrt2$.

The bound is attained for a known basis input with unrestricted control of everything except memory and no position mixing. Take $\chi$ with opposite $q$, unchanged $m,s,r$ and the equal superposition of both lever values. At each position project its image onto the input memory value and normalize that component to norm $1/\sqrt{90}$. All components are nonzero. Each is reachable by a unitary on the remaining material controlled by dial position since the memory factor is fixed there. Their overlap attains the bound. A device that knows less or accesses fewer subsystems may do worse. Mixing dial positions or modifying memory is outside this bound.

These device tests **add** operational assumptions for the purpose of testing access. The stationary law itself makes $Q$ conserved and supplies no operation to change it. The model realizes coherent alternatives, repeated records, a check and a precise limitation on their interpretation. It supplies no autonomous chooser or physical ordering of those alternatives.

## Verification

[Exchange.lean](Exchange.lean) proves that the genuine law's full set of local equations on complex amplitudes has exactly the stated solutions. It also checks the finite permutations, responses, false witness, reversal, exchange matrix entries, incompatible memory bands and scalar bounds. [check.py](check.py) checks all signed columns of all three constructions, including the hidden labels, sector counts, defect rates and outward-rounded numerical bounds, using only the standard library. The sum-of-squares reduction, measurement, norm and optimality arguments are given above on paper.
