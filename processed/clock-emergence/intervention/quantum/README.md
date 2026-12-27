# Can a local clock reading carry an independent quantum choice?

**A sharp obstruction.** Give a lab a quantum bit and ask whether sorting by a local dial makes that bit appear in a disjoint receiver, with all its quantum information intact. Suppose that at each claimed reading the apparent transformation fits a single fixed Hamiltonian. In one stationary state with an independent input, at most **half** the probability can be assigned to such readings. Even that half has a problem. An untouched separate memory trying to identify those readings can do no better than always saying “no.”

The half becomes $1/d$ for $d$ possible basis values. We give the exact tradeoff with imperfect transfer, unreliable memories and initial correlations. There is also a positive result. A local joint measurement really can reproduce perfect quantum transfer in the conditional data at the bound. It needs no interval of time to be specified in the construction.

This attacks a **strong** meaning of intervening. An observer with only a classical switch need not be able to transfer an unknown quantum state. The impossibility result concerns disjoint subsystems in a fixed state. It does not apply unaltered to observables on overlapping degrees of freedom, a system that can exchange carriers with its surroundings, or a record created by communicating the reading.

## 1. A test without input dates

Take finite factors $R,L,B,M$. The local lab is $L$, the receiver is $B$, a reference is $R$, and a separate memory is $M$. Both $R$ and $B$ have dimension $d\ge2$. Use **one state**. The lab produces a symbol $K$ by a local measurement on $L$. One of the symbols can be a refusal $\bot$. Independently read a guess $D$ on $M$. Only disjoint measurements and the resulting subnormalized states on $RB$ enter the proof. There is no schedule, time variable, direction of information flow or demand that any symbol be first.

To test a free quantum input, the lab can contain a factor $X$ maximally entangled with $R$ and otherwise independent of its apparatus. This is an explicit resource. It supplies all input coherences at once. In fact the upper bounds only require the weaker condition

$$
\rho_{RBM}=I_R/d\otimes\rho_{BM}.
\tag{1}
$$

This says the reference carries no information about the *joint* receiver and memory when the local outcome is ignored. The defect of this condition is

$$
\eta=\tfrac12\|\rho_{RBM}-I_R/d\otimes\rho_{BM}\|_1 .
$$

It measures a static correlation, without deciding which system produced it. Pairwise independence alone does not suffice. The lab is allowed any local instrument. After its systems are traced out, only its measurement effects matter. The sum over all outcomes always gives back $\rho_{RBM}$.

Let $G$ be the claimed symbols, with all others merged into $\bot$. Their total probability is $p$. A proposed transformation $U_k$ of the quantum input has the test vector

$$
|u_k\rangle = (I\otimes U_k)d^{-1/2}\sum_j|j,j\rangle,\qquad P_k=|u_k\rangle\langle u_k|.
$$

If $\tau_k$ is the unnormalized state on $RB$ for outcome $k$, define the **score over all trials**

$$
F=\sum_{k\in G}\operatorname{tr}(P_k\tau_k)\le p .
$$

Thus $F=p$ exactly when every positive-weight claimed branch has the target state. With the independent entangled input, this is the Choi test of a quantum operation. In coordinates the unnormalized conditional map $\mathcal N_k$ satisfies $\tau_k=d^{-1}\sum_{a,b}|a\rangle\langle b|\otimes\mathcal N_k(|a\rangle\langle b|)$. Hence exact agreement gives $\mathcal N_k(A)=\Pr(K=k)U_k A U_k^\dagger$ for every input matrix $A$. The branch probability is then input-independent. For $\eta>0$ the same score remains measurable, but a channel acting on an independent input is no longer established.

**Where the candidate time law enters.** We ask whether the ideal transformations all preserve the *same* matching of input and receiver basis values. After fixed changes of basis they are diagonal. This is a necessary feature of a single fixed generator $U_k=e^{-iHt_k}$ and also of that family with fixed basis changes on the two sides. No values or ordering of the $t_k$ are supplied or recovered. A basis-free test is whether the relative unitaries $U_*^\dagger U_k$ commute pairwise for one anchor $*$. Commuting unitary matrices have a common eigenbasis. Conversely a fixed matching makes those relative unitaries diagonal in the same basis. A general driven evolution need not have this property.

## 2. Exact bounds

Put $q=1/d$. Give a disjoint memory an error budget $e$ for guessing $K$, counting every trial including refusals. For this full reading put $b=1/d^2$. If the memory need only guess whether $K\in G$, put $b=q$ and count just binary mistakes. In both cases set

$$
A(p,e)=\min\left\{p,\ q,\ bp+e,\ \frac{bp+(1-q)e}{1-q+b}\right\}.
$$

**Theorem.** For an independence defect at most $\eta$,

$$
\boxed{F_{\max}=\min\{p,A(p,e)+\eta\}.}
\tag{2}
$$

The upper bound applies to every permitted choice of bases, target family and measurement. The maximum allows the source, measurement and ideal family to be chosen. The same family of $d$ phase rotations about a common generator suffices at every point. Fixed narrower menus or a particular state can perform worse. In the binary case $A(p,e)=\min\{p,q,qp+(1-q)e\}$.

Consequences include the following.

- At $\eta=0$, perfect conditional transfer implies $p\le1/d$ and $e\ge p$. Always predicting refusal attains that error. No remote fragment, even one permitted arbitrary quantum measurements, improves the prediction under (1).
- With no refusals and a perfect remote copy of the full reading, the maximum score under independence is $1/d^2$. Exact apparent transfer then requires defect at least $1-1/d^2$. For a qubit this is $3/4$, while ignoring the copy reduces the required defect to $1/2$.
- With no refusals and no memory requirement, the score is at most $1/d+\eta$. A measured score above that value rules out this fixed-source explanation under the stated defect bound. It does not prove that time has emerged.
- For $m$ jointly tested independent input pairs, a common matching on their full tensor product gives $p\le d^{-m}$ at zero defect and exact transfer. This tests all coherent superpositions jointly. Separate tests on the individual pairs do not justify exponentiation.

### Proof of the upper bounds

In the matching basis take the projector $C=\sum_j|jj\rangle\langle jj|$. Every $P_k$ is supported there. For any subnormalized receiver state $T$,

$$
\operatorname{tr}[C(I/d\otimes T)]=q\,\operatorname{tr}T,
\qquad
\operatorname{tr}[P_k(I/d\otimes T)]=q^2\operatorname{tr}T .
\tag{3}
$$

The second identity follows from maximal entanglement. The first uses the common preserved basis. Each test on $RBM$ has probability within $\eta$ of the independent comparison. This follows by taking the positive and negative parts of the traceless state difference. Since the comparison uses the actual marginal $\rho_{BM}$, all probabilities of $D$ are unchanged. In particular $F\le q+\eta$ by summing the claimed branches against $C$, a positive test, and extending the sum to all branches.

Write $s=\Pr(D\text{ predicts active})$ and $z=\Pr(D\text{ predicts active},K=\bot)$. Then $s\le p+z$. Correctly guessed active outcomes contribute at most $bs+\eta$. For a full guess use the combined effect $\sum_{k\in G}P_k\otimes E_k$ with $E_k$ the memory effects. For a binary guess use $C\otimes E_{\rm active}$. These effects bound the contribution because for a fixed guess one can sum over all true outcomes instead of only the correctly guessed ones. Erroneous active outcomes have mass at most $e-z$. Thus

$$
F\le bs + e-z+\eta.
\tag{4}
$$

Regardless of which active symbol was guessed, its score is bounded by the common subspace test. All active guesses together contribute at most $qs+\eta$. True active outcomes with inactive guesses have mass $p-s+z$. Thus

$$
F\le qs + p-s+z+\eta.
\tag{5}
$$

Equation (4) gives $F\le bp+e+\eta$. Multiply (4) by $1-q$ and (5) by $b$, then add. The coefficient of $s$ cancels, and the coefficient of $z$ is $q+b-1\le0$. This proves (2) as an upper bound. The full-guess inequality $F\le p/d^2+e+\eta$ even survives arbitrary target unitaries because it only uses maximal entanglement.

## 3. Attainment in a single state

Use an independent maximally entangled pair $RX$ and a second one $AB$, with $X,A$ in the lab. Define the orthonormal basis

$$
|v_{uj}\rangle=d^{-1/2}\sum_{a=0}^{d-1}e^{2\pi i j a/d}|a,a+u\bmod d\rangle .
$$

Measuring $XA$ in its complex conjugate basis gives each pair $(u,j)$ probability $1/d^2$ and leaves $RB$ in the corresponding vector $v_{uj}$. Direct contraction gives the unnormalized vector $v_{uj}/d$. This is entanglement swapping. The dial can report the phase $j$ or refusal. The ideal target at symbol $j$ is $v_{0j}$, arising from powers of a single diagonal unitary. All raw outcomes remain in the normalization. The zero-shift outcomes have total mass $q$. Selecting them all already gives the perfect $p=q$ example.

Here is the construction for arbitrary $p,e$ under (1). Put $F_0=A(p,e)$ and

$$
y=\max\!\left(0,\frac{F_0-qp}{1-q}\right),\qquad
s=p-y,\qquad x=F_0-bs-y .
$$

Then $0\le s\le1$, $0\le y\le q(1-s)$, $0\le x\le(q-b)s$, and $x+y\le e$. For $F_0\le qp$ this follows from $bp\le F_0\le bp+e$. Otherwise $x=(q-b)s$, the cap $F_0\le q$ gives the bound on $y$, and the fourth term of $A$ gives the error bound.

Use a shared classical coin with probability $s$ of an active prediction. One copy sits in the lab and one in the remote memory. It is independent of the two pairs. The local reporting rule is as follows. Randomized fractions can be implemented directly as measurement effects.

- **Full guess, active prediction.** The memory guesses symbol zero. The lab reports zero except on a fraction of the $u=0,j\ne0$ outcomes, of mass $x$ over the whole experiment, on which it reports $j$. The score contribution is $bs+x$ and the error contribution is $x$.
- **Binary guess, active prediction.** The lab reports $j$ on every outcome. The score contribution is $qs=bs$ and no mistake is made on the flag. In this case $x=0$.
- **Inactive prediction.** The lab reports $j$ on a fraction of the $u=0$ outcomes, of total mass $y$, and otherwise reports refusal. This contributes $y$ to both score and error.

The active mass is $s+y=p$, the score is $F_0$, and error is at most $e$. The joint measurement is local to the lab. Nobody at the receiver applies a correction. The local label is needed to sort the statistics.

**Allow a defect.** Write the same construction as a static mixture of the memory prediction, local raw labels and Bell vectors on $RB$. All its statistics for this test are identical. Among active outcomes on which the Bell vector is orthogonal to its assigned target, change a total mass $\min(\eta,p-F_0)$ to that target without changing any classical label. Every Bell vector has the same receiver marginal. The memory and joint receiver-memory marginal remain unchanged. The reference remains uniform. Replacing this mass costs at most that much trace distance from the independent state by the triangle inequality. The score goes up by exactly the mass moved. This proves the other inequality in (2). For a positive defect this is a correlated imitation, with no claim of a free input.

**Stationarity.** These examples use joint states and local effects. For an explicit energy realization encode each logical $d$-level register in two physical ladders using $|a,d-1-a\rangle$. Each pair has the same fixed total bare energy on every code vector. The joint states are stationary and the measurements can be extended block diagonally outside that sector. The degeneracy is a supplied resource. The construction does not explain how the apparatus is assembled, how a choice becomes available or how its result is permanently written.

### A stronger test if pairwise independence is known

A reference can be individually independent of the receiver and individually independent of the memory while still sharing information with the pair. Suppose $\rho_{RB}=I/d\otimes\rho_B$ is additionally verified. The same subspace argument now gives $F\le q$ regardless of the joint defect. For exact transfer $F=p\le q$, the **minimum** defect compatible with the prediction budget is

$$
\boxed{\eta_{\min}=(p-e)_+(2-q-b).}
\tag{6}
$$

The attaining example even has all three pairwise marginals product. For a qubit at $p=1/2$ and zero error, the complete memory of the dial requires defect $5/8$, while a record of the active flag alone requires $1/2$.

To prove the bound, use a single test block diagonal in the memory outcome. For an active prediction use the corresponding $P_k$, or $C$ if only the flag is predicted. For an inactive prediction use $I-C$. On the active guesses the excess over the independent comparison is at least $p-e+z-bs$. On the inactive guesses the excess is at least $s-z-qs$. Indeed, the total $C$ probability agrees with its independent value by the pairwise condition, while all correctly predicted active flags lie in $C$. The summed excess is at most $\eta$. Since $s\ge p-e$ and $q+b\le1$, this proves (6). For an imperfect transfer each of the two lower estimates can lose at most $p-F$. Consequently $\eta+2(p-F)\ge(p-e)_+(2-q-b)$.

For equality start with the uniform mixture over the $d^2$ Bell vectors $v_{uj}$, with a local classical register indexing the mixture. Assign $p$ of the total mass to successful labels by taking a uniform fraction $p/q$ of the $u=0$ cases, and report their true phase $j$. Mark a uniform subfraction of these successes of total mass $s=(p-e)_+$ with the correct memory value. The memory says inactive on everything else. This is a single fixed distribution over local and memory labels, with no operation from the lab to the memory. The unconditional $RB$ state is completely mixed. Each component is maximally entangled, so $R$ and $B$ separately have uniform marginals even with the memory label specified. In the active memory blocks the total trace distance from independence is $s(1-b)$, since each normalized block is one specified phase mode or the uniform mixture over all zero-shift modes. The inactive block lacks mass $s$ uniformly from the zero-shift modes, giving distance $s(1-q)$ after comparison with its own weight times the uniform state. All operators here are diagonal in the Bell basis. The sum attains (6). The local register and remote memory exploit a genuine three-way correlation. No independent quantum input has been constructed in this example.

## 4. What would escape the obstruction?

A lab can sort a fixed state into perfectly convincing conditional transfers. A recipient with only an untouched remote memory cannot identify when those successful transfers occurred. To use the label one must explain a way for the recipient to obtain it. A communicated label, an overlapping physical encoding, initial dependence of the reference on the joint apparatus, and a comparison of different global solutions violate different assumptions here. None is a derivation of a time direction by itself.

A second escape is to abandon the single preserved basis. With every shift and phase retained as a separate symbol the same Bell measurement gives $p=F=1$ under exact independence. The proposed unitaries now include shifts and phases, with no common matching of basis states for the entire family. The combined outcome is unpredictable to any disjoint memory beyond probability $1/d^2$. One can obtain perfect conditional curves in every branch by giving up the one-generator criterion. No ordering of the symbols follows.

This study supplies a quantitative obstruction for coherent intervention and an exact stationary imitation at its boundary. It leaves the weaker goal of deriving an ordinary classical choice in a common history open.

## 5. Scope, checks and related work

The [earlier static-cost calculation](../../../../studies/temporal-dimension/cost.tex) treats classical requests for a known target state, optimized over a local success filter. Here a coherent reference, the observed dial, a single candidate family of transformations and an untouched predictor are tested together. The Bell construction is standard. For the relation between complete teleportation schemes, orthogonal maximally entangled bases and unitary corrections, see [Werner (2001)](https://arxiv.org/abs/quant-ph/0003070). For the role of maximally entangled overlap in quantum information, see [König, Renner and Schaffner (2009)](https://arxiv.org/abs/0807.1338). This is a mathematical proposal for review. No novelty or empirical claim is made.

[Dial.lean](Dial.lean) proves the sum calculation on the projected diagonal, the finite probability-table reduction from row budgets, the upper inequalities with a defect, the binary consequence and both directions of the scalar construction. [check.py](check.py) checks the exact Bell projector identities in dimensions two and four and 3,179 rational parameter cases across dimensions two, three, four, five and eight, including changes in the source. The reductions to quantum tests, trace-distance argument and physical implementation are written proofs. These are synthetic checks. No experiment is reported.
