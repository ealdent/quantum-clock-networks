# When can a sampled event have a stable, truthful record?

**For an exact stationary sector, the yes and no outcomes must reach that sector in orthogonal subspaces.** This is necessary and sufficient for an unrestricted record. There is a stronger condition if the record must be located in one particular memory. An exact error versus disturbance bound follows when all states in the sector give the same chance to sample the event.

This is a test of compatibility. It does not assume a measurement happens, a clock advances, or a fresh pointer is available. Stability here means that either outcome of reading the record leaves an allowed stationary solution, possibly a different one. This suffices for repeatability on the sector. Stability against unknown perturbations, thermal fluctuations or actual erasure is a different demand.

## 1. The exact criterion, including unequal sampling weights

Use a finite Hilbert space. Let $P$ project on a specified eigenspace of the energy operator, or on a stationary solution subspace within one eigenspace. Write $C,W$ for orthogonal projections specifying the two mutually exclusive events, such as success and failure at a particular dial reading. $D=C+W$ is the region in which there is a question to answer. There is no relative order on these three possibilities. The complementary region is $O=I-D$.

A binary record is a projection $M$ commuting with $C,W$, so the event and report can be checked together. Yes is $M$, no is $I-M$. Truth on all solutions means

$$
(C(I-M)+WM)P=0.
$$

The two summands are disjoint error projections. Stability means $[M,P]=0$. Define the positive operators on the sector

$$
X=PCP|_P,\qquad Y=PWP|_P .
$$

**Theorem.** There is a stable truthful record on the whole apparatus if and only if $XY=0$.

* Necessity. On the sector $T=M|_P$ is a projection. Truth gives $XT=X$ and $YT=0$. Taking adjoints gives $TY=0$, so $XY=0$.
* Sufficiency. Split the sector into $\mathcal Y=\operatorname{ran}X$, $\mathcal N=\operatorname{ran}Y$, and their joint null space. The split is orthogonal. $W$ kills $\mathcal Y$, $C$ kills $\mathcal N$, and both kill the null space, since expectation zero for a projection implies annihilation. Moreover $O\mathcal Y$ is orthogonal to the $O$ images of the other two spaces. This follows by subtracting the two sampled inner products from the full inner product. Set $M=C+\operatorname{proj}(O\mathcal Y)$. It is the identity on $\mathcal Y$ and zero on the other two spaces. It commutes with $C,W$, preserves $P$ and is truthful even outside $P$.

When $PDP=pP$ for $0<p\le1$, the criterion is precisely that the **conditional effect** $T_0=X/p$ be a projection, since $Y=p(I_P-T_0)$. If $T_0=tI_P$ with $0<t<1$, every stable record is conditionally independent of the answer on every solution. Indeed for any compatible stable $M$, $PCM P=ptPMP$ and $PDM P=pPMP$. Even the best stable prediction errs with probability $\min(t,1-t)$. Predicting a likely outcome can be very accurate while revealing nothing about the exceptional cases.

**A local memory.** Suppose $PDP$ is invertible on the sector and $C,W$ act outside the proposed memory. An exact record on that memory exists precisely when the theorem holds **and** the reductions of the projectors onto $\mathcal Y,\mathcal N$ to the memory have disjoint supports. Necessity follows since $M$ must give opposite definite values on these entire subspaces, including their parts outside the sample. For sufficiency, read the local support of the first reduction. It acts identically on $\mathcal Y$ and vanishes on $\mathcal N$, which exhaust the sector. This last test can fail even if an unrestricted record exists. For example two orthogonal Bell states of a memory and a partner have identical memory reductions. One can add an orthogonal external sign to label the two global alternatives.

## 2. Sharp price of an accurate record

Assume $PDP=pP$. Allow worst-case conditional error at most $e$ for every normalized sector vector. Define

$$
d=\max_{t\in\operatorname{spec}T_0}\min(t,1-t),\qquad
b=p\max(0,d-e).
$$

Use the standard unread projective test as a measure of how far the record fails to preserve the sector. For a normalized solution $\psi$ its failure weight is

$$
L_\psi(M)=\|(I-P)M\psi\|^2+\|(I-P)(I-M)\psi\|^2.
$$

**Theorem.** For every compatible binary projection $M$ meeting the error budget,

$$
\boxed{\sup_{\psi\in\operatorname{ran}P,\ \|\psi\|=1}L_\psi(M)
\ \ge\ 2b(1-b).}
$$

The bound is attainable for zero error in every dimension. It is attainable for all errors if each sampled outcome space has enough unused dimensions to perform the splits below. There is no claim of attainability by a given local memory. An arbitrary operation that discards the system and prepares a replacement is outside this test.

**Proof.** Write $V=PMP|_P$. The two amplitudes outside the sector differ by a sign, so $L_\psi=2\langle V-V^2\rangle_\psi$. The sampled part of $V$ differs from $X$ by false positives minus false negatives, bounded on both sides by the error projection compressed to $P$. The rest lies between zero and $(1-p)I_P$. Therefore

$$
p(T_0-eI_P)\le V\le p(T_0+eI_P)+(1-p)I_P .
$$

Order the eigenvalues of $V$ and $T_0$ increasingly. By the variational characterization of eigenvalues, entry $i$ satisfies $p(t_i-e)\le v_i\le1-p+p(t_i+e)$. No common eigenbasis was assumed. For the entry attaining $d$ this gives $b\le v_i\le1-b$, hence the bound.

**Attainment.** Diagonalize $T_0$ on the sector with basis $\psi_i$. In each of the three regions the projected vectors with distinct $i$ are mutually orthogonal, and their squared lengths are $pt_i,p(1-t_i),1-p$. At zero error, agree with all sampled answers. In $O$ assign the more probable answer to each projected vector. This puts $v_i$ at $pt_i$ or $1-p+p t_i$, whichever is closer to a pole. These assignments extend to a projection by completing each regional basis.

With error allowance, if $t_i\ge1/2$ reassign a fraction $\min(e,1-t_i)/(1-t_i)$ of the no component to yes, leaving the other two assignments unchanged. For $t_i<1/2$ use the opposite rule on the yes component. Ignore zero denominators. For a fractional assignment $s$, take a unit vector $u$ along that component and a fresh orthogonal **direction** $v$ within the same sampled outcome space, perpendicular to all occupied components and the other spare directions. A projection onto $\sqrt{s}\,u+\sqrt{1-s}\,v$ assigns exactly that fraction to the minority component's new answer. This uses dimension, with no state initialization. The compressed error and $V$ stay diagonal. Each $v_i$ is now at distance $p\max(0,\min(t_i,1-t_i)-e)$ from a pole, proving the claim.

## 3. Apply it to the internal responder

For success at region $R$ in [the seven-bit law](README.md), $p=229/825$ and $T_0=(225/229) I_P$. A stable memory can guess success every time and be correct 98.25% of the time. It cannot identify the failures at all. For a perfectly truthful log the **minimum worst-case failure of the unread test** is

$$
2(4/825)(821/825)=6568/680625\approx 0.965\%.
$$

This small number reflects how rare the exceptional cases are. The observable that says no just on a sampled failure attains the bound. The sample spaces each have dimension 32 and each occupied image has dimension 16, so the full error curve is available to unrestricted projections. This is a statement about the success question. It does not say all facts are lost. The external calibration sign, for example, can be conserved exactly.

There is a subtle trap in the word *record*. The command at $R$ is decoded perfectly by majority. The target can check the physical sign of the coupling perfectly. Yet the compressed event “command was the one that met the goal” has an eigenvalue strictly between zero and one. No stable exact record of that event exists in this sector, even giving the observer global access. Appending hardware and changing the solution space can change the conclusion.

[Retention.lean](Retention.lean) checks the compression algebra, the orthogonality obstruction for a globally truthful report, scalar steps of the error bound, endpoint formulas and exact example. The sector-only extension, spectral comparison, local criterion and construction of the attaining projections are written proofs above. [check.py](check.py) checks the example on the full physical space and tests a rational grid of error budgets.
