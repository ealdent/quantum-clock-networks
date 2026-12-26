# Can a resident make a change?

[Study 26](README.md) · [How the order was inferred](Branches.md) · [Check the complete matrices](checks/records.py)

**A record can be read inside one stationary solution. Changing the record by operating only on a setting register is a much stronger demand.** The exact price of that distinction depends on how much of the clock carries the change. It can be computed for every tree that passed the connection tests. On a circle there is another obstruction even to replacing one contact in the law.

## 1. Separate three experiments

1. **Compare laws.** Replace one coefficient of a constraint, solve again with the same reference input and compare the answers. This is how the [tree](Branches.md) and [circle](Resonance.md) were inferred. It does not establish that a resident can replace a coefficient.
2. **Compare preparations in one law.** Include a program, a data bit and two blank memories in the quantum system. Read the records conditioned on positions. All these degrees of freedom can be in a single coherent stationary state.
3. **Act on an existing history.** Apply an operation on specified physical factors or positions. Require the result to satisfy the same constraint, with a changed record. This tests a proposed account of how the resident could make a change while remaining in the physical sector. It is an extra hypothesis about admissible actions. Other approaches describe an action by the correlations in experiment 2.

The [earlier reader experiment](../frontiers/CLOCK_PRIORITY.md) concerns a different freedom. It changes *which property is measured* and compares the resulting ensembles. Here the reading and the position basis are held fixed.

## 2. One law with two memories

Use registers $(p,x,m,n)$ for the program, data, first and second memories. Let two unitary permutations act on computational basis states,

$$
A:(p,x,m,n)\longmapsto(p,x,m\oplus px,n),\qquad
B:(p,x,m,n)\longmapsto(p,x,m,n\oplus m).
$$

Both are Hermitian involutions. Choose an input $\sum_{p,x}|p,x,0,0\rangle a_{px}$, where each coefficient may be a vector on an untouched reference. On the open three-site line insert $A,B$ on the two links of a scalar unit-weight path Laplacian. The diagonal blocks are $I,2I,I$. The off-diagonal blocks are $-A,-B$ and their adjoints. The stationary amplitudes in the aligned basis are $u,Au,BAu$ for **every** $u$. The last two displays have memory values $(px,0)$ and $(px,px)$ in each branch. More identity links retain both copies for as many positions as desired. Either memory can be read independently to report that classical bit. Arbitrary quantum states have not been cloned.

A coherent input with $p=1$ and $x$ maximally entangled with a reference gives the **same** reduced data-reference state at those two displays, an equal mixture of $00$ and $11$. The second memory is blank in the first case and a perfect record in the second. Dephasing or departure from an initial subspace cannot count accessible records.

For the [circle](Resonance.md), take nine equally weighted positions, $d_i=0$, $b=1$. The inverse block is $i$ times the eight-site ordered sign matrix, invertible since the equations for a kernel vector give alternating entries and then a zero first entry. Use these aligned raw terms in cyclic order,

$$0,\ A,\ 0,\ B,\ 0,\ B,\ 0,\ A,\ 0.$$

The four gates are $iA,iB,iB,iA$. Their product is identity. The five zero-term positions are physical displays,

$$u,\quad iAu,\quad -BAu,\quad -iAu,\quad u.$$

At a loaded position the actual amplitude is $(I-iA)^{-1}$ or $(I-iB)^{-1}$ applied to the incoming boundary vector. Its squared norm is half the incoming squared norm. Thus the physical normalization is input independent. In coordinates with bare amplitude one, the squared norm of the complete state is $7\|u\|^2$. The probability of each passive display is $1/7$, and of each contact $1/14$. The copies exist, agree, and are then erased. The calculation assumes the program, the gates, a choice of blank memory boundary, and the readout convention. [Lean](formal/Copy.lean) verifies the basis actions with general coefficients, the two involutions, symmetry and the four-gate identity. [The check](checks/records.py) solves both full Hamiltonians.

### Why a single change cannot work around the circle

Take a cut, a fixed product $P$ up to a changed gate, and the remaining product $R$. If both $RAPu=u$ and $RBPu=u$, injectivity of $R$ gives $APu=BPu$. Every unaffected display agrees. At the changed contact both faces agree, so subtraction fixes its load $w$ and then its raw amplitude as well. The same result holds on any common input subspace. In the two-record example the program controls **two** occurrences of $A$.

For different inputs $u,v$ and respective closure errors at most $\epsilon,\eta$ in vector norm,

$$
\|APu-BPv\|\le\epsilon+\eta+\|u-v\|,\qquad
\|APu-BPu\|\le\epsilon+\eta+2\|u-v\|.
$$

Use the isometry of $R$ and the triangle inequality. This controls near-closure too. [Lean](formal/Closure.lean) · [Bounds on closure errors from calibration](Tests.md).

## 3. A local action on an open history

Let $G_v$ be the product inferred at site $v$ of a rooted tree, with $G_o=I$. Absorb position phases in the basis and write $p_v=|\psi_v|^2>0$, $\sum p_v=1$. The **whole** solution space is the range of the isometry

$$
W u=\sum_v\sqrt{p_v}|v\rangle G_vu.
$$

Consider one outcome operator $K$ of an intervention applied to $Wu$. A particular branch can mix clock positions, entangle extra systems and have norm less than one. Use amplitudes $x_v=G_v^\dagger\langle v|KWu\rangle/\sqrt{p_v}$ in the common input frame. An extra retained system can be included with identity propagation. In this frame membership in the sector means $x_v$ is **constant**. Orthogonal projection gives its weighted mean $m=\sum p_v x_v$. For any $z$,

$$
\|KWu-Wz\|^2=\underbrace{\sum_v p_v\|x_v-m\|^2}_{\ell}+\|m-z\|^2 .
$$

Assume the branch leaves the amplitudes outside a region $S$ equal to one common $a$ in this frame. For an action confined to $S$ one has $a=u$ or a scalar multiple of $u$, including $a=0$ for a click confined to $S$. This restriction is on the **output amplitudes**, so it also covers more general actions. Write $q=\sum_{v\in S}p_v>0$ and $b=q^{-1}\sum_{v\in S}p_v x_v$. Then

$$
m=a+q(b-a),\qquad
\ell=\sum_{v\in S}p_v\|x_v-b\|^2+q(1-q)\|b-a\|^2.
$$

These are expansions of squared norms. Consequently

$$
\boxed{\qquad (1-q)\|m-a\|^2\ \le\ q\,\ell .\qquad} \tag{1}
$$

[Projection.lean](formal/Projection.lean) proves the identity and inequality for arbitrary amplitudes, using the real part of the complex inner product. It also proves the zero-error obstruction directly. The lower bound is attained whenever the transformed amplitude is constant throughout $S$. For example, at each touched position apply $G_v B G_v^\dagger$ for a common unitary $B$, leaving the rest alone. If $B$ is nontrivial on the input and $0<q<1$, this attains the bound with positive leakage.

* **Exact action.** Even one untouched position determines the entire logical vector of a valid output. A proper-region action equal to identity elsewhere cannot change a stationary history into a different one. For a channel preserving the sector every Kraus branch must individually stay in it, since out-of-sector probabilities are nonnegative and add. Branches that are scalar elsewhere therefore act only by scalars on the code.
* **Local click.** For $a=0$, $\|m\|^2\le q\|KWu\|^2$. Even after conditioning on a successful nonzero click, at most fraction $q$ remains in the original sector. Projecting onto the touched positions attains this exactly. A second, global projection back onto the sector is a further operation.
* **Position-preserving logical action.** An operator diagonal in position with blocks $K_v$ implements $B$ on the full sector precisely when $K_v=G_vBG_v^\dagger$ at every site. Compare coefficients of $KW=WB$. For an action independent of position this requires commuting with all the $G_v$, by first using $G_o=I$. This specifies the support needed by this implementation. Other physical operations can mix positions.

## 4. Flipping an actual program

Use a single block-diagonal constraint with independent orthogonal program states $|0\rangle,|1\rangle$. In each block there is a tree law of the preceding form. Only the unitary on link $e$ changes, from $U$ to $V$. The subtrees, bare weights and other gates agree. This includes the example in §2 with the program separated from the other bits.

Let $G_v$ denote the old and $F_v$ the new products. Let $R$ be the common product to the tail of $e$. Put
$$
D=D_e,\qquad q=\sum_{v\in D}p_v,\qquad A=R^\dagger V^\dagger U R .
$$
Since the parts after the changed gate cancel in the relative product,
$$
F_v^\dagger G_v=\begin{cases}
I&v\notin D,\\
A&v\in D.
\end{cases}
$$
This holds for **arbitrary noncommuting gates**, including untested links in the original scalar law subject to the [partial experiment](Branches.md). It uses exactly the recovered path lists. Let $W_0,W_1$ be the two history isometries with the tag stripped off. Thus $W_1^\dagger W_0=(1-q)I+qA$.

A deterministic operation on the program factor alone, starting at sharp $0$ and ending at sharp $1$, leaves the rest in $W_0u$. The same holds on a successful program-only branch after normalization. For every new input $z$,

$$
\boxed{\quad
\|W_0u-W_1z\|^2
=q(1-q)\|(A-I)u\|^2+\|(1-q)u+qAu-z\|^2 .
\quad} \tag{2}
$$

[Edit.lean](formal/Edit.lean) proves cancellation from the inferred lists. [ProgramEdit.lean](formal/ProgramEdit.lean) proves (2) from the two stationary equations, the existence of the minimizing solution and the exact obstruction. The program-factor operation uses the usual tensor product rule. The optimization is over the linear sector, without requiring the minimizing vector to be normalized.

For a unit input the first term is the probability of failing a new-sector check. The probability of projecting onto the **specified** new state for the same input is $|1-q+q\langle u,Au\rangle|^2$. In particular, when the change creates a perfectly distinguishable record the probabilities are $2q(1-q)$ and $(1-q)^2$, respectively. With weights $(1/2,3/10,1/5)$ in the open example and data bit $1$, the failure probability is $1/2$, and the same-input success probability only $1/4$. At $q$ close to one, failure can be tiny because the nearest legal history has almost completely changed its input.

There is an exact way to obtain the requested history. Along with changing the program, apply $F_vG_v^\dagger$ at each affected position, controlled by the position. The inverse prescription on the other tag makes this a unitary exchange. Every affected position with $Au\ne u$ has a changed amplitude. A switch at the program alone cannot accomplish this. Requiring an independently readable changed result on a separate memory gives a further elementary constraint. Any trace-preserving operation on disjoint factors leaves the reduced state of that memory and any untouched clock unchanged. A postselected comparison must include its success flag.

**Scope.** All three experiments fit ordinary quantum mechanics. They separate the existence of a coherent history, a counterfactual change of the law, and the support of a physical action on a completed history. None says that a resident must edit an already completed history in order to act. To decide that question one needs a physical account of which interventions are available, and at which boundary the data are held fixed.
