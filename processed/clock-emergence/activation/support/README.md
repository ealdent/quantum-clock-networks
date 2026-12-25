# Where must an observer be able to touch the carrier?

A contact at one clock position suffices for an exact switch at a leaf. A switch between two larger regions requires more. If the observer has to preserve positions and leave the carrier alone somewhere, it must generally be able to touch the carrier at **every position across the cut and consult every switch there**. This applies even to a proposed symmetry of a single stationary law. It requires no decision about which side is the past.

There is an important way around the obstruction. If the observer can rearrange clock amplitudes coherently, a single suitably equipped contact can suffice anywhere. We give the exact cost of this freedom below. Neither premise follows from an observer obtaining a clock reading. The results characterize possible maps. They leave open how an observer comes to apply one.

## 1. Physical assumptions and score

Use the [stationary tree](../../intervention/graph/README.md) with an undirected edge for each switch. In a fixed setting $x$ its allowed vectors are

$$
V_x\phi=\sum_v\sqrt{\pi_v}\,|v,x\rangle T_{v,x}\phi,
\qquad \sum_v\pi_v=1,\quad\pi_v>0.
$$

Each $T_{v,x}$ transports a two-level system from an arbitrary reference vertex. The matrix on a link is the identity for switch value 0 and a determinant-one unitary for value 1. Inversion changes the endpoint convention. A controlled setting change $x\mapsto y$ succeeds with the probability of projection into the full image of $V_y$. The score is the minimum over the unknown carrier state, including an untouched reference. No particular logical rotation is demanded in the target space. Tested maps are deterministic, all outcomes count and we grant independent private memory. For the upper bounds it suffices to test the carrier maximally entangled with a reference.

Sections 2–4 require **position preservation**. After retaining the environment, the proposed operation acts at each position $v$ by an isometry $O_v$ on the carrier with possible extra outputs. Equivalently we permit arbitrary channels whose outputs stay at $v$ for every input initially supported at $v$. For $v$ outside an addressable set $D$, the operation there is the identity on the carrier tensored with an apparatus isometry. It may give that branch a phase or a distinct memory. The apparatus may flip the desired switch everywhere. Positions may have arbitrary coherent tags fixed by $v$. We disallow using a tag of an unread switch or any other setting-dependent resource in its place. A restriction on positions is a restriction on the operation, stronger than merely requiring unchanged final probabilities on one input. It is a model of access in configuration space, not a derivation of spatial locality.

Projecting each position's other outputs onto the requested apparatus values gives a contraction $B_v$ from the carrier to the carrier and private environment. The resulting amplitude in the target, with the target isometry undone, is

$$
\sum_v \pi_v (T_{v,y}^\dagger\otimes I)B_v T_{v,x}\phi. \tag{1}
$$

On the maximally entangled test we can treat these maps as vectors. The inner product of vectors for carrier matrices $M,N$ is $\operatorname{tr}(M^\dagger N)/2$, with a sum over any common environment coordinates. Use the real part when comparing amplitudes. Each contraction has vector norm at most one. Outside $D$ the vector at $v$ is $M_v\otimes e_v$, with $M_v=T_{v,y}^\dagger T_{v,x}$ and $\|e_v\|\le1$.

## 2. Sharp position bound

For a single switch $e$, cut its edge and use a reference on side A. The $M_v$ equal $I$ on A and a common matrix $J$ on B because transport beyond the changed link cancels. Write

- $a,b$ for the masses of positions outside $D$ on A and B respectively,
- $c=1-a-b$ for total mass in $D$,
- $t=|\operatorname{tr}J|/2$.

For a fixed input setting the exact optimum is

$$
\boxed{F_{\rm fixed}=(c+\sqrt{a^2+b^2+2ab t})^2.} \tag{2}
$$

**Upper bound.** The first two groups in (1) have norms at most $a,b$, and real inner product at most $abt$. The last group contributes at most $c$ in norm. Square the triangle bound on the sum.

**Attainment.** Use the same environment on both sides, choosing the sign of the second group so $\pm\operatorname{tr}J/2=t$. Write $R=aI\pm bJ$ and $d=\sqrt{a^2+b^2+2abt}$. A determinant-one qubit unitary is a real linear combination of $I,iX,iY,iZ$, where $X,Y,Z$ are the Pauli matrices. Every such combination has its adjoint times itself equal to its squared coefficient length times $I$. Thus $R/d$ is unitary when $d>0$. At each accessible position set $O_v=T_{v,y}(R/d)T_{v,x}^\dagger$. Every carrier input now passes with the displayed probability. If $d=0$, both protected masses vanish and an arbitrary common logical unitary works. This construction allows the device to use the other switch values. Section 4 tests that freedom.

For $t<1$ perfect membership requires and suffices that **one whole side be accessible**. Approximate acceptance also restricts the inaccessible masses. For achieved worst-case pass probability $F$,

$$
ab(1-t)\le (a+b)(1-\sqrt F).
$$

This follows by factoring $(a+b)^2-d^2=2ab(1-t)$. If a proposed map's tested output vectors differ by at most $\delta$ in norm from those of a permitted device on the maximally entangled input, in a common environment, the upper bound on $\sqrt F$ increases by at most $\delta$ by contractivity of the projection. A trace distance bound on output density operators instead adds directly to the probability bound.

For the uniform three-position example with $t=0$ and a switch between a leaf and the middle, the following scores are exact.

| Carrier contact, preserving positions | Best membership |
|---|---:|
| None | $5/9$ |
| Only the middle, or only the other leaf | $(1+\sqrt2)^2/9\approx 0.64760$ |
| Only the leaf of that switch | $1$ |

The exact leaf operation multiplies that leaf's carrier by the switched link rotation and changes the switch everywhere. Its reverse uses the inverse rotation. It needs no information about the other switch. The previous [apparatus-only bound](../../intervention/graph/Access.md) of $2/3$ allows arbitrary redistribution of clock weight. This explains why even a restricted contact at the middle can score below that number.

## 3. An exact expression beyond a single changed link

For any two qubit sectors of the displayed form the matrices $M_v$ have real four-component unit coefficient vectors $m_v$ in the basis above. Let $C$ be the protected positions, $c=1-\sum_{v\in C}\pi_v$. For a fixed setting pair define

$$
Z^2=\max_{E\succeq0,\ E_{vv}=1}\ 
\sum_{v,w\in C}\pi_v\pi_w (m_v\cdot m_w) E_{vw},\qquad E\text{ real symmetric}.
$$

Then $F_{\rm fixed}=(c+Z)^2$. For the upper bound take the real Gram matrix of the protected environment vectors. Completing its diagonal to one only increases the objective. For attainment realize an optimizing Gram matrix with real unit vectors $e_v$. Every environment component of $W=\sum_{v\in C}\pi_v M_v\otimes e_v$ is a real combination of the four basis matrices, so $W^\dagger W=Z^2I$. If $C$ is nonempty the identity Gram matrix gives $Z>0$. Accessible positions can implement the common isometry $W/Z$ in the decoded coordinates, exactly as in (2). The empty case is immediate.

Perfect membership holds exactly when all protected $M_v$ agree up to sign, vacuously true for zero or one protected position. Indeed reaching $(\sum_{C}\pi_v)^2$ requires every pair of unit coefficient vectors to have absolute inner product one. Conversely signs on the apparatus can align all of them. In particular position-dependent private memories do not remove this obstruction.

## 4. Which other switches must be accessible?

Fix a non-scalar rotation $U$ on edge $e$, oriented in the formula from A to B. Keep at least one protected carrier position on A. We now demand an exact flip across **all** assignments of the other switches, using one position-preserving device. Some switches may be used as coherent controls. For every unread switch $f$ the action is tensored with identity on its register, with no external copy. Only the lab's own switch is changed.

**Criterion.** Every carrier position on B must be accessible. For each unread edge $f$ inside B, its rotation $F$ must commute with every matrix $PUP^\dagger$ obtained by transport $P$ from the B endpoint of $e$ to the nearer endpoint of $f$, over the possible settings strictly between them. There is no requirement to consult the switches inside A.

**Necessity.** Equation (2) gives the carrier condition. Exact success also forces the same decoded map at every position for each setting. To see this, apply (1) to the entangled input. An average of vectors of norm at most one has norm one only if every positive-weight vector is identical and unit. A single protected position in A fixes that vector to the identity with one common environment vector. Hence the required physical correction at a vertex in B equals $P_v U P_v^\dagger$, where $P_v$ is transport from the B endpoint to the vertex. The common environment vector cannot change when an unread switch changes, by examining the protected position. The two required corrections just across $f$ are therefore $K=PUP^\dagger$ and $FKF^\dagger$ with the **same phase convention**. Equality is the commutation test. Even a minus sign would be detectable relative to A.

**Sufficiency.** Set the carrier correction to identity on A and to $P_v U P_v^\dagger$ on B for the off-to-on flip. For the reverse flip use the adjoint. The test makes each unread setting irrelevant at its edge, and conjugating by the rest of the path preserves equality. Thus the proposed maps use only the permitted registers. They agree with the same logical identity in every sector. In graph coordinates with transport undone these are bare coherent toggles. They commute with the full stationary Hamiltonian, whose graph operator is independent of setting in those coordinates.

With $U=i\,\mathbf n_e\cdot\boldsymbol\sigma$ and all other rotations of that type with pairwise nonparallel axes, setting the intervening switches off already shows that **every switch in B must be available**. Under this protected-position premise a device with access to its own switch alone is exact only if B is one leaf and the leaf is accessible. Collinear rotations, or the absence of any protected position, can invalidate this last conclusion.

### What it costs to give every edge an independent actuator

Assume the nonparallel traceless case and at least one protected position for each switch. Consider coherent reversible implementations on the physical registers with no extra output and demand exact commutation on the stationary space. Orient every edge from its protected side to the side whose carrier correction it forces. This orientation describes support, with no chronology assigned to it.

Two such edges cannot point into the same vertex. At that vertex their physical carrier operations are the two bare rotations. In the square where only those switches vary, protected-position phases could in principle differ along the two routes. Each phase, however, is common to the whole solution for a given move in the transported coordinates. To fix these phases for the commutation test we explicitly require **identity including phase** at a protected position for each assignment. Then at the common vertex the two products would have to agree on every vector, contrary to noncommutation. If only rays are protected, anticommuting rotations can differ by a sign and this argument alone does not exclude two inward edges.

With this phase convention, a tree has one vertex with no incoming edge and all edges point away from it. Indeed the indegrees sum to the number of vertices minus one, and each is at most one. Conversely any such choice gives commuting toggles by using that root as the common frame. They realize the support bounds simultaneously. Each edge must reach every carrier position in its far subtree and consult every switch entirely within that subtree.

Write $d(v)$ for the graph distance from the root and $n$ for the vertex count. The minimum total number of actuator–position incidences is $\sum_v d(v)$ because each position lies across every cut on its path to the root. The minimum total number of other-switch incidences is $\sum_v d(v)-(n-1)$, since every far subtree has one fewer internal edge than vertices. On a path, minimizing over roots gives $\lfloor n^2/4\rfloor$ position incidences by summing the two arithmetic progressions from a middle vertex. A single-position, own-switch actuator for every edge is possible precisely on a star, including the two-vertex case. These counts apply to actual toggle maps with protected positions. Merely imposing equalities between components of a stationary state does not grant those maps.

**Dropping the phase premise changes the result.** On three positions, orient both edges from the leaves into the middle. Take perpendicular rotations $U=iX$ and $F=iZ$. Use the middle as frame. The two ordinary toggles preserving their own leaf are then $U^{1-2x_e}$ and $F^{1-2x_f}$ on the logical qubit together with the corresponding bit flip. They anticommute in every setting since $UF=-FU$. Multiply the first toggle by $(-1)^{x_f}$. Both still square to identity, and the extra sign acquired on exchanging the order cancels the anticommutation. At the first protected leaf the carrier is now unchanged only up to that conditional sign. The two inward choices pass a test on definite-setting carrier density operators, though they fail coherent bare-contact equality. The extra sign consults a second switch, already available for the nontrivial correction across its edge.

More generally, granting access to every setting for phase control, phase-only repair of a family of reversible logical toggles is possible exactly when every elementary setting square commutes up to scalar. Necessity follows by cancelling the phases of a repaired square. For sufficiency, choose an arbitrary reference assignment and a path of bit flips to each assignment $x$, with logical product $P_x$. The products along any two paths with the same endpoints differ only by a scalar. Indeed adjacent distinct flips can be exchanged at scalar cost by hypothesis, and adjacent repeated flips cancel by reversibility. Sorting and cancelling reduces any path to a common representative. The corrected maps $P_y P_x^\dagger$ therefore differ from the old ones only by phases and satisfy every square exactly. The path choices here index an algebraic consistency test. They carry no physical order.

### Sharp penalty for a single unread switch

There is an exact quantitative version on the two assignments with all the other switches off and $f$ inside B either off or on. Take $U,F$ to be the traceless rotations above. Let $a$ be protected mass in A, $b$ the entire mass beyond $f$ away from A, with all positions outside the protected part of A accessible. Now $b$ counts **accessible** carrier positions where the observer cannot consult $f$. Set $c=1-a-b$ and $t=|\mathbf n_e\cdot\mathbf n_f|$. The optimal worst-case score over both assignments is again

$$
\boxed{(c+\sqrt{a^2+b^2+2abt})^2.} \tag{3}
$$

Further restrictions only decrease this ceiling. For the upper bound use the A endpoint of $e$ as frame. The protected group is $I\otimes h$, with $\|h\|\le a$. Let $W$ sum the physical contractions on the far group with their position weights, so $\|W\|\le b$ in the entangled-input norm. It is the same for both assignments. The two far-group contributions in (1) are $U^\dagger W$ and $U^\dagger F^\dagger W F$ with implicit identity on the environment. Averaging their real inner products against the protected group gives the real inner product of $W$ with

$$
\tfrac12(U+F U F^\dagger)\otimes h.
$$

The matrix in parentheses divided by two is $i(\mathbf n_e\cdot\mathbf n_f)\,\mathbf n_f\cdot\boldsymbol\sigma$, of norm $t$. Thus at least one assignment has cross term at most $abt$. Equation (2)'s upper-bound argument applies.

For equality choose the same unitary $Y$ throughout the far group equal to that midpoint divided by $t$, or $I$ at $t=0$. It commutes with $F$, so both decoded far contributions are $bU^\dagger Y$. Their overlap with the identity is $bt$. The free positions can align with $aI+bU^\dagger Y$ by the construction in §2, independently of $f$ since they are outside the far group. The reverse branch may be supplied by the adjoints. These are exact optima for the two specified tests. There is no claim of simultaneous optimality for many unread switches.

## 5. If the observer can rearrange the clock

We now change the access assumption and take the all-off sector as test input, so the apparatus and unknown carrier are initially a product in the map's domain. An apparatus unitary can route some weight to a designated contact subspace. A joint unitary there can touch the carrier and internal flags, acts within that subspace and is identity off it. A final apparatus isometry can rearrange the clock and restore its records. Factorizations of this kind are a resource comparison. Reading the factors as a scheduled circuit would **supply an order**. We do not assume each factor preserves the stationary constraint.

Let $V$ be the target isometry, $G=\operatorname{tr}_S(VV^\dagger)/2$ its reduced apparatus operator, $\lambda$ its largest eigenvalue, and $s=1-\lambda$. Let $q$ be an upper budget on the probability weight routed to the contact. With sufficient internal flags, for a qubit target as in §1 the optimum is

$$
\boxed{F_{\rm routed}(q)=
(\sqrt{\lambda(1-r)}+\sqrt{s r})^2,\qquad r=\min(q,s).} \tag{4}
$$

In particular $1-\lambda$ is the minimum contact weight for exact membership.

**Upper bound.** Test on a maximally entangled pair $\Phi$ with untouched reference. For actual contact weight $r$ the purified output is $\sqrt{1-r}\,x+\sqrt r\,w$, where the unit vectors $x,w$ have orthogonal apparatus supports and $x$ factors into an apparatus vector and $\Phi$. Omit zero branches. Every target unit vector $z$ including environment and reference satisfies $|\langle x,z\rangle|\le\sqrt\lambda$, since projection of $x$ has squared norm at most $\lambda$ by the definition of $G$. Put $a=\sqrt\lambda,b=\sqrt s,u=\sqrt{1-r},v=\sqrt r$. If $r\le s$ then $bu\ge av$. For $b>0$, choosing the target phase to make the left overlap real, use

$$
b\operatorname{Re}\langle u x+v w,z\rangle
=(bu-av)\operatorname{Re}\langle x,z\rangle+v\operatorname{Re}\langle a x+b w,z\rangle
\le (bu-av)a+v=b(au+bv).
$$

The expression $au+bv$ increases up to $r=s$ by differentiation, or the angle addition formula. Larger budgets have the trivial ceiling one. If $s=0$, no contact is needed.

**Attainment.** A real singular value decomposition of the weighted four-component coefficient rows of the target rotations gives

$$
V=\sum_i\sqrt{\lambda_i}\,|h_i\rangle U_i,\quad
\lambda_0=\lambda,\quad \sum_i\lambda_i=1.
$$

The apparatus vectors are orthonormal. Each unit right singular vector gives a determinant-one qubit unitary $U_i$. There are at most four nonzero terms. For $s>0$ implement the isometry

$$
\sqrt{1-r}\,|h_0\rangle I+
\sqrt{r/s}\sum_{i>0}\sqrt{\lambda_i}\,|h_i\rangle U_iU_0^\dagger.
$$

Route the first term around the contact and the other terms through it with orthogonal internal labels, then map those labels to the $h_i$. Multiplication by $V^\dagger$ returns exactly $(au+bv)U_0^\dagger$. This reaches (4) on every input. A single position with at most three orthogonal internal flags suffices. No device for unknown settings is granted by this argument.

### Fixed weight and a single rotation

For a single traceless switched bridge write $V=\sqrt p\,|h\rangle I+\sqrt s\,|l\rangle J$, with $p=1-s\ge s$, $J^\dagger=-J$ and $J^2=-I$. Now require **exactly** weight $q$ at a port that performs one unitary $W$ on the carrier, with no extra flags. Replace $r$ in (4) by $\min(q,1-q,s)$. To see the second ceiling interchange the two branches. The entangled-input projection bound for $x$ also holds for the branch with $W$ since its reduced carrier state is again maximally mixed. For $q\le s$ use $W=J$. For $q\ge p$ exchange the branches with $W=J^\dagger$ and the free logical rotation $J^\dagger$.

For $s\le q\le p$ choose real $C,S$ with $C^2+S^2=1$ and $p S^2+s C^2=q$. In the apparatus basis $C h+S l,-S h+C l$ the coefficient matrices are $\sqrt{1-q}\,A$ and $\sqrt q\,B$ with $A,B$ unitary by the real-combination identity. Take $W=BA^\dagger$. The result is $VA^\dagger$ and always passes. Thus exact membership with one rotation and a fixed weight requires and suffices that $s\le q\le p$.

In the uniform three-position example the contact can be at the middle with weight $1/3$ once this rearrangement is available. The $64.76\%$ ceiling in §2 disappears. The difference comes entirely from the allowed interaction algebra. No timestamp, prior order of graph positions, or clock readout was used to establish either value.

## 6. Checks and limits

[Contact.lean](Contact.lean) checks Hilbert-space amplitude bounds, alignment, the exact and robust cut tests, perturbation, the hidden-switch overlap and dichotomy, the conjugation criterion and fixed midpoint, and the routed bound and saturation identities. [check.py](check.py) exercises the algebra with rational quaternions, assignments, and exact comparisons. The quantum reductions, accessibility assumptions, tree arguments, global optimization and physical interpretations are written arguments. These are finite model results. No priority claim or general physical identification of a mathematical toggle with an internally activated event is intended.
