# Can a clock reading make internal quantum switches independent?

Consider three unnamed positions with one link from the middle to each end. Each link has a switch. Both switches act on the same quantum bit. We can define precisely what it costs to flip a switch without changing the physical law. We never have to name a first position.

Here are the three different answers in this model.

- **Allow any change across the entire stationary system.** Both switches can be made independent, even without a measurement. Choosing which position is left alone fixes an arbitrary reference point.
- **Require each switch to disturb the carrier as little as possible.** In general the two best choices conflict. A sufficiently informative clock reading removes this conflict separately for each outcome. On a tree, knowing the position to within the two ends of a single link is necessary and sufficient under the assumptions below.
- **Require the same stationary constraint to include the measurement apparatus.** The different recommended changes cannot all be performed inside that stationary space. For a three-position example, even a perfect device with arbitrary extra quantum memory has a nonzero error. Alternatively it must leave the specified stationary space with nonzero probability.

This is a conditional test of a proposed mechanism. Least disturbance is a physically interpretable selection rule that we add. It is not entailed by the existence of an agent. The switch operations are logical transformations on the space of allowed states. We check whether the corresponding physical operation could be confined to the switch. We do not assume that every such transformation can actually be performed by an agent.

The [physical access theorem](Access.md) removes the least-disturbance rule and gives the lab access to the entire measuring apparatus. Its algebraic checks are in [Reach.lean](Reach.lean).

## 1. A single constraint and independent settings

Let $T$ be a finite undirected tree with positions $v$, edges $e$, and positive clock probabilities $\pi_v$ summing to one. For each edge there is a two-valued quantum register with computational basis $x_e=0,1$. A two-level carrier is shared by the network. For writing one term choose an endpoint convention $v,w$ and use the link relation

$$
\psi_{w,x}/\sqrt{\pi_w}=U_e^{x_e}\psi_{v,x}/\sqrt{\pi_v}.
\tag{1}
$$

Reversing the endpoint convention replaces $U_e$ by its adjoint and leaves the physics identical. The full Hamiltonian is the sum over $x$ and edges of the squared norm of the difference in (1), with arbitrary fixed positive edge weights. Dependence on $x$ is through one switch per term, so the projectors on the other settings sum to the identity. There is one Hamiltonian. There are no replacement fields.

The letters $v,w$ name clock configurations, not spacetime laboratories. A link relates two components of a vector. There are no empty memories, initial states or directed inputs. We **do** supply tensor factors, a carrier, a graph, a clock position basis and a coherent identification of the carrier at different switch settings. A relative phase convention for switch flips is meaningful because the settings may be in superposition.

For a calculation choose any frame vertex $r$. The product of the matrices or their adjoints along the unique undirected path from $r$ to $v$ defines $T_{v,x}$ with $T_{r,x}=I$. The ground isometry in setting $x$ is

$$
V_x|\phi\rangle=\sum_v\sqrt{\pi_v}|v,x\rangle T_{v,x}|\phi\rangle .
\tag{2}
$$

Equation (1) forces every amplitude from its value at $r$, proving completeness. There are two free complex amplitudes for every setting. Uniformly mixing the entire ground space gives independent fair settings. The freedom to use a different state in the space is retained. In the coordinates obtained by undoing $T_{v,x}$ the Hamiltonian is just the same weighted graph operator for every setting, tensored with identity on carrier and switches.

**Why a tree?** Suppose a controlled edge of this type were on a cycle, every other switch could be off, and both independent carrier amplitudes were required for every setting. Turn on just that edge. Transport around the cycle would require its matrix to fix every carrier vector. A nonidentity edge therefore has to be a bridge under these conditions. More general graphs can have correlated controls, or fewer solutions, and need not satisfy this conclusion. A tree is an allowed spatial pattern of constraints. A path in that tree has a geometric betweenness relation from the start.

## 2. Three meanings of an internal flip

Let $y=x\oplus e$ differ from $x$ only at switch $e$. The bare local unitary $X_e$ changes the physical switch and nothing else. For a transformation staying within the ground space while changing that switch with certainty, the most general reversible action on that block is

$$
V_x\phi\longmapsto V_y L_{yx}\phi,\qquad L_{yx}\text{ unitary}.
\tag{3}
$$

For a reversible toggle we require $L_{xy}=L_{yx}^\dagger$. Equations (2)–(3) give a full energy-conserving extension. In the coordinates with the $T$ matrices undone, apply $L_{yx}$ and change $x$ to $y$ independently of $v$, then restore the coordinates. In physical coordinates the carrier change at $v$ is $T_{v,y}L_{yx}T_{v,x}^\dagger$. This can involve remote registers and clock control. Commutation with the Hamiltonian alone says nothing about the laboratory having that reach.

**Existence without measurement.** Set every $L_{yx}=I$ in one common frame. These toggles commute on the entire physical space and preserve the maximally mixed ground state. They leave the carrier at $r$ untouched. Every other frame gives a competing solution. On a link the carrier at one endpoint can be kept fixed, forcing a compensating rotation at the other. The law supplies neither a preferred frame nor a schedule for applying these symmetries.

**Strict locality fails.** A deterministic unitary on the switch alone that flips its two basis states has to act as $X_e$ up to phases. If every other degree remains untouched, (1) on the two sides requires the carrier to be fixed by $U_e$. This fails for the rotations below. A channel confined to the switch, even with a private auxiliary system, has exactly the same problem on any definite input setting. The carrier and clock marginal is unchanged while the output setting is required to be definite. This also rules out an implementation of (3) by such a channel. Conditioning on a successful trial is a different task.

**A way to choose among extensions.** Let $q$ be a probability distribution on positions. First take $q=\pi$. We will also test the distribution associated with a dial outcome. Compare a proposed stationary edit with the bare physical flip by the largest squared vector difference over unit carrier inputs,

$$
D_q(L)=\max_{\|\phi\|=1}\sum_v q_v
\|T_{v,y}L\phi-T_{v,x}\phi\|^2 .
\tag{4}
$$

This is an amplitude error with phases fixed by the physical switch. It can be tested on coherent inputs. It is a single weighted sum, without a stipulated order on positions. At $q=\pi$ it is the squared operator distance on the input sector to the local flip. Choosing this loss, or a criterion that insists on protecting a particular record, affects the result.

## 3. The unique closest stationary flip

Use $U_e=i\,\mathbf n_e\cdot\boldsymbol\sigma$ where $\mathbf n_e$ is a real unit vector and $\boldsymbol\sigma$ are the three Pauli matrices. Equivalently $U_e^\dagger=-U_e$, $U_e^2=-I$, and the trace is zero. Unless otherwise stated, no two axes are parallel or antiparallel. The axes, which may all be chosen on the same two-level system, supply the noncommutativity.

Cut edge $e$ and put the frame in one component. Let $a$ be the $q$-mass of the other component. The comparison $T_{v,y}^\dagger T_{v,x}$ equals identity on the frame side. Everywhere on the opposite side it equals the same matrix $J$, a conjugate of $U_e$ or its adjoint. The remainder of the unique path cancels. Define

$$
M=(1-a)I+aJ,\qquad c=\sqrt{(1-a)^2+a^2},\qquad R=M/c.
$$

Since $M^\dagger M=c^2I$, $R$ is unitary. Expanding the norm in (4) gives the exact identity

$$
\boxed{D_q(L)=2(1-c)+c\,\|L-R\|_{\rm op}^2.}
\tag{5}
$$

Indeed both cross terms use the real part of $\langle L\phi,R\phi\rangle$. This proves uniqueness, including at equal side weights. Reversing the toggle gives the inverse optimum. The construction is independent of the calculation frame when expressed in physical coordinates. The bare operation is exact on the tested positions precisely for $a=0$ or $1$. For $q=\pi$ the probability that the actual bare flip remains in the ground space is $c^2$, independently of the carrier. That is because its ground compression is $M$. No projection is included in (3).

A separate support criterion is also informative. Insisting that as many positions as possible, by total probability, remain **exactly** unchanged selects the heavier side to protect. A nontrivial rotation cannot fix the entire carrier at even one vertex on each side. Within one side the comparisons are identical. Hence this alternative criterion can keep the entire heavier side and no more. All these heavier-side decisions admit a common reference vertex if ties are resolved consistently. To see it, move from a vertex into a neighboring component of mass greater than $1/2$ whenever one exists. A move cannot be immediately reversed, and a tree has no cycles. At termination the resulting vertex is on every strict heavier side. Choose it to break ties. The resulting commute-compatible toggles need no clock reading. This shows why the choice of loss cannot be silently treated as a physical law.


## 4. Exactly how much must a clock reveal?

A test of independence should compare both routes around the square of two switch values. We require equality of the resulting coherent operations for all inputs and settings. This is a consistency test on maps. The square is not a physical cycle of events.

**Theorem.** For a common weight $q$, all the individually closest toggles commute on the stationary space if and only if the support of $q$ is contained in a vertex or the two ends of one edge.

**Proof.** Fix any two edges $e,f$. Removing both leaves two outer components and one middle component. Use a calculation frame anywhere in the middle. Let $a$ and $b$ be the masses of the outer components beyond $e$ and $f$. The comparison for each toggle is independent of the value of the other toggle. Its path to the relevant edge never crosses that other edge. At every fixed value of the remaining switches,

$$
[R_e,R_f]=\frac{ab}{c_e c_f}[J_e,J_f].
\tag{6}
$$

For the reverse toggles the signs can change, which does not affect zero. In the all-other-switches-off sector the last commutator has operator norm $2|\mathbf n_e\times\mathbf n_f|>0$. Thus the condition across all settings for this pair is exactly $ab=0$. If two positive positions are separated by two or more edges, choose the first and last edge of their connecting path. Both outer masses are positive. Conversely a distribution on adjacent positions cannot put mass beyond both cuts of any pair. Pairwise adjacent vertices in a tree all lie in one vertex or one edge. This proves both directions, including the one-edge case. ∎

For a classical readout of the position, let $r(k\mid v)$ be the probability of outcome $k$, $p_k=\sum_v\pi_v r(k\mid v)$ and $q_{v|k}=\pi_v r(k\mid v)/p_k$ for nonzero outcomes. Use every such outcome. Measurements are independent of the switch values. The theorem applies separately to every posterior. In particular:

- The **minimum number of dial symbols** for these conditional optima to commute is $N-\nu$, where $N$ is the number of vertices and $\nu$ the maximum number of disjoint edges. Assign each vertex to any outcome that can report it. The nonempty groups have size one or two. The pairs are disjoint edges. A maximum matching and singletons attain the bound. Random reporting cannot reduce it.
- To make the **bare** flip exact on the tested positions for every switch, each symbol must identify a single vertex. Any two vertices differ across at least one cut. This is a conditional fit criterion, not an implementation on the original stationary state.
- If the commutator error is at most $\epsilon$ for an outcome, each pair satisfies $ab\le\epsilon/(2|\mathbf n_e\times\mathbf n_f|)$ since $c_e,c_f\le1$. The test deteriorates for nearly parallel axes. Commuting axes admit no inference of this kind.

### Exact cost of enforcing independence without reading the clock

For two switches one can compute the optimal compromise instead of just testing for failure. Keep the other settings fixed. Traverse the four directed sides of their setting square in either direction. Let $R_j$ be the four closest edits, $c_j$ the corresponding factors in (5), and $W=R_4R_3R_2R_1$. Define $\Theta$ to be the maximum absolute principal eigenphase of $W$, in $[0,\pi]$. The following is the exact minimax excess in squared disturbance, normalized by the local $c_j$:

$$
\boxed{
\min_{L_4L_3L_2L_1=I}\ \max_j
\frac{D_q(L_j)-2(1-c_j)}{c_j}
=4\sin^2(\Theta/8).}
\tag{7}
$$

For each undirected side take the reverse map by adjoint. Identity around the square is then equivalent to independent toggles. To prove (7), use the angle distance between unitaries given by the maximum absolute eigenphase of their relative unitary. It is the supremum over unit vectors of the real spherical angle between the two images, as seen by diagonalizing the relative unitary. The spherical triangle inequality gives a bi-invariant metric. Its relation to operator distance is $2\sin(\text{angle}/2)$. The four edit angles must sum to at least $\Theta$. For attainment choose a Hermitian logarithm $W=\exp(iH)$ of norm $\Theta$ and set $P_0=I$, $P_j=R_j\cdots R_1$. The modified prefixes $Q_j=P_j\exp(-ijH/4)$ have $Q_4=I$. Each $L_j=Q_jQ_{j-1}^\dagger$ is at angle $\Theta/4$ from its optimum. This also proves that arbitrary per-side angle budgets are feasible exactly when their sum reaches $\Theta$, by splitting the exponent accordingly. Neither traversal is privileged.

Here $2\sin(\Theta/2)=\|[R_e,R_f]\|_{\rm op}$ for the forward maps since the opposite sides are inverses. This solves the isolated square. Larger setting cubes have shared sides, so (7) supplies a lower bound there, without a simultaneous attainment claim.

## 5. A record inside the same stationary constraint

The result so far permits a different best edit for each clock outcome. A serious problem appears when the device holding that outcome belongs to the very same constrained system.

Use a coherent recording at each position, $|m_v\rangle=\sum_k\sqrt{r(k\mid v)}|k\rangle$. A phase convention on the coefficients is inessential. Extend (2) to the isometry

$$
\widetilde V_x\phi=\sum_v\sqrt{\pi_v}|v,x\rangle|m_v\rangle T_{v,x}\phi
=\sum_k\sqrt{p_k}|k\rangle V_{x,k}\phi .
\tag{8}
$$

Here $V_{x,k}$ is (2) with weights $q_{\cdot|k}$ and the same calculation frame. This is a **single fixed code including the record**, for example by imposing the local one-dimensional memory subspace at each vertex and transporting it along each link. Equivalently use one position-controlled unitary to conjugate the graph operator plus a memory penalty. This specifies correlations and a sector. It does not describe how a measurement was made. A classical external record resulting from decoherence need not satisfy this coherent constraint.

**Exact obstruction.** Any reversible edit inside this code acts by **one** $L$ in (3) at every nonzero outcome. A different desired optimum $R_k$ at each outcome can be attained coherently in this space only if all $R_k$ agree. For an edge this is equivalent to the posterior mass on its far side being constant in $k$, since $a\mapsto ((1-a),a)/c$ is injective. If this holds for every edge, every posterior equals $\pi$. Indeed the masses of all single vertices are recovered by subtracting the disjoint neighboring component masses from one. Thus an informative reading cannot implement all the conditional optima inside the same stationary sector. For the tree with at least three vertices and positive weights, uninformative readings fail the commutator test in §4.

**The same obstruction survives arbitrary auxiliary systems and loss of relative phases.** Allow a channel with output supported in the target code. Test it on half of a maximally entangled carrier pair. The other half is an untouched reference. After decoding each outcome by $V_{y,k}^\dagger$, the same logical density matrix of reference and carrier must occur for every $k$, by (8). Write
$R_k=s_k I+t_k J$, with $(s_k,t_k)=(1-a_k,a_k)/c_k$ and $a_k$ the conditional mass across the chosen cut. The target maximally entangled vectors associated with $I,J$ are orthonormal since $J$ is traceless. The optimum average probability of passing the corresponding conditional pure-state tests is exactly the largest eigenvalue of

$$
G_e=\sum_k p_k
\begin{pmatrix} s_k^2&s_k t_k\\s_k t_k&t_k^2\end{pmatrix}.
$$

No state has larger expectation. A top eigenvector can be chosen real with unit length, hence corresponds to a unitary $sI+tJ$ and is attained by (3). This is an optimization over actual channels on the code, not just test vectors. The sharp error is therefore

$$
\boxed{\ell_e=\tfrac12(1-\sqrt{1-4\det G_e}),\qquad
\det G_e=\sum_{k<l}p_kp_l\frac{(a_k-a_l)^2}{c_k^2c_l^2}
\ \ge\ {\rm Var}_p(a_k).}
\tag{9}
$$

The determinant identity follows by pairing the terms in the two products. The last step uses $c_k\le1$ and the pairwise variance identity. Also $\ell_e\ge\det G_e$ since $\det G_e=\ell_e(1-\ell_e)$. The order used in $k<l$ is just a way to count unordered pairs.

**If the device can leave the code.** Let $P$ be the target code projection including the reference identity. Let $Q$ be the projection onto the span of the mutually orthogonal accepted vectors, one at each outcome, in the undecoded space. Then $\|QP\|^2=1-\ell_e$ by the preceding calculation. For any output, if $\eta$ is its probability outside $P$ and $F$ its pass probability for $Q$, then

$$
\arcsin\sqrt{\eta}+\arccos\sqrt F\ \ge\ \arcsin\sqrt{\ell_e}.
\tag{10}
$$

Purify the output. Normalize its two projected vectors and apply the triangle inequality for angles between rays, since their overlap is at most $\|QP\|$. If a projection vanishes the inequality is immediate. Thus passing every test forces $\eta\ge\ell_e$, even allowing the outcome frequencies to change. This does not assume fixed amplitudes on the accepted branches.


## 6. A tradeoff that does not depend on a preferred switch

Choose either side of each edge for the calculation. Let $\pi_e$ be its prior mass, $a_{ek}$ its conditional mass at reading $k$, and $D$ the graph distance between two independent draws from $\pi$. These draws are a sum over pairs of configurations, with no temporal interpretation.

**Theorem.** If each reading permits commuting individual optima, then

$$
\boxed{\sum_e \ell_e\ \ge\ \tfrac12\mathbb E D-\tfrac14.}
\tag{11}
$$

The errors in (9) already allow different, separately optimized devices for the different switch tests. Requiring one consistent device can only increase this lower bound.

Each edge separates two draws with probability $2\pi_e(1-\pi_e)$. In a given outcome at most one edge can split its support. Hence $\sum_e a_{ek}(1-a_{ek})\le1/4$. The decomposition of variance gives

$$
\sum_e {\rm Var}_k(a_{ek})
=\sum_e\pi_e(1-\pi_e)-\sum_k p_k\sum_e a_{ek}(1-a_{ek}).
$$

Use (9). On a uniform path of $N$ vertices the mean distance is $(N^2-1)/(3N)$, by counting pairs at each distance. For a uniformly selected switch the lower bound approaches **one failure in six** as $N$ grows. This is a statement about the stipulated quantum test.

**Approximate compatibility.** Let $\epsilon_{ef,k}$ be the operator norm of the optimal-edit commutator with all other switches off. Put $s_{ef}=|\mathbf n_e\times\mathbf n_f|$. Subtract the following quantity from the right of (11) to get a valid bound with no exact compatibility assumption:

$$
\sum_k p_k \sum_{\{e,f\}}\epsilon_{ef,k}/s_{ef}.
\tag{12}
$$

Indeed, for two independent positions from a single posterior let $d$ be their distance. Since a tree is bipartite, the probability of odd $d$ is at most $1/2$. Also $d\le\mathbf1_{\rm odd}(d)+d(d-1)$. The probability that both cuts separate the pair is twice the product $ab$ of the two outer masses. Thus $\mathbb E[d(d-1)]=4\sum_{\{e,f\}}ab$. Divide the bound on $\mathbb E d$ by two and apply (6). This estimate can be loose when many commutators are appreciable.

**An alternative test keeping all branch amplitudes.** Applying each desired $R_k$ under coherent control of the tag gives probability outside the target code exactly

$$
1-\left(\sum_k p_k s_k\right)^2-\left(\sum_k p_k t_k\right)^2.
$$

Project (8) back onto the code. Its returning carrier amplitude is $(\sum p_k s_k)I+(\sum p_k t_k)J$, with the same squared norm on every input. The leakage is at least $\operatorname{Var}(a_k)$ because $(a_k-a_l)^2\le(s_k-s_l)^2+(t_k-t_l)^2$. The determinant of the two unit vectors has magnitude $|a_k-a_l|/(c_k c_l)$ and is at most their chord length. The same global bound (11) follows. The sharp test (9) also covers more general channels.

## 7. Three positions, two switches, sharp numbers

Take the uniform path with two edges, with $iX$ and $iZ$ on the two links relative to the middle. Here $X$ and $Z$ are the Pauli matrices. The three positions have no prescribed traversal.

- Without a readout, each $c=\sqrt5/3$. A bare flip stays in the code with probability $5/9$. The closest edits have commutator norm $2/5$. The isolated-square optimum in (7) is $4\sin^2(\arcsin(1/5)/4)$.
- If a dial groups the left and middle together and leaves the right separate, the conditional optima commute. Equation (9) gives minimum test errors $(1-\sqrt5/3)/2$ and $1/3$ on the two links.
- If the dial identifies all three positions, both conditional optima fit the bare flips exactly on the reported positions. Inside the tagged code the minimum test error is still $1/3$ for each switch.

**A sharp minimax statement.** Over *all* readouts for which the conditional optima commute, including noisy ones, the smallest possible value of the worse of the two separate in-code test errors is

$$
\boxed{\min_r\max(\ell_{\rm left},\ell_{\rm right})
=\frac{1-\sqrt2/3}{2}\ \simeq\ 0.26430 .}
\tag{13}
$$

No outcome can cover both ends. Choose the end whose outcomes have total probability at most $1/2$. Include enough other outcomes with zero mass at this end to bring the selected weight to $1/2$, splitting weights as needed. Within that half use normalized weights and put $a$ equal to the posterior probability at the chosen end, $b=1-a$. Then $\mathbb E a=2/3$ and $\mathbb E b=1/3$. The other half of all trials has $a=0$. For the two-by-two matrix in (9) its eigenvalue gap is the length of $(G_{11}-G_{22},2G_{12})$. Here this vector equals

$$
\mathbb E\frac{(b^2,ab)}{a^2+b^2}.
$$

Its length is bounded by $\mathbb E[b/\sqrt{a^2+b^2}]\le\sqrt2/3$. This proves the lower bound.

For attainment, report each endpoint privately with probability $1/2$, otherwise report the pair consisting of that endpoint and the middle. At the middle report either neighboring pair with probability $1/2$. All four outcomes are used. At each end's switch the posterior masses $a=1,1/2,0$ have probabilities $1/6,1/3,1/2$. The gap vector is $(1/3,1/3)$ for both switches. This attains the bound. The readout makes the **conditional** optima independent. The two separate best **in-code** approximations need not commute. The minimax statement grants separate in-code devices and therefore also lower bounds more demanding implementations.

### What was assumed, and what was learned

A single stationary system admits coherent symmetries changing program values. The closest symmetries to local operations can fail to be independent. Measurement data can repair that independence *in the conditional comparison*, at a price inside the stationary sector that encodes the record. These statements do not establish that the program symmetries can be initiated from within, that clock weights have to be retained in every physical theory, or that a measurement creates an evolution. Choosing a looser sector, allowing a communicated record, or using a different intervention criterion changes the problem.

## 8. Prior work and verification

The undirected Hamiltonian uses the unitary graph framework discussed by [Bausch and Crosson](https://arxiv.org/abs/1609.08571) and the repository's [unmarked graph calculation](../../../../studies/formal/EMERGENCE.md). Comparing subspaces by the unitary part of an overlap and composing these maps around a loop is related to [discrete quantum holonomy](https://arxiv.org/abs/quant-ph/0607198). The loop here is in the settings. [Baumann and Lock](https://arxiv.org/abs/2603.08845) discuss the distinction between choosing solutions and including operations in relational constraints. The optimal-edit test here has its own assumptions. This is a targeted comparison, with no assertion of priority.

- [Cuts.lean](Cuts.lean) verifies the general noncommutative obstruction, equivalence to a zero product for noncommuting axes, the weighted support criterion given the separating-cuts property, and the bare equality condition.
- [Leakage.lean](Leakage.lean) verifies the chord bound, weighted pairwise variance identity, coherent leakage bound, one-cut variance cap and summed inequality. [Tests.lean](Tests.lean) verifies the determinant identity, variance comparison and scalar steps of the three-position minimax calculation.
- [check.py](check.py) checks finite trees, rational posteriors and example matrices with exact arithmetic. The graph-to-operator reductions, unitary distance argument, channel characterization and geometric and analytic steps are written proofs, without a complete Lean formalization.

