# Inferring a quantum update law without an ordered dial

[Study 26](README.md) · [Wiring](Wiring.md) · [Prior results](RELATED_WORK.md)

A test of two sites can tell whether their combined effect depends only on the two settings. A test of three can expose a loop that all pair tests miss. Here is a case where this limited information forces the same list to work for **every dimension of quantum payload and every simultaneous assignment of Hermitian local terms**. The experiment infers the existence of a list. To learn its labels takes a different probe.

## 1. A static experiment

There are $N=n+1$ positions, a reference $o$ and a set $P$ of $n$ other positions. They have names and independently adjustable contacts. There is no assumed graph, unit of time, direction, ranking or group of translations. The reference is a place to read a compensation, without a designation as the past. The observation is a resonance, meaning a zero eigenvalue. A physical spectrometer may already use time. This is an inverse problem about the information in these observations.

Let the finite Hermitian constraint $H$ have a simple zero eigenvalue with unit eigenvector $\psi$ nonzero at each position. Write $D=\mathrm{diag}(\psi)$ and $H_*=D^\dagger H D$. This is a congruence, so it preserves the zero equation with the corresponding change of amplitudes. Other eigenvalues need **not** be preserved. In these coordinates the bare null vector is constant. A physical diagonal change $V_i$ becomes $t_i=p_i V_i$ with $p_i=|\psi_i|^2$. This fixes the units of every dial, including the reference. The weights could also be inferred from first-order compensation ratios and their normalization.

Write $C X=(X_i-X_o)_{i\in P}$. The row and column sums of $H_*$ vanish, so $H_*=C^\dagger A C$ where $A$ is the block away from $o$. The map $C$ is onto, hence $A$ is invertible by the simple-kernel hypothesis. Write $L=A^{-1}$. A payload in a finite complex Hilbert space $E$ is a spectator in the bare law $H_*\otimes I_E$. Detune each position by a Hermitian operator $T_i$ on that same payload. At a scalar setting it is just multiplication by $t_i$. These contacts act on orthogonal position sectors. No gate schedule is specified.

With $w_i=T_i X_i$, the exact zero equation becomes

$$
w_o+\sum_{i\in P}w_i=0,\qquad
X_i=X_o-\sum_{j\in P}L_{ij}w_j. \tag{1}
$$

Indeed, the nonreference rows give $A C X=-w_P$ and summing all rows gives the balance equation. Conversely these equations imply every row. [Lean](formal/Constraint.lean) starts at the grounded matrix $A$, proves this equivalence for all vector amplitudes and proves the bare solution rule. The normalization from physical $H$ is the preceding written linear algebra.

A convenient change of variables is $x_i=X_i+d_i w_i$ with real $d_i$. Equation (1) keeps its form with $X$ replaced by $x$ and

$$
B_{ij}=L_{ij}-d_o-\mathbf1_{i=j}d_i.
$$

For scalar tests the calibrated strength $u_i$ means $w_i=u_i x_i$. Set the raw dial to $t_i=u_i/(1-d_i u_i)$ when the denominator is nonzero. For a Hermitian probe $U_i$ in calibrated units the corresponding raw term is $U_i(I-d_i U_i)^{-1}$ when defined. Neither this programming convention nor the tests use the transformation at a pole. The forward result for arbitrary raw $T_i$ needs no such inverse.

## 2. A finite protocol with no target phase law

Start with the scalar payload. Set the reference amplitude to 1 and read $f=-t_o$ at resonance. Work on the branch where the solution with this normalization exists and is unique. This holds near the origin by invertibility. Count a singular, ambiguous or inaccessible test as inconclusive.

1. **One position.** With only $i$ detuned, $f=t_i/(1+L_{ii}t_i)$. Determine $L_{ii}=1/f-1/t_i$ at a nonzero regular setting. Use $d_i=L_{ii}$ and $d_o=0$. Call this matrix $K$, so its diagonal is zero.
2. **Pairs.** Choose two nonzero calibrated strengths $r,s$. Give **both** sites of a pair strength $r$, then both strength $s$, leaving the rest unperturbed. Require the same readings $f,g$ for every unordered pair, with $f\ne g$. Fit the common numbers $h,m$ by
   $$
   2h-fm=(2r-f)/r^2,\qquad 2h-gm=(2s-g)/s^2 .
   $$
   In the model $m\ge h^2$. Put $b=\sqrt{m-h^2}$. No time ordering enters this calculation.
3. **Recenter.** Set $d_o=h$ and $d_i=L_{ii}-h$ for $i\in P$. Now read $z=-u_o$ where $u_o=t_o/(1+h t_o)$. Equivalently normalize $x_o=1$ and read $z=\sum_{i\in P} w_i$. The new matrix has $B_{ii}=0$ and $B_{ij}=K_{ij}-h$ otherwise.
4. **Triples.** If $b>0$, choose one nonzero regular calibrated strength $t$. Give that strength to all three positions of each triple. Require the same $z$ on every triple. For $n\ge4$ no target value for $z$ is necessary. For $n=3$ use the ordered target in (3) below, since there is just one triple.

The number of scalar settings beyond the initial calibration is at most $n+2\binom n2+\binom n3$, counting the one-position runs but excluding the bare reading. In real experiments the equality tests need tolerances. Exact equality of rounded numbers is insufficient. See [error tests](Tests.md).

## 3. Why it works

For two positions let $a=K_{ij}$ and $a'=K_{ji}=\bar a$. Their amplitudes solve $x+ra y=1$, $y+ra'x=1$. Elimination, even without dividing by the determinant, gives

$$
(1-r^2aa') f=2r-r^2(a+a'). \tag{2}
$$

Two common readings force a common sum and product. Hence $a=h\pm ib$ for each pair. The pivot pair used in [Lean](formal/Pair.lean) selects which root to call positive. If $b=0$, $B=0$ and (1) becomes $x_i=x_o$ with $\sum w_i=0$. When the calibrated loads are defined their sum must annihilate the common vector. Even with noncommuting operators this law contains no information about their order.

If $b>0$, draw $i\to j$ when $B_{ij}=c=ib$. This is a mathematical comparison inferred from the kernel. Calling $-ib$ positive reverses every comparison. On three sites there are only two cases.

$$
\begin{array}{ll}
\text{cycle} & z=3t,\\[2pt]
\text{transitive} & (1-3b^2t^2)z=t(3-b^2t^2).
\end{array}\tag{3}
$$

In a cycle the three rows sum to the constant 3. In the transitive case list the three sites as $i,j,k$ with positive upper entries. Multiply the equations $x+Btx=\mathbf1$ by $(1+tc)^2$, $1-(tc)^2$, $(1-tc)^2$ respectively and add. The predicted values differ by $8b^2t^3/(1-3b^2t^2)$ wherever regular.

If a cycle exists, any fourth site points the same way relative to two of its three vertices, giving a transitive comparison triple. Thus uniform triple data exclude every cycle of length three. In a complete orientation, $i\to j$ and $j\to k$ now force $i\to k$. This gives a strict total order on the nonreference sites. [Order.lean](formal/Order.lean) constructs a list without assuming a prior numbering. [Triple.lean](formal/Triple.lean) proves (3) and the dichotomy.

**Necessary control.** Choose arbitrary signs with one cyclic triple, take $K_{ij}=\pm i$ above the diagonal and the conjugate below, and put $L=K+aI$ with $a>n$. The matrix $L$ is positive definite by strict diagonal dominance. Set $H_*=C^\dagger L^{-1} C$. This is a positive ground-state model passing *all* pair tests, including a continuum of strengths. With exactly three nonreference sites, equality across triples would also be vacuous. The example shows why pairs alone and an unqualified triple test are insufficient.

## 4. Quantum updates without a postulated list

The scalar result is stronger than fitting more scalar observations. For the inferred listing put $o$ just before the first contact, and join the last contact back to $o$. For every simultaneous assignment of raw Hermitian terms define

$$
Y_i^- = X_i+(d_i-c)w_i,\qquad Y_i^+ = X_i+(d_i+c)w_i.
$$

Equation (1) is **equivalent** to $Y_i^+=Y_j^-$ for each consecutive pair on this circle, including the return. To see this, $x_i=x_o+c\sum_{j<i}w_j-c\sum_{j>i}w_j$ on the nonreference sites. Thus $Y_i^-=Y_o^++2c\sum_{j<i}w_j$. Conversely, telescoping the links gives $2c\sum w_i=0$ including the reference. Cancel $2c$ and recover the equations. This equivalence does not even require the loads to be linear.

The Hermitian specialization gives one unitary at each site,

$$
Y_i^+=U_i Y_i^-,\qquad
U_i=[I+(d_i+ib)T_i][I+(d_i-ib)T_i]^{-1}. \tag{4}
$$

The two factors before inversion have identical Gram matrices. They are nonsingular since $b\ne0$ and the spectrum of $T_i$ is real. With $u=Y_o^-$ the complete allowed set at the cut is

$$
\boxed{\quad U_{i_n}\cdots U_{i_2} U_{i_1} U_o u=u .\quad} \tag{5}
$$

Every such $u$ extends uniquely to all raw amplitudes, including zero. Degeneracies of the product matter. In particular, arbitrary payload inputs are available exactly when the product is identity. The same ordering serves all probes, untouched references and choices of local operators. This statement depends on the spectator extension of $H_*$ and the local form of the couplings. Arbitrary additional interactions are outside the theorem.

[Resonance.lean](formal/Resonance.lean) joins the inference, calibration and link equivalence. [Unitary.lean](formal/Unitary.lean) constructs the unitary on the full finite Hilbert space. [Loop.lean](formal/Loop.lean) and [Dynamics.lean](formal/Dynamics.lean) prove (5), existence and uniqueness. [Circle.lean](formal/Circle.lean) permits the cut to be rotated. The proof uses no expansion in the strength of $T_i$.

### What is an actual clock reading?

$Y_i^\pm$ are boundary values in this algebra. A sharp position measurement of the physical clock yields **$\psi_i X_i$**, with probability proportional to $p_i\|X_i\|^2$. In general, inferring a unitary relation for the $Y$'s does not make the raw conditional states unitary samples. An unperturbed site has $Y_i^-=Y_i^+=X_i$, so unperturbed witnesses on opposite sides of a contact can display the transformation exactly. Normalization of the full state can still depend on the input. [Records](Records.md) gives an encoding with input-independent normalization and names the resources it uses.

### Which conclusions survive a change of description?

For real scalar loads, all factors in (4) are phases. The scalar closing condition is independent of their permutation. Even observing **every scalar resonance** can leave every circular order with the same calibrated site data possible. The off-diagonal matrix elements, the response to noncommuting probes and the joint tests of amplitudes have more information. The conjugate model reverses the links. A simultaneous conjugation of the probe convention preserves the observations.

The model presupposes a division into contact sites. A different decomposition need not make the same operators local. This qualifies the sense in which an order is forced. No proof here selects a preferred factorization of a universe, an initial condition, or an act of measurement.

## 5. A qubit reads the labels

At the reference set the calibrated Hermitian load to $Z/b$. At two named positions set $X/b$ and $Y/b$ respectively, with $X,Y,Z$ the Pauli matrices. All other terms are zero. Assume the three raw settings are finite. Since each Pauli $P$ is an involution, (4) is $iP$. Thus

$$
(iY)(iX)(iZ)=-I,\qquad (iX)(iY)(iZ)=I .
$$

In the first ordering there is no zero mode. In the second the kernel has complex dimension two. This tests a relative comparison with **one fixed reference setting** and only a resonance or its absence as outcome. The two products would give the same quantum channel on an isolated qubit. Here their global signs matter because the stationary equation requires vector equality around the loop. A probe apparatus unable to distinguish the two phase conventions would lose the orientation. If the quarter turns land on raw poles this particular programming recipe is unavailable.

[Qubit.lean](formal/Qubit.lean) checks the involution, the two Pauli signs and the fixed-vector result. The commuting case is a theorem for arbitrary permutations. [The matrix examples](checks/resonance.py) compute the nullities directly from the constraint for every pair in all 24 four-site listings. They also test a nonuniform complex bare mode.
