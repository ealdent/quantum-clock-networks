# A clock face with no first tick

**Result.** A single neutral energy packet, a hole with two possible energies, and one observer can have a stationary joint state from which the observer's different readings recover the layout of a dial. There is a four-symbol example in which the observer's memory is exactly maximally mixed. No symbol means empty. The statistics determine which readings are neighbors and which are opposite. Both directions around the dial remain possible.

The same conditional dial occurs with a coherent memory and with a projection onto its symbols. If the latter is interpreted as a physical collapse inside the same closed constraint, it carries a strictly positive cost. Project a different observable and the dial disappears. The observable, access and meaning of collapse matter.

This is a finite example. The geometry is a relative phase. A clock rate, an enacted history and a first observation are separate claims. See [the sharp finite-memory and collapse results](Pointer.md) for the internal examples. [The cut and balance argument](Balance.md) gives the corresponding limits on a directed emission.

## 1. Inputs supplied without a clock

Take a fixed bare total energy. The observer has an energy absorber and a memory. Label the following three orthogonal configurations by the location of one transferable quantum of energy $\varepsilon$. All three have the same bare total energy.

| Symbol | Hole | Free packet | Energy in absorber |
|---|---:|---:|---:|
| A | $E$ | 0 | 0 |
| B | $E-\varepsilon$ | $\varepsilon$ | 0 |
| C | $E-\varepsilon$ | 0 | $\varepsilon$ |

The model uses the same lower hole state in B and C. A has an orthogonal hole state. The observer has access only to the exterior. All memory states are allowed in each configuration. Free energy zero in the absorber is an energy label. It says nothing about the observer's memory.

Let $g,d>0$ and define a real symmetric constraint on these three sectors,

$$
J=\begin{pmatrix}0&g&0\\g&0&d\\0&d&0\end{pmatrix},
\quad L=\sqrt{g^2+d^2},\quad f=g/L,\quad h=d/L,\quad F=f A+h C.
$$

Vector letters stand for kets. The links represent a reciprocal exchange between hole and field and between field and absorber. No matrix element selects an emission direction. $J$ is an effective constraint in a truncated energy shell. Its edges and real phase convention are physical inputs. No field theory result requires this precise $J$. In particular, replacing an evaporating horizon by a reciprocal system is a test of what follows *without* an outgoing boundary condition.

Give the memory a Hermitian operator $S$ with $S^2=I$. The full constraint and its allowed states are

$$
K=J\otimes I+ L I\otimes S,\qquad K\rho=0,\qquad \rho\ge0,\quad\operatorname{tr}\rho=1 .
\tag{1}
$$

All terms preserve the bare energy shell. Condition (1) is stronger than merely commuting with $K$. It selects **one eigenspace**, not a particular vector. A scalar shift of energy makes the value zero conventional. Equivalently the allowed states minimize $K^2$. The memory splitting is matched to $L$. This resonance is supplied and tested below. $J$ and $S$ in (1) act on separate systems. Their common eigenspace permits correlations but does not cause them. We do not posit a product of the observer and the field at any stage.

**Explicit vulnerability to changing the assumptions.** If $L$ in the memory term is replaced by $l>0$ different from $L$, the kernel is empty. For any density matrix, $\operatorname{tr}(\rho K_l^2)\ge\min(l^2,(L-l)^2)$ because the candidate energies are $\pm l$ and $\pm L\pm l$. If the memory term is absent, the remaining kernel is $(hA-fC)\otimes M$. No B amplitude exists there. This particular clock requires a matched sector and correlations. Perfect resonance alone does not force a dial.

## 2. Algebraic solution and observable tests

On the span of $F,B$ the operator $J$ is $L X$, where $X$ interchanges $F$ and $B$. The orthogonal vector $hA-fC$ has eigenvalue zero and cannot enter (1). Use the usual two-by-two Pauli matrices $X,Y,Z$ on $F,B$, with $Y_{FB}=-i$, $Z_{FF}=1$. The allowed projector on this active space is

$$
P=(I-X\otimes S)/2 .
\tag{2}
$$

The sign of $X$ is exactly opposite to the sign of $S$ in this space. For example a memory with positive and negative sectors admits both product solutions and entangled superpositions. Tracing out the memory gives an operator diagonal in the eigenbasis of $X$. Likewise the memory state commutes with $S$. Neither requires a pure or ready memory.

Let $k$ denote an outcome of any local readout on the memory, of probability $p_k>0$. On the active pair its conditional density matrix is

$$
R_k=\frac12\begin{pmatrix}1+z_k& x_k-i y_k\\x_k+i y_k&1-z_k\end{pmatrix}.
$$

The triple is its Bloch vector, the three real coordinates specifying a two-level state. Positivity means $x_k^2+y_k^2+z_k^2\le1$. For any measurement the ensemble average obeys

$$
\sum_k p_k y_k=\sum_k p_k z_k=0 .
\tag{3}
$$

The first identity already prevents a common imaginary sign on every reported branch. One does not have to measure the hole to test these vectors. On the exterior, put vacuum, free packet and captured packet in that order. The state is

$$
D_k=\frac12\begin{pmatrix}
 f^2(1+z_k)&0&0\\
 0&1-z_k&h(x_k+i y_k)\\
 0&h(x_k-i y_k)&h^2(1+z_k)
\end{pmatrix}.
\tag{4}
$$

It follows immediately by discarding the orthogonal high and low hole labels. Vacuum probability here is an exterior joint energy configuration. In particular it does not single out an empty mind. B and C have the same total exterior energy. Their real and imaginary interference terms can be measured by joint exterior effects commuting with that bare energy. This needs coherent access to both the free mode and the absorber. A particle counter alone sees only the diagonal. Resolving an imaginary sign also requires a handed phase convention.

All tables of conditional states are ensemble predictions. One outcome does not deliver a table. Estimating it would require access to repeated equivalent preparations or equivalent modes. Reading several undated probabilities is not a source of freely supplied ticks.

## 3. Recover an interval or circle from unordered data

Consider the testable case $z_k=0$ and $x_k^2+y_k^2=1$ at every outcome. These are assumptions to be checked on the data. All position probabilities are then independent of the memory symbol. Write $u_k=(x_k,y_k)$. No angle or order of the symbols is given. The observable overlaps alone determine

$$
G_{kl}=\frac{4\operatorname{tr}(D_kD_l)-(1+f^4+h^4)}{2h^2}
=u_k\cdot u_l .
\tag{5}
$$

The overlaps could also be measured by exchanging two independent exterior samples in a joint test. If $f,h$ are unknown their squares follow from the diagonal weights in (4). For small $h$, recovering the geometry from overlaps amplifies errors as $1/h^2$.

**Reconstruction.** Check the entire matrix for positive semidefiniteness, diagonal one and rank at most two. These conditions are necessary and sufficient for a unit-vector embedding in a plane. An explicit reconstruction chooses one symbol at $(1,0)$ and any second with first coordinate $c=G_{12}$ strictly inside $(-1,1)$. Place it at $(c,\sqrt{1-c^2})$. The other symbols must have coordinates

$$
\left(G_{1k},\quad \frac{G_{2k}-cG_{1k}}{\sqrt{1-c^2}}\right).
$$

Verify their pairwise dot products. Reflecting the second coordinate and rotating all coordinates exhaust the ambiguity in a rank-two table, since a basis and its inner products fix every vector. This identifies cyclic adjacency for distinct symbols and the shorter arc $\arccos G_{kl}$. Points in a unique short arc permit a linear geographical order up to reversal. No number of completed turns, elapsed seconds, or direction of travel follows. A rank-one result gives at most two different points. Three equally spaced symbols have no preferred neighbors. Four already supply a nontrivial opposite-pair test.

These states lie on an exact orbit of *relative* phase rotations of B with respect to C. This is an output of (5) for the selected case. Both B and C have identical bare total energy, so this relative rotation cannot be identified with the action of the free total energy on the pair. A claim about an actual rate requires more physics.

**Concrete robustness for the square.** For a true square the off-diagonal Gram entries are zero or $-1$. If each recovered entry has absolute error strictly below $1/2$, thresholding at $-1/2$ classifies all opposite pairs and gives the unique four-cycle. For exactly calibrated $h=3/5$ this permits individual off-diagonal overlap errors strictly below $9/100$. If the positions or measured offsets are uncertain their errors must also be included. The test distinguishes neighboring and opposite positions, without selecting a successor.

## 4. How much must a local measurement disturb the constraint?

A different question is whether an outcome can be physically extracted while staying inside (1). Describe a proposed local measurement by arbitrary operations on the memory, one per outcome, whose sum preserves total probability. These are counterfactual preparation tests. No measurement cycle or external pulse is used to define (1). For the output conditioned on $k$, let $s_k$ denote its probability of passing projection (2). The **leakage** is $1-\sum p_k s_k$, the probability of failing the original constraint. It is neither elapsed time nor entropy production. A calculation with outcome labels outside the original memory is a relaxation. Section 5 and [Pointer.md](Pointer.md) identify the price of that freedom.

**Sharp bound.** At fixed data (4), with all outcomes counted,

$$
\boxed{\ s_k\le\frac{1+\sqrt{1-y_k^2-z_k^2}}{2}.\ }
\tag{6}
$$

Indeed $X\otimes S$, $Y\otimes I$, and $Z\otimes I$ square to identity on the active space and anticommute pairwise. A real linear combination squares to the sum of squares of its coefficients. Take the coefficients to be the three expectations, and use nonnegative variance. Their squared sum is at most one. This yields (6). If the record is required to be repeatable with no other accessible memory, the bound can become stricter.

**Attainment and an inverse result.** Every ensemble of valid $R_k$ satisfying (3) with positive weights summing to one can be realized in the relaxed problem, if both signs of $S$ exist. Start with a purification of the average $R=\sum p_kR_k$ on the two opposite memory signs. In the $X$ basis this is $\sum_\alpha\sqrt{r_\alpha}|\alpha,-\alpha\rangle$ with $r_\alpha$ the eigenvalues of $R$. This is a possible correlated state in (1), with no presumed blank symbol.

Choose a purification of each $R_k$ on the active pair and memory so that the expectation of $X\otimes S$ is minimal. The optimum is $-\|\sqrt{R_k}X\sqrt{R_k}\|_1$ by choosing the two memory signs opposite to the signs of the two eigenvalues. This follows directly by expanding a purification in an eigenbasis of $R_k$ and taking the transpose of the memory operator in that basis. The Hermitian matrix under the norm has trace $x_k$ and determinant $-\det R_k$. Its trace norm is $\sqrt{x_k^2+4\det R_k}=\sqrt{1-y_k^2-z_k^2}$. To realize all these purifications by one instrument, write the chosen vector at $k$ as $\sum_\alpha|\alpha\rangle |b_{k\alpha}\rangle$. Define a memory operator by

$$
L_k|-\alpha\rangle=\sqrt{p_k/r_\alpha}\,|b_{k\alpha}\rangle .
$$

Use only nonzero $r_\alpha$. The average-state identity gives $\sum L_k^\dagger L_k=I$ on the occupied support, with a trivial completion on the unused complement. The output vector is the desired purification times $\sqrt{p_k}$. This proves simultaneous saturation. It permits access to a classical outcome label without costing its storage inside the memory. No extra label is free in [the internal model](Pointer.md).

## 5. A lower bound that needs no handedness or phase calibration

For the pure balanced circle, (6) becomes $s_k\le(1+|x_k|)/2$. If $\sum p_k u_k=0$, the best possible retention over all alignments with the supplied constraint is

$$
\boxed{\max\sum_k p_k s_k=\frac{1+\kappa}{2},\qquad
\kappa^2=\max_{\epsilon_k=\pm1}\sum_{k,l}p_k p_l\epsilon_k\epsilon_l G_{kl}.}
\tag{7}
$$

For a fixed horizontal axis $n$ the weighted absolute projection is the maximum signed projection of $\sum p_k\epsilon_k u_k$. Maximizing over $n$ gives its length. Centering ensures that every rotation satisfies (3). Each optimum is attainable by §4. Without centering the expression is still an upper bound, but the fixed mean must align with $X$.

For three equally weighted equidistant points the largest signed squared length is $4/9$, giving minimum leakage $1/6$. For the square it is $1/2$, giving $(1-1/\sqrt2)/2$, approximately 14.64%. The signed maximum is computable from the data. If working with a labeled cyclic embedding one need only test signs separated by a diameter, since at an optimum the signs match the projections. If every Gram entry has absolute error at most $\delta$, every weighted signed sum and its maximum have error at most $\delta$ for fixed weights. This stability statement concerns the Gram expression. Departures from purity need the next test.

**A noisy-data test.** Use the actual two-coordinate vectors $(x_k,y_k)$ inferred from the surviving interference, of length at most one. Let $\lambda_2$ be the smaller eigenvalue of $\sum_k p_k u_k u_k^T$. For all alignments, $\sum p_k y_k^2\ge\lambda_2$. Concavity of the square root in (6) gives

$$
1-\sum p_k s_k\ \ge\ \tfrac12(1-\sqrt{1-\lambda_2}).
$$

Thus a two-dimensional spread itself enforces nonzero disturbance. For a square with equally shortened radii $r$ the bound is $(1-\sqrt{1-r^2/2})/2$. The optimum over alignments and relaxed instruments attains it by putting the four directions along the diagonals. This survives small errors without demanding exact saturation of a purity test.

## 6. What the example establishes

The three-configuration structure is undirected, and the memory can be fully mixed. The clock face requires coherence, a matched split and an accessible joint test of field and absorber. The rank-two geometry is inferred. It supplies no motion around the circle. Measurement choices can change the ensemble on the very same entangled state. With an unrestricted menu of local readouts §4 realizes any centered polygon. One must justify why a particular record is physically available. That is why the fixed pointer analysis matters.

[Dial.lean](Dial.lean) verifies the scalar bound from anticommutation, equality condition in a two-component source, the Gram and sign inequalities, and the trine constants. [Pointer.lean](Pointer.lean) includes the exterior overlap identity. The operator, purification and inverse-construction arguments are written proofs. The construction is related to [Hughston, Jozsa and Wootters on ensembles](https://doi.org/10.1016/0375-9601(93)90880-9) and the stationary viewpoint of [Page and Wootters](https://doi.org/10.1103/PhysRevD.27.2885). Those results alone do not imply (1), identify detector outcomes with dates or require this choice of probes.
