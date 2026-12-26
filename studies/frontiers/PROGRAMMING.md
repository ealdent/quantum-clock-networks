# How much memory does a programmable quantum detector need?

A single detector should be able to measure along any chosen set of axes. The only way to tell it which measurement to make is to give it a program state. How small can that state be if the detector must be accurate on every input?

**Answer for projective measurements.** Fix system dimension $d$ and the ordered list of positive outcome ranks $r_1,\ldots,r_m$ summing to $d$. For error at most $\delta$ in total variation, the minimum program dimension is

$$
D_*(\delta)=\Theta(\delta^{-q/2}),\qquad
q=d^2-\sum_j r_j^2 .
$$

This is a written deduction from the [clock programming argument](../../explainer/index.html#literature/3) and published unitary estimation. In particular, for two outcomes of ranks $k,d-k$, the cost is $k(d-k)\log_2(1/\delta)+O(1)$ qubits. This gives the exponent conjectured by [Yoshida, Soeda and Murao after Eq. (148)](https://arxiv.org/pdf/2401.10137#page=30) under the uniform interpretation below. The constants may depend on the ranks and dimension. Independent review and priority checks remain open.

## Problem and quantifiers

For each accuracy choose one POVM $T_1,\ldots,T_m$ on the system and a $D$-dimensional register. For **every** ordered family of orthogonal projections $P_j$ resolving the identity with these ranks, there must exist a density matrix $\sigma_P$ such that for **all** system states $\rho$,

$$
\frac12\sum_j\left|\operatorname{Tr}(T_j(\rho\otimes\sigma_P))-\operatorname{Tr}(P_j\rho)\right|\le\delta.
$$

The program is independent of the input. All ancillary resources available to the decoder apart from that register are independent of the target. We require the outcome statistics only. With one outcome the answer is one register level. Below take $m\ge2$.

Equation (145) in the cited text prints an infimum over targets alongside a worst-case description. An infimum alone would allow a device to hardwire one target and score zero error. The universal question is the one above.

## Lower bound. One program can identify many targets

**1. Turn the detector into a coherent query.** Let $E_j$ be the system effects induced by $\sigma_P$. Testing singleton events on every pure input gives $\|E_j-P_j\|_{\mathrm{op}}\le\delta$. Dilate the fixed detector to projections $Q_j$ on system, register and a fixed ancillary space. Explicitly, extend the isometry $v\mapsto\sum_j\sqrt{T_j}v\otimes |j\rangle$ from the input slice with ancilla zero to a unitary, and pull the label projections back through it.

Choose distinct phases $z_j$ on the unit circle. Write $W=\sum_j z_j Q_j$ and $U_P=\sum_j z_j P_j$. Both are unitary. Let $J$ adjoin the initialized ancilla and a purification of $\sigma_P$. The purifying space is untouched and inaccessible, and identities on it are implicit. Then

$$
J^\dagger WJ=\sum_j z_jE_j,\qquad
\|WJ-JU_P\|_{\mathrm{op}}^2
=\|2I-U_P^\dagger J^\dagger WJ-J^\dagger W^\dagger JU_P\|_{\mathrm{op}}
\le 2m\delta .
$$

Thus one application of $W$ to an ideal state with the program in place approximates the desired gate **with the program returned** to vector error $\sqrt{2m\delta}$. Tensoring by any reference preserves the bound. We construct $W$ from the mathematical description of the fixed detector. This step would require extra access if the only available object were a sealed box returning classical outcomes.

**2. Reuse the register in a decoder.** [Haah, Kothari, O’Donnell and Tang, Theorem 1.1, items 1, 2 and 4](https://arxiv.org/pdf/2302.14066#page=2) estimate a unitary channel to diamond distance $3\eta$ with probability at least $2/3$ using at most $C_d/\eta$ forward queries for small $\eta$. Replace those queries by $W$, always using the **same** program and ancillary space.

After $s$ queries the trace distance from the ideal joint experiment is at most $s\sqrt{2m\delta}$. Indeed, applying the real operation to both states contracts the previous distance. On the ideal state the program is still a product, so the additional distance is bounded by step 1 and the pure-state distance inequality, with purification if necessary. Intermediate measurements, updates controlled by classical outcomes and stopping branches preserve the induction. This requires no assumption about the actual register after a query. Set $\eta=A\sqrt{\delta}$ with $A\ge6 C_d\sqrt{2m}$. The success probability stays at least $1/2$.

**3. Count distinguishable channels.** At a fixed decomposition let $U=\sum z_jP_j$. Vary it as $U_X=e^X Ue^{-X}$ with $X$ skew Hermitian and all diagonal blocks zero. These coordinates have real dimension $2\sum_{i<j}r_i r_j=q$. For $F(X)$ the channel of $U_X$, the derivative at zero acts by commutation with $[X,U]U^\dagger$. A zero derivative forces that matrix to be scalar. Its diagonal blocks vanish, so it is zero. Distinct phases then give $X=0$.

In finite dimensions the injective derivative expands every unit vector by at least some $c>0$ in diamond norm. On a sufficiently small ball its variation in operator norm is less than $c/2$. Integrating the difference from the derivative at zero along each segment gives $\|F(X)-F(Y)\|_\diamond\ge c\|X-Y\|/2$. Thus a grid in an inscribed cube with spacing $14\eta/c$ gives $N=\Omega(\eta^{-q})$ channels more than $6\eta$ apart. This local argument removes any ambiguity from global phases.

**4. Decode the index.** Round the estimate to the nearest grid channel. This identifies each index with probability at least $1/2$. Since the entire procedure is fixed, it induces a POVM $M_i$ on a single program. For uniform indices,

$$
\frac12\le\frac1N\sum_i\operatorname{Tr}(M_i\sigma_i)
\le\frac1N\sum_i\operatorname{Tr}M_i=\frac{D}{N}.
$$

This proves the lower bound, including for mixed programs. In particular no finite register programs the whole nontrivial family exactly.

## Upper bound. Interpolate nearby detectors

The ordered decompositions form the compact space of unitary bases modulo independent unitary basis changes inside each block. It has smooth coordinates of dimension $q$. For instance the off-block rotations above give local coordinates by the inverse function theorem, since adding the block-diagonal directions completes the tangent space of the unitary group.

Cover this space by finitely many small coordinate boxes each contained in a slightly larger chart. Use a grid of mesh $h$ in each larger box. For a target in a small box choose a random vertex of its grid cell by rounding each coordinate up or down independently with probabilities preserving its mean. Each projector is a smooth matrix function with bounded second derivatives on these boxes. Taylor expansion around the target cancels the first-order term in expectation. Each **averaged** projector therefore differs from the target in operator norm by $O(h^2)$, uniformly. Total variation is at most half the sum of these errors.

Use an orthogonal program label for each vertex. The detector reads the label internally and performs that vertex measurement. The program encodes the rounding distribution, with no extra output identifying the vertex. A pure superposition with the same probabilities works too. Mesh a sufficiently small constant times $\sqrt\delta$ gives dimension $O(\delta^{-q/2})$.

## Consequences and limits

* For a labelled rank-one basis the exponent is $d(d-1)/2$. This answers the projective version of [Pérez-García’s question](https://arxiv.org/pdf/quant-ph/0602084#page=4).
* For **all binary POVMs** the exponent is $\lfloor d^2/4\rfloor$. Any effect $0\le E\le I$ is the mean of its spectral projections onto eigenvalues at least a uniform threshold in $[0,1]$. Only finitely many projections occur. Mix their programs using a direct sum over ranks. The largest exponent controls the sum and the balanced projective subfamily supplies the lower bound. This argument does not cover arbitrary measurements with three or more outcomes.
* [Hashimoto, Yoshida and Murao, Theorem 1](https://arxiv.org/pdf/2611.02441) already analyze smooth unitary families. The point here is the reduction from outcome probabilities to coherent queries and the constant-success count. The projective upper bound uses interpolation. No conservation law is imposed on this detector.

**Proof status.** [ProgramPacking.sharp](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.sharp) proves a related conditional dimension estimate given specific finite decoder hypotheses. The proof above uses a direct constant-success count. The tomography result, its use with one program, the local packing and interpolation are outside that Lean theorem. The [conserved clock rank theorem](../../explainer/index.html#emergence/265) is a different problem.
