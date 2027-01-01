# How much memory does a programmable quantum detector need?

**January 2027 update.** [Higuchi, Theorems 1–2 and Corollary 3](https://doi.org/10.5281/zenodo.25407325) already state the fixed-dimension exponents for binary projectors, labelled projective orbits and arbitrary binary measurements. The [program comparison](../../explainer/program.html#review/paper-iv-and-a-priority-correction) explains the error conventions and distinguishes the Lean proofs from priority.

A single detector should be able to measure along any chosen set of axes. The only way to tell it which measurement to make is to give it a program state. How small can that state be if the detector must be accurate on every input?

**Answer for projective measurements.** Fix system dimension $d$ and the ordered list of nonnegative outcome ranks $r_1,\ldots,r_m$ summing to $d$. For error at most $\delta$ in total variation, the minimum program dimension is

$$
D_*(\delta)=\Theta(\delta^{-q/2}),\qquad
q=d^2-\sum_j r_j^2 .
$$

[Lean proves the fixed-rank theorem](../../explainer/index.html#proof/ProgMeas.projective_scaling), including the [binary projection case](../../explainer/index.html#proof/ProgMeas.yoshida_soeda_murao_conjecture). The new [changing-rank theorem](../../explainer/index.html#proof/ProgMenu.menu_scaling) also handles every finite mixture. On a qubit, [one three-outcome measurement](../../explainer/index.html#case/programmable-measurements/6) stays a strictly positive distance from every such mixture. In particular, for two outcomes of ranks $k,d-k$, the cost is $k(d-k)\log_2(1/\delta)+O(1)$ qubits. This gives the exponent conjectured by [Yoshida, Soeda and Murao after Eq. (148)](https://arxiv.org/pdf/2401.10137#page=30) under the uniform interpretation below. The constants may depend on the ranks and dimension. Independent review and priority checks remain open.

## Problem and quantifiers

For each accuracy choose one POVM $T_1,\ldots,T_m$ on the system and a $D$-dimensional register. For **every** ordered family of orthogonal projections $P_j$ resolving the identity with these ranks, there must exist a density matrix $\sigma_P$ such that for **all** system states $\rho$,

$$
\frac12\sum_j\left|\operatorname{Tr}(T_j(\rho\otimes\sigma_P))-\operatorname{Tr}(P_j\rho)\right|\le\delta.
$$

The program is independent of the input. All ancillary resources available to the decoder apart from that register are independent of the target. We require the outcome statistics only. With one outcome the answer is one register level. For the written derivation below discard any identically zero outcomes and take at least two positive ranks.

Equation (145) in the cited text prints an infimum over targets alongside a worst-case description. An infimum alone would allow a device to hardwire one target and score zero error. The universal question is the one above.

## Lower bound. One program can identify many targets

Here is a short derivation using published unitary estimation. The checked formalization builds its own decoder. The final section links both major steps.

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

* For a [labelled rank-one basis](../../explainer/index.html#proof/ProgMeas.perez_garcia_projective) the exponent is $d(d-1)/2$. This answers the projective version of [Pérez-García’s question](https://arxiv.org/pdf/quant-ph/0602084#page=4).
* For **[all binary POVMs](../../explainer/index.html#proof/ProgMeas.binary_povm_scaling)** the exponent is $\lfloor d^2/4\rfloor$. Any effect $0\le E\le I$ is the mean of its spectral projections onto eigenvalues at least a uniform threshold in $[0,1]$. Only finitely many projections occur. Mix their programs using a direct sum over ranks. The largest exponent controls the sum and the balanced projective subfamily supplies the lower bound. This argument does not cover arbitrary measurements with three or more outcomes.
* [Hashimoto, Yoshida and Murao, Theorem 1](https://arxiv.org/pdf/2611.02441) already analyze smooth unitary families. The point here is the reduction from outcome probabilities to coherent queries and the constant-success count. The projective upper bound uses interpolation. No conservation law is imposed on this detector.

## Let the program choose the ranks

[Try different system sizes and labels](../../explainer/index.html#case/programmable-measurements/5). A system with six levels can be split into two sectors of sizes 1 and 5, or 3 and 3. The exponents are 5 and 9. A device covering both needs exponent 9. Allow three named outcomes and the hardest split becomes 2, 2, 2 with exponent 12.

The extension lets a target be **any mixture of projective measurements** with $m$ labels, including zero effects and random reassignment of outcomes. This is the established class of projective-simulable measurements. See [Oszmaniec et al., Fact 1](https://arxiv.org/pdf/1609.06139#page=2). Take $t=\lfloor d/m\rfloor$ and $u=d\bmod m$. The minimum dimension obeys

$$
D_*(\delta)=\Theta(\delta^{-e}),\qquad
e=\frac{d^2-mt^2-(2t+1)u}{2}.
$$

1. **Balance the ranks.** For every integer $n\ge0$, $(n-t)(n-t-1)\ge0$. Summing over the ranks with fixed sum $d$ gives the least possible sum of squares when $u$ ranks are $t+1$ and the others $t$. This gives the largest exponent. That single family already costs $\Omega(\delta^{-e})$. [Lean proof of the maximum](../../explainer/index.html#proof/ProgMenu.largest).
2. **Build one detector.** Place the programs for all ordered rank lists in orthogonal parts of one register. The detector is block diagonal. Its dimension is the sum of the individual program sizes. There are only finitely many lists for fixed $d,m$. This preserves the largest exponent and charges for the choice of block. [Construction](../../explainer/index.html#proof/ProgMenu.combine).
3. **Mix the programs.** If a device implements two targets within $\delta$, mixing their program states in the desired proportions implements their mixture within $\delta$ by linearity and the triangle inequality. The opposite direction uses the original targets. The same hardware works, so the [minimum is exactly equal](../../explainer/index.html#proof/ProgMenu.same_cost) at each achievable tolerance. To relabel stochastically, draw one new label independently for each old one. Each resulting deterministic map groups orthogonal projections and the mixture implements the requested [stochastic rule](../../explainer/index.html#proof/ProgMenu.stochastic).

[The two-sided bound](../../explainer/index.html#proof/ProgMenu.menu_scaling) includes existence and the minimum over positive integer sizes. It yields [logarithmic memory](../../explainer/index.html#proof/ProgMenu.memory_law) of $e\log_2(1/\delta)+O(1)$ qubits, with rounding costing less than a qubit. For $m\ge d$ the exponent stays at $d(d-1)/2$. When $d,m\ge 2$, [no finite program works perfectly](../../explainer/index.html#proof/ProgMenu.exact_impossible). For a single outcome a one-dimensional program suffices. [Every binary measurement is in the class](../../explainer/index.html#proof/ProgMenu.binary).

## A sharp limit of this extension

[Inspect the three-outcome example](../../explainer/index.html#case/programmable-measurements/6). Suppose the source sends one of three unit vectors
$v_0=(1,0)$, $v_1=(-1,\sqrt3)/2$, $v_2=(-1,-\sqrt3)/2$.
Their real overlaps are $-1/2$. Define $P_i=|v_i\rangle\langle v_i|$. The sum is $3I/2$, so $E_i=2(I-P_i)/3$ is a legitimate measurement. It never outputs $i$ on input $v_i$. This is an exclusion test. It leaves the receiver uncertain between the other two inputs.

Among all projective-simulable measurements $A$ on this qubit, the exact distance is

$$
\min_A\max_\rho \frac12\sum_i
\left|\operatorname{Tr}((A_i-E_i)\rho)\right|
=\frac{2-\sqrt3}{6}\approx 0.0446582 .
$$

**Why the error cannot vanish.** Any sharp three-outcome qubit measurement has a zero effect. Write its other two effects as $A,B$, with corresponding vectors $u,w$. Let $H=\langle u|A|u\rangle+\langle w|B|w\rangle$. Add the nonnegative expectations of $A$ on $tu+w$ and $B$ on $u+tw$, using $A+B=I$ and $t=2+\sqrt3$. Their sum is $(t^2-1)H-t+2$. Hence $H\ge1-\sqrt3/2$. This is a linear bound on the sum of the three forbidden probabilities, so it survives every mixture. On at least one test input, the forbidden probability is at least $(2-\sqrt3)/6$. Total variation bounds each individual discrepancy. [Lower bound](../../explainer/index.html#proof/ProgMenu.Trine.need).

**How to match it.** Choose one of the three unordered pairs $i,j$ uniformly. Use the binary projector $I/2+(P_j-P_i)/\sqrt3$ to report $i$, and its complement for $j$. The resulting effects are $I/3+(\sqrt3/6)(I-2P_i)$. Each probability differs from the target by at most $(2-\sqrt3)/6$ on every density matrix. For three probabilities summing to one, total variation equals the largest absolute coordinate difference. [Construction](../../explainer/index.html#proof/ProgMenu.Trine.best_mem) · [exact if and only if](../../explainer/index.html#proof/ProgMenu.Trine.closest).

The trine and the pair construction have precedents. [Rout et al., Theorem IV.2 and Appendix A.2](https://arxiv.org/pdf/2611.33559#page=8) use the same local visibility $\sqrt3/2$ for correlations on two qubits. Here the input is a single arbitrary qubit and the metric is worst-case total variation. The positive distance rules out filling the gap by mixing sharp tests on the original system. A general programmable detector is allowed to perform a joint measurement. This example does not force a larger programming exponent.

## What Lean checks

The [archived suite](../../explainer/index.html#programmable-measurements) proves both bounds with finite-dimensional constructions. [One supplied program](../../explainer/index.html#proof/ProgMeas.one_use_dimension_bound) is tested using a [coherent circuit](../../explainer/index.html#proof/ProgMeas.QueryCircuit.telescoping). A [decoder with increasing resolution](../../explainer/index.html#proof/ProgMeas.adaptive_decoder_exists) and a [matching interpolation](../../explainer/index.html#proof/ProgMeas.universal_upper_bound) give the result. The earlier [conditional counting lemma](../../explainer/index.html#proof/ClockNetwork.ProgramPacking.sharp) and the external tomography theorem above are unnecessary for the Lean proof. The [new proofs](../../explainer/index.html#case/programmable-measurements/5) add the changing ranks, convex hull, minimum cost and exact separation. None of these proofs imposes an energy conservation law. The [conserved clock-reader theorem](../../explainer/index.html#emergence/265) concerns a different physical restriction.
