# Does a measurement identify or select the origin?

In the [unmarked contact model](README.md), there are three distinct experiments. Their attainable probabilities differ even for an equally weighted three-position path.

| Task | Resources and success criterion | Exact answer on three vertices |
|---|---|---:|
| Find a uniformly chosen origin | Clock alone, a completely mixed unknown carrier at the origin, ordinary guesses allowed | $1/3$ |
| Identify a supplied origin without mistakes | Entire system, inconclusive allowed, maximize worst case across origins and carrier inputs | $(5-\sqrt{17})/4\approx21.92\%$ |
| Select sharp origins out of a mixed state | A purifying register, prescribed normalized ground projector, maximize total with equal probabilities for all origins | $(5-\sqrt{17})/2\approx43.84\%$ |
| Same selection, allowing unequal weights | All origins count, but their relative frequencies are free | $(7-4\sqrt2)/3\approx44.77\%$ |

A less than perfect guarantee can be informative. In the second row every positive answer is correct. In the third and fourth rows there is no previously chosen label to guess. All rates count inconclusive outcomes in the denominator. These tests do not require a physical ordering of observations. The measurement capabilities and preparations are additional inputs.

## 1. Information in a clock

Position has distribution $\pi_v$ for every state supported on $\mathcal K$, even conditional on a separate memory. In fact (1) of the [first note](README.md) identifies the full switch-carrier slice at any position with a unitary image of that at any other position after division by $\sqrt{\pi_v}$. The same holds with spectator registers. Merely observing position cannot steer another memory into a correlated origin label. A projection onto a position generally leaves the ground space.

For a sharp-origin input with carrier state $I_2/2$ the entire clock density matrix is independent of the origin. For a fixed word $x$ the $(v,w)$ clock block after tracing the carrier is proportional to
$\operatorname{tr}(T_{v\leftarrow r,x}T_{w\leftarrow r,x}^{\dagger})=\operatorname{tr}(T_{v\leftarrow w,x})$.
This also rules out a better *guaranteed* clock-only guess for unknown input, by averaging. A specially calibrated pure carrier or access to the switches is a different experiment.

## 2. Overlaps and error-free identification

For the isometries of (3) in the first note, $W_r^\dagger W_s=\mathbb E_x T_{r\leftarrow s,x}$. Independent uniform settings on the unique path replace each link matrix in the product by $(I+U)/2$. For $U=i\mathbf n\cdot\boldsymbol\sigma$, this is $q=1/\sqrt2$ times a unitary, with adjoint on reversal. Choose one temporary coordinate frame on the tree and absorb the resulting path unitaries by independent changes of input basis at each root. Thus
$$
W^\dagger W=G\otimes I_2,\quad W=[W_1\ \cdots\ W_n],\qquad
G_{rs}=q^{d(r,s)}.
$$
Here $d$ counts edges. Neither the physical spaces nor the tests change. In this basis the code is unitarily equivalent to vectors $|g_r\rangle\otimes\phi$ with $\langle g_r,g_s\rangle=G_{rs}$. For instance use the columns of $G^{1/2}$ and the isometry $W(G^{-1/2}\otimes I_2)$.

Direct multiplication gives
$$
D=G^{-1}=I+\operatorname{diag}(\deg)-\sqrt2\,A
$$
where $A$ is adjacency. At the diagonal each neighbor contributes $-\sqrt2 q=-1$. Off diagonal, exactly one neighbor lies one step closer, and all others one step farther. Those contributions cancel the diagonal term. This supplies an independent rank check.

To report only correct roots, let an inconclusive answer be allowed. A successful effect for $r$ vanishes on every other root subspace by positivity. The effects can be averaged over the input qubit without lowering worst-case success, or bounded by their matrix elements on a single fixed input. On the origin factor use the dual vectors $\langle \tilde g_r,g_s\rangle=\delta_{rs}$. The only possible successful effects there are $p_r|\tilde g_r\rangle\langle\tilde g_r|$. They sum to at most identity exactly when $G-\operatorname{diag}(p)\succeq0$, by evaluating on arbitrary combinations of the $g_s$. Taking all $p_r$ equal proves the optimal worst-case success is $\lambda_{\min}(G)$. This is an application of standard [unambiguous discrimination](https://arxiv.org/abs/quant-ph/0206093).

No nondisturbing instrument that returns every sharp-origin pure state exactly can read any information about the origin. For each pure input its dilation would factor into that same input and a tag. For any nonorthogonal pair, preserving the inner product forces equal tags. The network of such pairs is connected, even across orthogonal qubit inputs by including their superpositions.

## 3. Selecting an origin by a measurement elsewhere

Give a separate register a purification of the normalized ground projector $\rho=I_{\mathcal K}/(2n)$. This chooses one specific state and a powerful resource. No such register or operation is forced by the Hamiltonian. An ensemble of positive subnormalized operators summing to $\rho$ can be selected by measurement on the partner. In its maximally entangled basis use the transposed operators multiplied by $2n$ as effects. This is the [Hughston–Jozsa–Wootters construction](https://doi.org/10.1016/0375-9601(93)90880-9).

Group the successful terms by sharp origin and write $p_r$ for their unconditioned probabilities. Tracing out the logical qubit gives the necessary inequality
$\sum_r p_r|g_r\rangle\langle g_r|\preceq I/n$. It is sufficient by giving each successful term the same mixed logical qubit and assigning the residual to failure. Equivalently,
$$
\operatorname{diag}(w)\preceq D,\qquad w_r=np_r\ge0 .
$$
For equal probabilities, total success is at most $\lambda_{\min}(D)=1/\lambda_{\max}(G)$ and equality is feasible. Thus obtaining a label on every trial is impossible for this preparation even with arbitrary steering. A different mixed state, such as a mixture of sharp origins with its labels already copied, need not satisfy this limit.

**Exact optimum without the fairness restriction.**
$$
\max \sum_r p_r=\frac1n\min_{z_r\ge1} z^\mathsf T D z .
$$
Any feasible pair satisfies $\sum_r w_r\le\sum_r w_r z_r^2\le z^\mathsf T D z$. A minimizing vector exists since $D$ is positive definite. The coordinate derivatives give $(Dz)_r\ge0$, with equality whenever $z_r>1$. Set $w_r=(Dz)_r/z_r$. The residual is positive semidefinite since for every real $a$,
$$
a^\mathsf T(D-\operatorname{diag} w)a
=\sqrt2\sum_{rs\text{ link}}z_r z_s(a_r/z_r-a_s/z_s)^2.
$$
Finally $\sum_r w_r=\sum_r w_r z_r^2=z^\mathsf T D z$. This proves the formula, including the case where some labels never occur.

On paths $D\mathbf1$ has all entries positive, so $z=\mathbf1$ works and the total is $1-(2\sqrt2-2)(n-1)/n$. For a three-position path the extreme eigenvalues of $D$ are $(5\pm\sqrt{17})/2$ with remaining eigenvalue 2. This yields the table. [Rigidity.lean](Rigidity.lean) verifies the two scalar conversions and the edge square. The measurement and optimization proofs are written arguments.

## What the comparison says about time

A choice of measurement can select an ensemble containing sharp *conditional* orders. The original state, the ensemble average and the stationary law do not acquire a new direction. The stronger observation is that the usual measurement of clock position has no origin information here. Coherent control by position, access to a separate purifying system and possession of a classical clock record are different physical resources.
