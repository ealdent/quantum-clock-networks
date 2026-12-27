# Isolate the part of the signal that gravity can send

Use the [exterior model](README.md). The marker $A$ and memory $M$ are internal degrees of freedom on the same ring. Suppose their scaled mass costs add,
$$
j=j_A\otimes I+I\otimes j_M.
$$
There is no direct joint term in the material action. Allow any other generator terms that are sums of local terms. These can include independent derivative couplings on each side. Information in a preexisting correlation can be localized, even when neither marginal alone contains any evidence. The issue is how much.

## 1. Exact distance from a local generator

At a fixed radius let $x_0,x_1$ and $y_0,y_1$ be the least and greatest costs on the two sides. Put $F(x,y)=p_r(x+y)$ and
$$
 C_{AM}=F(x_1,y_1)-F(x_1,y_0)-F(x_0,y_1)+F(x_0,y_0).
$$
On the physical action interval $W$ decreases since $j^2/r^2<\Delta$, so $p_r$ is convex and all subrectangles have nonnegative mixed differences. Exactly
$$
 \inf_{H,K}\|p_r(j)-H\otimes I-I\otimes K\|_{\rm op}=C_{AM}/4.
$$

For the lower bound take the four diagonal entries on product eigenvectors at the extrema. Local terms cancel in their alternating sum, even for nondiagonal $H,K$. For the upper bound subtract
$$
 \tfrac12[F(x,y_0)+F(x,y_1)+F(x_0,y)+F(x_1,y)]
 -\tfrac14\sum_{i,j=0}^1 F(x_i,y_j).
$$
This is a sum of functions of just one cost. The residual at $(x,y)$ is a signed sum of the four subrectangle differences divided by four. Their unsigned sum is $C_{AM}$. The spectral theorem concludes the proof, including degeneracies.

For total action in $[0,J]$, $J=\Delta/2$, the maximum is
$$
 C_{AM}\le C_*:=p_r(J)-2p_r(J/2).
$$
Enlarging a rectangle cannot decrease its mixed difference. Equivalently for total low cost $q$ and spans $x,y$ with $H=q+x+y$, start at $(q,q+x,q+y,H)$ in total costs. Increase the first span by $q$ at its low side to obtain $(0,q+x,y,H)$, then enlarge the high side to $J$. Balance the resulting spans by convexity. Zero is a limiting action. Positive low floors tending to zero and equal spans tending to $J/2$ realize the supremum simultaneously at all radii.

In fact $p_r(J)/2\le C_*\le p_r(J)$. For $z=j^2$,
$$
\frac{d p_r(\sqrt z)}{dz}=
\frac{1}{r^2\sqrt{\Delta^2-4(1-B/r^2)z+z^2/r^4}}.
$$
The radicand is decreasing for $0\le z\le J^2$ since $1-B/r^2\ge\Delta/(2r^2)$. Thus $p_r$ is convex even in squared cost and $p_r(J/2)\le p_r(J)/4$. The removable local terms can be very large. They cannot increase the amount of information actually exchanged.

## 2. Binary acquisition with arbitrary old correlations

Let $\rho,\sigma$ be any two joint states with the same $M$ marginal at $R$ and $d_0=\|\rho-\sigma\|_1/2$. Use the same dynamics in both hypotheses. Set
$$
 K=\frac{1}{4\epsilon}\int_R^T C_{AM}\,dr.
$$
Then the marginal trace distance and optimal equal-prior success obey
$$
 \boxed{d_M(T)\le d_0\sin\min\{\pi/2,2K\},\qquad
 P_{\rm guess}=\tfrac12(1+d_M(T)).}
$$

**Proof.** Factor out the evolution from the local subtraction of §1 together with all other local generators. This unitary is a product even with varying axes. Conjugating the residual leaves its norm unchanged. For $d_0>0$ divide the positive and negative parts of $\rho-\sigma$ by $d_0$. They are normalized states with identical $M$ marginals since the original difference has zero partial trace. Purify both on a sufficiently large common space. Their lifts of that identical marginal differ by a unitary on its complement by the Schmidt decomposition. Keep this alignment for comparison and conjugate one generator by it. Both pure lifts now start at the same ray and travel at most $K$ in projective distance. Their final angular distance is at most $\min(\pi/2,2K)$. Take its sine for pure trace distance, use contraction under partial trace and restore the factor $d_0$. Reinstating a common local output unitary preserves marginal trace distance. If $d_0=0$ the result is immediate.

For two fixed cost axes and the [parity states](Record.md) with bias $\eta$, $d_0=|\eta|/2$. The two conditional rotations of the transverse memory vector have angular difference $\int C_{AM}\,dr/\epsilon=4K$. Half the chord length times the bias gives
$$
 d_M=\tfrac{|\eta|}{2}|\sin(2K)|.
$$
This saturates the bound up to the first maximum. Known local frame rotations can be absorbed in one fixed final readout for the chosen comparison. In the calibrated binary example both signs of radial orientation have the same readout. With free choice of constant spectra, smaller mixed phases down to zero follow by continuity. At fixed geometry the supremum over all such additive models therefore uses $C_*$ up to the first maximum. This is an optimum for obtaining a difference, without requiring storage. The separate construction achieves the full maximum **with** storage when the budget is sufficiently large.

Numerically the earlier coarse $63000/R$ bound can be replaced, on a complete end in this additive class, by
$$
P_{\rm guess}-1/2\le \frac{d_0(a-c)}{4\epsilon}\log(1+s/R)
\le\frac{d_0\Delta}{8\epsilon R}.
$$
For the old parameters $\Delta=0.144,\epsilon=10^{-6}$ this is $18000 d_0/R$. For the original source $d_0=0.3$ it is $5400/R$ when the **whole** reader marginal agrees at $R$. The exact mixed-difference integral is tighter. A single report with equal means is insufficient if other memory coordinates already know the answer.

## 3. How many different marker values can a permanent recorder represent?

Take a conserved scalar marker value $x$ in a fixed interval $[x_0,x_1]$. The memory, including every accessible local label, has the **same** old joint state for each input. The conditional reader generator is $p_r(x+j_M(r))/\epsilon$ plus any marker-independent local term and irrelevant scalar. Every interpolating $x$ is on the common sector. Fix an output section $T$ and vary $x$ mathematically, with no interpolation operation required. Differentiating the unitary transport gives its generator in $x$ as the integral of unitary conjugates of $\partial_x p_r(x+j_M)/\epsilon$ (up to sign and scalars). This follows directly by differentiating $U^\dagger\partial_x U$ in radius with common identity boundary condition. Operator diameter is subadditive. Since $p_r'$ increases, the length of the family of output purifications in the marker variable is bounded by
$$
 L_A\le\frac1{2\epsilon}\int_R^T dr\int_{x_0}^{x_1}
 [p_r'(x+y_1(r))-p_r'(x+y_0(r))]\,dx
 =2K\le\frac{a-c}{2\epsilon}\log(1+s/R).
$$
This argument allows marker-independent local rotations of arbitrary size. At degenerate endpoints use limits of regular intervals. A singular zero-cost endpoint is only used as a supremum.

Applying the [one-read bound](../ticks/README.md) to this curve, $N$ equally likely marker values decoded with mean success $p$ require
$$
 \boxed{Np\le1+2K\le1+\frac{\Delta}{4\epsilon R}.}
$$
This also bounds any permanent output, since it must be readable at one such section. The [explicit lower construction](Record.md) has $N=1+\lfloor\Delta/(2048\epsilon R)\rfloor$ at success at least $147/160$. For $R$ a fixed multiple of $a$, $\Delta/(\epsilon R)=(a+c)\Delta S/(2\pi R)$, so the growth of the optimal alphabet is **linear in the comparison entropy difference**. Its binary storage capacity in the sense of $\log_2 N$ grows logarithmically. These are alternative messages in one record. They are not $N$ independently written bits or repeated trials.

The scalar restriction matters. A label-specific arbitrary function of radius, a direct conditional derivative term, free observation of the marker, or different old reader states can invalidate this proof. The separate binary theorem allows prior correlations but measures only a difference between two alternatives.

[Transfer.lean](Transfer.lean) checks the rectangle and balancing inequalities, squared-cost kernel ordering, algebraic cancellations, chord and linear estimates. Operator norms, continuous parameter differentiation, purification and optimal discrimination are written proofs.
