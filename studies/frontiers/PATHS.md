# How many signals does a continuous path need?

A sender prepares a quantum state at a chosen position along a path. There is a limit $L$ on the sum of angles between successive states. Sending many distinct states might seem to make best use of a continuous path. There are several ways to measure the resources.

* **What if the carrier has only two levels?** Two pure signals already [attain the sharp qubit ceiling](QUBIT.md) for any number of messages at any budget. Adding levels and adding messages are distinct resources.

* **Can three beat every pair?** Yes. [Try the comparison](../../explainer/index.html#case/path-capacity/2). The gap is certified even when the displayed numbers round to the same value.
* **Could a winning distribution use infinitely many positions?** Under the integrated path equation and optimality assumptions below, no. Lean starts with an arbitrary Borel probability distribution. It proves finite support and counts its positions. The derivation of those assumptions from full entropy maximization is still a written argument.

For a clock this is a limit on how much information can be carried by distinguishable preparations. It is measured in units of information for an angular budget. To infer seconds would need a separate connection between motion through states and duration. Establishing the passage of time would need more again.

## Two signals versus three

For pure signals the Holevo information is the entropy of their average density matrix. Its nonzero eigenvalues are those of the weighted Gram matrix, whose entries are the signal overlaps times the square roots of the two probabilities. Here entropy is $-\sum_i \lambda_i\log\lambda_i$, in nats. It need not be accessible in a single measurement.

For $0<L<\pi/2$ the best pair uses equal endpoint weights and has eigenvalues $(1\pm\cos L)/2$. For a pure pair this follows by maximizing the determinant $p(1-p)(1-|\langle u,v\rangle|^2)$ at fixed trace one. The [formal comparison](../../explainer/index.html#proof/PathCode.binary_ceiling) allows any positive prior and any two mixed states with a finite output dimension. Use the [noisy-signal theorem](MIXED.md) to pass to a real positive Gram matrix with off-diagonal entry at least $\sqrt{p(1-p)}\cos L$. Its determinant is at most $\sin^2(L)/4$. The smaller eigenvalue is at most $(1-\cos L)/2$ and binary entropy increases up to $1/2$. [Two real pure states](../../explainer/index.html#proof/PathCode.binary_attained) attain the bound. More generally, [replacing any finite ordered list](../../explainer/index.html#proof/PathCode.shorter) of finite-dimensional mixed states by real pure signals can only shorten its path while preserving or increasing its information.

For a triple use weights $(a,p,a)$ with $p=0.139297634$ and $a=(1-p)/2$. The two neighboring overlaps are $c=\cos(L/2)$. The endpoint overlap is $r=0.270853333$. On the slider interval the antisymmetric eigenvector has eigenvalue $u=a(1-r)>0$. The other block has trace $1-u$ and determinant $ap(r-\cos L)>0$. This verifies feasibility, with the two remaining eigenvalues

$$
 \lambda_\pm=\frac{1-u\pm\sqrt{(1-u)^2-4ap(r-\cos L)}}2 .
$$

At $L=1.44036603428$ the [rational certificate](../../explainer/index.html#check/path-capacity/certificate) bounds the triple from below and the pair from above. The supplied program certifies a difference above $10^{-13}$ nats. It uses a cosine polynomial, integer square roots and a logarithm series with a tail bound. It also checks 158 intervals used elsewhere in the draft.

[PathCode.crossing](../../explainer/index.html#proof/PathCode.crossing) gives an independent Lean proof of a slightly stronger margin, **more than $3\times10^{-13}$ nats**, against every binary competitor in finite dimension. It [bounds the cosine at half length](../../explainer/index.html#proof/PathCode.near_box) by alternating series, [encloses the logarithms](../../explainer/index.html#proof/PathCode.log_est) after scaling by powers of two and [certifies the separation](../../explainer/index.html#proof/PathCode.advantage). A [factorization](../../explainer/index.html#proof/PathCode.factor) counts all three eigenvalues with multiplicity. Finally, [the realizing vectors](../../explainer/index.html#proof/PathCode.triple_code) have exactly the advertised total Bures angle and Holevo information.

The finite comparison is separate from the continuous optimization. The [numerical search](../../explainer/index.html#case/path-capacity/3) can miss solutions. Defeating the best pair does not prove that this triple is optimal, that three is the next winning size or that an earlier loss could never have been followed by a recovery.

## What about every larger budget?

From $L_0=1.44036603428$ onward, [one code](../../explainer/index.html#proof/PathQubit.needs_three) beats both resource limits. It uses three labels on three levels. It beats every finite qubit alphabet, including mixed states, and every pair in arbitrary finite dimension. [PathCode.all_larger](../../explainer/index.html#proof/PathCode.all_larger) constructs a triple that beats every pair at each $L\ge L_0$. Set $t=\min(L,\pi/2)$. The certified advantage in nats is greater than

$$
3\times 10^{-13}+\frac{\cos L_0-\cos t}{8}.
$$

Use the same weights and the same endpoint overlap at every budget. Change the adjacent overlap to $\cos(t/2)$. After a right angle the triple can stay fixed because no pair can exceed one bit.

[The earlier comparison](../../explainer/index.html#note/curve-information/Curves.md) starts at 1.44037 with slightly different parameters. The new proof bounds finite changes in entropy. Put $x=\cos t$. When $x$ falls by $d\ge0$, the smaller eigenvalue of the two-dimensional block [gains at least](../../explainer/index.html#proof/PathCode.movement) $0.09d$. Throughout the interval the ratio of the larger eigenvalue to the smaller is at least 24. A [tangent inequality](../../explainer/index.html#proof/PathCode.secant) for entropy then bounds the triple’s gain below by $0.279d$ and the best pair’s gain above by $0.152d$. Their difference [grows by at least](../../explainer/index.html#proof/PathCode.widens) $d/8$. This argument only follows the explicit triple and the exact binary benchmark. It does not require regularity of any globally winning family.

## Exact sampling in fixed dimension

How could we compare a continuum of readings with the best finite code? **On a continuous path of $d$-level states over an interval, at most $d^2$ positions suffice to reproduce the information of any prior.** This means four for a qubit and nine for a three-level system. The positions are on that same path, the selected weights are positive and the cost stays within the original budget. The prior may have atoms, a density or neither. For a qubit this already lets the finite ceiling and its entropy-floor version cover every such prior.

The [general statement](../../explainer/index.html#proof/PathMoments.Source.reduce) allows $d^2+1$ positions. It uses a compact linearly ordered parameter space with measurable opens, a probability measure, a continuous density matrix and a budget bounding each ordered finite sample. On an interval the last condition is exactly a length bound in the Bures angle. No time derivative is required.

### Why this works

1. Keep the average density matrix and the mean entropy of the signals. These two quantities suffice for the exact Holevo information. To put them in $d^2$ real coordinates, encode each entry by its real part plus its imaginary part. Reading the transposed position separates the two parts by Hermitian symmetry. Add the signal entropy to the first diagonal entry. The trace is one, so the diagonal sum now gives one plus that entropy.
2. The coordinates are continuous, even where the rank changes. For the entropy, use the matrix function of $-x\log x$ extended by zero. Fixed-dimensional functional calculus on $[0,1]$ is continuous. Taking the trace avoids any need for a continuous choice of eigenvectors.
3. Their integral is in the convex hull of the coordinate image. Compactness matters here. Carathéodory bounds the number of points in a convex combination by $d^2+1$, so the hull is a finite union of continuous images of compact products. Choose a positive representation, take preimages and order them. Recovering the matrix and entropy gives exactly the desired equalities.

[Convex hull](../../explainer/index.html#proof/PathMoments.compact_hull) · [Ordered positive selection](../../explainer/index.html#proof/PathMoments.quadrature) · [Entropy continuity](../../explainer/index.html#proof/PathMoments.continuous_entropy) · [Recover the matrix](../../explainer/index.html#proof/PathMoments.Source.read_state) · [Recover both averages](../../explainer/index.html#proof/PathMoments.Source.nodes).

### What it buys and what it leaves open

* [Every continuous qubit source](../../explainer/index.html#proof/PathMoments.Source.qubit) obeys the same ceiling as the best pair, including [a mean signal entropy floor](../../explainer/index.html#proof/PathMoments.Source.noisy). The [three-level example](../../explainer/index.html#proof/PathMoments.Source.beats) beats even this qubit benchmark at the stated budgets.
* With the output dimension allowed to change, a [finite real pure list](../../explainer/index.html#proof/PathMoments.Source.real_list) can carry at least as much at no greater cost. The selection step keeps the old states. Only this second step changes them.
* This finds **one equivalent prior** in fixed dimension. The original prior may still have infinite support. The continuous optimization in the draft allows the dimension itself to grow without bound. The next proof has different assumptions and a different conclusion about the support of a candidate itself.

The sampling principle is classical. [Schumacher and Westmoreland, §5](https://arxiv.org/pdf/quant-ph/9912122#page=8) use Uhlmann and Carathéodory to discuss optimal ensembles with at most $d^2$ states for a channel. Here the request is to match both averages of a specified prior, even for a nonconvex path image. [Merkle, Theorems 3.2–3.3](https://arxiv.org/pdf/1506.05551#page=7) gives the stronger $d^2$ selection for a path-connected domain by applying the mean-value theorem to these coordinates. The $d^2+1$ proof above also allows disconnected parameter sets.

### Why an interval saves one position

Lean checks the stronger selection for connected sets using an intermediate value argument. Suppose the first reduction needed all $k+1$ points in $k=d^2$ real coordinates. These points are affinely independent, so every other point $y$ has unique coordinates $\alpha_i(y)$ relative to these vertices. They sum to one and can have either sign. Divide each by the corresponding original weight $p_i>0$. At each vertex, its own ratio is strictly largest. Across the connected image, the maximum must be tied somewhere. Otherwise the identity of its winner would split the image into disjoint open sets.

At a tie the maximum $B$ is positive because the weighted average of the ratios is one. Give the new point $y$ weight $1/B$ and the old points weights $p_i-\alpha_i(y)/B$. This preserves the two averages and leaves all weights nonnegative. At least two old weights vanish. Dropping zero weights leaves at most $k$ positions. The same argument with an extra coordinate [preserves one more continuous statistic](../../explainer/index.html#proof/PathMoments.Source.more) using at most $d^2+1$ positions.

[Tie](../../explainer/index.html#proof/PathMoments.equal_max) · [Smaller hull](../../explainer/index.html#proof/PathMoments.smaller) · [Ordered selection](../../explainer/index.html#proof/PathMoments.connected_quadrature) · [Continuous source](../../explainer/index.html#proof/PathMoments.Source.connected) · [Changing the carrier](../../explainer/index.html#proof/PathMoments.Source.connected_change).

### Can a finite list really be driven along a continuous path?

Yes, when the sender can design any continuous path of density matrices. **The finite and continuous problems have exactly the same attainable information values at each fixed dimension and budget.** The result works for each value, including those below the maximum. It is about the geometry of quantum states. It allows corners, permits changes of spectrum and places no restriction on how to drive the states.

Here is the missing direction. Suppose a list specifies $n+1$ density matrices. Place them at $0,1/n,\ldots,1$ for $n>0$. For a single state use a constant path. To connect neighbors $A,B$, take square matrices $X,Y$ such that $XX^\dagger=A$, $YY^\dagger=B$. Regard them as unit vectors with real inner product $\operatorname{Re}\operatorname{tr}(X^\dagger Y)$. Choose $X=\sqrt A$. A unitary multiplying $\sqrt B$ on the right can make the inner product exactly $\sqrt{F(A,B)}$, even if either state has a kernel. For any other choice the inner product can only be smaller.

Follow the shortest great-circle arc between the vectors. Mapping a point $Z$ on the arc to $ZZ^\dagger$ cannot increase the angle between any two points. Since the endpoints already use the full angle, the triangle inequality forces equality on every subarc. Join the segments. Every ordered partition costs at most the original sum of angles, and sampling at the prescribed positions recovers the whole sum. Assign the original probabilities to those positions. The matrices, their mean entropy and the Holevo information agree exactly. Labels with identical states may occupy different positions.

[Unitary alignment](../../explainer/index.html#proof/PathMoments.aligned) · [Maximum overlap](../../explainer/index.html#proof/PathMoments.overlap_le) · [Triangle inequality](../../explainer/index.html#proof/PathMoments.turn_triangle) · [Shortest arc](../../explainer/index.html#proof/PathMoments.segment) · [Join](../../explainer/index.html#proof/PathMoments.append_track) · [Exact cost](../../explainer/index.html#proof/PathMoments.realize) · [Exact information](../../explainer/index.html#proof/PathMoments.insert_list) · [Both directions](../../explainer/index.html#proof/PathMoments.connected_values).

The purification method and shortest paths are established geometry. See [Uhlmann on transition probability](https://doi.org/10.1016/0034-4877(76)90060-4) and [Carrasco and Spehner on geodesics for singular states](https://arxiv.org/abs/2606.06759). The formal proof here needs existence, even with changing ranks. It makes no uniqueness claim.

**Return to the three-level test.** [One continuous source](../../explainer/index.html#proof/PathMoments.three_levels) uses pure states at the three positions $0,1/2,1$. Counting the path in between still leaves a strict advantage at every budget from $1.44036603428$ radians upward over every continuous qubit path and every pair of finite-dimensional signals. That is an upper bound on where the first transition occurs. The optimality of this triple, or of any triple at the first transition, remains open. Equal spacing is in the chosen parameter. [A single fixed Hamiltonian](ORBIT.md) gives a certified win at $1.5$ radians. The smaller threshold here applies to adjustable paths.

## When the prior itself must have finite support

The [main formal implication](../../explainer/index.html#proof/PathFlow.from_integral) uses a real Hilbert space, $L>0$, $b>0$ and any Borel probability measure $\mu$ on $[0,L]$. It allows atoms, a density, singular continuous weights or a mixture. Write $h$ for the force, intended to be $Hx$ for the centered negative logarithm of the average density. The integrated equation defines

$$
 x(t)=\cos(t)x_0-\frac1b\int_{[0,t]}\sin(t-u)h(u)\,d\mu(u).
$$

The hypotheses require a unit vector path with unit speed almost everywhere **in length**, zero outgoing velocity at $L$, and $h$ continuous on the interval. Symmetry means $\langle x(s),h(t)\rangle=\langle x(t),h(s)\rangle$. If two path vectors are scalar multiples, their forces must have the same relation. Finally $q(t)=\langle x(t),h(t)\rangle$ is nonpositive along the path and vanishes almost everywhere **in signal probability**. The two measures may have entirely different supports.

### 1. Find the velocity jump

Write the kernel as $\sin(\max(t-u,0))$. At an atom $u=t$ its right derivative is one and its left derivative is zero. Its difference quotients have magnitude at most one. Dominated convergence gives the two velocities, $v_+$ and $v_-$. At every position of mass $p_t$,

$$
 p_t h(t)=b(v_-(t)-v_+(t)).
$$

One-sided limits extend unit speed to every interior side. In particular $v_-(0)=0$ while the right side has norm one, so the first position must have positive mass $a$. The last position has positive mass by the same argument. Symmetry gives $q'_\pm=2\langle v_\pm,h\rangle$ without differentiating the unbounded logarithm. Continuity makes $q$ zero on the whole support.

[Integral derivative](../../explainer/index.html#proof/PathFlow.differentiate) · [Jump](../../explainer/index.html#proof/PathFlow.jump) · [Velocity limits](../../explainer/index.html#proof/PathFlow.velocity_limit) · [Unit speed](../../explainer/index.html#proof/PathFlow.incoming_unit) · [Quadratic derivative](../../explainer/index.html#proof/PathFlow.quadratic_deriv) · [Support](../../explainer/index.html#proof/PathFlow.on_support).

### 2. Reach the next position without assuming a list

At zero, $q'_+=-2b/a<0$. This opens an interval with no support point. Intersect the compact support with the interval remaining on the right and take its least element. Between the two positions the integrated formula gives a free circular arc. At the next zero the incoming slope has the opposite sign and the same magnitude. For an interior position the outgoing slope must be nonpositive. The jump then forces positive mass, and equality of the two speeds forces $q'_+=-2b/a$ again.

[Least next point](../../explainer/index.html#proof/PathContact.successor) · [Free arc](../../explainer/index.html#proof/PathFlow.free) · [Slope reversal](../../explainer/index.html#proof/PathContact.reflect) · [Turn](../../explainer/index.html#proof/PathContact.turn) · [Matching endpoint mass](../../explainer/index.html#proof/PathContact.terminal).

### 3. Prove that the process stops

Each interior turn contributes $p_t\|h(t)\|^2=2b^2/a$ to the second moment, with half as much at each endpoint. Any finite selection costs at most the whole integral. Without a finite chain reaching $L$, the preceding step would construct arbitrarily many interior turns. This contradicts the finite moment and also excludes an accumulation of turns just short of the endpoint.

Only **after** proving exhaustion do we replace the integral by the sum over $n$ support points. The exact identity is

$$
 \int\|h(t)\|^2\,d\mu(t)=\frac{2(n-1)b^2}{a}.
$$

[Budget from the integral](../../explainer/index.html#proof/PathContact.allowance) · [Exhaustion](../../explainer/index.html#proof/PathContact.exhaustion) · [Exact count](../../explainer/index.html#proof/PathContact.exact_count) · [Whole implication](../../explainer/index.html#proof/PathFlow.from_integral).

## Where the proof still depends on analysis

The [draft](../../explainer/index.html#note/path-capacity/Proof.md) argues for a maximizer, transfers a mixed prior to a real unit path and derives the oscillator by a constrained entropy variation. This involves compactness, log moments, a positive multiplier and domain control for an unbounded operator. Those inputs are consequential. The formal implication does not prove that every entropy maximizer meets them. The [explicit ceiling](../../explainer/index.html#proof/PathFlow.bound) $n\le1+4\cdot10^{10}L$ also needs the supplied variance, endpoint and multiplier inequalities. It is far too large for practical enumeration. A unique first transition, the full winning sequence and priority for the analytical characterization have not been established by the verification.
