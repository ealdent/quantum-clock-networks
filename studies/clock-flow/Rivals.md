# How close can an inconsistent order come?

[Study 26](README.md) · [The scalar experiment](Tests.md) · [Checked theorem](formal/Threshold.lean) · [All small tables](checks/rivals.py)

The nearest competing explanation for a scalar reading can change when the strengths change. Here the competition is **all** Hermitian sign tables left after exact pair calibration, including those with many directed triangles. The number of signs grows quadratically. The exact answer uses four real numbers.

## The result

Write $\alpha_i=\arctan r_i$, with all normalized strengths $r_i>0$. Let $\theta=\sum\alpha_i<\pi/2$. Let $a\le b\le c$ be the three smallest angles, counting ties. The letters $a,b,c$ here denote angles, independent of the earlier kernel parameters. For three block angles $A,B,C$ put

$$
M=A+B+C,\qquad P=8\sin A\sin B\sin C,\qquad
F_\theta(A,B,C)=
\frac{\sin\theta-P\cos(\theta-M)}{\cos\theta+P\sin(\theta-M)} .
$$

For $n\ge3$ the **largest possible value among comparison tables with a directed triangle** is

$$
\boxed{R=\max\{F_\theta(a,b,c),\,F_\theta(a,b,\theta-a-b)\}<\tan\theta.} \tag{1}
$$

The responses here are normalized reference compensations. They are obtained from $x+iS\,\mathrm{diag}(r)x=\mathbf1$, $F=\sum r_i x_i$. The transitive response is exactly $\tan\theta$. Thus, in the model, one measurement above $R$ implies the existence of a single order. A measurement at $R$ can be produced by a competitor. Values in the open gap $(R,\tan\theta)$ cannot occur in exact data. This is useful for checking model fit as well as excluding alternatives.

The [Lean proof](formal/Threshold.lean) proves existence of the three floors, strict separation, the equivalence with an order and attainment by a competitor at the threshold. [Ceiling.lean](formal/Ceiling.lean) also accepts conservative lower bounds for the three angles. An upper bound obtained with smaller floors need not be attained.

For four equal angles the switch is easy to see.

| Total angle | Ordered | Isolated triangle | All four in the three blocks |
|---:|---:|---:|---:|
| 0.20 | 0.202710 | **0.201682** | 0.200674 |
| 1.00 | 1.557408 | **1.269724** | 1.122910 |
| 1.54 | 32.461139 | 3.194590 | **6.951166** |

Near a pole the raw compensation and its experimental uncertainty can both be large. An increase in this mathematical gap alone is no guarantee of better sensitivity.

## 1. Reduce the discrete optimization

Use the real objective $J_S$ and planar area $[x,y]$ from [the simultaneous test](Tests.md). Every permitted table has a unique maximizing vector $x$ and $J_S(x)=F$. There are finitely many tables. Choose a best table $S$ **among those containing a directed triangle**. The following changes compare mathematical rivals. They do not assume an observer can enact them.

* Reverse every comparison incident to $i$. If this always leaves a triangle, reflect the corresponding coordinate of $x-2e_i$ while changing these signs. The area term is invariant under the paired change. The net gain over $J_S(x)$ is $4r_i(1-\Re x_i)$. Thus every $\Re x_i\ge1$.
* With positive real parts, a directed triangle has an edge $S_{ij}=1$ with $[x_i,x_j]\le0$. Otherwise the three slopes increase strictly around the triangle. Reverse this one edge and try $x-i_{\mathbb C}r_i e_j$, where $i_{\mathbb C}=\sqrt{-1}$. The trial costs $r_jr_i^2$ at the original signs. Reversing the edge adds $-4r_ir_j([x_i,x_j]-r_i\Re x_i)$, strictly more than the cost. The result must be transitive or it beats the chosen competitor.

So a best competitor is one vertex switch or one edge reversal away from transitivity. [Best](formal/Best.lean), [moves](formal/RivalMoves.lean), [repair](formal/Rival.lean).

Start from the repaired line. Reversing a nonadjacent pair gives three consecutive transitive blocks consisting of the first endpoint, the strictly intermediate list and the other endpoint. The outside pieces retain the original order. Switching an interior vertex gives three cyclic blocks formed by that vertex, its predecessors and its successors. No outside pieces are needed. In both cases the blocks have orientation $A\to B\to C\to A$. An empty block would give the ordered score. The [formal decomposition](formal/Decomposition.lean) allows empty pieces and the [score proof](formal/Ceiling.lean) excludes the degenerate cases.

## 2. Compute the response of the three blocks

Every member of a block sees the same exterior forcing $u$. If the total weighted amplitude of the block is $X=\sum_{i\in\mathrm{block}}r_i x_i$, a transitive block of angle $A$ obeys

$$\cos A\,X=\sin A\,u.$$

For one member this is the definition of its angle. Two blocks with coefficients $(p,a)$ and $(q,b)$ obey $pX=a(u-iY)$ and $qY=b(u+iX)$. Elimination gives $(pq-ab)(X+Y)=(aq+bp)u$, proving the rule by induction. Here and below $i$ in an equation for block amplitudes denotes the imaginary unit.

For a cyclic triple the three equations are $\cos A\,X=\sin A\,(u-iY+iZ)$ and its two cyclic rotations. Elimination gives

$$\cos M\,(X+Y+Z)=(\sin M-P)u.$$

Adjoin the two outside pieces by the two-block rule. Their angles sum to $\theta-M$. This gives exactly $F_\theta$ above, independently of how the outside pieces split. The denominator is positive. The identity

$$
\sin\theta\,\mathrm{denominator}-\cos\theta\,\mathrm{numerator}=P\cos M
$$

shows strict loss when all three blocks are present. See [Series](formal/Series.lean) and [Blocks](formal/Blocks.lean).

## 3. Optimize the continuous relaxation exactly

The formula is symmetric in the three block angles. Once sorted, they are at least $a,b,c$ component by component. This follows by choosing one distinct site in each nonempty block. Allow **every** real triple satisfying these floors and $A+B+C\le\theta$, even if the angles are impossible subset sums.

Fix $A,B$ and an upper score threshold $m<\tan\theta$. Write $D=\theta-A-B$ and $z=\cot C$. Multiplying $F_\theta\le m$ by its positive denominator, then dividing by $\sin^2 C$, gives

$$
(\sin\theta-m\cos\theta)(z^2+1)
\le 8\sin A\sin B\left[(\cos D+m\sin D)z+\sin D-m\cos D\right].
$$

This sublevel set is an interval since the left minus right side is a convex quadratic. It follows that on any closed interval of allowed $C$ the largest score occurs at an endpoint. This is a statement about the maximum, without any monotonicity assumption. Apply it successively to the three coordinates. Each can be lowered to its floor or raised until the total is $\theta$. The only remaining candidates are the three floors or a triple with full total.

At full total, maximizing the score minimizes the product of sines. For $u,v\ge h\ge0$ in this range,

$$\sin u\sin v-\sin h\sin(u+v-h)=\sin(u-h)\sin(v-h)\ge0.$$

Move the excess of the first angle above $a$ into the third, then that of the second above $b$. The minimum is attained at $(a,b,\theta-a-b)$. This proves the upper bound in (1). For the first score, make a cycle of the three smallest sites and put everyone else after them. For the second, make the two smallest sites singleton blocks and everyone else the third ordered block. Both are actual sign tables and can also be realized with a sufficiently large positive diagonal in the bare inverse. [Endpoint proof](formal/Endpoint.lean) · [sine argument](formal/Sharp.lean) · [attainment](formal/Extremizers.lean).

## 4. A consequence for the spectrum of comparison tables

This section is a written corollary with an independent numerical check. The competition is now over $N=n+1$ vertices. Two tables are switch-equivalent if they differ by conjugation by a diagonal sign matrix and a relabelling. The known maximal skew spectral radius is $\cot(\pi/(2N))$ for a transitive table and its switches. [Deng et al., maximum skew spectral radius of tournaments](https://doi.org/10.1080/03081087.2017.1357676)

Outside that class, for $N\ge5$, the sharp upper bound on the spectral radius of $i\widehat S$ is $\cot\alpha_*$, where

$$
(n-2)\alpha_*+\arctan(3\tan\alpha_*)=\pi/2,\qquad
0<\alpha_*<\pi/(2n).
$$

The left side increases continuously from zero and passes $\pi/2$ by the upper endpoint, since $3\tan x>\tan 2x$ at $x=\pi/(2n)$ for $n>3$.

**Proof.** Normalize the distinguished row to point outwards by switching. Then $\widehat S=\left(\begin{smallmatrix}0&\mathbf1^T\\-\mathbf1&S\end{smallmatrix}\right)$. For a switched line this normalization puts the vertices after the distinguished point first, followed by those before it, each in the original order. Thus the excluded class is exactly the one with transitive $S$.

At $r=\tan\alpha_*$ the lower block $I+i r S$ is positive definite by the pole-free bound. Positivity of $I+i r\widehat S$ is equivalent by elimination to $1-rF\ge0$. Both terms in (1) give $F=1/r$ at this angle. Indeed the isolated triangle has response $3r$, and the exterior contributes angle $(n-3)\alpha_*$. For the full split, use
$$
\cos((n+1)\alpha_*)+8\sin^3\alpha_*\,\sin((n-2)\alpha_*)=0,
$$
obtained by expanding about $(n-2)\alpha_*$ and using $\cot((n-2)\alpha_*)=3\tan\alpha_*$. The spectrum comes in opposite pairs by conjugation, proving the bound. Either construction gives a singular bordered matrix and attains it. For $N=4$ the remaining normalized three-cycle gives $(i\widehat S)^2=3I$ directly. There is no outside class for $N<4$.

[The enumeration](checks/rivals.py) checks the responses of all tables with three through six nonreference sites at nine profiles each, then computes the eigenvalues of their bordered matrices directly. These results make no claim of publication priority.
