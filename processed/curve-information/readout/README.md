# Exact information in one measurement of a short curve

Consider arbitrary signal probabilities, arbitrary numbers of signal states and arbitrary readout outcomes. A single constraint limits the total angle swept by the signal family. Up to **1.1852508 radians**, the largest possible mutual information in a readout is achieved by just two equally probable messages passed through a binary symmetric channel. This holds even if all signals commute. It is a separate optimization from maximizing the Holevo quantity.

The main step is an obstruction for a channel with at least three active inputs. At any stationary maximum, the two end arcs together put an upper bound on the marginal information gain per radian. This bound falls below the gain available to a binary channel throughout the certified interval.

## Statement

For conditional distributions $P_s$ in a family indexed by an ordered interval, define length by the supremum over finite ordered lists of the sum of neighboring angles
$$
d(P,Q)=\arccos\int\sqrt{dP\,dQ}.
$$
In this integral take densities against any common dominating measure. For quantum states use the same convention with root fidelity $\|\sqrt{\rho}\sqrt{\sigma}\|_1$ replacing the classical overlap. Let $A(L)$ be the supremum of Shannon mutual information $I(S;Y)$, in nats, over all priors and families of length at most $L$, including optimization over the one fixed measurement in the quantum version.

Put $h(p)=-p\log p-(1-p)\log(1-p)$ and
$$
F(L)=\log 2-h((1-\sin L)/2),\qquad 0\le L\le\pi/2.
$$
Let $a$ solve
$$
F'(a)=\cos a\,\operatorname{atanh}(\sin a)=\tfrac{11}{10}\sin(a/2),\qquad 0<a<\pi/2.
$$
Then $1.1852508<a<1.1852509$, and in both versions
$$
\boxed{A(L)=F(L)\qquad (0\le L\le a).}
$$
For $a<L\le\pi$, the same argument gives
$$
A(L)\le F(a)+\tfrac{11}{5}\big(\cos(a/2)-\cos(L/2)\big).
$$
The second bound need not be sharp. The crossover $a$ only limits this proof. The theorem leaves the true change of optimal support open.

For a differentiable regular statistical model with Fisher information $J(s)$, this length is $\tfrac12\int\sqrt{J(s)}\,ds$ in the usual root-density convention. For any fixed quantum measurement the output angle is bounded by the input angle because fidelity cannot decrease under measurement. Conversely every finite classical construction is realized by diagonal quantum states. Thus the upper bound applies to one readout, including collective readout if the length budget is computed on the **complete joint state**.

## Proof

### Finite reduction and the binary case

It suffices initially to consider finite inputs and outputs. Write $f_i=\sqrt{P_i}$ coordinatewise, so each row lies on the positive part of the Euclidean unit sphere. Its polygonal length $\ell$ is the sum of adjacent spherical angles. Conversely any such list extends by positive great-circle segments without increasing length. For two equiprobable inputs use the rows
$$
(1-\epsilon,\epsilon),\quad (\epsilon,1-\epsilon),\qquad
\epsilon=(1-\sin L)/2.
$$
Their angle is $L$ and their mutual information is $F(L)$ for $L\le\pi/2$.

For completeness, a binary bound for arbitrary priors follows from the posterior. Let $g(v)=h((1-\sqrt{1-v^2})/2)$ for $0\le v\le1$. It is increasing and convex. For $z=\sqrt{1-v^2}$ its derivatives in the interior are $v\operatorname{atanh}(z)/z$ and $(\operatorname{atanh}(z)-z)/z^3$, respectively. For prior $p$ put $v=2\sqrt{p(1-p)}$. The mean of $2\sqrt{p_y(1-p_y)}$ over the posterior $p_y$ is $v\cos\ell$. Thus the information is at most $g(v)-g(v\cos\ell)$, increasing in $v$ by convexity and hence at most $F(\ell)$. This binary solution is classical prior work. See, for example, Fuchs, [*Distinguishability and Accessible Information in Quantum Theory*](https://arxiv.org/abs/quant-ph/9601020), on the result for two pure states. The key issue here is arbitrary input support.

### The endpoint multiplier bound

Fix bounds on numbers of inputs and outcomes. Suppose a differentiable, strictly increasing comparison function $G$ dominates the binary bound and has $G(0)=0$. If $I>G(\ell)$ anywhere with $\ell\le L$, maximize $I-G(\ell)$ subject to this length cap. A maximizer exists by compactness and continuity. Remove inputs of weight zero and merge consecutive identical rows, which cannot increase length or change information. Discard unused outcomes. At least three inputs remain. Write $w_i>0$ for their weights and $q=\sum_i w_i P_i$ for the output marginal. Variation of the weights on their open simplex gives
$$
D(P_i\Vert q)= I\quad\text{for every retained row}.
$$

All entries of every retained $f_i$ are positive. Otherwise some coordinate vanishes in a row and is positive in a neighboring row. Adding a positive amount $t$ to that coordinate and renormalizing shortens the path to first order. Indeed, both neighboring overlaps have nonnegative derivative with at least one strictly positive. The information changes by $O(t^2|\log t|)$. This contradicts maximality when $G'(\ell)>0$. Hence every adjacent angle is strictly between $0$ and $\pi/2$. The length has a nonzero derivative at either endpoint, so constrained first-order optimality on the product of unit spheres gives a common multiplier $k\ge G'(\ell)$ with $\nabla I=k\nabla\ell$. The excess over $G'(\ell)$ is the nonnegative multiplier of the length cap.

At one endpoint let $P$ denote its row, $Q$ its neighbor, $w$ its weight, $\theta$ its adjacent angle, $c=\cos\theta$, and $u_j=\sqrt{Q_j/P_j}$. Expectations below use $P$. Then $\mathbb E u=c<1$ and $\mathbb E u^2=1$. The tangential information gradient is $2w\sqrt P(\log(P/q)-I)$ componentwise, and the length gradient is $(c\sqrt P-\sqrt Q)/\sin\theta$. The endpoint equation and the neighboring divergence equality therefore give
$$
2w\sin\theta\,(\log(P/q)-I)=k(c-u),\qquad
\mathbb E[u^2(\log(P/q)-I+2\log u)]=0.
$$
Consequently
$$
k\,\mathbb E(u^3-u)=2w\sin\theta\,\mathbb E(2u^2\log u).
$$
The moment on the left is at least $2(1-c)>0$, by $u(u-1)^2\ge0$. Now use the scalar inequality
$$
2u^2\log u\le\tfrac{11}{10}(u^3-u)-\tfrac1{10}(u^2-1)\qquad (u\ge0).
$$
For $u>0$ multiply the difference by $10/u^2$. Its derivative is $(u-1)(11u^2-9u+2)/u^3$ and it vanishes at $u=1$. The quadratic factor is positive and the case $u=0$ follows by continuity.

This yields $k\le(11/10)2w\sin\theta$. Apply the same result at the other endpoint, with weight $w'$ and angle $\theta'$. The weights sum to at most one. With $x=\sin\theta$, $y=\sin\theta'$, adding the bounds after division by $x,y$ gives
$$
k\le \tfrac{11}{10}\frac{2xy}{x+y}
 \le\tfrac{11}{10}\frac{x+y}{2}
 \le\tfrac{11}{10}\sin(\ell/2)
 \quad(0<\ell\le\pi).
$$
Here the two end arcs are distinct because the list has at least three rows. Thus $\theta+\theta'\le\ell$, and sine is concave and increasing on $[0,\pi/2]$.

### The comparison function

The ratio $F'(L)/\sin(L/2)$ decreases from $2$ to $0$. Indeed, setting $x=\cos L$, $s=\sqrt{1-x^2}$, its logarithmic derivative with respect to $x$ is
$$
\frac1x+\frac1{2(1-x)}-\frac1{x s\operatorname{atanh}s}>0.
$$
This follows from $s\operatorname{atanh}s>s^2\ge 2(1-x)/(2-x)$. Hence $a$ exists and is unique. Take $G$ equal to the displayed piecewise upper bound (first $F$, then the cosine expression), **plus** $\delta L$ for any $\delta>0$. It dominates every binary value, is continuously differentiable and satisfies $G'(L)>(11/10)\sin(L/2)$ for $0<L\le\pi$. The multiplier bound rules out a positive maximum. Letting $\delta$ decrease to zero proves the result.

### General priors and readouts

For each finite partition of the outcome space use its induced finite-output channel. A measurable prior on the signal index induces a distribution on the compact finite simplex. Approximate that distribution by replacing each occupied cell of a finite simplex partition with a representative row actually in the family. Order the finitely many representatives by their original indices. Their polygonal length is still at most $L$. As cell diameters tend to zero the finite-output entropy formula $H(\mathbb E P)-\mathbb E H(P)$ converges by continuity. Finally mutual information is the supremum over finite output partitions by the finite-partition characterization of relative entropy. This requires no regularity of the prior beyond measurability.

## Verification and scope

[Endpoint.lean](Endpoint.lean) proves the scalar logarithmic inequality, strict moment positivity, the finite weighted endpoint bound from the two stationarity equations, and the two-end combination from a sine budget. Its six declarations use only standard Lean foundations. [check_readout.py](check_readout.py) gives the stated numerical interval with rational alternating-series bounds for trigonometric functions and a positive-series remainder for inverse hyperbolic tangent. Optimization, differentiation of mutual information, the binary argument, trigonometric comparison, quantum data processing and limit passages are written proofs.

This is a candidate refinement of results bounding information by Fisher length, including Górecki et al., [*Mutual Information Bounded by Fisher Information*](https://arxiv.org/abs/2403.10248). No priority or peer-review claim is made.
