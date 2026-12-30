# Exact cost of a finite controlled memory

The [two-switch test](BYPASS.md) compares two clocks locally with two meters. In the version with links the stationary source may use arbitrarily complicated controlled energies and a **single unturned qubit of gap two**. Fix the number $N\ge2$ of distinct occupied total energies on the controlled side. How little mutual information between the two sides can reproduce the entire table of contrast $v$? Here we allow entanglement. Section 5c of the [preceding analysis](BYPASS.md#5c-an-explicit-separable-realization-with-the-same-leading-correction) treats separability in the large-$N$ limit.

**Proposed result.** The minimum is attained on a single equally spaced ladder, with **equal populations of the unturned qubit**. Only a strictly concave maximization on a classical probability simplex and one scalar solve remain. Uneven energy spacings, degeneracies and nonuniform populations of the unturned qubit cannot save information. For $0<v<1$ the optimal controlled populations are positive, unique in the ladder calculation and symmetric under path reversal. Every extra occupied energy strictly decreases the minimum. The relevant resource is the number of energies and the initial correlations across a particular physical boundary. The statement does not restrict how much memory fits inside an energy sector.

| Occupied controlled energies | Information required in bits, $v=1/2$ |
|---:|---:|
| 2 | 0.3774437511 |
| 3 | 0.2607439331 |
| 4 | 0.2276111143 |
| 8 | 0.1982929189 |
| 16 | 0.1911472437 |
| 64 | 0.1888765411 |
| Unbounded, infimum | 0.1887218755 |

The table uses floating point, with a separate upper and lower calculation. The proof of the optimization formula is mathematical. Formal verification is partial, specified at the end.

## 1. The formula

Write $g_t$ for the excess of the two-dimensional trace exponential over its diagonal trace. For $x,y>0$, $t>0$,
$$
 g_t(x,y)=2\sqrt{xy}\cosh\sqrt{t^2+\tfrac14\log^2(x/y)}-x-y .
$$
Extend it to be zero on the axes. Let $\Delta_N$ be the probability simplex on $1,\ldots,N$. Set
$$
 \lambda_t(q)=\max_{p\in\Delta_N}\sum_{i=1}^{N-1}g_t(qp_i,(1-q)p_{i+1}),\qquad
 \Phi_N(t)=\log(1+\lambda_t(1/2)).
 \tag{1}
$$
Use $\Phi_N(0)=0$. In nats the answer for $0<v<1$ is
$$
 \boxed{ I_N(v)=t_*v-\Phi_N(t_*),\qquad \Phi_N'(t_*)=v. } \tag{2}
$$
The derivative equation has a unique positive solution. The two endpoints are $I_N(0)=0$ and $I_N(1)=\log 2-\log\cos(\pi/(N+1))$, as in [the perfect-sign calculation](BYPASS.md#6-a-perfectly-readable-sign). At $N=2$, (1) gives $\Phi_2(t)=2\log\cosh(t/2)$ and (2) gives exactly $2f(v)$, independently recovering the direct answer.

**Why a new step is needed.** In the compression of [section 5a](BYPASS.md#5a-the-lower-certificate) the product of marginals has weights $q p_i,(1-q)p_{i+1}$ on consecutive paired states. Order disconnected chains one after another, with zero input coherence across every join. The two unused diagonal entries at a join can be grouped into a new block for testing. Its test has zero expectation there and adds a nonnegative trace excess. Unmatched outer endpoints have no excess. This reduces any occupied spectrum to a path. Lower-dimensional inputs may be padded in (1). For a positive contrast both qubit populations are nonzero. The binary distinction between the two constant settings demands sum of twice the block coherences at least $v$. Data processing and the exponential test therefore give
$$
 I(X:Y)\ \ge\ tv-\log\bigl(1+\lambda_t(q)\bigr).
 \tag{3}
$$
Reversing the path interchanges $q$ and $1-q$. Symmetry by itself does not rule out a pair of equally good unbalanced optima. We prove that $\lambda_t(q)$ is **strictly concave** on $0<q<1$. This is the main step.

## 2. One edge

For this section fix $t>0$ and abbreviate $g=g_t$. There is a positive integral representation
$$
 g(x,y)=\int_0^1 x^s y^{1-s} W(s)\,ds,\quad
 W(s)=t^2\sum_{k\ge0}
 \frac{[t^2s(1-s)]^k}{k!(k+1)!}. \tag{4}
$$
This is [Katsnelson, equations (6.6)–(6.7)](https://arxiv.org/pdf/1505.00084#page=12) with $\mu=2s-1$ and the power series of $I_1$. It also follows directly by expanding $\operatorname{Tr}\exp(\mathrm{diag}(\log x,\log y)+tD)$ for the exchange $D$. A closed path using $2k+2$ exchanges spends a fraction $s$ of its duration on the first state. The two starting states give simplex volumes $s^{k+1}(1-s)^k/((k+1)!k!)$ and $s^k(1-s)^{k+1}/(k!(k+1)!)$. Their sum gives (4). The zero-exchange term is the subtracted $x+y$.

The integral proves continuity at the axes and homogeneity. Its restriction to a fixed ratio is linear. It is strictly concave in other directions. Define
$$
 A=xg_x,\quad B=yg_y,\quad C=xyg_{xy},\qquad \theta=A/g .
$$
For the density proportional to the integrand, these have the interpretations
$$
 A+B=g,\quad \theta=\mathbb E S,\quad
 C=g\,\mathbb E[S(1-S)],\quad
 \frac{d\theta}{d\log(x/y)}=\operatorname{Var} S>0.
$$
For changes $dx,dy$ the Hessian quadratic form is $-C(dx/x-dy/y)^2$. We shall need
$$
 C\ \ge\ \tfrac23\,g\,\theta(1-\theta). \tag{5}
$$

### A variance bound used in (5)

The positive density in (4) is log-concave in $s$. To see this, put $F(z)=\sum z^k/(k!(k+1)!)$. Then $F'>0$ and $F'/F$ is the weighted mean of $1/(k+2)$ under those summands. Increasing $z>0$ decreases the mean, since its derivative with respect to $\log z$ is the covariance with $k$. This covariance is nonpositive by pairing two independent copies. Thus $\log F$ is concave and increasing, and $s(1-s)$ is concave. The remaining logarithmic tilt is linear.

For any positive log-concave density on $[0,1]$ with mean $\theta$, variance is bounded above by the variance of the **exponential density with the same mean**. Indeed choose density proportional to $\exp(2u s)$. Its mean increases continuously from zero to one as $u$ goes from $-\infty$ to $+\infty$ because its derivative is twice the variance. The log density ratio is concave, so the difference of densities has signs $-,+,-$ unless identical. Equal total mass and mean rule out only one crossing. If the crossings are $\alpha,\beta$, multiply the difference by $(s-\alpha)(s-\beta)$ and integrate. This proves the second-moment comparison directly.

For this exponential family
$$
 2\theta-1=\coth u-1/u,\qquad
 4\operatorname{Var} S=1/u^2-1/\sinh^2 u
$$
by differentiating the normalizer. Consequently $3\operatorname{Var} S\le\theta(1-\theta)$ is equivalent to
$$
 u\sinh u\cosh u+u^2-2\sinh^2 u\ge0 .
$$
The left side is even, vanishes with its first derivative at zero and has second derivative $4\sinh u\,(u\cosh u-\sinh u)\ge0$ for $u\ge0$. At zero the original density is uniform and the inequality is equality. This proves (5). We give this elementary comparison to specify the coefficient used below. We make no separate priority claim for the variance inequality.


## 3. Strict concavity after optimizing all the controlled populations

Fix $0<q<1$, write $r=1-q$, and let $\lambda=\lambda_t(q)$. The sum in (1) is continuous on a compact simplex. The maximum is positive. Every maximizer $p$ is interior. If some but not all entries vanish, put mass $\epsilon$ on an empty vertex next to an occupied one and scale the old law by $1-\epsilon$. The loss on old edges is $O(\epsilon)$ by homogeneity. By integrating over $1/3\le s\le 2/3$ in (4), the gain on the new edge is at least a positive constant times $\epsilon^{2/3}$ for small $\epsilon$. This also proves strict increase in the path length. On the interior the Hessian in $p$ is strictly negative on nonzero tangent directions by the edge Hessian and connectivity. Thus the maximizer is unique and depends smoothly on $q,t$ there, by the implicit function theorem on the simplex.

For edge $i$ evaluate the previous section at $x_i=q p_i,\ y_i=r p_{i+1}$. Use subscripts $i$ on the quantities $g,A,B,C,\theta$ and write $a_i=g_x,\ b_i=g_y$. Use $b_0=a_N=0$ and ignore missing endpoint terms. Stationarity and homogeneity give
$$
 q a_i+r b_{i-1}=\lambda,\qquad
 A_i+B_{i-1}=\lambda p_i . \tag{6}
$$
As the ratio $x/y$ increases, $a$ strictly decreases and $b$ strictly increases. Since $q a_1=\lambda$ and $b_1>0$, we have $a_2<a_1$ when edge 2 exists. Equation (6) then inductively gives decreasing $a_i$, increasing $b_i$ and increasing ratios $x_i/y_i$. In particular $\theta_i$ increases along the path.

Let $\bar\theta=\sum_i A_i/\lambda$. Define a cumulative sum for $1\le i<N$ by
$$
 U_i=(1-\bar\theta)\sum_{j\le i}A_j
       -\bar\theta\sum_{j<i}B_j .
$$
Two facts control its size:
$$
 0<U_i\le g_i\,\theta_i(1-\theta_i). \tag{7}
$$
For positivity, the sequence $a_j-b_{j-1}$ strictly decreases. Its $p$-weighted mean is
$D=\lambda(\bar\theta/q-(1-\bar\theta)/r)$ by (6). Direct substitution gives
$$
 U_i=qr\sum_{j\le i}p_j(a_j-b_{j-1}-D)>0 .
$$
For the upper bound, the sum of $g_j(\theta_j-\bar\theta)$ over any initial segment is nonpositive by monotonicity and zero total sum. Subtract the sums through $i-1$ and through $i$ separately in the definition of $U_i$. This yields
$$
 U_i\le\min\{(1-\bar\theta)A_i,\bar\theta B_i\}
 \le g_i\theta_i(1-\theta_i).
$$
The last inequality follows according as $\bar\theta\ge\theta_i$ or its reverse.

Vary $q$ at speed one together with the optimizing $p$. Write $d_i=p_i'/p_i$, $h=1/(qr)$ and $\Delta_i=d_i-d_{i+1}$. The second derivative of the optimum is
$$
 \lambda''(q)=
 -\sum_i C_i(h+\Delta_i)^2+2\sum_j p_j d_j(a_j-b_{j-1})
 =\sum_i \big[-C_i(h+\Delta_i)^2+2h U_i\Delta_i\big]. \tag{8}
$$
For the first equality the logarithmic changes of the two arguments of $g_i$ are $1/q+d_i$ and $-1/r+d_{i+1}$. The cross terms from differentiating $q p_i$ and $r p_i$ twice give the second sum. The terms with $p''$ cancel by (6) and normalization. For the second equality subtract $D$ inside the second sum, using $\sum p_i d_i=0$, then sum by parts.

Complete the square in each $\Delta_i$. By (5) and (7), $U_i\le3C_i/2$. Thus
$$
 -C_i(h+\Delta_i)^2+2h U_i\Delta_i
 \le h^2 U_i(U_i/C_i-2)
 \le -\tfrac12 h^2 U_i<0 .
$$
So $\lambda_t(q)$ is strictly concave. Its reflection symmetry fixes its only maximum at $q=1/2$. The unique controlled distribution there equals its path reversal.

## 4. Why the dual answer is attainable

Use the physical label registers and reserve meters of [the link construction](BYPASS.md#4-how-a-controlled-memory-approaches-the-information-bound). For the maximizing $p,q$ at a chosen $t$, let $\tau=\mathrm{diag}(p)\otimes\mathrm{diag}(q,1-q)$ on the label pair and the outside qubit. Let $D_N$ exchange the states $|i,0\rangle$ and $|i+1,1\rangle$ within each matched-energy block, vanishing on unmatched vectors. Set
$$
 \sigma=\frac{\exp(\log\tau+tD_N)}{\operatorname{Tr}\exp(\log\tau+tD_N)} .
$$
The denominator is exactly $\exp\Phi_N(t)$. This is a stationary state. The off-diagonals are real and positive in the paired blocks. Differentiating the trace by cyclicity shows that $\operatorname{Tr}(\sigma D_N)=\Phi_N'(t)$. Derivatives of the maximizing arguments vanish in this calculation because of normalization and stationarity of the objective.

For fixed positive $p$ the logarithm of the denominator is strictly convex in $t$. For completeness, the second derivative is
$\int_0^1\operatorname{Tr}\sigma^s H\sigma^{1-s} H\,ds$
where $H=D_N-\operatorname{Tr}(\sigma D_N)I$. It is positive by full rank and nonscalarity. This formula follows by differentiating the exponential under the trace, or termwise from its power series. Strict convexity of the optimized function follows by taking the interior optimizer at any strict convex combination and comparing its two endpoint values to the optima there. Also
$$
 0\le \Phi_N(t)\le\log\cosh t,\qquad
 \Phi_N(t)\ge\log((1+\cosh t)/2)
$$
by the [trace estimate](BYPASS.md#5a-the-lower-certificate) and the two-vertex trial law. Its right derivative at zero is zero and its derivative tends to one at infinity. Thus there is exactly one $t_*$ in (2).

At $t_*$ the state produces the required contrast and all four answer laws through the physical measurement of $D_N$ followed by a conditional reserve flip. Its information obeys
$$
 I_\sigma(X:Y)\le D(\sigma\Vert\tau)=t_*v-\Phi_N(t_*)\le I_\sigma(X:Y).
$$
The first inequality is the product-reference identity for relative entropy and the second follows from (3) and section 3. In particular equality forces $\tau$ to be the product of the actual marginals. This last fact can also be checked by differentiating the trace with respect to each marginal. To obtain strict improvement from $N$ to $N+1$, use the optimal $t_*>0$ for $N+1$ in the bound for $N$ and the strict simplex improvement proved in section 3.

There is a simple way to check a proposed numerical answer. At fixed $t,q=1/2$ the maximum over $p$ is no greater than the **largest component of the gradient** at any positive trial law, by concavity and homogeneity. This turns any such law into a lower bound on the price. The tilted state at a parameter tuned to the desired contrast gives the other direction.

## 5. Checks, scope and open points

[The numerical audit](verification/finite.py) optimizes by Newton's method. The Newton equation in relative probability coordinates is a weighted path Laplacian, solved by two cumulative sums. The script tests 75 integrals in (4), checks the optimized curvature against centered differences at 140 points and compares lower and upper costs for 66 combinations of $N$ and $v$. The largest numerical gap was below $2\times10^{-11}$ nats. For the smaller systems it also exponentiates the full matrix independently and verifies the marginals and achieved contrast. These are floating-point checks, without directed rounding.

[The scalar Lean proofs](ModularTime/FinitePrice.lean) establish the exponential certificate and the explicit universal bound (7) of [the preceding analysis](BYPASS.md#5a-the-lower-certificate) for lists of compressed blocks. [The path calculation](ModularTime/ShiftOptimum.lean) includes the normalized extremizer at the perfectly readable endpoint for the associated entropy difference. The reductions to physical blocks, the optimized concavity argument above and the differentiation of the quantum exponential are written arguments unless explicitly covered in [the proof guide](VERIFICATION.md).

The older graph and matrix results explain the form of the calculation. [Jevtic, Jennings and Rudolph](https://arxiv.org/abs/1112.3372) also optimize mutual information, on unitary orbits with prescribed spectrum. Here the spectrum can vary. The gap restriction, the correlations allowed at the handoff and the required answer table fix the problem. The possible contribution is the reduction of this operational problem to (1)–(2), including the strict concavity which prevents a biased qubit from improving the answer. Priority remains provisional. This solution leaves open the exact finite-size answer under separability and for a general outside Hamiltonian.

