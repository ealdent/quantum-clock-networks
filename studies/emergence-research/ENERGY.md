# Exact finite-grid energy calculation

Here is a way to compute the minimum energy in the [backward-clock problem](REVERSE.md) without optimizing over an infinite-dimensional Hamiltonian. It also gives a finite certificate for the optimum at a fixed energy shift. The extremal polynomial for that step has a close, explicit predecessor in [Carneiro and Gonçalves, Theorem 13](https://arxiv.org/pdf/1412.1050#page=21).

## 1. Which data enter

Let $N\ge1$, $h>0$, $R=2\pi/h$. Suppose one has determined $F_j=\mathbb E e^{ijhX}$ for $j=0,\ldots,N$ up to one linear phase. Set $F_{-j}=\bar F_j$. This determination follows from all exact complex triples with nonvanishing sampled amplitudes by elementary recursion, or from the [smaller design](TRIANGLES.md) under its conditions. Fixing the reference energy origin now costs no generality.

The backward clock with energy $Y\ge0$ must have the moments of $c-X$ modulo $R$ for some arbitrary real $c$. Write
$$
 v(x)=(1,e^{ihx},\ldots,e^{iNhx})^{\mathsf T},\qquad
 A=\mathbb E v(X)v(X)^*=(F_{j-k})_{j,k=0}^N.
$$
Then the minimum over backward laws is
$$
 \boxed{\min_{c\bmod R}\sum_{x\in Q_c}p_x[c-x]_R} .\tag{1}
$$
Here $[y]_R\in[0,R)$ and $Q_c$ is the following **finite weighted rule representing $A$**, including a prescribed point $c$ when $A$ is positive definite.

1. For singular $A$, take its unique circle law. There are at most $N$ atoms. In (1) it suffices to try each atom as $c$ since between them the function increases with slope one.
2. Otherwise put
   $$
   p_c=(v(c)^* A^{-1}v(c))^{-1}.
   $$
   Use this atom and the unique $N$-atom law of $A-p_c v(c)v(c)^*$. Its total weight is $1-p_c$.

One may also calculate the minimum mean energy for any **specified** complex amplitudes of a nonnegative generator, by taking their own moment matrix, prescribing the node zero and using the positive remainders directly. This gives an exact reduction even in noisy or zero-amplitude problems. Optimize over the positive semidefinite Toeplitz matrices with diagonal one that pass the selected tests, then use the zero-node rule on each. The outer optimization is generally nonlinear. In particular a noise tolerance does not permit simply perturbing the exact price by that amount. In every case a minimizing clock exists on at most $N+1$ levels. Indeed probability laws on the circle form a compact space, finite moment constraints with closed error bars are closed, and the nonnegative remainder is lower semicontinuous on the circle.

### Construction of the rule

For any positive semidefinite Toeplitz matrix of size $N+1$, choose Gram vectors $w_0,\ldots,w_N$ spanning its rank, with entries $\langle w_k,w_j\rangle$ in position $jk$ (inner product linear in the second slot). Translation $w_j\mapsto w_{j+1}$ for $j<N$ preserves inner products and extends to a unitary. Its spectral measure at $w_0$ represents the entries. If the rank is $r\le N$, the first $r$ vectors are independent. Indeed a first dependence earlier propagates by the unitary to all later vectors. Thus the translation is unique on the span. Alternatively a null vector supplies a polynomial vanishing at every possible atom, and a first dependence gives one of degree $r$. There must be at least $r$ distinct atoms by rank. Their weights are unique by Vandermonde inversion.

For full rank, conjugating by $A^{-1/2}$ shows the stated rank-one subtraction is positive semidefinite of rank $N$ and is maximal. It remains Toeplitz. The residual law cannot contain $c$, by maximality. Numerically one may use the zeros of $v(c)^*A^{-1}v(x)$ for the remaining nodes, since $A^{-1}v(c)$ is in the residual nullspace.

### Why these nodes minimize the energy

At fixed $c$ pass to angles $y=h[c-x]_R$. In the positive definite case the translated and reflected rule has one node zero and $N$ interior nodes $0<y_1<\cdots<y_N<2\pi$. Use the real trigonometric polynomial $P$ of degree at most $N$ satisfying
$$
 P(0)=0,\quad P(y_j)=y_j,\quad P'(y_j)=1 .
$$
Existence and uniqueness follow from dimension $2N+1$ and the count of zeros with multiplicities. A nonzero trigonometric polynomial of degree at most $N$ has at most $2N$ zeros in one period, by multiplication by $e^{iNy}$ and the ordinary polynomial root bound.

On $[0,2\pi)$ we have $P(y)\le y$, with equality exactly at the rule's nodes. To see this, $r(y)=y-P(y)$ has derivative of mean one, hence not identically zero. Its derivative vanishes at the $N$ interior nodes and at least once in each of the $N$ open intervals from the preceding node. All $2N$ zeros of the derivative are therefore simple and there are no others. On the last interval $r$ rises from zero to $2\pi$. Working backwards, consecutive interior contacts are minima and the intervening critical points maxima. The same applies to the interval starting at zero.

Every feasible law integrates $P$ to the same value. Its mean energy times $h$ is at least this value, and the rule achieves equality. Any minimizer must be supported at the contacts and at the cheapest nonnegative representative of each angle. The singular case has no freedom except for representatives. This proves (1) and the zero-node statement.

**Equivalent generating clock.** Take a diagonal Hamiltonian with entries $[c-x]_R$, and a unit vector with components $\sqrt{p_x}$. Every moment, and therefore every required pure-state overlap product, is realized. Nothing here asserts that the laboratory has that Hamiltonian available.

## 2. When the dates coalesce

Keep $N$ fixed as $h\downarrow0$. Assume $\mathbb E|X|^{2N}<\infty$ and at least $N$ distinct support points. Define $J_N$ as multiplication by $x$ compressed to polynomials of degree $<N$ in $L^2(\mu_X)$, and set $\lambda_N=\lambda_{\max}(J_N)$. In monomial coordinates this is a generalized eigenvalue using just the moments through $2N-1$,
$$
 \lambda_N=\max_{u\ne0}\frac{\sum_{i,j<N}u_i u_j\,\mathbb E X^{i+j+1}}
                                    {\sum_{i,j<N}u_i u_j\,\mathbb E X^{i+j}}.
$$
Use the price notation $M_{N,Nh}$ of [the general experiment](REVERSE.md). Then
$$
 \boxed{\lim_{h\downarrow0} M_{N,Nh}(0)=\lambda_N-\mathbb E X .} \tag{2}
$$
Replacing $X$ by $-X$ gives the minimum cost of imitating the *forward* motion with an arbitrary law. Its limit is $\mathbb E X-\lambda_{\min}(J_N)$. The sum of the two prices tends to the width of this finite compression. A common upper energy budget between the two prices can select one sign from the data. A pure clock with a reversing antiunitary still needs a shared complex convention in this experiment.

### Lower bound

Take a sequence of bounded-cost exact rivals. By [amplitude recovery](ModularTime/TriangleRecovery.lean), for small $h$ there is a principal shift $c_h\in[-\pi/h,\pi/h]$ giving equality of the first $N$ moments of the circle for $X$ and $Z_h=c_h-Y_h$. The first moment gives $|1-e^{ihc_h}|\le h(\mathbb E|X|+\mathbb E Y_h)$, hence the shifts are bounded. Along a subsequence the shifts converge to $c$ and $Y_h$ converge in law to $Y\ge0$, by tightness. Write $V_h(x)=(e^{ihx}-1)/(ih)$. Since $|V_h|^{2N}$ has degree $N$,
$$
 \mathbb E|V_h(Z_h)|^{2N}=\mathbb E |V_h(X)|^{2N}\le \mathbb E|X|^{2N}.
$$
The variables $V_h(Z_h)$ converge in distribution to $c-Y$ by local uniform convergence of $V_h$ to the identity and tightness. For each $j\le2N-1$ split $j=l+m$ with $l,m\le N$. The mixed power $V_h^l\bar V_h^m$ has frequencies in $[-N,N]$. Its expectations agree and pass to the limit by uniform integrability. Thus $c-Y$ and $X$ share moments through order $2N-1$. Testing $(c-x)q(x)^2$ for every real polynomial of degree $<N$ forces $c\ge\lambda_N$. Finally $\liminf\mathbb E Y_h\ge \mathbb E Y=c-\mathbb E X$.

### Exact upper bound, including the missing even moment

Using the ordinary $N$-node Gaussian rule alone need not give *exact* grid data. Put $a=h/2$, $z=\tan(ax)/a$, and push the measure $\cos^{2N}(ax)\,d\mu_X$ to the real $z$ axis, omitting poles. For $j\le2N$ its moment integrand away from poles is
$$
 (\sin(ax)/a)^j \cos^{2N-j}(ax).
$$
It converges to $x^j$ and is bounded by $|x|^j$, with the usual constant for $j=0$. Thus these moments converge. The Hankel matrix on degrees $<N$ is positive definite for small $h$. The Gaussian rule for the resulting finite measure has $N$ nodes $z_l$ and weights $w_l$, matches moments through $2N-1$, and has nonnegative shortfall $\Delta$ at order $2N$ by integrating the square of the monic node polynomial. Here $\Delta=O(1)$.

Undo the change of variable. Give $x_l=a^{-1}\arctan(a z_l)$ weight $w_l(1+a^2z_l^2)^N$. Put any original pole mass, plus $a^{2N}\Delta$, at $\pi/h$ on the energy circle. This reproduces every trigonometric polynomial of degree $\le N$. Indeed after the substitution and multiplication by $(1+a^2 z^2)^N$, such a polynomial is an ordinary polynomial of degree $\le2N$. Its leading coefficient is $a^{2N}$ times its value at the pole, by letting $z\to\infty$. This also proves normalization. The total pole mass is $O(h^{2N})$ by the moment bound.

The real nodes and weights converge to the ordinary Gaussian rule for $X$ by continuity of the positive definite moment matrices, simple eigenvalues and Vandermonde inversion. Reflect the circle rule about the largest ordinary $x_l$, using the cheapest representative of each resulting energy. Its pole contribution is $O(h^{2N-1})$. The remaining contribution tends to $\lambda_N-\mathbb E X$, proving (2). [A stronger noisy limit](ZOOM.md) shows exactly which rates of vanishing error preserve it.

## 3. What was known

* The prescribed-point quadrature and the optimal one-sided sawtooth polynomial have substantial prior art. In particular [Carneiro and Gonçalves, section 4.2 and Theorem 13(ii)](https://arxiv.org/pdf/1412.1050#page=21) cover arbitrary nontrivial probability weights in their terminology. Their odd periodic example is minus twice the centered sawtooth away from the discontinuity. The relevant majorant therefore gives a lower bound for the remainder, including its low value at the jump. The derivation above gives the finite moment version directly. Compare [Peherstorfer](https://arxiv.org/abs/1001.2451) and the quantum Krylov application of [Kirby et al.](https://arxiv.org/abs/2509.19195).
* For $N=1$ the data amount to a single fidelity. The optimum is the sharp arbitrary-fidelity Margolus–Levitin bound of [Hörnedal and Sönnerborn](https://arxiv.org/abs/2301.10063) and [Chau](https://arxiv.org/abs/2305.10101), with two occupied energies in the nontrivial case. No new speed limit is claimed in that case.
* [Lasserre](https://arxiv.org/abs/1011.0138) gives support bounds from moment matrices. [Blekherman et al.](https://arxiv.org/abs/1805.12047) study generalized eigenvalues for Gaussian quadrature, and [González-Vera, Perdomo-Pío and Stessin](https://www.sciencedirect.com/science/article/pii/S0022247X14005009) connect real and circular quadrature by a Cayley transform. The contribution proposed here is the application to a finite constrained **direction** experiment, especially the fixed-count limit with sharp errors, not these tools.

[Numerical checks](verification/reverse.py) test the rules and their dual polynomials. The exact calculation and limits here are written proofs.
