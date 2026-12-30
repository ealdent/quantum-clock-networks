# A finite version with an intrinsic ground state

[One comparison on two copies](COMPARISON.md) uses a continuous half-line and a distinguished atom. Here is a sequence of finite comparisons which recover a circle internally and converge on every bounded interval to those line readings, planes and transition probabilities. The order of limits matters. No finite member gives a nonrepeating clock.

[Ground estimation under noise](ESTIMATOR.md) · [Unknown spacing](DYNAMICS.md#11-finite-clocks-with-unknown-scale) · [Calibration limits and size](SIZE.md)

## Exact finite construction

Choose an integer $N\ge3$ and $0<h<1$. Use the weighted space of functions on $\{0,\ldots,N\}$ with weights $\mu_0=1$, $\mu_j=h$ for $j>0$. On two copies take the projection $R$ onto functions of $j+k$. Its normalized vectors for each total $s$ have coefficients $\sqrt{\mu_j\mu_k/\nu_s}$ on $j+k=s$ in the orthonormal basis, where
$$
 \nu_0=1,\quad \nu_s=h(2+(s-1)h)\ (1\le s\le N),\quad
 \nu_s=h^2(2N+1-s)\ (N<s\le2N).
$$
The rank is $2N+1$. Supply only $R$ and the identification of the two factors. The coordinates and the weights are part of the verification model.

1. The passing product rays in the **function** coordinates are exactly $(1,z,\dots,z^N)$, $z\in\mathbb C$, and the last basis ray. Indeed comparison with the pair $(0,j+1)$ gives the geometric recursion. If the first entry is zero, compare $(j,j)$ with $(j-1,j+1)$ successively. [Lean classification](ModularTime/FiniteCopies.lean).
2. At a finite $z$, the linear test (1) of [the continuum note](COMPARISON.md) gives exactly the span of $z^j$ and $j z^{j-1}$, taking the derivative of the constant to be zero. [Lean proof](ModularTime/FiniteVariation.lean). Reverse the indices for the other chart. In particular at both endpoints this dimension is two. Picking the exceptional tangent dimension from the continuous example would fail here.
3. The top eigenvector of the partial trace $\operatorname{Tr}_2 R$ is uniquely the first ray $g$. Here is a proof from the actual weights. Tracing the second coordinate kills all off-diagonal entries. Write $a_k=1/(2+kh)$. The eigenvalues are
   $$
   \lambda_0=1+\sum_{k=0}^{N-1}a_k,\quad
   \lambda_{j+1}=a_j+h\sum_{k=j+1}^{N-1}a_k+
                 \sum_{k=0}^j\frac1{N-j+k}\quad (0\le j<N).
   $$
   The last sum is at most $H_{j+1}=\sum_{k=1}^{j+1}1/k$, strictly less if $j<N-1$. Meanwhile $1+\sum_{k=0}^{j-1}a_k\ge H_{j+1}$ with strictness for $j\ge2$. The remaining part is multiplied by $h<1$. Hence $\lambda_0$ is strictly greatest. [Lean inequality](ModularTime/FiniteAnchor.lean). Its value decreases strictly as $h$ increases, so $h$ too is recoverable. For $h=1$ the endpoints can be exchanged and for $N=2$ their eigenvalues tie.
4. Normalize a passing ray by setting its coefficient at a fixed unit $g$ to one. Equal Born weights on $g$ and its complement fix $|z|=r$ by $h\sum_{j=1}^N r^{2j}=1$. The unique solution is positive by strict increase from zero to infinity. The tangent test at $g$ identifies the **first excited line** as the orthogonal complement of $g$ in $S_g$. The complex ratio of the projections of two normalized passing vectors onto this same line gives their parameter ratio $z'/z$. It is independent of representatives once $g$ is fixed, and independent of the phase of $g$. Thus the angular displacement, modulo a turn, is determined. All rotations occur and are implemented by the diagonal powers of one phase. These are all the simultaneous projective unitary symmetries since fixing $g$ and the first excited phase makes the action on every passing ray known, and any $N+1$ distinct circle vectors span by Vandermonde. An antiunitary can also reflect the circle.
5. Use $z=r e^{-i\delta t}$ with any choice of positive unit $\delta$. Then the tangent plane is spanned by $f_t$ and $H f_t$ with $H_{jj}=j\delta$. The two moment matrices at the end of [section 7](COMPARISON.md#7-how-special-is-this-example) apply with $m_k=h\sum_{j=1}^N(j\delta)^k r^{2j}$. The strict moment inequality again gives change. This local comparison can be continued around repeated turns. The instantaneous readings record no count of them.

## Limit on bounded intervals

Choose $\delta\downarrow0$, $N\delta\to\infty$, and set
$$
 h=\left(\sum_{j=1}^N e^{-j\delta}\right)^{-1}=\frac{e^\delta-1}{1-e^{-N\delta}},\qquad
 r=e^{-\delta/2}.
$$
For all sufficiently large members $h<1$. This choice makes the time unit $\delta=-2\log r$ recoverable from the finite data and matches the continuum convention. Riemann sums give, for every fixed integer $k\ge0$,
$$
 h\sum_{j=1}^N(j\delta)^k e^{-(1+it)j\delta}\ \longrightarrow\ \frac{k!}{(1+it)^{k+1}} .
$$
The convergence is uniform on any compact interval of $t$. To see this, $h/\delta\to1$. The tail is bounded by the integral of an eventually decreasing polynomial times $e^{-x}$, uniformly in $t$. On bounded $x$ the integrands are uniformly continuous jointly in $x,t$. The limiting Gram is positive definite. Matrix inversion, orthonormalization and the finite-dimensional exponential therefore give convergence of the compressed evolution, the transfer matrices, the single-reading Born probability and the limiting repeated-projection signal. This is convergence of these quantities. There is no claim of global convergence on all real times, or operator-norm convergence of projections on different spaces. For fixed $N$, every time $2\pi/\delta$ apart is aliased.

## Numerical check

[comparison.py](verification/comparison.py) constructs the full two-copy projectors at 20 choices with $3\le N\le13$, takes actual partial traces and null spaces, and checks the plane and the three-state exception in [CHOICE](CHOICE.md). The minimum ground gap across those samples was $0.0011148272$. Radial sums for the larger approximants and direct continuum integration gave the following at $\Delta=3\pi/(2\sqrt{19})$. The signal is conditional on the first yes.

| $N$ | Spacing | First yes | Signal | Transfer error, Frobenius norm |
|---:|---:|---:|---:|---:|
| 16 | 0.25 | 0.72323 | 0.10264 | 0.28759 |
| 128 | 0.0625 | 0.67556 | 0.15471 | 0.00791 |
| 4,096 | 0.00390625 | 0.66710 | 0.15829 | 0.000485 |
| 458,752 | 0.000061035 | 0.66667 | 0.15790 | 0.00000754 |
| Continuum | limit | 2/3 | 3/19 | 0 |

For the continuum the check integrates the matrix elements numerically before exponentiating, independently of the rational formula. At that same date, with 16, 256, and 65,536 projection steps the probabilities of succeeding and reaching the initially absent direction were 0.138986, 0.156620 and 0.157890. The last probability of succeeding irrespective of direction was 0.999992. These are numerical checks of the model. No laboratory data enter them.

The geometric sequence and its tangent are the usual rational normal curve and derivative in weighted coordinates. The proposed result uses that standard geometry to get the distinguished ground, displacement, law and continuum limit from a single finite comparison. See [the literature discussion](COMPARISON.md#9-what-was-known).

