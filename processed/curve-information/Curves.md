# How much information fits on one quantum path?

Let $C(L)$ be the supremum of the Holevo information in nats over every separable output space, continuous path of states of length at most $L$, and Borel prior on that path. Length is the supremum of sums of successive Bures angles $\arccos\|\sqrt\rho\sqrt\sigma\|_1$. For pure signals this is the projective angle in radians. All priors, including discrete ones, are allowed. One can use a compact interval $[0,L]$ with speed at most one by taking arc length and extending constantly. Write $h$ for binary entropy with natural logarithms.

**What is solved.** The binary formula is exact at least through $1.2242689$ radians and false throughout $[1.44037,\infty)$. At every length we give a convergent finite optimization with a dimension-independent error. The precise transition, a closed form for unrestricted longer paths and the optimal large-length coefficient remain open.

## 1. The two-state regime and its failure

[The spectral proof](local/README.md) gives
$$
C(L)=h(\sin^2(L/2))\qquad (0\le L\le L_*\simeq1.22426894856).
$$
This extends the earlier $1/16$ sufficient interval by a factor of about 19.6 in length. The crucial new ingredient is the sharp bound on the sum of square roots of all but the largest eigenvalue. It costs actual path length to spread mass across new dimensions.

The [spectral entropy extension](Orders.md) shows that some nonempty interval of exact binary optimality exists precisely for Rényi orders above one half.

The [single-readout proof](readout/README.md) gives the different exact maximum
$$
A(L)=\log 2-h((1-\sin L)/2),\qquad 0\le L\le1.1852508.
$$
The same two pure endpoint states attain both optima in the common range. Measuring them in the optimal binary basis gives the symmetric classical channel in that proof. This gives a sharp distinction between information in the encoding and information in one readout without assuming smoothness, an input distribution or a Hilbert dimension.

Here is a rigorous upper limit on the binary regime for $C$. At $1.44037\le L\le\pi/2$ put $x=\cos L$, $c=\cos(L/2)$, $p=1393/10000$, $a=(1-p)/2$, $r=2705/10000$. Use probabilities $(a,p,a)$ and normalized Gram matrix
$$
M=\begin{pmatrix}1&c&r\\c&1&c\\r&c&1\end{pmatrix}.
$$
The path consists of two shortest arcs. The weighted Gram eigenvalues are $u=a(1-r)$ and
$$
\lambda_\pm=\tfrac12(s\pm\sqrt{s^2-4ap(r-x)}),\quad s=1-u.
$$
Indeed the antisymmetric direction decouples and the remaining block has diagonal $a(1+r),p$ with off-diagonal $\sqrt{2ap}c$. Thus the matrix is positive definite. At the left endpoint [check_curves.py](check_curves.py) proves that this entropy exceeds the best binary entropy by between $8.0$ and $8.1$ times $10^{-7}$ nats using rational intervals. It also checks the strict scalar comparison below.

As $x$ increases the ternary entropy has derivative
$$
-ap\frac{\log\lambda_+-\log\lambda_-}{\lambda_+-\lambda_-}
\le-\frac{2ap}{s}<-\frac{x}{1-x^2}\le-\operatorname{atanh}x,
$$
by the midpoint bound for the integral of $1/y$ and monotonicity of $x/(1-x^2)$. The last expression is the binary derivative. The gap therefore grows as $L$ increases. At $\pi/2$ the ternary code already beats one bit. It remains feasible at every larger budget, while two labels can never exceed one bit. In fact no two-dimensional output can reach that larger value.

This is a counterexample, without a claim of global ternary optimality. In particular the root of the *spectral relaxation* in the local proof and the observed crossover of any one three-state family need not be the same as the true change of optimal support.

## 2. Finite approximation at every length

Let $C_m(L)$ optimize over at most $m$ ordered signals. No more than $m$ output dimensions are needed. For any fixed positive prior $p$ and adjacent angle budgets $\theta_i\in[0,\pi/2]$ summing to at most $L$, apply [Theorem 1](Fidelity.md) on the path with $c_{i,i+1}=\cos\theta_i$. Optimize the resulting scalar Gram entropy over those priors and budgets. The outer optimization need not be convex. The maximum exists, equivalently by compactness over $m$ unit vectors in $\mathbb R^m$ with the appropriate constraints and the closed simplex. Join realizations by shortest arcs.

**Uniform error.** For $L/m\le L_*$,
$$
\boxed{0\le C(L)-C_m(L)\le h\big(\sin^2(L/(2m))\big).} \tag{5}
$$
The loss is $O((L/m)^2\log(m/L))$ as $L/m\to0$.

To prove it, split any ordered ensemble into $m$ equal-length cells. Let $J$ be the cell label. Independently sample a representative in each nonempty cell from its conditional prior, giving a random list $R$, independent of $J$. Emit the state for the representative indexed by $J$. The pair $(J,R)$ gives exactly the original Holevo information with output $B$. The chain rule and data processing give
$$
\begin{aligned}
\chi&=I(R:B)+I(J:B\mid R)\\
&\le I(R:B\mid J)+C_m(L)\\
&=\sum_j P(J=j)\chi_j+C_m(L).
\end{aligned}
$$
Indeed adjoining $J$ to $B$ can only increase the information about $R$ and $I(R:J)=0$. Each cell has budget $L/m$. One may do this entirely for finite ensembles and then approximate general ones by representatives, using lower semicontinuity as in the local proof. Importantly, selecting representatives preserves the total path budget. Replacing the conditional signals with their **averages** need not have that property.

The same sampling argument with single-readout information proves $0\le A(L)-A_m(L)\le A(L/m)$. For the position-limited optical curve it also applies, though the geometry there permits much smaller losses.

**A finite list of convex problems to any accuracy.** First choose $m$ by (5). Use a time-coordinate mesh on $[0,L]$ of width $\delta$ (only an arc coordinate), and prior probabilities in multiples of $1/M$. For every ordered string of at most $m$ grid points, and each grid prior, optimize the path program with adjacent caps equal to the grid differences clipped at $\pi/2$. Repeated points merge, and zero-weight points can be removed when the direct caps between retained points are recomputed. Let $D$ denote the best value. With $m\ge2$ and $e=\delta+m/M\le1-1/m$,
$$
D\le C(L)\le D+h(\sin^2(L/(2m)))+h(e)+e\log(m-1).
$$
For the last two errors, take a real $m$-dimensional optimizer for $C_m$, interpolate it at unit speed and round every label position down to the grid. The average state changes in trace distance by at most $\delta$. Rounding probabilities with total variation at most $m/M$ then gives the stated finite-dimensional entropy continuity bound [1]. Every grid code obeys the original budget. This supplies a constructive approximation theorem even though exhaustive search is costly. For a fixed graph [graph_solver.py](graph_solver.py) evaluates candidate primal and dual bounds numerically. It does not solve the outer search.

## 3. Existence and the large-length coefficient

Theorem 2 in [Sensors.md](Sensors.md) replaces any signal family by a real pure family of no greater speed, preserving or raising $\chi$ for the chosen prior. An optimum exists including the optimization over priors. For a maximizing sequence take a uniformly convergent subsequence of the scalar kernels and a weakly convergent subsequence of priors on $[0,L]$. To see spectral convergence with changing priors, the traces of each integer power $k\ge2$ are integrals of cyclic products of $k$ kernel entries and hence converge. The eigenvalue-weighted probability measures $\sum_j\lambda_j\delta_{\lambda_j}$ converge weakly by polynomial approximation. The uniform $O(j^{-3})$ spectral tail from [the path bound](local/README.md) gives uniform integrability of $-\log\lambda$ under these measures, so the entropies converge. The limiting kernel satisfies the same angle constraints. This also identifies $C(L)$ as a maximum over compact prior and kernel data.

Put $W(L)=e^{C(L)}$. Splitting an ensemble into two contiguous parts of budgets $a,b$ and maximizing $h(p)+pC(a)+(1-p)C(b)$ gives subadditivity $W(a+b)\le W(a)+W(b)$. Conversely, concatenating optimal codes in orthogonal output subspaces costs one extra $\pi/2$ arc and attains the same combined entropy, so $W(a+b+\pi/2)\ge W(a)+W(b)$. Hence
$$
\boxed{\displaystyle \kappa=\lim_{L\to\infty}W(L)/L
=\inf_{s>0}W(s)/s=\sup_{s>0}W(s)/(s+\pi/2).}
$$
For fixed $s$ use the ceiling of $L/s$ for the upper comparison and the floor of $L/(s+\pi/2)$ for the lower. The two limiting ratios coincide by evaluating the lower ratio along large $s$ approaching the upper limit, or by ordinary subadditivity. In particular $\kappa L\le W(L)\le\kappa(L+\pi/2)$, an additive bound at every length. The established estimate $C(L)\le\log(1+L)$ [2] gives $\kappa\le1$. For arbitrary paths this estimate follows first on a finite list by dominating every signal by $X=\rho_1+\sum_i(\rho_{i+1}-\rho_i)_+$, whose trace is at most $1+L$. Log monotonicity relative to $X/\mathrm{Tr}X$ and the relative entropy chain rule give the claim, with compression and finite approximations for the general case.

**A constructive lower bound beating orthogonal signaling.** For $\beta>0$ and $n$ labels use the real Gram matrix supplied by the cycle with uniform prior and Fourier eigenvalues
$$
w_k=\frac{\exp(\beta\cos(2\pi k/n))}{\sum_j\exp(\beta\cos(2\pi j/n))}.
$$
These are eigenvalues of the weighted Gram matrix. Each adjacent normalized overlap equals $c_n=\sum_k w_k\cos(2\pi k/n)>0$ by Fourier symmetry. Traverse $n-1$ equal arcs, leaving the loop open. The entropy is the log denominator minus $\beta c_n$. By Riemann sums,
$$
\kappa\ \ge\ \frac{I_0(\beta)\exp(-\beta c)}{\arccos c},\quad
c=I_1(\beta)/I_0(\beta),\quad
I_j(\beta)=\frac1{2\pi}\int_0^{2\pi}e^{\beta\cos u}\cos(ju)\,du.
$$
The script certifies $\kappa>0.73119$ at $\beta=2039/2000$. Orthogonal signaling gives $2/\pi\simeq0.63662$. Even the sharp uniform-arc asymptote $\sqrt{e/(2\pi)}\simeq0.65774$ from [Sensors.md](Sensors.md) is strictly worse when exponentiated and divided by length. Thus optimizing the prior changes the leading coefficient of $W$ even on very long paths. This does not establish optimality of the cycle construction for a free prior.

## Sources and verification

1. Audenaert, [A sharp continuity estimate for the von Neumann entropy](https://arxiv.org/abs/quant-ph/0610146).
2. Górecki et al., [Mutual information bounded by Fisher information](https://doi.org/10.1103/PhysRevResearch.7.L022013), Theorem 3.

The finite compression, existence, large-length limit and code construction are analytic arguments. [check_curves.py](check_curves.py) uses exact rational inequalities for the finite counterexample and asymptotic coefficient. The Lean checks for short-curve and readout results are described in their respective notes.
