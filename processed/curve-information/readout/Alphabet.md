# The number of real coherent amplitudes needed near capacity

Fix any peak mean photon number $t>0$ and the real coherent-state model in [Optics.md](../Optics.md). All logarithms are natural and information is in nats. Let $C$ maximize the Holevo information over all priors on $I=[-\sqrt t,\sqrt t]$ and let $A_N$ maximize it over priors with at most $N$ atoms, with **both locations and probabilities free**. In particular, $A_3$ here need not equal the value denoted $C_3$ for the prescribed triple in the small-energy calculation.

**Theorem.** For every fixed $t>0$,
$$
\boxed{\log\log\frac{1}{C-A_N}=N\log N+O_t(N)\qquad(N\to\infty).}
$$
The gap is strictly positive for every finite $N$. Equivalently, for an additive error $\epsilon\downarrow0$ the minimum alphabet size satisfies
$$
N_\epsilon\sim\frac{\log\log(1/\epsilon)}{\log\log\log(1/\epsilon)}.
$$
This asymptotic need not be numerically accurate at ordinary error targets. The result concerns the alphabet size, allowing unlimited precision in amplitudes and probabilities and unrestricted joint decoding. It gives existence, not an efficient algorithm for finding a code. The proof uses two observations. The missing direction in a finite alphabet is visible in its first $N+1$ photon levels. In the reverse direction the logarithmic cost of the optimal state, truncated at a very large value, gives an analytic function with almost stationary values at nearly all amplitudes used.

## 1. No finite alphabet can do better than this scale

Write $a=\sqrt t$. Compactness and entropy continuity give an optimal $N$-point average $\sigma$, repeating amplitudes if necessary. For its amplitudes $x_1,\ldots,x_N$ take the monic polynomial
$$
P(z)=\prod_{i=1}^N(z-x_i)=\sum_{k=0}^N p_k z^k.
$$
The vector $v=\sum_{k=0}^N p_k\sqrt{k!}\,|k\rangle$ has norm at most $\sqrt{N!}(1+a)^N$ and is orthogonal to every signal used, since $\langle v,\psi(x)\rangle=e^{-x^2/2}P(x)$. The $N$th forward difference of $P$ on the uniform grid of step $2a/N$ starting at $-a$ is $N!(2a/N)^N$. The absolute binomial coefficients sum to $2^N$, so some grid point $x$ has
$|P(x)|\ge N!(a/N)^N\ge(a/e)^N$.
The signal $\psi(x)$ has probability $r$ outside the support of $\sigma$ satisfying
$$
r\ge r_N:=\frac{e^{-t}}{N!}\left(\frac{a}{e(1+a)}\right)^{2N}.
$$

Give this additional signal weight $s\in(0,1)$. The entropy of the new average equals $(1-s)A_N$ plus the binary Holevo information of the pair $\sigma,P_{\psi(x)}$ with weights $1-s,s$. Testing whether the state lies outside the old support gives the mutual information
$$
h(sr)-s h(r)\ge sr\log(1/s).
$$
The inequality is concavity of $-(1-z)\log(1-z)$ between zero and $r$. The Holevo bound makes this a lower bound on the binary contribution. Choosing $s=\exp(-1-A_N/r)$ yields
$$
C-A_N\ge r\exp(-1-A_N/r)\ge r_N\exp(-1-C/r_N).
$$
Consequently $\log\log(1/(C-A_N))\le N\log N+O_t(N)$ once the gap is small. This direction does not use asymptotic perturbation of the smallest eigenvalue of $\sigma$.

## 2. A bounded analytic cost with tiny mean deficit

Let $\mu$ be the continuum optimizer and $\rho$ its average. We use only [Section 1 of the support proof](OpticalSupport.md), independent of the potential-theory argument. In particular $\rho$ has no kernel, $T=\operatorname{Tr}\sqrt\rho<\infty$ by the factorial eigenvalue tail, and
$$
D(x)=\langle\psi(x),(-\log\rho)\psi(x)\rangle\le C\quad(x\in I),
\qquad\int D\,d\mu=C.
$$
Also $D(y)\ge\operatorname{dist}(y,I)^2$ on the real line by Jensen's inequality. Choose a fixed real $y>a$ with $D(y)>C+2$.

For $q>1$ clip the positive operator $-\log\rho$ at height $q$ by spectral calculus to obtain $K_q$. With the inner product linear in its second argument define the entire function
$$
F_q(z)=C-\langle\psi(\bar z),K_q\psi(z)\rangle,
\qquad
\psi(z)=e^{-z^2/2}\sum_{k\ge0}\frac{z^k}{\sqrt{k!}}|k\rangle .
$$
The vector power series converges in norm on compact sets. Thus
$$
|F_q(z)|\le C+q e^{2|z|^2},\qquad F_q(x)\ge0\ (x\in I),\qquad F_q(y)<-1
$$
for all sufficiently large $q$, the last fact by monotone convergence. For the eigenvalues $\lambda_j$ of $\rho$,
$$
\int F_q\,d\mu=\sum_j\lambda_j(-\log\lambda_j-q)_+
\le T e^{-q/2}.
$$
Indeed $u e^{-u/2}\le2/e<1$ for $u\ge0$. The compact good set $E_q=\{x\in I:F_q(x)\le e^{-q/4}\}$ therefore has measure at least $1-T e^{-q/4}$.

## 3. Packing the good amplitudes

For an integer $n\to\infty$ choose
$$
q=q_n=\exp(n\log n-Bn),\qquad d=d_n=\exp[-q/(100n)]
$$
where $B$ is a sufficiently large fixed constant depending on $t,y$. The set $E_q$ at distance at least $d$ from the two endpoints cannot contain $n$ points with pairwise distances at least $d$.

To prove this claim, suppose such points $z_i$ exist. The second derivative on $I$ satisfies $|F_q''|\le M_t q$ by Cauchy's estimate on disks of radius one. Nonnegativity at $z_i\pm h$ with $h=e^{-q/8}<d$, and Taylor's formula, give
$$
|F_q'(z_i)|\le F_q(z_i)/h+M_t qh/2\le e^{-q/10}
$$
for large $n$. The derivative is important. It allows **double** interpolation at every interior node.

Put $P(z)=\prod_{i=1}^n(z-z_i)$ and $L_i(z)=\prod_{j\ne i}(z-z_j)/(z_i-z_j)$. Let $M>1$ exceed $|y|+a+1$. At $y$, $|L_i(y)|\le(M/d)^{n-1}$ and $|L_i'(z_i)|\le(n-1)/d$. The Hermite interpolation polynomial of degree at most $2n-1$ has value
$$
H(y)=\sum_{i=1}^n L_i(y)^2
\left[(1-2(y-z_i)L_i'(z_i))F_q(z_i)+(y-z_i)F_q'(z_i)\right].
$$
Therefore $|H(y)|\le n(M/d)^{2n-2}(1+2Mn/d+M)e^{-q/10}=o(1)$ by the choice of $d$. The usual interpolation remainder, obtained by residues at $y$ and the double nodes, is
$$
F_q(y)-H(y)=\frac{1}{2\pi i}\int_{|z|=R}
\frac{F_q(z)}{z-y}\frac{P(y)^2}{P(z)^2}\,dz.
$$
Set $R=\sqrt n>2M$. The absolute value of the right side is bounded by
$$
2(C+q e^{2n})\left(\frac{M}{\sqrt n-a}\right)^{2n}
\le\exp\big(\log q-n\log n+O_t(n)\big)=o(1)
$$
by taking $B$ large enough. For example the weaker substitution $\sqrt n-a\ge\sqrt n/2$ permits $B=4+2\log(2M)$. This contradicts $F_q(y)<-1$.

A maximal separated set among the allowed interior good points thus has at most $n-1$ elements. Including both endpoints gives **at most $n+1$ amplitudes** within distance $d$ of all $E_q$. This is a quantitative concentration statement about the exact continuum optimizer, independent of subsequent entropy estimates.

## 4. A finite code and its error

Move each good amplitude to a nearest selected point, assigning all exceptional mass to either endpoint. The resulting average $\sigma_n$ satisfies
$$
\|\rho-\sigma_n\|_1\le 2d+2T e^{-q/4}\le 3d
$$
for large $n$, since pure coherent projectors at separation $h$ have trace-norm difference $2\sqrt{1-e^{-h^2}}\le2|h|$.

For clarity, both spectra have the uniform tail estimate from [OpticalSupport.md](OpticalSupport.md), so their $j$th ordered eigenvalues are bounded by $K_t 2^{-j}$ for some fixed $K_t$. Each eigenvalue changes by at most the operator norm, hence by at most $3d$. The scalar entropy summand $-p\log p$ is $1/2$-Hölder on $[0,1]$ since its derivative is bounded by a constant times $p^{-1/2}$. Keeping the first $m=\lceil 2\log_2(1/d)\rceil$ eigenvalues and bounding the remaining entropy by the square-root tail gives
$$
0<C-A_{n+1}\le C-S(\sigma_n)=O_t(m\sqrt d+2^{-m/2})\le d^{1/3}
$$
for large $n$. Thus $\log\log(1/(C-A_{n+1}))\ge\log q-\log(300n)=n\log n-O_t(n)$, completing the proof. Monotonicity and inversion of $N\log N$ give the alphabet-size equivalent.

## 5. Consequences for the input distribution

Every fixed set $\{x\in I:D(x)=C,\ \langle\psi(x),\rho^{-1/2}\psi(x)\rangle\le m\}$ is covered by the $n+1$ intervals of radius $d_n$ above for all sufficiently large $n$ depending on $m$. Indeed at such a point $F_q(x)\le m e^{-q/2}$. The union over positive integers $m$ has full measure because the integrated second quantity equals $T$. Taking closures of the pieces preserves finite covers by closed intervals. Since
$\log\log(1/d_n)=n\log n-O_t(n)$,
each piece has covering number
$$
O_t\left(\frac{\log\log(1/d)}{\log\log\log(1/d)}\right)
$$
as $d\downarrow0$, by taking consecutive radii. Thus the prior is carried by a countable union of compact sets of upper box dimension zero. This strengthens the dimension conclusion in [OpticalSupport.md](OpticalSupport.md) in this model. It still does not force countable support. The full topological support can be larger than any particular full-measure carrier.

## Verification boundary

This is a proposed independent analytic theorem. The quantitative proof uses no asymptotic expansion in $t$. [Alphabet.lean](Alphabet.lean) verifies the rare-event binary information inequality, the optimized lower comparison, the scalar clipping bound and its finite spectral sum. Its five axiom audits use only standard Lean foundations. The optical and operator reductions, passage to infinite sums, Hermite interpolation, spectral estimates and resulting limits are written proofs. The result needs independent mathematical review. No priority claim is made.
