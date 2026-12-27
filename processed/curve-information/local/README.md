# How far must a quantum path travel to carry a given spectrum?

**The main consequence.** Among all signals on one path of Bures length $L$, with arbitrary prior and no dimension bound, two equiprobable pure states achieve the largest possible Holevo information whenever

$$
0\le L\le L_* = 2\arctan \sqrt{a_*}\simeq 1.22426894856.
$$

Here $a_*$ is the unique zero in $(0,1)$ of

$$
\frac{2+a}{a}\log\frac{1+a}{1+a/2} - \frac{\log a}{1+a}-2\log 2=0.
$$

The answer in nats is $h(\sin^2(L/2))$, with $h(p)=-p\log p-(1-p)\log(1-p)$. This sufficient interval comes from an exact optimization over a **larger set of spectra**. Its endpoint need not be the true transition. The proof uses the singular values of a matrix of signal amplitudes. It requires no dimension-dependent entropy continuity bound. A second consequence is an exact solution for Rényi orders $\alpha\ge 2$ on the entire interval through $\pi/2$ for pure-state averages.

## 1. A spectral inequality from central projection

Take pure signals on a rectifiable path of rays of length at most $L$. Distance is $\arccos |\langle x,y\rangle|$ for unit representatives. Let $\lambda_1\ge\lambda_2\ge\dots$ be the eigenvalues of the prior average of their projectors. For $L<\pi$,

$$
\boxed{\quad \sum_{j\ge 2}\sqrt{\lambda_j}\le \sqrt{\lambda_1}\tan(L/2). \quad} \tag{A}
$$

Equivalently, any path visiting a pure-state decomposition of a given density operator must have length at least $2\arctan(\sum_{j\ge2}\sqrt{\lambda_j/\lambda_1})$. Interpret an infinite sum as a bound of $\pi$. The estimate is exact for every rank-two density operator. Use the two states $\sqrt{\lambda_1}e_1\pm\sqrt{\lambda_2}e_2$ with equal weights, in an eigenbasis. This also gives an exact minimum for rank-one measurements that prepare ensembles on the other half of a pure bipartite state of Schmidt rank two, since the two superpositions arise by measuring in the balanced sum and difference basis on the first half. Length here is the cost of *visiting the possible output rays*, with any ordering allowed.

**Finite proof.** Use the arc-length coordinate, extending by a constant if needed. Insert both endpoints and the midpoint as zero-weight knots when absent. Sort the knots $t_i$, $0=t_0<\dots<t_n=L$, merging coincidences. Handle $L=0$ separately. Choose the phases of their unit representatives $x_i$ consecutively so that each adjacent complex inner product is nonnegative real. On the real unit sphere with inner product $x\cdot y=\operatorname{Re}\langle x,y\rangle$, adjacent spherical distances are now at most $t_{i+1}-t_i$. Let $h$ be the midpoint vector and write

$$
a=L/2,\qquad v_i=t_i-a,\qquad
s_i=h\cdot x_i\ge \cos v_i>0,\qquad y_i=x_i/s_i.
$$

The inequality is the spherical triangle inequality along either half of the chain. For consecutive vectors $x,x'$ write $s,s'$ for the two projections and $c=x\cdot x'$. Positivity of the real Gram determinant of $h,x,x'$ gives

$$
s^2+(s')^2-2ss'c\le 1-c^2.
$$

Each coordinate increment is at most $a<\pi/2$ because the midpoint was inserted. Hence

$$
\|y_{i+1}-y_i\|\le \frac{\sin(v_{i+1}-v_i)}{s_i s_{i+1}}
\le \tan v_{i+1}-\tan v_i.
$$

This telescopes. It is the key geometric step.

For prior masses $p_i$, form the complex column operator $X_i=\sqrt{p_i}x_i=q_i y_i$, with $q_i=\sqrt{p_i}s_i$ and $Q=\|q\|_2$. Then $Q^2\le \langle h,XX^*h\rangle\le \lambda_1$. Subtract the rank-one operator with columns $q_i(y_0+y_n)/2$. The residual is a sum of rank-one operators, one per increment $y_{k+1}-y_k$, each multiplied by a row with entries $q_i/2$ for $i>k$ and $-q_i/2$ otherwise. By the trace norm triangle inequality this costs at most $Q\tan a$. The singular values of $X$ are $\sqrt{\lambda_j}$, and the best rank-one error in trace norm is their sum after the first. This proves (A).

For a direct dual proof let $X=U|X|$ be a polar decomposition and let $P$ project orthogonally off $q$. The contraction $W=UP$ kills $q$. Its real trace pairing with $X$ is
$\mathrm{Tr}|X|-\langle q,|X|q\rangle/Q^2\ge\sum_{j\ge 2}\sqrt{\lambda_j}$.
The prefix vector $\sum_{i\le k}q_i W e_i$ has norm at most $Q/2$ by flipping the signs on the complementary suffix, using $Wq=0$. Summation by parts and the telescoping estimate bound this pairing by $Q\tan a$. This proof uses only real coefficients in the contraction test, even on a complex signal space.

**Infinite rank and arbitrary priors.** On a separable Hilbert space approximate the prior by finite support on a fine partition in arc length. Uniform continuity in trace norm of the projectors gives trace-norm convergence of the averages and convergence of every fixed eigenvalue. Pass (A) first for each finite partial sum and then to the supremum. The same reasoning passes the grouped bounds below.

### Several segments and longer curves

For every positive integer $m$,

$$
\boxed{\quad
\sum_{j>m}\sqrt{\lambda_j}\le \frac{L}{2\sqrt m},
\qquad
\sum_{j>m}\sqrt{\lambda_j}\le
\sqrt{m\sum_{j\le m}\lambda_j}\,\tan\frac{L}{2m}
\quad (L<m\pi\text{ for the second bound}).\quad} \tag{B}
$$

Partition the arc into $m$ equal cells. Keep all original probabilities unnormalized on each cell. Apply the rank-one construction to each cell, giving a combined rank at most $m$. For the first bound, use the original phase-aligned vectors without central projection and weights $\sqrt{p_i}$. The sum of chords per cell is at most $L/m$. The sum of square roots of cell masses is at most $\sqrt m$. For the other bound, the sum of the squared $Q$ values is bounded by the trace retained by projecting onto the span of all $m$ midpoint rays. That trace is at most $\sum_{j\le m}\lambda_j$. Cauchy–Schwarz gives the result. Independent phase choices by cell do not change the averaged state.

For instance, by using $m=\lfloor j/3\rfloor$ in the first bound and monotonicity,

$$
\lambda_j \le \frac{L^2}{4m(j-m)^2}
=\left(\frac{27}{16}+o(1)\right)\frac{L^2}{j^3}.
$$

## 2. The entropy step

Suppose $0<L<\pi/2$ and the spectrum has more than one nonzero entry. Define

$$
r=\sum_{j\ge2}\sqrt{\lambda_j/\lambda_1},\qquad
a=r^2\le\tan^2(L/2),\qquad b_i=\sqrt{\lambda_{i+1}/\lambda_1}/r.
$$

Here and below $a$ denotes a squared ratio, separate from the angle in Section 1. Then $\sum b_i=1$. The spectrum is $(1,a b_1^2,a b_2^2,\dots)$ normalized by $Z=1+a t$, where $t=\sum b_i^2$. Write $u=-\sum b_i^2\log b_i$. Its entropy is

$$
H=\frac{Z\log Z-a t\log a + 2 a u}{Z}. \tag{C}
$$

Two distribution inequalities suffice,

$$
u\le (1-t)\log 2,\qquad u\le -t\log t. \tag{D}
$$

For the first let $F(x)=-x\log x/(1-x)$ with its continuous endpoint values. It is increasing and concave on $[0,1]$, because
$F(x)=\int_0^1 x/(s+(1-s)x)\,ds$ for $x>0$ and each integrand is increasing and concave. Thus $F(b_i)+F(b_j)\le 2\log 2$ for $i\ne j$. Multiply by $b_i b_j$ and sum over unordered pairs. The second inequality follows by concavity of $-x\log x$ under weights $b_i$.

Let $H_k(a)$ be the entropy of $(1,a/k^2,\dots,a/k^2)$ normalized, with $k$ equal entries after the first. Then, for $0<a\le 1/2$,

$$
H\le \max\{H_1(a), H_2(a)\}. \tag{E}
$$

Indeed when $1/2\le t\le1$, use the first bound (D). The numerator of the resulting bound (C) is convex in $t$ and the denominator is positive affine. Its ratio cannot exceed the larger endpoint ratio. For $0<t\le1/2$, use the second bound (D). The derivative of the resulting upper bound is
$a[\log(1/(at^2))-1-at]/(1+at)^2>0$, so the maximum is at $1/2$.

The difference $H_1(a)-H_2(a)$ is $a/(2+a)$ times the equation defining $a_*$ above. Its bracket is strictly decreasing for $0<a<1$. The first term is $\log(1+z)/z$ at $z=a/(2+a)$, and the second is $-\log a/(1+a)$. The bracket is positive at $0.49$ and negative at $0.5$. Thus for $L\le L_*$ the right side of (E) is $H_1(a)$, which increases with $a$ up to one. Substituting $\tan^2(L/2)$ proves the bound. Equiprobable endpoints of a geodesic realize it, since their average has eigenvalues $\cos^2(L/2),\sin^2(L/2)$. Infinite spectra follow from (D) directly or by lower semicontinuity on finite path approximations.

**Mixed signals.** For any finite ordered list with adjacent Bures angles of sum at most $L$, match successive purifications one pair at a time by the purification characterization of root fidelity. There is no loop consistency constraint on a path. Equivalently, in finite dimension use matrix amplitudes $\sqrt{\rho_i}U_i$ and successive relative unitaries from polar decompositions. The Holevo quantity cannot increase on discarding the purifying system. A common finite-rank compression channel with an orthogonal overflow flag treats infinite-dimensional signals by fidelity monotonicity and lower semicontinuity of relative entropy. For arbitrary priors, approximate the path by finite representatives in arc length. States and averages converge in trace norm, so Fatou's lemma applied to $D(\rho_x\Vert\bar\rho)$ gives the upper bound. This avoids any subtraction of infinite entropies. The pure spectral inequalities apply to the chosen lift. A constant mixed signal may itself have an arbitrarily spread spectrum.

### What the relaxation gives beyond the crossing

For $R=\tan(L/2)>0$, $L<\pi$, the entropy maximum under the constraint $\sum_{j\ge2}\sqrt{\lambda_j/\lambda_1}\le R$ alone is

$$
\max_{k\in\mathbb N,\ k\ge R}
\left[\log(1+R^2/k)+\frac{R^2}{k+R^2}\log(k^2/R^2)\right]. \tag{F}
$$

This is a relaxation of the curve problem. To prove it, first fix a finite number of tail coordinates $x_i=\sqrt{\lambda_{i+1}/\lambda_1}\in[0,1]$. Write $Z=1+\sum x_i^2$ and $C=-\sum x_i^2\log x_i/Z$. At a maximum any positive entry equal to one in the presence of a strictly intermediate entry could be decreased to improve entropy, since $\partial_i H=-4 x_i(\log x_i+C)/Z$. If all positive entries equal one and there is still room in the budget, the entropy is bounded by taking more coordinates. Indeed $H_k(R^2)$ at $k=\lceil R\rceil$ exceeds or equals $\log(1+\lfloor R\rfloor)$ when $R$ is an integer or when $\lfloor R\rfloor=0$. Otherwise put $j=\lfloor R\rfloor\ge1$. For fixed $k=j+1$, $H_k(R^2)$ increases in $R$ for $R\le k$. At $R=j$ its value exceeds $H_j(j^2)=\log(1+j)$, since the derivative in the real variable $k$ is positive on $[j,j+1]$ by $\log((1+1/j)^2)<1+j^2/(j+1)$.

For any two strictly intermediate unequal entries $x>y$ vary $x$ upward and $y$ downward at unit rate. The derivative is $-4(x-y)(D+C)/Z$ for $D=(x\log x-y\log y)/(x-y)$. At a stationary point $C'=(H'-Z'/Z)/2=-(x-y)/Z<0$. Also $D'<0$, since it is the average of $1+\log z$ over a symmetrically expanding interval and that function is strictly concave. Hence the second derivative is strictly positive, ruling out a maximum. All positive entries at an unsaturated coordinate maximum are therefore equal. Scaling them up to exhaust the budget or reach one increases entropy. This proves (F) in finite dimension as an upper bound, attained with enough coordinates. Truncate and renormalize for infinite spectra. Ratios of retained coordinates are unchanged and entropy is lower semicontinuous. To evaluate (F) it suffices to test the neighboring integers at the unique real root above $R$ of $\log(k^2/R^2)=1+R^2/k$, respecting $k\ge R$, as follows by differentiation.

## 3. Rényi entropies of pure-state averages

For this section the objective is $H_\alpha(\lambda)=\frac{1}{1-\alpha}\log\left(\sum_j \lambda_j^\alpha\right)$, with the Shannon limit at one and the min-entropy limit at infinity. It is a spectral statistic of a pure-signal average. There are several distinct quantum Rényi generalizations of Holevo information for mixed signals. We make no claim about those.

**Exact binary optima.** For every $\alpha\ge1$ the same equiprobable geodesic endpoints maximize $H_\alpha$ on $[0,L_*]$. For every $\alpha\ge2$ they do so throughout $[0,\pi/2]$.

To see the second starting point, let $T,U$ be independent prior draws of arc coordinate. For $L\le\pi/2$,

$$
\mathrm{Tr}(\bar\rho^2)
=\mathbb E|\langle x_T,x_U\rangle|^2
\ge \mathbb E\cos^2(T-U)
=\frac{1+|\mathbb E e^{2iT}|^2}{2}
\ge \frac{1+\cos^2 L}{2}.
$$

The last step projects the complex expectation onto the direction $e^{iL}$. This is exactly the purity of the binary spectrum $q=(\cos^2(L/2),\sin^2(L/2))$. Projection onto the midpoint ray also gives $\lambda_1\ge q_1$.

For the extension in order, first take finite spectra and let

$$
G(s)=\sum_j(\lambda_j-s)_+-\sum_j(q_j-s)_+,\qquad 0\le s\le 1.
$$

On $[0,q_2]$ it is convex and starts at zero. On $[q_2,1]$ it is nonnegative by $\lambda_1\ge q_1$. Thus its sign can only go from negative to positive, ignoring zeros. The Shannon comparison is $\int_0^1 G(s)s^{-1}ds\ge0$ and the purity comparison is $\int_0^1 G(s)ds\ge0$. For Shannon, integrate from $\epsilon$ below every positive entry, then cancel the equal total masses and take the limit. For $\alpha>1$ the power-sum difference equals $\alpha(\alpha-1)\int_0^1 G(s)s^{\alpha-2}ds$. Multiplying either starting integrand by a nonnegative increasing power of $s$ preserves a nonnegative integral by the sign pattern. This proves both conclusions. Finite approximations pass to arbitrary priors by continuity of power sums of order above one. Min-entropy follows directly from the largest eigenvalue bound.

**Sharp finiteness threshold.** For every finite $L$ and $\alpha>1/3$, the supremum of $H_\alpha$ is finite by (B) and the Shannon result or an entropy comparison with a summable power law. For every $L>0$ and $0<\alpha\le1/3$, it is infinite. Take the periodic unit vector

$$
x(t)=\sqrt{1-\epsilon}\,e_0+
\sqrt\epsilon\sum_{j\ge2}\sqrt{w_j}\,e^{ijt} e_j,\qquad
w_j=\frac{c}{j^3(\log j)^2},\quad 0\le t\le2\pi,
$$

with $c$ normalizing the weights. Its ordinary Hilbert speed is $\sqrt{\epsilon\sum j^2 w_j}<\infty$, so reducing $\epsilon>0$ fits any positive path budget. A uniform prior removes every off-diagonal entry. The resulting average has divergent power sum through order $1/3$. Truncating the sum and moving the leftover probability to $e_0$ gives arbitrarily large finite-dimensional examples under the same budget.

## 4. Verification boundary

[Chart.lean](Chart.lean) proves the Hilbert-space Gram inequality, central projection bound and the finite telescoping dual estimate under the stated contraction and midpoint hypotheses. [Split.lean](Split.lean) proves (D), the entropy step from two scalar comparisons, and the complete finite inequality (C) through $a=49/100$, or $L\le2\arctan(7/10)\simeq1.22145193$. Both files were checked with Lean 4.24.0 at trust zero, warnings treated as errors. All 19 axiom reports use standard foundations only.

[check_local.py](check_local.py) uses rational series bounds for the logarithm and arctangent, certifying $1.2242689485617<L_*<1.2242689485619$.

The construction of the polar witness, spectral identities, extension from the rational cutoff to the crossing, infinite-dimensional limits, mixed-state reduction, (F), and Rényi results above are written proofs. No priority claim is made. The finite adjacent purification technique is standard, see Fannes et al., [Matrices of fidelities for ensembles of quantum states and the Holevo quantity](https://arxiv.org/abs/1104.2271).
