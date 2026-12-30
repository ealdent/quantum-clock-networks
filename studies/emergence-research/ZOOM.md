# A precision threshold for assigning direction from three readings

For three equally spaced dates $0,h,2h$, an asymmetric clock with finite energy moments typically has a signed phase of order $h^3$. Is resolving that phase enough to exclude **other** backward clocks with the same energy budget?

**No.** For a clock with energy density $e^{-x}$ on $x\ge0$, the sharp threshold for the two measurements below is
$$
 \delta_{\rm crit}(h)\sim 1.4821188792\ h^{11/3} .
$$
At this error, a small amount of probability at energies close to one whole phase turn changes which direction one can afford. Those rival energies are of order $1/h$ even though their contribution to the *mean* stays finite. The threshold is different under a fixed ceiling or additional moment constraints. The proof prices arbitrary rivals with a floor only.

This is a statement about deterministic accuracy of measured complex numbers, with the interval and phase convention given. The two explanations may use different clocks. Single-shot discrimination of a fixed known law, [the question in Paper III](../../papers/direction-window/), has a different resource count.

## 1. A testable case

Use $F(t)=\mathbb E e^{itX}=1/(1-it)$. Compare the two quantities
$$
 |F(2h)|^2,\qquad F(h)^2\overline{F(2h)} .
$$
The rival uses any $Y\ge0$ with $\mathbb E Y\le1$ and the opposite orientation, substituting $\mathbb E e^{-itY}$ for $F(t)$. The loss is the larger of the absolute errors, including the complex modulus for the second measurement. Define $\delta_{\rm crit}(h)$ to be the smallest possible loss of a rival. If one also measures $|F(h)|^2$ with the same tolerance, the leading coefficient increases to **$2.0749664309$**. This extra measurement is redundant at perfect precision.

More generally let $X$ have mean $\mu$, positive variance $v$, third centered moment $u$ and finite fourth moment. Put
$$
 D(s)=u-vs+v^2/s,\qquad
 s_0=\frac{u/v+\sqrt{(u/v)^2+4v}}2 .
$$
The minimal backward mean under tolerance $\delta\sim\tau h^{11/3}$ for fixed $\tau>0$ tends to
$$
 \boxed{\displaystyle \min_{0<s\le s_0}\left\{s+
       \frac{2\pi D(s)^4}{(C\tau)^3}\right\},
       \qquad C=\begin{cases}
       7 &\text{two tests},\\
       5 &\text{all three}.
       \end{cases}} \tag{1}
$$
If $\delta=o(h^{11/3})$ the limit is $s_0$. If $\delta/h^{11/3}\to\infty$ the limit is zero. In particular there are intermediate errors small enough to determine the sign for the known clock, for which a different clock of arbitrarily small mean can match the reverse data as $h\to0$.

For the exponential law $\mu=v=1$, $u=2$. In the exact limit the backward price is $1+\sqrt2$, the forward price is $\sqrt2-1$ from [the compression calculation](ENERGY.md). The true clock itself costs one. For the cutoff at one, solve (1) for $\tau$. This amounts to
$$
 \tau_*=\frac1C\left(2\pi\min_{0<s<1}\frac{(2-s+1/s)^4}{1-s}\right)^{1/3}.
$$
The numerator stays strictly positive, the ratio diverges at both endpoints, and the derivative vanishes precisely at $3s^3-2s^2+5s-4=0$. The polynomial is strictly increasing, giving the unique root $s=0.7653271949\ldots$. This yields the two coefficients above. For each fixed $\tau<\tau_*$ the limiting minimum cost exceeds one, for $\tau>\tau_*$ it is below one. Monotonicity in the tolerance gives the stated asymptotic equivalence. The imaginary part of the actual equal triple is $2h^3/((1+h^2)^2(1+4h^2))$, so this distinction is not a cancellation of the leading signed phase.

## 2. All fixed numbers of readings

For fixed $N\ge2$ take the dates $0,h,\ldots,Nh$ and let $h\downarrow0$. Use all pairs $(i,j)$ with $i,j\ge0$, $i+j\le N$, or the [$N$ selected entries](TRIANGLES.md), denoting the selected set by $\mathcal I$. The test at $(i,j)$ is $B_{ij}=F(ih)F(jh)\overline{F((i+j)h)}$. Keep the error convention of section 1. Write $M(h,\delta)$ for the infimum of $\mathbb E Y$ for a backward rival, without a budget cutoff.

Assume $\mathbb E|X|^{2N}<\infty$ and that the support contains at least $N$ points. For each $k=2,\ldots,N$ put
$$
 r=2k-1,\qquad \gamma_k=r+1-\frac1r,\qquad
 c_k(D)=\max_{\substack{q\in\mathbb R[x],\ \deg q<k\\q\ne0}}
 \frac{\mathbb E[Xq(X)^2]-D\,q_{k-1}^2}{\mathbb E[q(X)^2]}.
$$
Here $q_{k-1}$ is the leading-slot coefficient, taken to be zero for smaller degrees. Write $\lambda_k=c_k(0)$ and $\lambda_1=\mu$. These quantities are finite generalized eigenvalues. In the orthonormal polynomial basis $c_k(D)$ is the largest eigenvalue of $J_k$ with the last diagonal entry decreased by $D$ times the square of the leading coefficient of the last orthonormal polynomial. In particular $c_k$ is continuous and decreases to $\lambda_{k-1}$ as $D\to\infty$. For the limit, normalize $\mathbb E q^2=1$, take maximizers on this compact sphere, and observe that their last coefficient must tend to zero.

**Threshold theorem.** With $C_{N,k}$ given below, for $0<\tau<\infty$,
$$
 \frac{\delta}{h^{\gamma_k}}\longrightarrow\tau
 \quad\Longrightarrow\quad
 \boxed{\lim M(h,\delta)=
 \min_{D\ge0}\left\{c_k(D)-\mu+\frac{2\pi D^{r+1}}{(\tau C_{N,k})^r}\right\}.} \tag{2}
$$
Between successive thresholds the limiting cost is constant.

| Error regime | Limit |
|---|---|
| $\delta=o(h^{\gamma_N})$, including exact data | $\lambda_N-\mu$ |
| $h^{\gamma_{k+1}}=o(\delta)$ and $\delta=o(h^{\gamma_k})$, $2\le k<N$ | $\lambda_k-\mu$ |
| $h^{\gamma_2}=o(\delta)$ | $0$ |

Thus extra readings successively expose higher moments. The first three critical exponents are $11/3$, $29/5$ and $55/7$. This result keeps the number of dates fixed. The limit in [the tail analysis](REVERSE.md) keeps their total span fixed and lets their number diverge.

### A constant determined by the test design

Given $x=(0,x_1,\ldots,x_N)$, define the linear functional $L_x$ on even real trigonometric polynomials of degree $\le N$ by $L_x(\cos(j\theta))=x_j$. Put $U(\theta)=2-2\cos\theta$. Let $C_{N,k}$ be the maximum possible atom $\sigma(\{0\})$ of a positive finite even measure on the circle subject to
$$
 |x_i+x_j+x_{i+j}|\le1\quad ((i,j)\in\mathcal I),\qquad
 \int\cos(j\theta)\,d\sigma=L_x(U^k\cos(j\theta))
 \quad(0\le j\le N-k). \tag{3}
$$
It is a finite semidefinite program. For a proposed atom of size $b\ge0$, subtract $b$ from each specified cosine moment and require the residual real Toeplitz matrix to be positive semidefinite. Necessity and sufficiency follow by the [unitary representation of such matrices](ENERGY.md#construction-of-the-rule), symmetrizing the law. The $x_j$ are bounded by four by the [size contraction](ModularTime/Slices.lean) with unit right sides. Thus the maximum is attained. It is positive by taking the functional $P\mapsto P^{(2k)}(0)/(2k)!$ times a sufficiently small positive constant. On $U^k P$ it returns that constant times $P(0)$.

At $N=k=2$ the moment to maximize is $-8x_1+2x_2$. The restrictions $|2x_2|\le1$, $|2x_1+x_2|\le1$ give the optimizer $(-3/4,1/2)$ of value seven. Adding $|2x_1|\le1$ gives $(-1/2,1/2)$ of value five. To see the other expression in (1), impose $c_2(D)\le\mu+s$. The condition on a monic polynomial $x-\mu+b$ is
$$
 D\ge u-sv+2bv-sb^2\quad \text{for all }b.
$$
Maximizing over $b$ gives $D(s)$. Constants require $s\ge0$, and $s=0$ is impossible at finite $D$ when $v>0$. For $s\ge s_0$ the smallest nonnegative penalty is zero. This proves the reduction to (1).

## 3. Lower bound in the threshold theorem

Take a sequence of bounded-cost rivals approaching any finite lower limit, with $\delta/h^{\gamma_k}\to\tau\in[0,\infty)$. Assume $\mathbb E Y\to m$ along the sequence. The [Lean alignment theorem](ModularTime/TriangleRecovery.lean) gives principal shifts $c_h$ and variables $Z=c_h-Y$ such that, for $0\le j\le N$,
$$
 \mathbb E e^{ijhZ}-\mathbb E e^{ijhX}=O(\delta).
$$
All reference amplitudes tend to one, so the implicit constant is uniform. From the first frequency $|1-e^{ihc_h}|\le h(\mathbb E|X|+\mathbb E Y)+O(\delta)$. Thus $c_h$ stays bounded. Choose a further subsequence with $c_h\to c$.

**What can escape the finite moments?** Let $x_j$ be the subsequential limits of the real parts of these amplitude differences divided by $h^{\gamma_k}$. Since the reference amplitudes tend to one, the real part of the difference of the products gives $|x_i+x_j+x_{i+j}|\le\tau$. Define $\sigma_h$ by taking the law of $\theta=hZ\bmod 2\pi$, weighting by $h^{-\gamma_k} U(\theta)^k$ and averaging with its reflection. For the true law the analogous mass is $O(h^{2k-\gamma_k})=o(1)$. Thus the $\sigma_h$ have bounded mass and any weak limit $\sigma$ satisfies the moment equations in (3). In particular $\sigma(\{0\})\le \tau C_{N,k}$, including at $\tau=0$.

For any fixed real polynomial $q$ of degree $<k$ consider the real test
$$
 P_h(z)=\frac{\sin(h(z-c_h))}{h}
     \left|q\!\left(\frac{e^{ihz}-1}{ih}\right)\right|^2.
$$
It has degree at most $k$ and sum of absolute Fourier coefficients $O(h^{-r})$. Hence its expectation difference tends to zero. On $X$, dominated convergence gives the limit $\mathbb E[(X-c)q(X)^2]$. On the rival, $P_h(Z)\le0$ whenever $Y\le\pi/h$. We only need to bound its positive part on larger $Y$.

For fixed $\eta\in(0,1)$ use the principal angle $\theta$. Outside $|\theta|\le\eta$ the probability is $O_\eta(h^{\gamma_k})$ by bounded total mass of $\sigma_h$, and the contribution is $o(1)$. Inside let $E_h=\{Y>\pi/h,\ |\theta|\le\eta\}$. Notice that
$$
 \mathbb E\frac{\sin(hY)}h\to c-\mu,\qquad
 t-\sin t\ge0\quad(t\ge0).
$$
The first identity follows by rotating and conjugating the first matched amplitude. On $E_h$, $hY$ is within $\eta+o(1)$ of a positive whole turn or higher, so
$$
 \limsup h^{-1}\Pr(E_h)\le\frac{m-c+\mu}{2\pi-2\eta}.
$$
This uses only the mean **in excess** of $c-\mu$, rather than charging the entire mean to the high levels.

Write $V=|e^{ihZ}-1|/h$. Since $|\sin(h(Z-c_h))|/h\le V+|c_h|$, for each $\epsilon>0$ we have
$$
 |P_h(Z)|\le(q_{k-1}^2+\epsilon)V^r+C_\epsilon .
$$
Hölder's inequality bounds $\mathbb E[1_{E_h} V^r]$ by
$$
 \Pr(E_h)^{1/(r+1)}
 \big[h^{-1/r}\sigma_h([-\eta,\eta])\big]^{r/(r+1)}.
$$
The powers of $h$ cancel. Take the upper limit using the closed-arc inequality for weak convergence, then send $\eta,\epsilon$ to zero. The result is
$$
 \mathbb E[(X-c)q(X)^2]\le q_{k-1}^2
 \underbrace{\left(\frac{m-c+\mu}{2\pi}\right)^{1/(r+1)}
       (\tau C_{N,k})^{r/(r+1)}}_{D}.
$$
Thus $c\ge c_k(D)$ and $m\ge c-\mu$. For $\tau=0$ this gives the required lower bound $\lambda_k-\mu$. For positive $\tau$ rearrangement proves the lower bound in (2).

## 4. Upper bound by an explicit family of rival laws

Fix $D>0$ and $0<\tau'<\tau$. Take an optimizer of (3), scale both $x$ and $\sigma$ by $\tau'$ and put $B=\tau'C_{N,k}$. Split $\sigma$ into its atom $B$ at zero and its remainder, and realize the latter moments by a finite even measure off zero. This uses positive cubature on the punctured circle for the finitely many cosines, followed by symmetrization, as in [Bayer and Teichmann, Corollary 2](https://arxiv.org/pdf/math/0502473#page=3). Dividing those off-zero masses by $U^k$ gives a finite measure $\rho$.

For real $t_0,\ldots,t_{k-1}$ we then have
$$
 x_j=\int\cos(j\theta)\,d\rho+\frac{(-1)^k B\, j^{2k}}{(2k)!}
       +\sum_{l=0}^{k-1}\frac{(-1)^l t_l j^{2l}}{(2l)!}. \tag{4}
$$
Indeed subtract the first two terms as functionals. The remainder vanishes on $U^k P$ for all even trigonometric polynomials $P$ of degree $\le N-k$. The space of even trigonometric polynomials of degree $\le N$ is the space of polynomials in $U$ of degree $\le N$. In the quotient by $U^k$ the first $k$ even Taylor coefficients give coordinates, since $U=\theta^2+O(\theta^4)$. This proves (4), with $t_0=-\rho(\mathbb T)$.

We build a law in the coordinate $Z$ before reflecting it into nonnegative energies. There are three parts.

1. **Fixed angles.** Put masses $h^{\gamma_k}\rho$ at the corresponding angles divided by $h$.
2. **A single remote point.** Put
   $$
   b_h=(B/D)h^{-1/r},\qquad
   p_h=D/b_h^r=h D^{r+1}/B^r
   $$
   for the position and mass. This point supplies exactly $D$ in moment $r$, asymptotically nothing in lower moments and $B h^{-1/r}$ in moment $r+1$.
3. **Bounded levels.** For $0\le j\le r$ represent the following residual moments by a positive $k$-point Gaussian rule,
   $$
   m_j(h)=\mathbb E X^j-p_h b_h^j+
    \begin{cases}
     t_{j/2}\,h^{\gamma_k-j}, & j\text{ even},\\
     0,&j\text{ odd}.
    \end{cases}
   $$

To justify the last instruction, the Hankel matrix on degrees below $k$ converges to the positive definite true one. Multiplication by $x$ compressed using the shifted moments through order $r$ is a real symmetric operator for this inner product. Its spectral measure at the constant one has exactly those moments through $2k-1$. For orders through $2k-2$ split the power into two powers at most $k-1$ and use that the iterates up to this degree are the corresponding monomials. For order $2k-1$ sandwich one more multiplication between the two degree-$k-1$ iterates. The iterates span, so the eigenvalues are simple and all weights are positive. The mass is $m_0(h)$, making the three parts sum to one. The top bounded node $c_h$ tends to $c_k(D)$ by continuity, since only the last shifted moment has a nonvanishing correction $-D$. All these bounded nodes can be negative before reflection.

By Taylor expansion to degree $r$ on the bounded nodes and $r+1$ at the remote point, the complex amplitudes of this law satisfy
$$
 \mathbb E e^{ijhZ}-F(jh)=h^{\gamma_k} x_j+o(h^{\gamma_k})
 \qquad (j=0,\ldots,N).
$$
The true and bounded-node remainders are $O(h^{r+1})$. At the remote point $hb_h\to0$ and $p_h(hb_h)^{r+1}=B h^{\gamma_k}$. The fixed angles contribute exactly the real first term in (4) after rescaling. Consequently all complex triple errors are at most $(\tau'+o(1))h^{\gamma_k}<\delta$ for small $h$.

Take $Y=[c_h-Z]_{2\pi/h}$. Reflecting and translating preserve the required backward comparisons. The bounded levels cost $c_k(D)-\mu+o(1)$. The fixed angles contribute $O(h^{\gamma_k-1})$. The remote point costs
$$
 p_h(2\pi/h+c_h-b_h)\longrightarrow 2\pi D^{r+1}/B^r .
$$
This attains the limiting cost in (2) by letting $\tau'\uparrow\tau$, and also $D\downarrow0$ if necessary. The minimum exists because the power penalty diverges at infinity and $c_k$ is continuous and bounded below.

### Between thresholds

The lower bound at $\tau=0$ was already proved. For $k=N$ the [exact positive rule](ENERGY.md#exact-upper-bound-including-the-missing-even-moment) attains it. If $\delta/h^{\gamma_{k+1}}\to\infty$, apply the upper bound for $k+1$ with any fixed positive multiple of $h^{\gamma_{k+1}}$, then let that multiple tend to infinity at fixed $D$. Taking $D\to\infty$ gives $\lambda_k-\mu$. The same argument with $k+1=2$ gives the zero regime. This proves every row of the table, with no interchange of uniform limits in $D$ needed.

## 5. Interpretation and checks

The exponent $2k-1/(2k-1)$ comes from a small amount of mass at the first positive alias. To see the scale in the three-date case, the rival puts probability proportional to $h$ at a level $2\pi/h-O(h^{-1/3})$. Its energy cost stays finite. The displaced phase is of order $h^{2/3}$. The cubic contribution is of order $h(h^{2/3})^3=h^3$, while the fourth-order trace of the change is only $h^{11/3}$. The upper bound corrects lower moments exactly to the necessary precision. The lower bound rules out doing better even with arbitrary continuous spectra or many alias periods.

The moment compression, positive quadrature and one-date speed limits are antecedents discussed in [the finite calculation](ENERGY.md#3-what-was-known). [Chau's moment-based speed-limit analysis](https://arxiv.org/abs/1301.0185) is another reason to distinguish a bound on motion of a supplied generator from a minimization over all rival laws. [The prior-art searches](CONSENSUS.md) cover these assumptions and the underlying circle approximation problem. I found no comparison giving (1) or (2). This is a candidate theorem pending independent review.

The [direct finite-spacing inequality](WITNESS.md) gives a second route to the three-date lower bound. Lean verifies the inequality for arbitrary nonnegative laws of finite mean, the amplitude alignment, the real error contraction, the [small design constants](ModularTime/ShortConstants.lean), the [one-variable minimization](ModularTime/PriceCurve.lean) and [numerical brackets](ModularTime/Cutoff.lean). The asymptotic measure arguments and explicit general matching family above are written proofs. [The numerical checks](verification/zoom.py) synthesize competitors, evaluate all tests as complex numbers and check the limiting prices and thresholds.
