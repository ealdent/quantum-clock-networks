# The energy a backward explanation requires

The [local orientation theorem](ORIENTATION.md) concerns a continuum of perfect comparisons. On **any finite set of dates**, a pure clock with energies above a floor can be imitated exactly in the opposite direction by a different clock with a floor. This statement includes all pair and triple comparisons, indeed the entire labelled pure-state geometry up to a common isometry. The cost of doing so distinguishes classes of physical spectra.

Three controls matter separately.

* Is the rival allowed to choose a different law? If it must use the same known clock, a single nonreal triple suffices for a statistical advantage in [Paper III](../../papers/direction-window/).
* How much energy may it put above its floor, measured in the **same time units**? Rescaling the generator and the time unit together would make the cost arbitrary.
* Are the complex phases comparable? An unknown common conjugation defeats any sign test on pure clocks. [The higher-rank experiment](CHIRAL.md) makes a different comparison.

Throughout, $\hbar=1$, $X\ge0$ is the fixed reference energy, $F(t)=\mathbb E e^{itX}$. In the rival write $Y\ge0$, $G(t)=\mathbb E e^{itY}$ and $m=\mathbb E Y$. It runs in the opposite direction, so its amplitude is $\overline{G(t)}$. Its cost is $m$. Energy shifts cancel from all triangles, so the competitor is free to put its actual floor at zero. This is a preparation constraint on an alternative explanation, not the work of transforming a physical clock by a channel.

## 1. Exact imitations

For arbitrary dates $t_1,\ldots,t_n$, apply [Bayer and Teichmann, Corollary 2](https://arxiv.org/pdf/math/0502473#page=3) to the constant one and the real and imaginary parts of $e^{i(t_j-t_k)X}$ for each distinct positive gap. This gives a finite nonnegative law $X'$ with the same sampled amplitudes, using at most $1+2g$ levels for $g$ distinct positive gaps. Set $Y=\max X'-X'$. Then $e^{it\max X'}\overline{G(t)}=F(t)$ on every gap. Rephase the individual vectors at each date by the corresponding linear phase. The two Gram matrices now agree. Equality of Gram matrices gives an isometry on the spans.

An unbounded-support requirement on both clocks does not, in general, prevent this. If the reference support has a finite accumulation point, put the real and imaginary coordinates above into a vector $v(x)$, omitting the constant. The closed convex hulls of $v(x)$ and $v(-x)$ over $x\ge0$ agree. Indeed there are arbitrarily large positive simultaneous approximate periods, by compactness of the finite torus and the pigeonhole principle. Translate any real argument by such periods in either direction. The mean vector is in the interior relative to this hull. A nontrivial supporting hyperplane would give a nonnegative exponential polynomial zero on the support, hence identically zero by analyticity. The relative interior belongs to the unclosed convex hull too, for instance by approximating the vertices of a surrounding simplex. Thus one can reserve a sufficiently small positive probability for any fixed unbounded nonnegative law of finite mean, and represent the residual vector by a finite law in the opposite direction. This argument allows a tail with an atom at zero. It does not assert the same for arbitrary resonant, purely discrete data.

Even on the **whole real line**, uniform approximation to any positive error is possible. Replace $X$ by $\min(X,b)$ and reflect about $b$. The amplitude error after rephasing is at most $2\Pr(X>b)$ uniformly in time. For triples the difference is at most $6\Pr(X>b)$ by telescoping. A vanishing extra unbounded tail is possible if required. This explains why no qualitative spectral condition alone supplies a finite precision margin.

## 2. What happens on a grid

Take dates $0,h,\ldots,Nh$ with $Nh=T>0$ fixed and
$$
 R=2\pi/h=2\pi N/T .
$$
$R$ is the energy alias period. Suppose $F$ has no zeros in $[0,T]$. This always holds on some starting interval. Use either all complex triples, including repetitions, or just the [$N$ tests](TRIANGLES.md). In units of the unnormalized complex invariants require maximum absolute difference $\le\delta$. Denote the infimum cost by $M_{N,T}(\delta)$ for either design. The bounds below apply to both. The infima need not coincide at finite precision. All noise statements mean deterministic tolerance at the level of expectations. They are not an assertion about single-shot data.

Put $L=\log(1/\delta)$, with $L=\infty$ at zero error. Here and below logs are natural and $\asymp$ means bounds above and below by fixed positive multiples. As $N\to\infty$, $\delta\to0$ jointly, the results are

| Reference law above zero | Minimum backward mean energy |
|---|---|
| Any unbounded support | Tends to infinity, even if the true mean is infinite |
| $\Pr(X>x)=(1+x)^{-p}$, $p>1$ | $\asymp \min(R^{1/(p+1)},\delta^{-1/p})$, with sharp constant below in the accurate regime |
| $\Pr(X>x)=e^{-x^\beta}$, $0<\beta<1$ | $\sim [\min(\log R,L)]^{1/\beta}$ |
| $\Pr(X>x)=e^{-x}$ | $\asymp\min(\log R,L)$, and $\sim\log R$ for exact tests |
| Density proportional to $e^{-x^2}$ on the half-line | $\sim\min(\sqrt{\log R},\sqrt{8L/(3\log L)})$ |
| Mass proportional to $e^{-j^2}$ on the nonnegative integers | $\sim\min(\sqrt{\log R},\sqrt L)$ |

The first four rows are proved here. The [Gaussian comparison](HIDDEN.md) proves the last two. A different limit keeps the number of dates fixed and shrinks the window. Its [exact answer](ZOOM.md) uses a finite Jacobi matrix.

**Qualitative divergence.** Suppose rival means stayed bounded on a subsequence. Markov's inequality gives tightness and a weakly convergent further subsequence on $[0,\infty)$. The corresponding characteristic functions have a common Lipschitz constant at most the mean bound. For every $0<t<T/2$ take the nearest diagonal grid triple. Continuity gives equality of the limiting triangles in opposite directions throughout this interval. The [one-sided orientation theorem](ModularTime/AbsoluteFloor.lean) rules this out. In this paragraph only the diagonal triples are needed and zeros in the window cause no problem.

For the exact *finite* grid there is also a one-dimensional minimization with a positive rule of at most $N+1$ levels. See [the finite calculation](ENERGY.md). For a direct finite-spacing lower bound from the first two amplitudes, see [the energy inequality](WITNESS.md).

### Complete infinite grid at fixed mesh

On the infinite grid consider exact return amplitudes up to an arbitrary linear phase. These are also forced by all exact complex triples if no grid amplitude vanishes. Repetitions give the magnitudes, then the $B_{1,j}$ equations give the phases recursively. The use of complete amplitudes in this auxiliary problem avoids any assumption about zeros outside the finite window.

Let $[x]_R$ be the representative in $[0,R)$ and $U=[X]_R$. The exact minimum in this auxiliary problem is
$$
 m_R=\min_{0\le c<R}\mathbb E[c-X]_R
     =\min_{0\le c<R}\{c+R\Pr(U>c)\}-\mathbb E U. \tag{1}
$$
Indeed all Fourier coefficients on the energy circle agree after reflecting and shifting, hence the probability measures agree by density of trigonometric polynomials. The cheapest representative of each required point is its nonnegative remainder. The strict tail sign in (1) matters at atoms. The minimum exists by lower semicontinuity on the circle. This construction works in particular for the finite exact tests, so $M_{N,T}(\delta)\le m_R$.

If $\mathbb E X<\infty$,
$$
 m_R=\inf_{c\ge0}\{c+R\Pr(X>c)\}-\mathbb E X+o(1). \tag{2}
$$
The tail cost error is at most $R\Pr(X\ge R)=o(1)$ uniformly in $c<R$. The mean error is bounded by the tail first moment. A trial $c=\sqrt R$ gives $o(R)$ before subtracting the mean, so the extension to $c\ge R$ is immaterial. Consequently

* A bounded law tends to the width from its mean to its essential supremum, by testing the supremum and ruling out every strictly smaller fixed cutoff.
* For the Pareto row, $m_R=(p+1)p^{-p/(p+1)} R^{1/(p+1)}-1-\mathbb E X+o(1)$ by differentiation.
* For the unit exponential $m_R=\log R+o(1)$. For the stretched exponential $m_R\sim(\log R)^{1/\beta}$. The latter follows by taking trial cutoffs $(1\pm\epsilon)(\log R)^{1/\beta}$. The same two-cutoff argument gives $m_R\sim\sqrt{\log R}$ for both Gaussian rows, since $\log\Pr(X>x)\sim-x^2$.

## 3. Passing from measured triples to an energy bound

The [Lean recovery theorem](ModularTime/TriangleRecovery.lean) gives a $c$ with $|c|\le R/2$ such that, with $Z=c-Y$,
$$
 |\mathbb E e^{ijhX}-\mathbb E e^{ijhZ}|\le C\delta\qquad (|j|\le N). \tag{3}
$$
Here $C$ can be fixed using only the minimum reference magnitude on the interval. If $P(x)=\sum_{|j|\le N}a_j e^{ijhx}$, write $\|P\|_A=\sum|a_j|$. The expectation error is at most $C\delta\|P\|_A$ and $\|P Q\|_A\le\|P\|_A\|Q\|_A$. These facts will be used also for polynomials of very large norm.

**Size of the unknown shift.** With $\mathbb E X<\infty$ and $m=o(R)$,
$$
 |c|\le(1+o(1))(1+\mathbb E X+m). \tag{4}
$$
Set $D=1+\mathbb E X+m$, $\lambda=\sqrt{\delta+hD}$ and $K=\lfloor\lambda/(hD)\rfloor$. Then $K\to\infty$, $K\le N$ eventually. For $1\le j\le K$,
$$
 |1-e^{ijhc}|\le jhD+C\delta\le(1+o(1))\lambda.
$$
This follows from (3) and $|e^{ix}-1|\le |x|$. All the principal angles have magnitude at most $(1+o(1))\lambda$. Each increment is the same small principal angle $hc$, so induction rules out adding a full turn. Divide the estimate at $K$ by $Kh\sim\lambda/D$. In each application we test putative costs much smaller than $R$, so the hypothesis on $m$ is harmless.

### A comparison with the infinite-grid optimum

For all sufficiently large $R$ and small errors,
$$
 m_R-O_T(\log R)-O_{F,T}(R\delta\log N)\ \le\ M_{N,T}(\delta)\ \le\ m_R. \tag{5}
$$
The constants are independent of the rival. Both inequalities allow zero error.

To see the lower estimate, let $k=\lceil5\log R\rceil$, $l=\lfloor N/k\rfloor$ and use an independent circular noise $V$ of density proportional to
$$
 \left|\frac{\sin(lhx/2)}{l\sin(hx/2)}\right|^{2k},\qquad -R/2\le x<R/2.
$$
This is a positive trigonometric polynomial of degree $k(l-1)\le N$ after normalization. Outside $|x|\le w=2R/l$ the ratio is at most $1/4$, using the linear lower bound on sine. Within $|x|\le R/(4l)$ it is at least $2/\pi$. Hence $\Pr(|V|>w)\le2l(\pi/8)^{2k}\le R^{-3}$ for large $R$. Also $w=O_T(\log R)$.

For the sawtooth $f(x)=[x]_R$, condition on $V$ to see that $m_R\le\mathbb E f(c-X+w+V)$. As a function of $X$ after averaging $V$, this is a polynomial of degree at most $N$. Its nonzero-frequency coefficients have modulus at most $R/(2\pi|j|)$ by direct integration against the sawtooth. The constant term cancels in (3). Change $X$ to $Z$ for an error $O(R\delta\log N)$. Now $c-Z=Y\ge0$. On the good noise event the argument is nonnegative, so the remainder is at most $Y+2w$. The bad event costs at most $R^{-2}$. This proves (5).

For Pareto this proves the sharp leading constant in (2) whenever $\delta=o(R^{-p/(p+1)}/\log R)$. For $0<\beta<1$, take the coarser mesh $bh$, $b=\lceil R/\min(R,1/\delta)\rceil$ and $\lfloor N/b\rfloor$ steps. One already has (3) at those frequencies, regardless of which triples were actually measured. The new period $R'=R/b$ is within a factor of two of $\min(R,1/\delta)$ and the window tends to $T$. Both errors in (5) for that period are $O(\log R')$, hence lower order. The upper bound follows by taking the better of (1) and reflection after a cutoff at $(\log(6/\delta))^{1/\beta}$.

## 4. A power tail with noise

For $\Pr(X>x)=(1+x)^{-p}$ put
$$
 b=\kappa\min(R^{1/(p+1)},\delta^{-1/p})
$$
with $\kappa>0$ a small fixed constant. Suppose $m\le b/4$, so $|c|\le b/3$ eventually by (4). Choose a fixed smooth function between zero and one, supported in $[1/2,3]$ and one on $[1,2]$. Apply it to $x/b$ and periodize with period $R$. Its Fourier coefficients are bounded by $C_q(b/R)(1+|j|b/R)^{-q}$ for any integer $q$, by rescaling and integration by parts. Thus its Fourier norm is uniformly bounded and the sum beyond order $N$ is $O_{q,T}(b^{1-q})$.

Under $X$ its expectation is at least a constant times $b^{-p}$ by the mass of $[b,2b]$. Under $Z$ the only way into its support is by $Y\ge R-4b$. Use Markov and (3), with $q>p+1$, to obtain
$$
 C_p b^{-p}\le \frac{m}{R-4b}+C'\delta+o(b^{-p}).
$$
Multiplying through by $b^p$ bounds the first two terms by constants times $\kappa^{p+1}$ and $\kappa^p$. This is a contradiction for small $\kappa$. Equations (1) and the cutoff construction give the reverse bound, proving the stated rate. This proof also explains why counting energy levels alone does not control the rival.

## 5. How to detect small amounts of mass

The next lemma lets us improve the error term in (5) in individual models. It tests a small piece of the spectral law using **only the measured frequencies**. It makes no assumption about where the rival spectrum lies above its lower endpoint.

**Lemma.** Let $s\to\infty$ with $s=o(R)$. Let $W\ge0$ be a real trigonometric polynomial with period $R$, degree at most $N/2$ and $A=\mathbb E W(X)>0$. The polynomial can change with the grid. Suppose

* under the probabilities with weights $W(X)/A$, $X/s\to 1$ in probability,
* $\delta\|W\|_A=o(A)$.

Then for every fixed $0<\eta<1$,
$$
 \Pr\{\operatorname{dist}(Z,s+R\mathbb Z)\le \eta s\}
 \ \ge\ (1-o(1))\,\frac{A}{\sup_{|x-s|\le\eta s}W(x)}. \tag{6}
$$
If $c<(1-\eta)s$ and $|c|=O(s)$, the event implies $Y\ge R-O(s)$.

**Proof.** By (3) $\mathbb E W(Z)=(1+o(1))A$. To check where that mass lies, multiply $W$ by
$$
 K(x)=\left|\frac{1}{l}\sum_{j=0}^{l-1}e^{ijh(x-s)}\right|^2,\qquad l=\lceil R/s\rceil.
$$
$K$ has Fourier norm one by the triangular coefficient formula and degree $l-1\le N/2$ eventually. On the weighted $X$ distribution it tends to one in probability, since $lh(X-s)\to0$. It is bounded by one. Thus $\mathbb E W(X)K(X)\sim A$, and (3) gives the same on $Z$. Outside the event in (6), $K$ is bounded away from one uniformly for large $R$. Indeed at signed principal distance $sy$ its limit on compact $y$ sets is $\operatorname{sinc}^2(\pi y)$ with $\operatorname{sinc}(v)=\sin(v)/v$. For large $|y|$ use $|\sin(hsy/2)|\ge 2s|y|/R$ to obtain $K\le1/(4y^2)$. Therefore all but $o(A)$ of the weighted rival mass is in the event. Dividing by the local supremum proves (6). The last assertion follows from $Z=c-Y\le c$.

### Exponential law

For zero error take $2k=s\sim(1-\epsilon)\log R$ even, with fixed small $\epsilon>0$, and
$$
 W(x)=\left(\frac{2\sin(hx/2)}h\right)^{2k}.
$$
It has degree $k$, is at most $x^s$ on the positive axis and is $(1+o(1))x^s$ uniformly for $0<x<2s$ since $s^3h^2\to0$. Weighting the exponential distribution by $x^s$ gives mass $s!$ and a gamma law with mean and variance both $s+1$. Thus $A\sim s!$, and the weighted concentration in (6) holds. On the target interval $W\le((1+\eta)s)^s$. Stirling's formula gives the lower bound $\exp(-s[1+\log(1+\eta)]+o(s))$ in (6). If $m\le(1-2\epsilon)\log R$, choose $\eta$ small enough for (4) to give $c<(1-\eta)s$ and for $(1-\epsilon)[1+\log(1+\eta)]<1$. This forces $m$ to grow at least like a positive power of $R$, a contradiction. Since $\epsilon$ was arbitrary, (1) supplies the matching asymptotic $M_{N,T}(0)\sim\log R$.

For positive noise take $k=\lfloor\kappa\min(L,\log R)\rfloor$ and let $\alpha$ be the largest integer multiple of $h$ no greater than $u/k$, with $u=\min(T/4,1/2)$. Use
$$
 W(x)=\sin^{2k}(\alpha x/2).
$$
It has degree at most $N/4$, Fourier norm at most one and values in $[0,1]$. On the scale $x=ky$ the weighted density is proportional to
$$
 \big[e^{-y}\sin^2((k\alpha)y/2)\big]^k.
$$
The function in brackets converges uniformly on compact sets to $e^{-y}\sin^2(uy/2)$. Its unique global maximum occurs at $y_*=2\arctan(u)/u>0$, by differentiation in the first lobe and exponential suppression of subsequent lobes. It follows that $A\ge e^{-Ck}$ for a fixed $C$, and the weighted distribution concentrates at $s=ky_*$. To see this directly, integrate over a small fixed interval about the maximum, use a strict ratio smaller than one off any specified neighborhood in a compact set, and bound the remainder by the tail integral of $k e^{-ky}$. Take $\kappa$ so small that $C\kappa<1/2$. Both $\delta=o(A)$ and $RA\gg \log R$ follow. If $m\le s/2$, (4) and (6) contradict this mass bound. The cutoff and (1) give the other direction. This establishes the order in the noise-limited regime. A sharp constant there remains open in this analysis.

## 6. Relation to the literature and proof status

The finite exact reduction uses [positive finite cubature](https://arxiv.org/abs/math/0502473). The arbitrary-law opponent has a [truncated trigonometric moment problem](https://arxiv.org/abs/1403.5592) after alignment. Standard [quantum speed limits](https://arxiv.org/abs/quant-ph/9710043) bound the time or energy required for specified evolution, such as reaching an orthogonal state. Here the prescribed data are a whole family of overlap products and the optimization is over an *alternative* law in opposite orientation. [Stoica's positive-energy construction](https://arxiv.org/abs/2607.01296) distinguishes an intrinsic generator from the original Schrödinger motion. Our time unit and the sign comparison belong to the given translation family.

[The orientation obstruction](ORIENTATION.md) and [amplitude recovery](TRIANGLES.md) have Lean proofs of the stated core claims. The approximation, tail bounds, weighted localization and energy asymptotics in this file are mathematical arguments on paper. [Checks](verification/reverse.py) test finite instances, including convergence of the weighted laws. No numerical fit establishes a limiting constant.

