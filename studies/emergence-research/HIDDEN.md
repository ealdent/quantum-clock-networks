# Two clocks with the same Gaussian tail can have different reversal costs

Take the [finite comparison](REVERSE.md) on a fixed interval $[0,T]$ with nonzero reference amplitudes. The experiment uses $N+1$ dates and either all complex triples or the [$N$ specified ones](TRIANGLES.md). A rival may change every detail of its spectrum, subject to a fixed lower bound of zero. We ask how little **mean energy** it can use to reproduce the readings backwards, to absolute tolerance $\delta$ on each complex comparison.

Consider two *fixed* reference clocks. One has the half-Gaussian energy density $w(x)=2e^{-x^2}/\sqrt\pi$ on $[0,\infty)$. The second has energy $j=0,1,\ldots$ with probabilities proportional to $e^{-j^2}$. Both satisfy
$$
 \log\Pr(X>x)\sim-x^2.
$$

**Theorem.** Put $R=2\pi N/T$ and $L=\log(1/\delta)$. In any joint limit $N\to\infty$, $\delta\to0$ the minimum costs satisfy
$$
 \begin{aligned}
 M_{\rm continuous}&\sim \min\left\{\sqrt{\log R},\
                 \sqrt{\frac{8L}{3\log L}}\right\},\\
 M_{\rm discrete}&\sim \min\left\{\sqrt{\log R},\ \sqrt L\right\}.
 \end{aligned}\tag{1}
$$
Interpret both noise terms as infinite for exact data. Here $\sim$ denotes ratio tending to one, including at crossover. In particular if $\log R\ge L$, the ratio of the second cost to the first is asymptotic to $\sqrt{(3/8)\log L}$. Both clocks can have a prescribed additional constant energy shift without changing a single test.

The difference is a property of **estimation at finite precision**. A continuum permits elimination of its tail by Gaussian quadrature with many cancellations at once. On the lattice a single polynomial can eliminate all the lower levels in a test of the tail. The cardinality of a finite rival is unrestricted in both parts of (1). No inference that a general continuum or lattice has these rates follows.

We use the [common lemmas](REVERSE.md) with their notation $m,c,Z,W,A$. In particular (3) there gives agreement of the low Fourier coefficients for $X$ and $Z=c-Y$. Bound (4) controls the shift. Bound (6) moves localized mass from the true law to the rival modulo $R$. In both rows of (1), the $\sqrt{\log R}$ upper bound follows directly from the exact alias construction. This section gives the remaining estimates.

## 1. The lattice

Truncate at the first integer above $(1+\epsilon)\sqrt L$ and reflect. The omitted probability is $o(\delta)$, sufficient for all the tests. For a lower bound set $S=\min(\sqrt{\log R},\sqrt L)$ and take
$$
 s=\lfloor(1-\epsilon)S\rfloor,\quad
 \alpha=h\left\lfloor\frac{\min(1,T/4)}{sh}\right\rfloor,\qquad
 W(x)=\prod_{j=0}^{s-1}(2-2\cos(\alpha(x-j))) .
$$
Here $h=T/N$. The degree of this polynomial in grid frequencies is at most $N/4$. Its Fourier norm is at most $4^s$. It vanishes at the first $s$ energies. At $s$ its value is at least $((2\alpha/\pi)^s s!)^2\ge e^{-O_T(s)}$, by the chord bound on sine. Thus
$$
 A=\mathbb E W(X)\ge e^{-s^2-O_T(s)},\qquad \delta 4^s=o(A).
$$
The weighted probability outside $[s,(1+\eta)s]$ tends to zero for each fixed $\eta>0$, using the original Gaussian tail and $W\le4^s$. Hence (6) applies. If $m\le (1-2\epsilon)S$, the shift satisfies $|c|\le (1-2\epsilon+o(1))S$. Take small fixed $\eta>0$ with $c<(1-\eta)s$. Then
$$
 m\ \ge\ (R-O(s))\exp(-s^2-O_T(s)).
$$
This grows as at least a positive power of $R$ for fixed $\epsilon$, a contradiction. Let $\epsilon\downarrow0$.

The same proof applies to nonnegative integer laws whose individual masses have $\log p_j\sim-j^2$. Zeros in the mass function or vanishing tested overlaps require separate treatment.

## 2. A needed fact about half-line Gaussian polynomials

Here is a self-contained derivation of the coefficient used below. This is orthogonal-polynomial theory with substantial prior literature. In particular the edge $2\sqrt6/3$ appears in [Bouali's limiting zero density](https://arxiv.org/pdf/1411.6834#page=19). See [Min and Chen](https://arxiv.org/abs/2208.05883) on recurrence asymptotics for the semi-classical Laguerre family. We need a statement about the *extreme node* and the polynomial localized there. Convergence of the empirical density alone would not exclude outliers.

Write $p_j$ for orthonormal polynomials of positive leading coefficient in $L^2(w)$, and
$$
 xp_j=a_{j+1}p_{j+1}+b_jp_j+a_jp_{j-1},\qquad a_0=0,\quad a_j>0\ (j>0).
$$
The three-term relation follows by symmetry of multiplication and degrees. Let $J_n$ be its $n$-by-$n$ compression on degrees $0,\ldots,n-1$. The determinant recurrence gives the zeros of $p_n$ as its eigenvalues. They are positive by the quadratic form of multiplication, simple by recursion from the first coordinate. Thus $p_j(0)$ alternates in sign. Integration by parts gives
$$
 \begin{aligned}
 b_j &=w(0)p_j(0)^2/2 ,\\
 a_j &= j/(2a_j)-\sqrt{b_j b_{j-1}}\quad(j\ge1),\\
 a_j^2+b_j^2+a_{j+1}^2&=j+1/2.
 \end{aligned}\tag{2}
$$
For the three identities integrate the derivatives of $p_j^2w$, $p_jp_{j-1}w$ and $xp_j^2w$, respectively. In the second, the coefficient of $p_{j-1}$ in $p'_j$ is $j/a_j$ by leading coefficients. In the third, the coefficient of $p_j$ in $xp'_j$ is $j$.

All recurrence entries are $O(\sqrt{j+1})$. Under $p_j^2w$ the third moment is $O((j+1)^{3/2})$ by three applications of the recurrence. Cauchy–Schwarz, in the form $(\mathbb E X^2)^2\le\mathbb E X\,\mathbb E X^3$, now gives $b_j\ge c_0\sqrt{j+1}$ for a positive constant. The middle identity in (2) therefore puts the lower and upper limits $l,u$ of $a_j/\sqrt j$ strictly inside $(0,1/\sqrt2)$. With $g(x)=1/(2x)-x$, use the last identity to bound the two adjacent $b$'s from below at the upper limit and from above at the lower limit. This gives
$$
 g(u)\ge\sqrt{1-2u^2},\qquad g(l)\le\sqrt{1-2l^2}.
$$
Since $4x^2(g(x)^2-1+2x^2)=(6x^2-1)(2x^2-1)$, it follows that $u=l=1/\sqrt6$ and $b_j/\sqrt j\to 2/\sqrt6$.

Let $s_n$ be the top eigenvalue. The row-sum bound gives the upper estimate, and a unit vector constant on the last $\lfloor\sqrt n\rfloor$ coordinates, zero elsewhere, gives the lower estimate in
$$
 s_n\sim B\sqrt n,\qquad B=4/\sqrt6=\sqrt{8/3}.\tag{3}
$$
For a real unit top eigenvector $v$, $v_{n-1}^2=o(1)$. Indeed $2v_jv_{j-1}\le v_j^2+v_{j-1}^2$ bounds its eigenvalue by a weighted average of row sums. The last row is short of $B\sqrt n$ by $(1/\sqrt6+o(1))\sqrt n$.

Set $q=\sum_{j<n}v_j p_j$. Then
$$
 \int q^2w=1,\qquad (x-s_n)q(x)=a_n v_{n-1}p_n(x),\qquad
 \int (x-s_n)^2 q(x)^2 w(x)\,dx=o(n). \tag{4}
$$
In particular $q$ has the other $n-1$ zeros of $p_n$ as its roots, and the magnitude of its leading coefficient is at most $(a_1\cdots a_{n-1})^{-1}=\exp(-\tfrac12 n\log n+O(n))$.

## 3. The continuum, upper bound

The spectral probability law of $J_n$ at the first coordinate is a positive $n$-point rule with the same moments through $2n-1$. In the matrix product for any such moment a walk leaving the first $n$ coordinates and returning would need at least $2n$ steps. Let $X'$ have this law. By Taylor's theorem with integral remainder on the real axis,
$$
 \sup_{|t|\le T}|\mathbb E e^{itX}-\mathbb E e^{itX'}|
 \le \frac{T^{2n}}{(2n)!}\left(\mathbb E X^{2n}+s_n^{2n}\right)
 \le \exp(-n\log n+O_T(n)).
$$
Here $\mathbb E X^{2n}=\Gamma(n+1/2)/\sqrt\pi$. Take $n=\lceil(1+\epsilon)L/\log L\rceil$ and reflect $X'$ about $s_n$. The amplitude error is $o(\delta)$ and hence the triple error is at most $\delta$ eventually. The cost is $s_n-\mathbb E X$. Apply (3) and let $\epsilon\downarrow0$.

## 4. The continuum, matching lower bound

Put $S=\min(\sqrt{\log R},B\sqrt{L/\log L})$. Choose
$$
 n=\left\lfloor(1-\epsilon)^2 S^2/B^2\right\rfloor,\quad
 s=s_n\sim (1-\epsilon)S,\quad
 \alpha=h\lfloor T/(4nh)\rfloor\sim T/(4n).
$$
The last equivalence holds since $n=O(\log R)$. Factor $q(x)=C_n\prod_{j<n,\ j\ge1}(x-r_j)$ from (4). Replace the squared factors by their trigonometric versions
$$
 W(x)=C_n^2\prod_{j=1}^{n-1}\frac{2-2\cos(\alpha(x-r_j))}{\alpha^2}.
$$
The degree is at most $N/4$ and
$$
 \|W\|_A\le C_n^2(4/\alpha^2)^{n-1}\le \exp(n\log n+O_T(n)).
$$
Thus $\delta\|W\|_A=o(1)$ even in the crossover regime. Everywhere $W\le q^2$. On $[0,2s]$ we have $W\ge c_T q^2$ for a constant $c_T>0$. Indeed each sinc-squared factor in the ratio is at least $1-O_T(1/n)$, since $r_j\in[0,s]$. Use continuity at the roots. By (4), $A$ is bounded below by a fixed positive constant and the weighted distribution concentrates at $s$ in relative units.

A local bound on $W$ is essential. For $b=(1+\eta)s$,
$$
 \sup_{[0,b]}W\le \sup_{[0,b]}q^2\le C\, n^4 e^{b^2}/b . \tag{5}
$$
To check it, put $x=b(1+\cos\theta)/2$. The resulting trigonometric polynomial for $q$ has Fourier coefficients at most its maximum absolute value $D$ on the interval. The derivative is bounded by $n^2D$. Thus the modulus is at least $D/2$ on an angular interval of length at least $1/(2n^2)$, whose image has length at least a constant times $b/n^4$ even at an endpoint. Integrate $q^2 w$ there.

If $m\le(1-2\epsilon)S$, take $\eta>0$ small enough for $c<(1-\eta)s$ and $b<(1-\epsilon/2)S$. By the [localization lemma](REVERSE.md#5-how-to-detect-small-amounts-of-mass) and (5),
$$
 m\ \ge\ (R-O(s))\frac{\mathrm{const}\cdot b}{n^4}\exp(-b^2).
$$
The right side grows faster than $S$ since $S^2\le\log R$. This proves the contradiction and the first row of (1).

## 5. What is established elsewhere

[Wu and Yang](https://arxiv.org/abs/1807.07237) use moments and positive quadrature to estimate Gaussian mixtures. [Ma, Wu and Yang, section 3](https://arxiv.org/pdf/2404.08913#page=9) use moment matching for approximation by finite Gaussian mixtures. [Capitao-Miniconi, Gassiat and Lehéricy](https://arxiv.org/abs/2304.09452) study statistical support and distribution inference from noisy observations. Those results involve different observation channels, distributions or losses. Neither the Gaussian rule nor the half-Hermite edge is being claimed as new. The candidate result is the joint limiting cost in (1) for *opposite* orientation with finite-window complex overlaps, including the different behavior under discretizing the spectrum. This is a written proof using the Lean-checked [comparison theorem](ModularTime/TriangleRecovery.lean). [Numerical checks](verification/reverse.py) cover its analytic ingredients.
