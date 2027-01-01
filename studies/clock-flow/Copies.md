# How many copies rescue an almost perfect record?

[Study 26](README.md) · [Missing-digit clock](DateGuess.md)

For the unmodified digit model of odd base $b\ge5$, let $G_{N,d}$ be the optimal success probability for a uniform choice from $N$ consecutive integer dates on $d$ independent copies, all shifted together. Write $\gamma=|\mathbb E e^{-2\pi i X}|$. For **each fixed target** $0<p<1$, the smallest copy count with $G_{N,d}\ge p$ obeys
$$
\boxed{\quad d_p(N)=\frac{\log\log N}{-2\log\gamma}+O_{b,p}(1).\quad}
$$
This is slow growth. For every fixed copy count the success tends to zero. A growing supply can reverse this, without a change in the law or a more accurate binary pointer. For a different family where even the errors vanish at late times, see [Decay](Decay.md). The formula here is asymptotic in the length of the date list at fixed base. The additive error can depend on the model and target. It does not price the laboratory needed to implement a collective measurement.

## The two measurement bounds

Write $F(t)=\mathbb E e^{-2\pi i tX}$ and let $k$ be of order $\log_b N$. There are constants depending only on $b$ such that for large $N$
$$
G_{N,d}\le\frac{C_b}{(\log N)\gamma^{2d}},\qquad
1-G_{N,d}\le\exp(C'_b(\log N)\gamma^{2d})-1
$$
with the second estimate required only for all sufficiently large $d$. These imply the claim by taking $d$ a sufficiently large constant below or above the displayed transition. More copies cannot hurt because they may be discarded.

For the first bound improve [the finite filter](DateGuess.md) by taking powers **after** estimating the one-copy covariance. For $l>j$ the one-copy product moment $a=F(b^l-b^j)$ differs from $\gamma^2$ by at most $4\pi b^{j-l}$. Both numbers have modulus at most $\delta=1/(b-1)$. Thus
$$
|a^d-\gamma^{2d}|\le d\delta^{d-1}4\pi b^{j-l}\le 4\pi b^{j-l}.
$$
The row sums of absolute centered correlations are bounded independently of $d$. Use $k=1+\lfloor\log_b N\rfloor$ in (2) of [DateGuess](DateGuess.md).

For the second bound let $G$ be the matrix of inner products of the candidate states. The standard basis measurement on the columns of $\sqrt G$ has error the sum of the squared off-diagonal moduli divided by $N$. Therefore
$$
1-G_{N,d}\le\frac{\|\sqrt G-I\|_F^2}{N}
\le\frac{\|G-I\|_F^2}{N}
\le 2\sum_{n=1}^{N-1}|F(n)|^{2d}.
$$
The middle inequality holds on each eigenvalue. We need a count of large overlaps that respects the structure of the integer dates.

## The largest overlaps

Use centered digits $a\in\{-m,\ldots,m\}$, $m=(b-1)/2$, to represent **integers**. These are distinct from the random digits used in $X$. Every integer has a unique finite expansion, by selecting the centered residue and dividing the remainder by $b$. For $n=\sum_{j\ge1}a_j b^{j-1}$ set $x_0=0$, $x_j=(x_{j-1}+a_j)/b$. Thus $x_j$ represents $n/b^j$ modulo one and $|x_j|\le1/2$. Put
$$
f(x)=\frac1{b-1}\sum_{r=0,\ r\ne m}^{b-1}e^{-2\pi i r x}.
$$
Independence gives $|F(n)|=\prod_{j\ge1}|f(x_j)|$. Every nonzero letter $a_j$ costs a factor at most $\rho<1$, the maximum of $|f|$ on $1/(2b)\le|x|\le1/2$. Indeed the random digits include both 0 and 1.

If $b\nmid n$, the first factor is $1/(b-1)$ and $|x_j|\ge b^{-j}$ for every $j$. At $j\ge2$ the factor is maximized by $|x_j|=b^{-j}$. To see this, remove the middle phase from $f$. The real result is the average of the cosines at frequencies $1,\ldots,m$. On $[0,1/(b-1)]$ it decreases strictly from 1 to $-1/m$ (sum the roots at the endpoint). For $1/(b-1)\le x\le1/2$ its absolute value is bounded by
$$
\frac{1+1/\sin(\pi x)}{b-1}\le \frac12+\frac1{b-1}\le\frac34
$$
using the geometric sum. At $b^{-j}$ the cosine average is at least $\cos(\pi(b-1)/b^2)>3/4$. This proves the maximum. Consequently
$$
\max_{b\nmid n}|F(n)|=\gamma,\qquad
\sup_{b\nmid n,\ n\ne\pm1}|F(n)|\le\gamma_*<\gamma .
$$
For the strict gap take the first letter different from the expansion of the closest sign of 1. If $|a_1|>1$ the second argument has magnitude at least $2/b^2$. Otherwise, at the first later nonzero letter the magnitude is at least $(1-1/b)/b$. In both cases that factor is uniformly below the maximizing one by the same bounds. All other factors are bounded by the maximizing factors.

## Counting separated groups of nonzero letters

Take $k=\lceil\log_b(2N+1)\rceil$. All $|n|<N$ fit among the centered words of length $k$. Append infinitely many zeros. Write $h=\lceil\log_b d\rceil$ for $d\ge2$. Group consecutive nonzero letters together if they have fewer than $h$ intervening zeros, continuing transitively. Assign each group its internal zeros and the first $h$ zeros after its last letter. These segments are disjoint, including for the final group because of the appended zeros.

At the start and end of a segment the argument has magnitude at most $1/(2d)$. For length $L$ and initial argument $x$, the final argument is $y=(x+n')/b^L$, where $n'$ is the centered integer encoded within the segment, $b\nmid n'$. The product of its factors is exactly
$$
\frac{|F(x+n')|}{|F(y)|}
$$
by splitting off $L$ digits in the random expansion. Since $F$ is $2\pi$-Lipschitz and $F(0)=1$, the product is at most $\gamma+O_b(1/d)$, improved to $\gamma_*+O_b(1/d)$ for at least two nonzero letters. The latter uses uniqueness of centered expansions. With $r$ nonzero letters it is also at most $\rho^r$.

For a specified starting position sum the **$2d$th powers** of these product bounds over possible segments.

* One nonzero letter has at most $b$ choices, with total $O_b(\gamma^{2d})$ since $(1+C/d)^{2d}$ stays bounded.
* Choose a fixed integer $R\ge2$ so that $\rho^R<\gamma$. For $2\le r<R$ there are at most $(bh)^r$ choices. The strict gap makes their total $o(\gamma^{2d})$.
* For $r\ge R$ the sum is bounded by $\sum_{r\ge R}(bh\rho^{2d})^r=o(\gamma^{2d})$.

Unused zeros cost at most one. Sum over subsets of the $k$ possible starts, overcounting by allowing even inconsistent overlaps between segments. The empty set gives the single zero word. Thus
$$
2\sum_{n=1}^{N-1}|F(n)|^{2d}
\le(1+C\gamma^{2d})^k-1\le\exp(Ck\gamma^{2d})-1 .
$$
This supplies the upper bound on the required number of copies. Both estimates apply to the date problem with errors. Exact identification without any possibility of a mistake remains impossible against the entire infinite list at every finite $d$.

This is a written proof. It uses the finite measurement inequality in [DateGuess](formal/DateGuess.lean) and the averaging bound in [DateAverage](formal/DateAverage.lean).
