# When do two signals suffice for a spectral entropy?

This extension concerns pure signals and the Rényi entropy $H_\alpha$ of their **average**. At order one this equals the Holevo information. Other orders here are spectral statistics and should not be given that operational meaning without a separate argument.

There are two distinct critical orders.

| Order | What follows under a path length bound $L>0$ |
|---|---|
| $0<\alpha\le 1/3$ | The supremum is infinite, even on arbitrarily short paths. |
| $1/3<\alpha\le 1/2$ | The supremum is finite, but no two signals are optimal at any positive length. |
| $1/2<\alpha<1$ | Two equiprobable endpoints are optimal on an explicit nonempty short interval depending on $\alpha$. |
| $1\le\alpha<2$ | Two endpoints are optimal at least through $1.2242689$ radians. |
| $2\le\alpha\le\infty$ | Two endpoints are optimal through $\pi/2$. |

The [spectral note](local/README.md) proves the finiteness threshold and the last two rows. We give the remaining short-interval dichotomy here.

## Orders strictly between one half and one

Use the central projection bound from that note. Put $R=\tan(L/2)$ for $L<\pi/2$. It suffices that
$$
2\alpha-1\ \ge\ (1-\alpha)R^2+\alpha R^{2(1-\alpha)} .
$$
For a nontrivial spectrum write it as $(1,a b_1^2,a b_2^2,\ldots)/(1+at)$ where $a\le R^2$, $\sum b_i=1$, $t=\sum b_i^2$. Concavity of $x^{2\alpha-1}$ gives $\sum b_i^{2\alpha}\le t^{2\alpha-1}$ by Jensen under weights $b_i$. Hence
$$
\sum\lambda_i^\alpha\le
\frac{1+a^\alpha t^{2\alpha-1}}{(1+at)^\alpha}.
$$
Differentiating in $t>0$ shows that this is nondecreasing precisely where
$2\alpha-1\ge(1-\alpha)at+\alpha a^{1-\alpha}t^{2-2\alpha}$, guaranteed by the hypothesis. At $t=1$ the expression increases with $a\le1$, so the upper bound is attained by the binary endpoints. The sufficient condition holds for all sufficiently small positive $L$ at each fixed $\alpha>1/2$ in this range.

## Orders at most one half

Fix $0<L\le\pi/2$ and set $d=\sin^2(L/2)$, $b=1-d$. In the symmetric three-state construction in [Curves.md](Curves.md) take middle weight $p\downarrow0$ and endpoint overlap $r=\cos L+2dp$. Keep both adjacent angles equal to $L/2$. The antisymmetric eigenvalue is $u=d(1-p)^2$ and the other two have sum $1-u$ and product $dp^2(1-p)>0$. Thus the new small eigenvalue is asymptotic to $(d/b)p^2$ and the two remaining eigenvalues change by $O(p)$. For $\alpha<1/2$ its contribution of order $p^{2\alpha}$ wins over those changes.

For $\alpha=1/2$ the sum of square roots is exactly
$$
\sqrt d(1-p)+\sqrt{1-d(1-p)^2+2p\sqrt{d(1-p)}}.
$$
Its right derivative at zero is $-\sqrt d+(d+\sqrt d)/\sqrt b>0$. Hence the third state helps even at the critical order and at arbitrarily short length. No other binary code does better than the equally weighted maximally separated binary pair, by the two-eigenvalue determinant formula. For $L>\pi/2$ use the construction at $\pi/2$ to exceed the binary ceiling $\log2$.

This proves that a positive interval of exact binary optimality exists **if and only if** $\alpha>1/2$. It does not assert where that interval ends. These arguments are written proofs using the separately verified components of the central projection inequality.
