# A reliable record with arbitrarily bad date information

[Study 26](README.md) · [Exact record](Latch.md) · [Error and energy](LatchNoise.md) · [Unambiguous date test](Supply.md) · [How many copies suffice?](Copies.md) · [Vanishing errors](Decay.md)

Does the clock forced by one permanent bit survive small errors? **No, even if the error bound holds forever.** For any $\epsilon>0$ a closed, pure-state model with a fixed binary pointer has all the following properties.

* The pointer starts certainly blank. At **each** positive integer delay the probability of reading blank is at most $\epsilon$.
* Its Hamiltonian is bounded and nonnegative. Its mean energy is exactly $\pi\hbar/T$, the minimum for the perfect record at spacing $T$.
* Give an observer the **whole system**, even any fixed number of independent copies delayed by the same amount. When the true date is uniform on $0,\ldots,N-1$, the largest probability of identifying it goes to **zero** as $N\to\infty$. The observer can redesign the joint measurement for each $N$.
* Even certifying a single specified date, with any positive chance of a conclusive answer and no false positives at all later dates, is impossible.

The model allows measurements at alternative dates on fresh preparations. Repeated interventions on one copy are a different test. A precise mathematical distinction is between detecting *departure from one state* and recovering a date. This also separates two orders of limits. For any **fixed finite** list the overlaps go to zero with $\epsilon$ and the states become nearly perfectly distinguishable. The conclusion reverses when the list grows first.

## How much can any date reader recover?

Let $U$ be the step, $v$ a unit vector and $\mu$ its spectral probability on the circle. Write $\mu=w\,m+\mu_s$ for its absolutely continuous and singular parts relative to normalized arc length $m$. Let $G_N$ be the best average probability of a correct date, allowing mistakes. Then
$$
\boxed{\displaystyle \lim_{N\to\infty}G_N=\left(\int\sqrt{w}\,dm\right)^2.} \tag{1}
$$
For unambiguous readout of **all** integer shifts with uniform success the answer was instead $\operatorname{ess\,inf}w$ in [Supply](Supply.md). For example, a density uniform on an arc of fractional length $r<1$ gives limiting guess probability $r$ and zero uniform unambiguous success. Formula (1) is for pure states. The same spectral distribution alone need not determine the answer for mixtures. For related asymptotics in a particular family of pure states see [Quantum Change Intervals](https://arxiv.org/abs/2608.24543).

**Lower bound.** Compress to the cyclic subspace $L^2(\mu)$ with $v=1$, $U$ multiplication by $z$. Project off the singular part and map $f$ to $\sqrt w f$ in $L^2(m)$. Measure in the Fourier basis $z^j$. The correct probability at every date is the right side of (1). Assign any failures or out-of-range answers to legal guesses.

**Upper bound.** Take near-optimal effects $M_0,\ldots,M_{N-1}$, extending the list by zero. Define
$$
D_j^{(N)}=\frac1N\sum_{k=0}^{N-1}U^{-k} M_{k+j} U^k,\qquad j\in\mathbb Z .
$$
Their sum is identity and the expectation of $D_0^{(N)}$ in $v$ is the achieved mean success. Take a subsequence approaching the upper limit and then a simultaneous weak operator limit for each $j$. This uses just a countable dense set in the cyclic space and uniform boundedness. All finite sums of limiting effects are at most identity. Shifting the averaging window changes only two boundary terms, so $D_j=U^jD_0 U^{-j}$. Mass may escape the limit.

Define a contraction $K h=(\sqrt{D_0}U^{-j}h)_{j\in\mathbb Z}$ into square summable vectors. Its squared norm is the sum of the limiting effect probabilities. It intertwines $U$ with the bilateral shift. Fourier transform $Kv$ into a vector-valued function $g$ on the circle using basis $z^j$. For every Laurent polynomial $p$,
$$
\int |p|^2\|g\|^2\,dm=\|Kp(U)v\|^2\le\int|p|^2\,d\mu .
$$
Uniform approximation of square roots of continuous positive tests gives $\|g\|^2m\le\mu$, hence $\|g\|\le\sqrt w$ almost everywhere. The limiting success is the squared norm of the zeroth coefficient $\int g\,dm$. This proves (1), including singular continuous laws. No smoothness or summable-overlap assumption is needed.

**A finite-copy alternative.** For $d$ copies replace $\mu$ by the law of the product of $d$ independent phases, the convolution $\mu^{*d}$. Either (1) vanishes at every finite $d$, or some finite number of copies permits unambiguous readout with positive uniform probability. Indeed a nonzero absolutely continuous part dominates a positive multiple of the indicator of a positive-measure set. Convolve that lower bound with itself. Continuity of translations in $L^2$ gives a continuous nonzero density, bounded below on an open arc. Sufficiently many sums of that arc cover the circle with interior to spare, giving a continuous strictly positive lower bound everywhere. Use [the pure supply criterion](Supply.md). Independent blocks can then drive the conclusive probability to one exponentially. This is a statement about repeated preparations with a common displacement.

## A clock with one missing digit

Choose an odd integer $b\ge3$ with $1/(b-1)^2\le\epsilon$. Use independent base-$b$ digits $D_j$ uniform on $\{0,\dots,b-1\}$ **except** for the middle digit. Set
$$
X=\sum_{j\ge1}D_j b^{-j},\qquad H=2\pi\hbar X/T.
$$
Here $H$ is multiplication on the probability space, the seed is the constant function 1, and the pointer is the [fixed controlled flip](LatchNoise.md) with the Hamiltonian conjugated once. Thus allowing access to the pointer does not change the Gram matrix of the dates. Reflection gives $\mathbb E X=1/2$. Specifying $k$ digits costs probability $(b-1)^{-k}$, and the corresponding cover of the support has length $((b-1)/b)^k$. The law is nonatomic and singular.

Write $F(n)=\mathbb E e^{-2\pi i nX}$. For any nonzero integer $n=b^k m$ with $b\nmid m$, digit $k+1$ averages a nontrivial character over all residues except one. Its modulus is $1/(b-1)$. Other factors have modulus at most one. Thus the false blank probability $|F(n)|^2$ meets the bound.

The crucial fact for **every** finite copy count $d$ is
$$
F(b^k)^d=c^d,\qquad c=F(1)\ne0 .
$$
The first digit contributes a nonzero factor, and the remaining phase lies in an arc of length $2\pi/b<\pi$. On the product space the variable $e^{-2\pi i b^k(X_1+\cdots+X_d)}$ depends only on the digits after position $k$. It is independent of any fixed finite prefix for large $k$. By density of finite-prefix functions in $L^1$, integration against any fixed integrable weight tends to $c^d$ times the integral of that weight. If the product phase law had a nonzero absolutely continuous component, use as weight the indicator of the complement of a null set carrying its singular component. The Riemann–Lebesgue lemma gives zero there, a contradiction. Hence (1) vanishes for every fixed $d$.

The same argument gives weak convergence of the state at date $i+b^k$ to $c^d$ times the state at $i$. A bounded measurement operator annihilating all later vectors must annihilate this one. This is stronger than ruling out a uniformly successful apparatus. There is no certifying click even at one date.

## A finite inequality behind the failure

Let $v_i=U^i v$. For finite offsets $S$, coefficients $a_l$ and $p(z)=\sum_{l\in S}a_l z^l$, put $r=\|v-p(U)v\|^2$. For any finite list $I$ and any set $J$ containing $I+S$, the effects $M_i=A_i^*A_i$ of a date measurement obey
$$
\sum_{i\in I}\|A_i v_i\|^2\le
2|I|r+2|J|\sum_{l\in S}|a_l|^2 . \tag{2}
$$
Approximate $v_i$ by $\sum_l a_l v_{i+l}$, split the squared norm at a cost of a factor two and apply Cauchy–Schwarz to the sum. Each destination $j$ can cost at most $\sum_i\|A_i v_j\|^2\le1$.

For the digit model, take the average of $k$ later shifts $b^j$, $0\le j<k$, divided by $c^d$. Their centered functions have a summable correlation bound. For $j<l$, truncate the earlier phase at digit $l$ in each copy. The change is at most $2\pi d b^{j-l}$. The truncated phase is independent of the later phase. Its covariance with the later phase vanishes, bounding the original covariance in modulus by $4\pi d b^{j-l}$. Thus
$$
r\le\frac{1+8\pi d/(b-1)}{k|c|^{2d}},\qquad
\sum_l|a_l|^2=\frac1{k|c|^{2d}}.
$$
With $b^{k-1}\le N$ we can take $|J|\le 2N$. This gives a direct finite upper bound of order $1/\log N$ at fixed $b,d$, without the representation argument in (1). The constants can be very large. This bound is not a prediction that small experiments will see the failure.

## Can a lower energy budget fix it?

Even the **infimum** mean energy for the noisy integer problem in [LatchNoise](LatchNoise.md) is unchanged if all finite copy counts are required to fail the date test. The following approximation makes that statement precise.

Fold any feasible law to $[0,1)$, which preserves the integer tests and can only reduce the mean. Smooth it on the circle by a normalized Fejér kernel of order $R$ translated right by $h=R^{-1/3}$. The resulting polynomial density $p$ has nonconstant Fourier coefficients at most $\sqrt\epsilon$ in modulus. Its mean approaches the folded mean even for mass at zero. Indeed the kernel places all but $O(1/(Rh^2))$ of its mass within $h/2$ of $h$ by the sine formula. Addition modulo one therefore converges in probability from the right at each fixed point in $[0,1)$, and the variable is bounded.

Take $M>2\deg p$, an independent uniform $J$ in $\{0,\ldots,M-1\}$ and $Z=(J+X)/M$. Tilt this law by $p(Z)$. The Fourier coefficients before tilting vanish except at multiples of $M$, where they equal $F(n/M)$. Each frequency after tilting has at most one contributing term. This proves exact normalization and the same nonzero-frequency bound. The mean converges to $\int_0^1 z p(z)\,dz$ by Riemann sums as $M$ increases. For the new law use shifts $M b^k$. The preceding tail argument allows any integrable weight, so it applies after the tilt and for every fixed tensor power. This proves equality of the infima. There is no claim of an attained minimum.

The distinction depends on access to arbitrarily large dates and the spectral type allowed for the Hamiltonian. In a model restricted to absolutely continuous excitations, such as the off-vacuum space in [Matter](Matter.md), this counterexample is excluded. Formula (1) then gives a strictly positive limit for each fixed pure excitation. The physical selection of the spectrum matters.

## Finite checks and proof boundary

At $b=11$ the probability of a false blank is at most **1%**. For 729 possible dates the [numerical example](checks/date_guess.py) puts the optimum between 83.7% and 88.8% on one copy, and between 99.96% and 99.98% on two. Both long-window limits are zero. A short trial can therefore give little warning.

For the finite test write $X$ for the positive square root of the date Gram matrix. Its columns have the same Gram matrix as the dates. Measuring the standard basis gives mean success $\sum_j X_{jj}^2/N$. For the upper bound, $X|j\rangle\langle j|X\le X_{jj}X$ by Cauchy–Schwarz. Pair with the $j$th measurement effect and sum, giving $(\max_j X_{jj})\operatorname{Tr}(X)/N$. The script computes both bounds in floating point. It also tests the moment bound and the approximation error for one to three copies.

[DateGuess](formal/DateGuess.lean) proves (2) for arbitrary contractions with the stated measurement budget and rules out a certifying click given approximation by later vectors. [DateAverage](formal/DateAverage.lean) proves the averaging estimate from the sum of centered correlations, the normalization of coefficients and the finite-window scaling. The spectral formula, digit construction, probabilistic correlation estimate, limiting arguments and equality of infima use the written proofs.
