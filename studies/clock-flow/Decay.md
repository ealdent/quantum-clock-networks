# If a record keeps getting better, must it contain a clock?

[Study 26](README.md) · [Exact bit](Latch.md) · [Guessing the date](DateGuess.md) · [Preparation criterion](Supply.md)

**Convergence to a perfect record is insufficient.** The binary memory below is certainly blank at zero. Its false-blank probability tends to zero through **all real delays**, and can be made uniformly as small as desired from one tick onward. Even given the whole device and any fixed number of copies, the best chance of naming an unknown integer date tends to zero as the date range grows. No measurement can even certify one date against all later dates.

**Any inverse power of the integer delay suffices** in the opposite direction. If the false-blank probability is $O(n^{-\alpha})$ for any $\alpha>0$, some finite number of copies allows unambiguous identification of every integer date. There may be inconclusive outcomes, but their probability can be made arbitrarily small at a finite copy count, uniformly in the date. This is a sufficient rate, not a necessary one.

Both statements concern a closed pure preparation, time-independent unitary evolution, one fixed pointer and measurements on independently delayed preparations. Copies experience the same delay. The conclusion permits an arbitrary joint measurement. A stationary mixture may have the same energy distribution as a coherent seed and behave quite differently. If a purification was used, access to it matters.

## A sufficient condition on the return errors

Let $e_n$ be the probability that the originally certain blank is still reported at tick $n>0$. Let $F(n)=\langle v,U^n v\rangle$ be the autocorrelation of the prepared state. We have $|F(n)|^2\le e_n$ by [the blank test](LatchNoise.md). Suppose for some real $s>0$ that $\sum_{n\ge1} e_n^s<\infty$. Choose integers $d\ge 2s$. Then
$$
R_d=2\sum_{n\ge1}|F(n)|^d\longrightarrow0 \qquad (d\to\infty).
$$
Indeed $|F(n)|=1$ would imply exact recurrence at all multiples of $n$ by equality in Cauchy–Schwarz, contradicting the summability. Use dominated convergence. If all errors are at most $\epsilon<1$, the explicit bound is $R_d\le 2\epsilon^{d/2-s}\sum e_n^s$ for $d>2s$.

On $d$ copies, the sum of absolute off-diagonal entries of each row of **any finite date Gram matrix** is at most $R_d$, counting both signs. Thus its quadratic form is at least $(1-R_d)$ times the identity form. Bound each cross term with $2|a_i a_j|\le |a_i|^2+|a_j|^2$. Whenever $R_d<1$, the [contraction construction](Supply.md) gives a uniform unambiguous test with success at least $1-R_d$ on the whole integer line. This argument needs no guess about the spectral type. It cannot by itself implement the joint detector in a bounded room.

## Where convergence alone fails

Use normalized arc length $m$ on $0\le x<1$. Choose $0<a_j\le\tau<1/2$ for $j=0,1,\dots$. Consider the weak limit $\mu$ of probability densities
$$
P_k(x)=\prod_{j=0}^{k-1}\left(1+2a_j\cos(2\pi 5^j x)\right).
$$
This is a classical Riesz product. For the harmonic-analysis context see [Peyrière, Étude de quelques propriétés des produits de Riesz](https://numdam.org/articles/10.5802/aif.557/). The claims needed here follow directly.

The factors are nonnegative. Signed sums of $5^j$ with digits in $\{-1,0,1\}$ have unique representations, even if digits through $\pm2$ are permitted. Reduce a difference modulo five and continue. The constant coefficient is 1. A signed sum with largest nonzero index $j$ has modulus between $5^j-\sum_{l<j}5^l$ and $5^j+\sum_{l<j}5^l$. Hence each Fourier coefficient stabilizes. Approximation of continuous functions by trigonometric polynomials on the circle gives the weak limit. Its moments $F(n)$ are zero for missing sums and otherwise equal the product of the $a_j$ at the occupied digits. Taking $d$ copies raises each coefficient to the $d$th power. Equivalently use the same construction with $p_j=a_j^d$.

Take a state constant 1 on $L^2(\mu)$, with Hamiltonian $2\pi\hbar x/T$ and the [fixed binary pointer](LatchNoise.md) attached by a single conjugation. Its blank probability is $|F(t)|^2$, where $F(t)=\int e^{-2\pi i t x}\,d\mu(x)$ and $t$ is in ticks. Its integer false blanks are bounded by $\tau^2$.

### A classification for this family

| Required capability on $d$ copies | Necessary and sufficient condition |
| --- | --- |
| Positive limiting probability of guessing a uniform integer date | $\sum_j a_j^{2d}<\infty$ |
| Positive uniform probability of an unambiguous date on the entire integer line | $\sum_j a_j^d<\infty$ |

For the first positive direction, the product with amplitudes $p_j$ has squared $L^2$ norm $\prod_{j<k}(1+2p_j^2)$. Indeed the squared factors have digits of size at most two, so only their constants contribute. Under square summability the norms stay bounded. Weak compactness in $L^2$ identifies the limiting probability with a density. Apply [the optimal guessing formula](DateGuess.md).

For the unambiguous direction, summability gives uniform convergence of the products and a positive lower bound $\prod_j(1-2p_j)$. This is the exact essential infimum since at $x=1/2$ every cosine is $-1$. Conversely test domination of $q\,m$ against the nonnegative polynomial $\prod_{j<k}(1-\cos(2\pi 5^j x))$. Its uniform integral is 1. Under the product law its integral is $\prod_{j<k}(1-p_j)$ by the same digit calculation. Thus $q=0$ if the sum diverges. The link with unambiguous discrimination is the pure supply criterion.

### A direct finite bound for failure

Let $v_i$ denote the joint state of $d$ copies at date $i$, including any pointer. For $r_j=5^j$ the moment rule gives
$$
\langle v_i,v_{i+r_j}\rangle=p_j,\qquad
\langle v_{i+r_l},v_{i+r_j}\rangle=p_l p_j\quad(l\ne j).
$$
Thus $v_{i+r_j}-p_j v_i$ are mutually orthogonal with squared norms $1-p_j^2$. With $W_k=\sum_{j<k}p_j^2$,
$$
\left\|v_i-\sum_{j<k}\frac{p_j}{W_k}v_{i+r_j}\right\|^2
=\frac{\sum_{j<k}p_j^2(1-p_j^2)}{W_k^2}\le\frac1{W_k}.
$$
The squared coefficients sum to $1/W_k$. For $N\ge5^{k-1}$, all destination dates for the first $N$ inputs lie in a window of size $2N$. [The finite measurement inequality](DateGuess.md) gives
$$
G_{N,d}\le 6/W_k .
$$
When the square sum diverges this tends to zero even for a different measurement at each $N$. Also every vector lies in the closed span of its strict successors. A conclusive operator that annihilates those successors annihilates the original vector. This proves the missing negative direction of the table and the stronger one-date impossibility.

### An example that passes every late real-time test

Choose $a_j=\tau/\log(j+3)$. Then $a_j\to0$ but every positive power sum diverges. All nonconstant moments tend to zero at large integer frequencies by the largest occupied digit. None of the finite tensor powers gives usable long-window dating.

The same decay holds at arbitrary real frequencies. There are no atoms, since the mean of $|F(n)|^2$ for $1\le n\le N$ tends both to zero and to the product measure of the diagonal, by the bounded geometric averages. Thus for any fixed $0\le u\le1$, $e^{-2\pi iux}$ can be approximated in $L^1(\mu)$ by periodic trigonometric polynomials. Smooth the seam on an interval of arbitrarily small mass and then use uniform approximation. Multiplying by $e^{-2\pi i n x}$ gives $F(n+u)\to0$. The functions of $u$ are uniformly $2\pi$-Lipschitz, so the convergence is uniform by finite nets. Reflection symmetry and absence of seam mass give mean energy $\pi\hbar/T$.

For every $t\ge1$, $|F(t)|<1$ since the level sets of the phase on this band are finite. Continuity and decay give $\sup_{t\ge1}|F(t)|=r<1$. To attain any prescribed uniform false-blank ceiling $\epsilon>0$ on that ray, take a **fixed** block of $D$ copies with $r^{2D}\le\epsilon$. Attach one pointer to the joint seed ray, with the conjugated sum Hamiltonian. Its mean is $D\pi\hbar/T$ and its norm is at most $2D\pi\hbar/T$. Any further finite number of blocks is still a finite power of the original spectral law, so the dating impossibility survives. This construction controls marginal readouts after the tick. It does not impose a bound on premature writes at negative delays or realize an indefinitely repeated invasive measurement.

## What the proofs check

[DateRecovery](formal/DateRecovery.lean) proves the Gram lower bound for all finite combinations from the row budgets. [DateDigits](formal/DateDigits.lean) proves the frequency separation and constant-term test. [DateWeighted](formal/DateWeighted.lean) constructs the orthogonal residuals and weighted approximation. [DateThreshold](formal/DateThreshold.lean) derives the window bound for arbitrary measurement contractions with the stated budgets and the impossibility of one conclusive outcome for unbounded peak sums. The product measure, its Fourier interpretation, convergence arguments and physical realizations are written. [date_decay.py](checks/date_decay.py) tests 27 finite products, including convolution powers, the two distinct spectral tests and the weighted filters.
