# What if the source changes between trials?

**It can change its strategy, but it still has to obey one inequality.** In the [one-clock test](PATTERN.md), give each observer a clock with $m$ energy levels. Let a stationary source choose a different hidden system, preparation and delivery device before each trial. Assume the source has at most $d$ hidden levels on every trial. Its choice must be independent of the observers' two private numbers.

The difficulty is that a source could be wrong at one setting today and at a different setting tomorrow. To test the average, compare a peak to a **weighted sum** of nearby settings. Every source in the allowed class must obey the same comparison.

## Three clock levels and two hidden levels

Write $p_n$ for the probability that both people say yes when both choose $n$. With $m=3$ and $d=2$ the inequality is

$$
 3p_3 \le 2(p_1+2p_2+2p_4+p_5).
$$

Independent clock and meter pairs predict $p_3=1/9$ and all four other terms zero. The difference is measurable in principle. If each of those five probabilities is known to within strictly less than $1/45$ of its prediction, **even a random mixture of two-level stationary sources is impossible**. A [single two-level source](PATTERN.md) attains the boundary.

## The general rule

Let $n$ run over shared choices from 0 through $2m-1$. Order the entries in a square, with $p_m$ on the diagonal. The [linear inequality](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Pattern.Budget.fixed_phases) is

$$
 m^2 p_m \le d \sum_{j=0}^{m-1}\sum_{i=0}^{m-1} p_{m-j+i}.
$$

The $m$ diagonal terms contribute $m p_m$. If every other term is at most $\delta$ and $p_m\ge 1/m^2-\delta$, rearrangement gives the [error floor](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Pattern.Budget.lower) for $1\le d<m$,

$$
 \delta \ge \frac{m-d}{m^2(m-d+d(m-1))}.
$$

For a fixed device it suffices to count the **distinct phases** of the hidden energy levels for one turn. The lower bound even allows an arbitrary joint detector. A [finite lottery](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Pattern.Budget.mix) preserves the inequality by addition. By continuity of finite sums it also survives limits of the resulting probability tables. That last observation is a mathematical deduction. The bound is on each draw. An average budget or a device that learns the settings in advance would be a different problem.

## Why it works

For a common setting $n$, stationarity transfers the turn onto the hidden levels. The probability has the form $\sum_v |f_v(n)|^2$, with each amplitude a sum of at most $d$ exponentials $z^n$ at the same allowed phases. Make a matrix $M_{ij}=f_v(m-j+i)$ for each amplitude. Each column belongs to the span of the $d$ vectors $(1,z,\ldots,z^{m-1})$. For the orthogonal projection $P$ onto this span, $PM=M$. Cauchy–Schwarz gives

$$
 |\operatorname{tr}M|^2=|\operatorname{tr}(PM)|^2\le d\sum_{ij}|M_{ij}|^2.
$$

The trace equals $m f_v(m)$. Sum over $v$. The [Lean proof](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Harmonics.amplitude_bound) expands the columns in an orthonormal basis and allows complex matrices without any symmetry condition. The rank argument is standard. In the special case of Gram matrices it is closely related to the [Welch bound discussed by Thill and Hassibi, Theorem 1](https://arxiv.org/pdf/1509.05087). The application here places the limit on the unturned part of a stationary source, with all the controlled equipment free to be larger.

[Try the probabilities](PATTERN.md) · [Return to the main question](REVIEW.md)

## Lean proofs
* [Bound the squared trace by the dimension of the column space](../../explainer/index.html#source/studies/formal/ClockInterveneTrace.lean)
* [An inequality for all hidden spectra](../../explainer/index.html#source/studies/formal/ClockInterveneLinear.lean)
* [Apply the bound to stationary meter deliveries](../../explainer/index.html#source/studies/formal/ClockInterveneRandomize.lean)
