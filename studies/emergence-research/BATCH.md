# What does repeating the clock experiment certify?

The [two-clock experiment](../frontiers/PULSES.md) uses private reversible turns. For independent clocks and meters it predicts two fair signs per trial, agreeing with probabilities $75\%,50\%,50\%,25\%$. Consider an alternative stationary preparation with a controlled part $X$ and an additional input $Y$ outside the turns at the meter machine, as in [the one-trial calculation](BYPASS.md). We price their initial quantum mutual information. In this note the data to match are the **entire conditional joint law of every pair of signs**, including independence across trials, for **every** allowed string of private settings.

Here are the proposed results for $n$ tests, in bits. “Cost” denotes the infimum over finite systems. The formulas in the proofs use natural logs.

| Assumptions | Cost to reproduce the independent data exactly |
|---|---:|
| Independent preparations, binary settings | $0.188722\ldots\, n$ |
| One stationary preparation, binary settings, all links processed together | $J_n/\log 2$, increasing to **one bit** |
| One stationary preparation, binary settings, each answer required before the next settings are chosen | **Same** $J_n/\log 2$ |
| One stationary preparation, $g$ equally spaced settings per arm | $\log_2 \min(g/\gcd(g,2),\sqrt n)+O(1)$ |
| One stationary preparation, all angles | $\tfrac12\log_2 n+O(1)$ |

In particular, independent-looking output data and fresh private settings do **not** imply a correlation budget that adds across trials. The conclusion survives a physical ordering of the choices and results. The resource saved here is correlation **across the specified boundary**. The construction makes use of correlations within $X$, controlled links that span successive trials and a memory at the machine. The direct four-qubit model has different constraints.

## 1. Which part of the data costs information?

For binary settings $a,b$ the probability for $j,k=\pm1$ is
$$
 P_v(j,k|a,b)=\frac{1+jk\,v\cos(\pi(a+b)/2)}4,\qquad 0<v<1.
$$
The original test has $v=1/2$. Call the sign product $d=jk$ the parity. Given $d$, the first sign is a fresh fair bit. For the all-off string write
$$
 P(d)=\prod_{i=1}^n\frac{1+v d_i}2,\qquad d\in\{-1,1\}^n .
$$
For the all-on string the corresponding probability is $P^-(d)=P(-d)$. Let $J_n$ be their Jensen–Shannon divergence with equal priors, or, equivalently, the information the parities give about a fair choice of these two strings. For each unordered pair $\lambda=\{d,-d\}$ take the representative with $P(d)\ge P(-d)$, breaking ties arbitrarily. Put
$$
 w_\lambda=P(d)+P(-d),\quad
 b_\lambda=\frac{P(d)-P(-d)}{w_\lambda},\quad
 J_n=\sum_\lambda w_\lambda f(b_\lambda),\quad
 f(b)=\tfrac12\sum_\pm (1\pm b)\log(1\pm b).
 \tag{1}
$$
This follows by conditioning on $\lambda$, whose distribution does not depend on the choice. The sufficient statistic is just the number of positive parities. If $p_\ell=\binom n\ell ((1+v)/2)^\ell((1-v)/2)^{n-\ell}$, then
$$
 J_n=\sum_{\ell=0}^n p_\ell\log\frac{2p_\ell}{p_\ell+p_{n-\ell}} .
$$

| Trials | 1 | 2 | 4 | 8 | 16 | 32 |
|---|---:|---:|---:|---:|---:|---:|
| $J_n/\log 2$ at $v=1/2$ | .18872 | .33188 | .53879 | .77109 | .93917 | .99513 |
| Independent cost in bits | .18872 | .37744 | .75489 | 1.50978 | 3.01955 | 6.03910 |

By discarding trials $J_n$ is nondecreasing. It tends to $\log 2$ since majority vote has error tending to zero and the conditional entropy is bounded by the binary entropy of this error.

### Lower bound

Assume additive stationarity of $\sigma_{XY}$ at handoff. All future preparations counted in the resource are present here. The two commands turn all of $X$ by a common energy phase or leave it unchanged. In a sequential version fix the full input string in advance for the analysis. Every unused link stays isolated until its own turn. The future turns commute to the front of that fixed circuit, and so do the delayed clock turns. The remaining instrument, including all memory and measurements, is independent of the settings. No later device reads an extra copy of a choice.

The two states have identical marginals and identical entropy. The Holevo quantity of this ensemble is the original mutual information minus the mutual information in its average state, by [the entropy identity](BYPASS.md#2-a-lower-bound-for-any-links-and-any-detector). Reading the parity vector gives
$$
 I_\sigma(X:Y)\ge J_n. \tag{2}
$$
The uniform prior over the two diagnostic strings is a mathematical test of a channel required to work for all strings. A protocol with every setting chosen independently must pass the same test for exact imitation.

## 2. Matching every input, even in sequence

Three elementary devices suffice.

**Relative settings.** List the $2n$ arms in chronological order, the two arms of each trial consecutive. Across each consecutive edge prepare independent halves of a fixed-total-energy token in the joint state
$$
 \frac12\sum_{\ell=0}^3|\ell\rangle_i|3-\ell\rangle_{i+1}.
$$
Here the two halves of a given token are entangled. Tokens on different edges are independent. Each ket has the displayed energy and belongs to its arm's link. A binary turn with setting $a_i$ multiplies the $\ell$ component up to a common phase by $i^{\ell(a_i-a_{i+1})}$, where the base $i$ in the exponential is the imaginary unit. The four Fourier vectors in this energy sector are orthogonal. Once both halves have arrived the machine measures the difference modulo four exactly, preserving energy. It can keep an early half until its partner arrives. Each arm holds at most two halves.

Differences identify every nonconstant binary string. Indeed, a nonzero edge fixes the actual two bits there, and all other bits follow by addition. The sole ambiguity is between all zeroes and all ones. This works prefix by prefix. Up to the first unequal edge the command is unknown but constant. From then on all bits seen so far are known. No future setting is required.

**A sign for the ambiguous prefix.** Prepare a flag $\lambda$ on the first controlled link with probabilities $w_\lambda$. This flag has degenerate energy. Conditional on it, include the stationary two-register source of [section 4 of the one-trial calculation](BYPASS.md#4-how-a-controlled-memory-approaches-the-information-bound) on the first two controlled arms and the unturned qubit $Y$, with contrast $b_\lambda$. The outside marginal is always the uniform qubit, independent of the flag. At the first trial the machine reads the flag and the sign from this source. When the two commands are equal, the sign selects either $d$ or $-d$ with the exact conditional probabilities for the all-off or all-on input. Store that vector. When the commands differ the sign is unnecessary.

**Physical outputs.** For each trial, the two clocks and two reserve meters start in the fixed-energy state
$$
 \big(|00\rangle_C|11\rangle_B+|11\rangle_C|00\rangle_B\big)/\sqrt2 .
$$
This factor lies entirely in $X$. For each trial still in the ambiguous prefix use the next stored parity. At and after the first trial where a difference is visible, sample each parity afresh according to its now known settings. Flip the phase of one reserve exactly when the chosen parity is negative. Deliver the two reserves as meters. The prescribed fixed local measurements give that parity with a fresh fair first sign. The two turns at each site cancel on this resource up to an overall phase.

For a fixed input with $k$ initially constant whole trials, the first $k$ parities are the $k$-coordinate marginal of $P$ or $P^-$. The rest have the correct independent product distribution. This proves the full claim. In particular this sequential construction gives the same conditional laws when the next settings are chosen adaptively from previous observations. Its behavior follows by conditioning on successive prefixes. Only the **agreement in law** is at issue. It would be a different experiment to inspect the machine's registers.

The mutual information is exactly the weighted average of the flag-conditioned costs, since $Y$ is independent of the flag. In the separable construction each cost is at most $f(b_\lambda/B_N)$ for $B_N=\cos(\pi/(N+1))$ and sufficiently large $N$. For fixed $n$ there are finitely many $b_\lambda<1$. Thus the infimum is exactly (1), even with separability across $X:Y$ and a single unturned qubit. The number of label energies needed for this particular separable approximation can be large. The biggest bias is $\tanh(n\,\operatorname{atanh} v)$. In a version using a classical count one need only store the absolute majority size on the flag, then sample a uniform representative at that count, splitting ties fairly. A sequential sampler can keep remaining plus and minus counts.

### Fixed controlled spectrum, arbitrary degeneracies

For a fixed $N\ge2$, the alternative pair mixture in [section 6](BYPASS.md#6-a-perfectly-readable-sign) achieves exactly
$$
 I=J_n-\log B_N
$$
using only $N$ occupied total energies of $X$. Tokens, flags and reserves besides the label pair are wholly on the controlled side with fixed total energy. This does allow the degeneracy of its energy spaces to grow. Here we drop the separability restriction.

With $Y$ a gap-two qubit, this cost is asymptotically optimal as $n\to\infty$ for fixed $N$. The trace distance between the all-off and all-on states has to exceed or equal $V_n=\mathrm{TV}(P,P^-)$, which tends to one. The finite certificate of [section 5a](BYPASS.md#5a-the-lower-certificate) therefore gives, at every fixed $t>0$,
$$
 I\ge t V_n-\log\big[B_N\cosh t+(1-B_N)\sinh(t)/t\big].
$$
Take first the lower limit in $n$ and then $t\to\infty$. This yields exactly $\log 2-\log B_N$. With two energies the limit is **two bits**. This is not a bound on the full memory dimension.

## 3. When the information really does add

Suppose the controlled marginal is invariant under turning both arms of any one trial together, **independently of the other trials**. This holds, for example, for a product of stationary trial preparations. Choose the two commands within a trial equal and use independent fair command bits for distinct trials. Now all $2^n$ settings produce states with the same two marginals, so the entropy identity and the product output require $I\ge n f(v)$. Independent near-optimal one-trial resources approach this bound. More generally, if invariance holds separately within each of a partition into groups of sizes $n_j$, the same argument and independent group constructions give the exact infimum $\sum_j J_{n_j}$.

Joint stationarity under a **single** time translation only guarantees invariance under the common command across the whole experiment. Relative settings in section 2 are precisely what the stronger independent symmetry would hide. Thus the assumptions have a testable consequence even with no appeal to a hidden direction of time.

## 4. Accuracy and causal order

Measure error by total variation of the **whole** $2n$-answer distribution for a given setting string. There are two different experimental questions.

### 4a. A guarantee for every string

For any worst-case tolerance $e\in[0,1]$, put $V_n=\sum w_\lambda b_\lambda$. If $e\ge V_n/2$ choose $c=0$. Otherwise choose $c\in[0,\max b_\lambda]$ by
$$
 \frac12\sum_\lambda w_\lambda (b_\lambda-c)_+ = e.
$$
The exact infimum in both the simultaneous and the sequential experiment is
$$
 \boxed{\displaystyle R_n(e)=\sum_\lambda w_\lambda f(\min(b_\lambda,c)).} \tag{3}
$$
The construction just clips the conditional biases in (1). All-off and all-on then have error at most $e$. Every other string uses only a marginal of one of those distributions followed by independent correct outputs. This cannot increase the error.

To prove optimality, the two constant commands already require at least the Jensen–Shannon divergence of their observed parity laws. Reflect all parities and swap the two inputs. Averaging the old and reflected channels cannot raise mutual information for a fixed prior, by convexity in the channel. Thus we need only minimize the divergence of $Q,Q^-$ with $\mathrm{TV}(P,Q)\le e$. At a pair of masses $x,y$, their contribution is
$$
 G(x,y)=x\log\frac{2x}{x+y}+y\log\frac{2y}{x+y}.
$$
It is convex by the log-sum inequality. At the clipped solution $Q_*$ the two derivatives are $\log(1+b')$ and $\log(1-b')$ with $b'=\min(b_\lambda,c)$. Over the whole alphabet these lie between $\log(1-c)$ and $\log(1+c)$. Moving mass at most $e$ away from $P$ can decrease this linear functional by at most $e\log((1+c)/(1-c))$. The clipped solution achieves that decrease, since it moves mass only from the maximum derivative to the minimum. The supporting-plane inequality proves (3). Zero cost at $c=0$ is immediate. Since $V_n\to1$ and all biases are in $[0,1]$, they tend to one in probability under $w_\lambda$. Hence $R_n(e)\to f((1-2e)_+)$.

### 4b. An average over independent fair settings

When processing can wait for **all** commands, only the two constant strings need any outside information. Each has probability $4^{-n}$. Exactly the same symmetrization gives infimum $R_n(4^n e/2)$ at mean tolerance $e$. For sufficiency use the difference tokens to sample every nonconstant string correctly from the beginning, reserving the clipped resource for the two constant strings. In particular with **zero** outside correlation, the smallest mean error is
$$
 V_n/4^n.
$$
At $n=8$, $v=1/2$ this is about $0.0000131$, even though the worst-case error at zero cost is about $0.4294$.

With answers required **before the next choices**, let $K$ count initially constant whole trials before a differing bit is seen, capped at $n$. Then $\Pr(K\ge k)=2/4^k$ for $1\le k\le n$. Write $P_k,Q_k$ for prefix marginals of $P,Q$. The corresponding exact infimum is the finite convex optimization
$$
 \min_Q\ \mathrm{JS}(Q,Q^-)
 \quad\text{subject to}\quad
 \sum_{k=1}^n\Pr(K=k)\,\mathrm{TV}(P_k,Q_k)\le e . \tag{4}
$$
Necessity follows by taking the two constant-command laws and symmetrizing them as before. Causality fixes the first $k$ answers on every input with the same prefix, hence its error is at least the error on that prefix. For sufficiency use (1) with the new pair probabilities of $Q$, dropping pairs of zero weight. Draw the ambiguous vector, use its prefix, and sample fresh correct signs as soon as a difference appears. Even a bias of one can be implemented to exact output accuracy by the pair mixture of section 2, with information overhead tending to zero. The symmetry of the prefix targets makes the mean error exactly the left side of (4).

At **zero** outside information $Q=Q^-$ is necessary. The triangle inequality forces error at least $V_k/2$ on average over the two signs of the common prefix, attained simultaneously for all $k$ by $Q=(P+P^-)/2$. Consequently the least sequential mean error is
$$
 \frac12\,\mathbb E V_K
 =\frac{v}{4}\sum_{m=0}^{\lfloor(n-1)/2\rfloor}
 \binom{2m}{m}\left(\frac{1-v^2}{64}\right)^m
 \ \longrightarrow\ \frac{v}{\sqrt{15+v^2}}. \tag{5}
$$
Indeed $V_k$ is the expectation of the sign of the partial sum of $k$ biased parities, assigning ties zero. One more step from even time $2m$ changes this expectation by $v$ times the tie probability $\binom{2m}{m}((1-v^2)/4)^m$. One more step from odd time changes it by zero, since the masses at $1$ and $-1$ are in the ratio $(1+v)/(1-v)$. Sum the increments against $\Pr(K\ge 2m+1)$ and use the binomial series. At $v=1/2$ the limit is $1/\sqrt{61}$, about **12.8%**.

More generally **any** sequence of mean tolerances tending to zero in the sequential experiment forces the infimum to tend to one bit. For each fixed $k$ its constant-prefix errors must tend to zero, since these prefixes retain positive probability. Equation (2) on this prefix and continuity give a lower limit at least $J_k$. Now let $k$ grow. This differs sharply from the result when answers can be delayed.

All the averages here use fair independent settings, without postselection. A sample long enough to estimate probabilities for rare strings is a separate requirement.

## 5. Many possible phase turns

The one-bit saturation depends on the alphabet. Restore the original $v=1/2$ and allow angles $\alpha,\beta$ at the two arms, with parity mean $v\cos(\alpha+\beta)$. Use all $g$ multiples of $2\pi/g$, or the continuous circle. The equipment for each trial and the energy units remain fixed as in the one-trial experiment, allowing arbitrary finite links. Put $m=g/\gcd(g,2)$, or $m=\infty$ for the circle. The infimum $C_{n,g}$ satisfies
$$
 C_{n,g}=\log\min(m,\sqrt n)+O(1),\qquad
 \lim_{n\to\infty} C_{n,g}=\log m\ \text{for each fixed finite }g .
 \tag{6}
$$
The additive constant is uniform in both $n$ and $g$. This also holds for sequential delivery. With worst-case whole-string error at most $e\in[0,1]$, the uniform estimate becomes
$$
 C_{n,g}(e)=(1-e)\log\min(m,\sqrt n)+O(1). \tag{7}
$$
For fixed finite $g$ the limit statement in (6) concerns zero error. In particular, adding both opposite quarter turns to make four settings per arm still gives a limit of one bit. Adding finer phases without bound can change the growth law.

### Two upper constructions

For a finite grid use the consecutive difference tokens with energies $0,\ldots,g-1$ and total energy $g-1$ on each edge. They yield all differences modulo $g$ as soon as the corresponding arms arrive. For settings $s_1,s_2,\ldots$ in grid units it is enough to learn $2s_1$ modulo $g$, since the sum at any trial is $2s_1$ plus known offsets. There are $m$ possible residues. If $m=1$ the tokens suffice.

Otherwise let $J$ be uniform on $1,\ldots,L$. Prepare an equal mixture over $j$ of
$$
 |\psi_j\rangle=\frac1{\sqrt m}\sum_{r=0}^{m-1}
 |j+r,j+r\rangle_X|r\rangle_Y .
$$
The controlled labels are on the first two arms. Each has energy $j+r$ and the outside label has energy $2(m-1-r)$. The terms for each $j$ have the same total energy, different $j$'s occupy orthogonal total-energy sectors, and all rotations are as prescribed. On sector $j$ the first two turns write the phase $\exp(2\pi i(s_1+s_2)r/g)$ up to a scalar. Remove the known $s_2-s_1$ term. Fourier measurement in this sector reads $2s_1\bmod g$ perfectly, since the remaining phases are exactly the $m$ characters in the $r$ coordinate. Thus the machine can sample the required parities from the first trial onward. The marginal law on $X$ for these labels is that of $J+R$ for $R$ independent uniform on $0,\ldots,m-1$. The joint entropy is $H(J)$. The mutual information is
$$
 \log m+H(J+R)-H(J)\le\log m+\log(1+(m-1)/L).
$$
Letting $L$ increase gives the first upper bound.

For **all angles**, take the original independent coherent clock pairs and coherent meter pairs. Average the whole system over one common energy phase. This state is separable across clocks versus meters and stationary. Its conditional joint answers agree exactly with the untwirled target since the turns commute with the average and the final measurements are invariant. The number of excited pairs labels orthogonal pure sectors for each marginal and the whole state, so its mutual information is exactly
$$
 2 H(\mathrm{Bin}(n,1/2))-H(\mathrm{Bin}(2n,1/2))
 =\tfrac12\log(\pi e_{\rm Euler} n/4)+o(1).
$$
Here $e_{\rm Euler}=\exp(1)$. The expansion follows by Stirling's formula, or the entropy asymptotics for sums discussed below. The same construction works on a grid. To allow error $e$, use a flag in $X$ and with probability $e$ replace the state by the product of its marginals, using the same downstream procedure. The $Y$ marginal does not change, the cost is multiplied by $1-e$, and each row changes by at most $e$ in total variation.

### Lower bounds from actual records

When both arms always receive a common grid command $s$, the parity mean is $v\cos(4\pi s/g)$. Its angular argument runs over an equally spaced grid of $m$ angles. Choose $K$ points of this grid on the arc $[\pi/4,3\pi/4]$, separated by at least a constant times $1/K$, with $K$ within constant factors of $\min(m,\sqrt n)$. On the circle choose them directly. For small $m$ or $n$ the uniform bounds follow with a larger additive constant, so one can assume $m\ge16$, $n\ge16$. For instance keep $\min(\lfloor m/8\rfloor,\lfloor\sqrt n\rfloor)$ evenly distributed grid indices in the arc. The derivative of the cosine is bounded away from zero there. Index these angles in increasing order and take a uniform prior $S$ over the indices.

From the mean of the $n$ parities, choose the closest predicted mean. If the estimator is $\hat S$, then
$$
 \mathbb E(\hat S-S)^2\le C K^2/n=O(1)
$$
by the spacing in predicted means and the variance bound $1/n$. The integer error has bounded entropy. Add an independent uniform number on $[-1/2,1/2]$ to turn this entropy into differential entropy, then use Gaussian maximality at fixed variance. Thus $H(S|\text{records})=O(1)$. The entropy identity at the handoff for any prior on common rotations now proves the matching lower bound.

Under the error tolerance, couple exact data $D$ and actual data $D'$ at each command with $\Pr(D\ne D')\le e$. On the success event the two records coincide. The probability-weighted conditional entropy there is at most $H(S|D)$ by conditioning further on the event. Failure adds at most $e\log K$ and the event flag costs at most $\log 2$. Hence $I(S;D')\ge(1-e)\log K-O(1)$, proving (7).

Finally, for **fixed** $g\ge3$ use half the trials with the two settings equal to $s$ and the rest with one arm offset by a single grid step. The two means are proportional to $\cos\theta$ and $\cos(\theta+2\pi/g)$ with $\theta=4\pi s/g$. Together they distinguish every one of the $m$ angles. The offset is fixed in advance, so all states are still common rotations followed by a fixed instrument. As $n$ grows the two sample means identify the finite index with vanishing error. The information tends to $\log m$. For $g=1,2$ the cost is already zero.

## 6. What is already known and what is proposed

* Memory invalidating conclusions from independent preparations is well established. [Weilenmann et al.](https://arxiv.org/pdf/2402.12318#page=1) prove impossibility results for certification under memory in networks. [Vaccaro, Croke and Barnett](https://arxiv.org/abs/1804.05154) analyze correlations from repeated use of a coherence resource. [Lostaglio and Müller](https://arxiv.org/abs/1812.08214) establish limitations on broadcasting asymmetry. The machine here spends the source and retains memory. It need not return a reference intact or leave it uncorrelated with all measurement records.
* The logarithmic behavior of phase resources is known. [Gour, Marvian and Spekkens](https://arxiv.org/pdf/0901.0943#page=7) give asymptotics for relative entropy of frameness. [Skotiniotis and Gour](https://arxiv.org/abs/1202.3163) relate this to alignment information. The twirled product is a direct application, and the needed binomial entropy asymptotic also follows from [Adell, Lekuona and Yu](https://arxiv.org/abs/1001.2897). Equation (6) addresses the minimum over stationary alternative sources for this entire answer table, with a matching lower bound that uses only the observed parities.
* Capping the bias in (3) is equivalent to clipping likelihood ratios, a standard idea in robust testing. See [Fauß and Zoubir](https://arxiv.org/pdf/1510.04524#page=1) on Huber's result and [Vallinayagam, Pensia and Jog](https://arxiv.org/abs/2605.24741) on total variation models. The supporting-plane proof is included to identify the exact objective and error convention. The proposed addition is the **physical attainability** for every string and the change from delayed to sequential mean error.
* No claim of priority for those general tools, the Jensen–Shannon identity or the phase average is needed. The specific proposed results are the costs under the stated handoff restrictions, the constant-prefix reduction, and the distinction between symmetry under one common rotation and symmetry for independent groups. An experiment restricted to single-use links without coherence between different trials would need a separate analysis.

[Finite checks](verification/batch.py) enumerate all inputs through five trials at three contrasts, compare two free output laws with (3) in 18 small numerical optimizations, test measurement of the grid and difference tokens through $g=17$, calculate 180 block resources, and check the entropy expansion at 50,000 trials. These checks concern mathematical models only.

