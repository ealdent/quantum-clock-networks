# Which clocks make a stationary imitation easiest to detect?

**Choose the same energy spacing for the clocks and the meters.** For the [two uniform entangled sources](FRONTIER.md), no other choice of distinct level energies of the same sizes gives better detection at any false-positive limit. This prediction assumes exact conservation and no uncertainty in the energies. It is a result about these sources. It does not optimize all possible quantum inputs.

With six levels per device, a single trial gives an optimal worst-case success probability of **29/36**, about **80.56%**, at equal priors. One can measure each lab just once. The bound includes even adaptive joint alternatives to that measurement. The word “six” here counts levels, unrelated to the six-site ring problem.

## When can the experiment distinguish anything?

One source prepares two clocks and the second prepares two meters, as in the [fixed measurement](FRONTIER.md). The hypotheses use exactly the same equipment and require separate preparation. Sort the clock levels $h_i$ and the meter levels $k_j$. A sum $h_i+k_j$ can repeat precisely when there is a [common nonzero energy difference](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.gap_match).

* **No common difference.** The common time average of the proposed state is exactly the [product of two separately averaged preparations](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.no_match). That one stationary input reproduces *all* the permitted experiments, including adaptive ones.
* **At least one common difference.** At every false-positive limit strictly between zero and one, [the detection probability strictly exceeds that limit](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.gain). There is [no stationary product explanation](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.decision). The limit is [attained by a definite ground configuration](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.exact_size).

## Why a matching ladder wins

Suppose there are $a$ clock levels and $b$ meter levels. Index each from zero. In an $a$ by $b$ grid, put $h_i+k_j$ in cell $(i,j)$. Let $m_{ij}$ be the number of cells with exactly that value.

$$
 m_{ij}\leq \min(a,b,i+j+1,a+b-1-i-j).
$$

Move down the rows of equal-valued cells. Because both spectra increase strictly, the columns must decrease strictly. Thus there is at most one in any row or column. Before the given cell there are at most $i$ earlier rows. After it there are at most $j$ smaller columns. That gives the third bound. Counting from the opposite corner gives the fourth. [Lean verifies all four](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.size_limit).

If both devices have the same spacing, every anti-diagonal is constant. Its [length reaches the bound](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.length). The detection probability at false-positive limit $\alpha$ is the [average](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.volume) of $\min(1,\alpha m_{ij})$ over the grid. Each term increases or stays fixed as its multiplicity increases. Therefore the matching ladder [wins at every limit](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.dominates), even for unequal sizes. Independent shifts of the two energy zeros and a common change of units leave every group unchanged.

## Can a different design tie?

Yes, at some settings. Take clock levels $0,1,2$. Try meters $0,1,2,3$ and then $0,1,3,4$. At false-alarm limit $1/2$, both detect $11/12$ of the proposed inputs. Every repeated sum already earns full credit. At limit $1/3$ they detect $7/9$ and $11/18$ respectively. In general, a [tie at any positive limit](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.ties) requires and suffices that each cell reach its multiplicity bound or already earn full credit.

**Only equal steps tie at every setting** if both devices have at least two levels. In fact [one tie](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.unique_steps) with $0<\alpha\leq 1/\min(a,b)$ forces this conclusion. At that limit every multiplicity must be maximal. Sum $1/m_{ij}$ over the cells. Each distinct energy contributes one, so the number of distinct sums [equals the ladder's](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.few_sums). A path from the bottom energy to the top, increasing one index by one at a time, visits $a+b-1$ increasing energies. These exhaust the list. Thus the [rank of cell $(i,j)$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.ranked), counting from zero, must be $i+j$. In particular $h_{i+1}+k_j=h_i+k_{j+1}$, so each clock increment equals every meter increment.

## How to set the decision threshold

With equal prior probabilities, minimize half the sum of the missed-detection and worst false-positive probabilities. Let $N=ab$. Choose the **largest** integer $k$ between $1$ and $\min(a,b)$ satisfying

$$
 (k-1)k(2k-1)\leq 3N .
$$

Use $\alpha=1/k$. For a matched record in a group of size $m$, give it credit $\min(1,m/k)$. Every unmatched record gets zero. Then

$$
 \Pr(\mathrm{miss})=\frac{k^2-1}{3N},\qquad
 \Pr(\mathrm{error})_{\rm worst}=\frac12\left(\frac{1}{k}+\frac{k^2-1}{3N}\right).
$$

**Derivation.** On a rectangular ladder, the short groups of size $j<k$ occur twice, one at each end. At $\alpha=1/k$ these alone can lose credit. The total missed weight is $2\sum_{j=1}^{k-1}j(1-j/k)=(k^2-1)/3$. Divide by $N$ for the miss probability. The curve between adjacent reciprocals is linear. Its slope just above $1/k$ is $2\sum_{j=1}^{k-1}j^2/N$. Pick the crossing of slope one, or the first bend if the smaller device runs out of levels. The [supporting inequalities](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.supporting) and [global optimization](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.best) cover the endpoints and ties.

The [minimax theorem](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.design) has both directions. The displayed risk is guaranteed against every stationary product. For any other pair of sorted spectra and any allowed decision procedure, [even a suitable definite configuration](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.limit) forces at least that much error. The worst input may depend on the procedure.

## Six levels, one trial

The energy-group sizes are $1,2,3,4,5,6,5,4,3,2,1$. The cutoff is $k=4$. The matched pairs at the two ends get quarter credit. Continue with half, three quarters and full credit from size four on. The proposed state misses with probability $5/36$. A stationary product passes with probability at most $1/4$. The mean of the correct probabilities is $(31/36+3/4)/2=29/36$.

[Lean checks the six-level numbers](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.six) and [proves optimality](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.six_optimal). [Independent calculations](../../explainer/index.html#check/time/check_clock_design) enumerate 576 rectangular ladder sizes and 4,096 pairs of small ordered spectra.

## How fast does the error fall?

With $d$ levels on each of the four devices, the [exact leading constant](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.asymptotic) is

$$
 d^{2/3}\Pr(\mathrm{error})_{\rm worst,opt}\ \longrightarrow\
 (9/32)^{1/3}\ \simeq\ 0.655185 .
$$

Multiply the number of levels by eight and the error eventually falls by a factor of four. This limits what one trial with two such sources can accomplish. For example with 100 levels the optimal rule has a 4% false-alarm limit and misses 2.08% of the proposed inputs, giving 3.04% worst equal-prior error.

To see the scaling, bracket $3d^2$ between $(k-1)k(2k-1)$ and $k(k+1)(2k+1)$. Thus $k$ grows without bound and [dividing by $3k^3$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.scaled_size) gives $d^2/k^3\to 2/3$. Substituting in the risk formula gives [$k$ times the risk tending to $3/4$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.scaled_risk). Cubing and combining gives the result, including either cutoff at a tie.

**Scope.** This improves a test for coherence already in the proposed sources. It cannot decide whether measuring a clock makes time pass. A [shared random start](SHARED.md) changes the physical restrictions and removes the distinction. Dimensional gain here concerns a larger coherent pair in one trial. The [many-pair error rate](ACCURACY.md) uses a different resource and objective.

[How the detectors work](FRONTIER.md) · [What looks new?](REVIEW.md)

## Lean proofs
* [Count energy matches](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierGain.lean)
* [Decide existence of a stationary explanation](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierBoundary.lean)
* [Count from both corners](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierOrdering.lean)
* [Optimize the energy spacings](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierLadder.lean)
* [Count the short energy groups](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierLoss.lean)
* [Prove the bounds between thresholds](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierLines.lean)
* [Evaluate every reciprocal threshold](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierKnot.lean)
* [Choose the best threshold](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierThreshold.lean)
* [Optimize the hardware and decision together](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierDecision.lean)
* [Check two and six levels](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierSix.lean)
* [Order all the distinct sums](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierRanks.lean)
* [Find all ties at a given limit](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierTie.lean)
* [Show when matching steps are necessary](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierRigidity.lean)
* [Find the growth of the optimal cutoff](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierGrowth.lean)
* [Prove the sharp error law](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierScale.lean)
