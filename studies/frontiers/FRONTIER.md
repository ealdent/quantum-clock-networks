# Can one fixed measurement do as well as every joint test?

**The question.** A supplier prepares a clock for Lina and a clock for Max. A second supplier independently prepares their two meters. Both labs have the same hardware. How often could the observers recognize a specified preparation if they insist that *every* separate stationary preparation has at most a chosen chance of passing?

This is a single trial, including failures. The observers can compare records. There is no assumed clock reading supplied from outside. An energy basis and control over comparisons inside degenerate energy spaces are trusted. The suppliers must obey the same independence rule in both hypotheses.

## Calculate the limit

The clock pair is in the uniform superposition of $|i,i\rangle$ over its $a$ energy levels. The meter pair is independently prepared in the corresponding state over $b$ levels. [Regrouping by laboratory](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.independent) gives a uniform superposition of $|x\rangle_L |x\rangle_R$ over all $N=ab$ local configurations $x=(i,j)$. Write $g(x)=h_i+k_j$ for the local energy. For each distinct sum $s$ let $m_s$ be the number of configurations with that energy. The individual spectra may differ. Assume neither individual spectrum has repeated levels. The sums may repeat in any pattern.

If the probability of a false positive is bounded by $\alpha$ for every permitted stationary input, the probability of recognizing the proposed input cannot exceed

$$
 B(\alpha)=\frac{1}{N}\sum_s m_s\min(1,\alpha m_s).
$$

For two equally spaced levels in each device the sizes are $1,2,1$. At $\alpha=1/2$ the ceiling is $3/4$. For six levels with matching spacing the sizes are $1,2,3,4,5,6,5,4,3,2,1$. At $\alpha=1/4$ the ceiling is $31/36$.

## Why even joint access has this limit

Every definite configuration of all four systems is an allowed stationary product. Hence [every diagonal of the acceptance effect is at most $\alpha$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.pointwise). Positivity bounds each matrix entry in absolute value by $\alpha$ too.

Total energy conservation removes interference between different sums $s$. The surviving part at energy $2s$ is the uniform coherent vector on $m_s$ matched configurations and has probability $m_s/N$. Its conditional pass probability involves $m_s^2$ entries divided by $m_s$. It is at most $\alpha m_s$, and at most one. [Summing proves the ceiling](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.ceiling). This argument allows even a detector shared between the labs.

## Why stationary mixtures inside a supplier cannot cheat

Consider a positive acceptance effect with diagonals bounded by $\alpha$ which connects configurations only when the two labs have the same energy $s$, unchanged across the entry. The [false-positive guarantee](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.safe) holds for arbitrary products of stationary clock and meter states. Each factor can be mixed or entangled across the labs. There can be many states of the same **pair** energy.

Here is the key counting argument. Write $u=(c,m)$ and $v=(c',m')$ in supplier order, so $c$ contains both clock indices. For $R=\rho\otimes\tau$, positivity of $\rho\otimes\tau^{\mathsf T}$ gives

$$
 2|R_{uv}|\le R_{(c,m'),(c,m')}+R_{(c',m),(c',m)}.
$$

Only terms with equal total clock energy in $c,c'$ can contribute, since stationarity and independence force each factor to be stationary. Given $(c,m')$, half its combined energy recovers $s$. Subtract the clock energy at each site from $s$ to recover the local meter level in $m$. Likewise $m'$ determines $c'$. Nondegeneracy of the individual spectra makes this recovery [unique](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.recover). The reversed assignment works as well.

Each sum of diagonal probabilities on the right therefore counts each configuration at most once. The [sum of the absolute values](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.total_mass) on the left, after dividing by two, is at most one. The effect contributes at most $\alpha$ per entry. This proves the stated guarantee, including for mixtures of such stationary products by linearity. The [precise bound](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Frontier.null_bound) only needs invariance of the input under clock translations and the displayed inequality.

[Reproduce the finite matrices](../../explainer/index.html#check/time/check_clock_frontier) · [Which two questions?](NEAREST.md) · [What counts as independent?](QUESTIONS.md)

## Lean proofs
* [Prepare two independent sources](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierSource.lean)
* [Split the input by its total energy](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierShell.lean)
* [Evaluate each surviving component](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierDecompose.lean)
* [Prove the upper limit](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierUpper.lean)
* [Recover the two indices](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierExchange.lean)
* [Bound false positives on all stationary products](../../explainer/index.html#source/studies/formal/ClockInterveneFrontierNull.lean)
