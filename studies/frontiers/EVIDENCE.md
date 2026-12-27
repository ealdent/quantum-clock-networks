# Could one finite record settle the question?

**No. A stationary source can make every finite record that the proposed source can make.** It can give these records different probabilities. That difference lets the observers reject a physical hypothesis with a specified chance of error.

Suppose they have $N$ independent pairs of Bell clocks and separately prepared meters. They decide in advance which records would count as a positive result. If those records occur with probability $p$ for the proposed source, there is a stationary source with probability at least

$$
 \frac{p}{4\sqrt N}
$$

of the same positive result. The [Lean theorem](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Evidence.bell_trials) uses **one** alternative for every accepted set, every number of private settings, every calibrated turn and every conserving detector in this experiment. It can keep the clock and meter banks independent, without adding hidden memory. The alternative can correlate different copies within a bank.

For example, 704 clock pairs and 704 meter pairs suffice for the [eight-choice calculation](DECISION.md) with $p$ about 99.98%. Every stationary supplier is below 23.44% for that particular test. The lower bound above guarantees that **some** stationary supplier still passes with probability at least 0.94%. The two bounds answer different questions. Neither number is the probability that a stationary explanation is true.

**Is this scale achievable?** [Yes, using four local comparisons](ACCURACY.md). The matching guarantee holds for every sufficiently large integer budget at a fixed required chance of accepting the proposed source.

## Why repetition needs care

A supplier can prepare a whole bank in a stationary state even when the proposed clocks are independent copies. Removing coherence **between different total energies of the bank** preserves coherence between distinct assignments of the same energy. Treating each trial as an independent attempt by the stationary supplier would miss these correlations. Multiplying a per-trial error rate is unwarranted unless independence or a conditional bound has been established separately.

This argument concerns a fixed finite input and an ordinary event in a probability distribution. It allows arbitrary classical processing of the final record. It assumes no promise that rules out the alternative input, such as a prior guarantee of a particular nonstationary pure state.

## A short proof for any finite source

Let $R$ be the state of the clocks. Write $P_j$ for its energy-sector projectors and $l$ for the number of distinct energies. Set $S=\sum_j P_j R P_j$. This stationary state uses exactly the same space. Cauchy–Schwarz applied to the $l$ vectors $\sqrt R P_j x$ gives $R\le l S$.

Tensor with any independent meter state $\tau$ and apply a positive effect $E$. The proposed probability is at most $l$ times the alternative probability. When $E$ commutes with total energy, the meters in the alternative can also be made stationary. Contributions between different meter energies already vanish because the clock state is stationary. [Both independent preparations](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Evidence.possible) then obey the same energy restrictions. This proves the finite-record statement even without the Bell assumption. With nonconserving tests the inequality still works if the same fresh meter is allowed on both sides.

## Why the square root appears

The equal-weight estimate can be loose. Give sector $j$ a positive penalty $h_j$, and put $C=\sum_j 1/h_j$. Weighted Cauchy–Schwarz gives

$$
 R \le C\sum_j h_j P_j R P_j.
$$

Normalize the sum on the right to get a single stationary alternative. For $N\ge1$ independent Bell pairs, the number $j$ of excited pairs has mean $z=N/2$ and variance $N/4$. Every occupied energy is $2j$ in the chosen units. Take $r=\sqrt N/2$ and $h_j=1+(j-z)^2/r^2$. The normalizing trace is 2. For $r\ge1/2$, [a telescoping estimate](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Evidence.lattice) bounds $C$ by $4r$. Specifically, for $F(x)=x/(r+|x|)$,

$$
 \frac{1}{1+x^2/r^2}\le 2r\big(F(x+1/2)-F(x-1/2)\big).
$$

This gives $R\le 4\sqrt N S$ for a [normalized stationary state](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Evidence.bell_bound) $S$. No minimum probability for the least populated energy is needed.

## How this relates to earlier work

Operator domination by symmetric states is central to [Piani and colleagues on robustness of asymmetry](https://arxiv.org/abs/1601.03782). For the pure bank one can use one vector per occupied energy sector and apply their pure coherence formula, Theorem 6. The optimal factor for domination on that span is $(\sum_j\sqrt{p_j})^2$ for sector weights $p_j$. Projecting any stationary majorant back to this span cannot increase its trace. This explains the numerical comparison below. A best domination factor need not be the optimum for a specific hardware test.

The square-root argument is related to [Carlson's inequality as reviewed by Ilyin and colleagues](https://www.ma.imperial.ac.uk/~alaptev/Papers/magnetic.pdf) and to established work on [phase reference frames](https://arxiv.org/abs/1202.3163). We use a finite weighted proof with explicit constants and transfer it to the internal clock record. No priority claim is made for the underlying inequalities.

[Matrix and sector checks](../../explainer/index.html#check/time/check_clock_evidence) · [Every switch outcome](RENEW.md) · [Why independent choices matter](INSIDE.md)

## Lean proofs
* [Compare energy sectors with unequal weights](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceGram.lean)
* [Normalize a common stationary alternative](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceBound.lean)
* [Keep every possible event possible](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceFinite.lean)
* [Sum the reciprocal penalties](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceLattice.lean)
* [Use only a second moment](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceVariance.lean)
* [Compute the variance of independent observations](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceMoments.lean)
* [Bound the false-positive probability](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceBell.lean)
* [Apply the bound to internal choices](../../explainer/index.html#source/studies/formal/ClockInterveneEvidenceTrials.lean)
