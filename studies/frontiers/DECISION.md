# How confidently can two observers reject a stationary source?

**As confidently as they like, in a specific experiment.** If even one of the [allowed phase comparisons](VISIBILITY.md) works, the observers can make the proposed preparation pass almost every time and make every stationary competitor pass almost never. They need more copies and finer control for a smaller error. The source under test can coordinate all its answers.

## One question per person, many answers

Imagine Lina and Max each choose a private number from 0 through 7. They choose independently, with all eight numbers equally likely. A number selects how far to turn the phase of that person's clocks and every connection to their later meters. They use the [same physical arrangement](PULSES.md) for a whole batch. The comparisons are set in advance and return a sheet of plus and minus signs. Only after the answers are fixed does the scorer get the two numbers.

The scorer compares possible questions with **the same difference**. For example, (4,2) competes with (2,0), (3,1), (5,3), (6,4) and (7,5). The batch passes if the observed answers are more probable for the actual pair under our proposed preparation than for any of these rivals. Ties fail. Every batch counts.

A stationary system gives **exactly the same answer distribution** throughout that list. Adding one to both numbers applies a common change of phase that depends only on total energy. A stationary input is unchanged. Even an apparatus that guesses the difference perfectly can win for at most one pair per difference on average. There are 15 differences for 64 equally likely questions, so its chance of passing is at most **15/64**, about **23.4%**.

## Why the proposed source can pass

The clock and meter preparations have a matching transition. Both observers can compare the alternatives without changing their local energy. Shifting the two numbers together rotates one measurable complex entry of the joint state. [Four fixed pairs of binary comparisons](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.fixed_tests) recover its real and imaginary parts. One comparison uses one fresh copy of each preparation. The observers repeat those four comparisons with the **same two numbers**. As they gather more answers, the likelihood of confusing any two settings with the same difference falls exponentially.

## Exact statement and assumptions

Let $m$ be the number of settings per observer and $n$ the number of repeats of the four comparisons. Pick a transition with total clock energy change $\Delta\ne0$. Each number $i$ controls the phase $\exp(2\pi\mathrm{i}\,iE/(m\Delta))$ on a level of energy $E$. Thus moving both numbers by one gives the selected entry a factor $\exp(2\pi\mathrm{i}/m)$. This is a calibrated operation, with no elapsed time given to the scorer.

Write $p_q$ for the distribution of a four-comparison answer sheet at setting pair $q$. Let $r$ be the largest overlap $\sum_v\sqrt{p_q(v)p_w(v)}$ over distinct pairs $q,w$ with the same difference. Then $0\le r<1$. For independent copies of the proposed preparation and arbitrary stationary competition,

$$
 \Pr_{\rm proposed}(\text{pass})\ge 1-(m-1)r^n,
 \qquad
 \Pr_{\rm stationary}(\text{pass})\le \frac{2m-1}{m^2}.
$$

For one rival, on an answer with at least as much likelihood under the rival as under the actual setting, the actual likelihood is bounded by the geometric mean of the two. Sum over answers. For independent repeats the overlap multiplies. There are at most $m-1$ rivals. The stationary bound uses only equality of distributions at fixed difference. It allows arbitrary correlations over the batch and any fixed processing of the rotated state.

Choose $m$ first, then $n$. [Lean proves](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.decisive) that for any positive error tolerance, both the chance of rejecting the proposed preparation and the chance of accepting any such stationary explanation can fall below it. [The converse](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.score_test) uses separately stationary preparations that give the same answers when no transition qualifies. With collective comparisons on blocks of $k$ copies, the [same rational matching criterion](COPIES.md) decides whether some **fixed** $k$ suffices for all error tolerances. Each batch then uses $4kn$ clock pairs and $4kn$ meter pairs.

## How many copies in the two-qubit example?

Take independent Bell pairs of clocks and meters, each in $(|00\rangle+|11\rangle)/\sqrt{2}$. The higher level on each qubit has energy one. Now $\Delta=2$. For private numbers $a,b$ write $\theta=\pi(a+b)/m$. Opposite rotations of the two comparison phases cancel an unwanted transition. For this source it vanishes already. Two comparisons have agreement probability $1/2+\cos(\theta)/4$ and two give $1/2+\sin(\theta)/4$. Each individual result looks fair.

For $m=8$ the [matrix calculation and count enumeration](../../explainer/index.html#check/time/check_clock_decision) give $r\approx0.96338835$. With 176 repeats the formula guarantees at least 99% up to numerical evaluation of $r$, using 704 clock pairs and 704 meter pairs. Summing the probabilities of the possible agreement counts gives about **99.98%**. The stationary ceiling is still 23.44%. These are predictions for the ideal preparation. The example has no measured data. Lean checks the general inequality. The displayed decimals come from the numerical calculation.

[What if something is hidden outside both observers' reach?](OUTSIDE.md) The same test can put a lower bound on how many distinct phases that system must provide. With repeated Bell pairs we can [match that bound with a stationary model](PHASE_COST.md).

## What the result can tell us

The test assumes exact phase controls, private independent settings, complete access to both links, independent fresh supplies, and no other path from the choices to the answers. Only the proposed preparation needs independent repeats. The stationary competitor can have arbitrary finite memory. A bypass can [restore an exact stationary explanation](PULSES.md). A pass is a statistical rejection under the stated assumptions. It cannot prove that a clock reading makes time pass. The preparation supplies coherence and the experiment already orders the choices, deliveries and scoring.

[Return to the question of time](REVIEW.md) · [See which clocks qualify](VISIBILITY.md)

## Lean proofs
* [Probability law for the two replies and their independent products](../../explainer/index.html#source/studies/formal/ClockInterveneRepeat.lean)
* [Overlap and the likelihood of a wrong answer](../../explainer/index.html#source/studies/formal/ClockInterveneAffinity.lean)
* [Scoring and the bound for settings with identical outputs](../../explainer/index.html#source/studies/formal/ClockInterveneContest.lean)
* [Exponential error bound](../../explainer/index.html#source/studies/formal/ClockInterveneReliable.lean)
* [How many rivals are possible?](../../explainer/index.html#source/studies/formal/ClockInterveneGrid.lean)
* [Stationary ceiling for a joint response](../../explainer/index.html#source/studies/formal/ClockInterveneShift.lean)
* [One full turn of the selected transition](../../explainer/index.html#source/studies/formal/ClockInterveneCircle.lean)
* [The four fixed local comparisons](../../explainer/index.html#source/studies/formal/ClockInterveneBank.lean)
* [Arbitrarily small error in both directions](../../explainer/index.html#source/studies/formal/ClockInterveneBatchScore.lean)
* [When even infinite statistics would be uninformative](../../explainer/index.html#source/studies/formal/ClockInterveneNoGain.lean)
* [The full criterion with collective comparisons](../../explainer/index.html#source/studies/formal/ClockInterveneAmplify.lean)
