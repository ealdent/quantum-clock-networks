# How big would a hidden system have to be?

Suppose a stationary source keeps a system that neither observer can turn, yet the final detector can use it. Could that explain a high score? **The score tells us how many distinct energy phases the hidden system must support.** Extra memory at one energy cannot help.

In the [eight-setting test](DECISION.md) each observer chooses a number from 0 through 7. A complete experiment returns one sheet of signs. Once those signs are fixed, the scorer checks which pair of numbers best explains them, comparing only pairs with the same difference. A pass rate of 99% would require at least **eight distinct phases** outside the controls in any globally stationary model satisfying the remaining assumptions.

## The limit for a stationary source

The entire input, including the hidden system, must be stationary under the sum of the controlled and hidden energy laws. The observers still choose independently and uniformly. There is no extra copy of either setting at the detector. The final measurement can act jointly on *everything*. It can even violate energy conservation. All uncontrolled systems together form the outside.

Write $m$ for the number of settings per person. Count how many different complex phases the outside energy levels would acquire in **one** setting increment. Call this number $k$. Levels whose phases agree, even after a whole number of turns, count only once. With energies $E$ and the step from [the decision test](DECISION.md), these are the distinct values of $\exp(2\pi\mathrm{i}E/(m\Delta))$.

[Lean proves the bound](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.hidden_cap)
$$
 p_{\rm pass} \le 1-\left(\frac{\max(m-k,0)}{m}\right)^2.
$$
Equivalently a success probability $p$ [requires](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.resource) at least $m(1-\sqrt{1-p})$ outside phases and therefore at least that many energy levels. Round the requirement up. For eight settings, seven phases allow at most $63/64$. Observed counts would need a confidence bound on $p$ before drawing that conclusion from real data.

* **One phase.** The original ceiling $(2m-1)/m^2$ returns. The outside can have unlimited degeneracy.
* **Any fixed finite limit on phases.** [There is a test](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.bounded_outside) driving the stationary pass probability and the proposed preparation's failure probability as low as desired, provided a qualifying clock transition exists. The required settings and number of copies can grow with the limit.
* **No such limit.** For a fixed experiment, a sufficiently rich outside may restore a stationary explanation. For [repeated Bell pairs](PHASE_COST.md), exactly $m$ hidden dimensions are necessary and sufficient for reproducing all the answers once the proposed pass rate exceeds $1-1/m^2$. The best *partial* score with fewer dimensions remains open for that particular experiment. The example below proves sharpness across guessing tests.

## Why the square appears

Arrange the $m^2$ possible questions in a square. On each diagonal the difference of the numbers is the same. Erase the coherence between different outside phase classes. Global stationarity then makes every answer distribution constant along a diagonal. A strict likelihood winner is unique within that diagonal, so the sum of pass probabilities along it is at most one.

Restoring the coherence can multiply the probability of any event by at most $k$. This is the ordinary pinching inequality, [Ogawa and Hayashi, Appendix B, Lemma 4, Eq. 61](https://arxiv.org/pdf/quant-ph/0206151). Lean gives an explicit proof by writing the difference of the two operators as a positive Gram matrix. Each diagonal can now contribute at most its length or $k$, whichever is smaller. Mark the first $k$ squares of every diagonal. The unmarked corner is a square of side $\max(m-k,0)$.

## A stationary model reaching that limit in a guessing game

The detector tries to communicate the first person's number. After the measurement the scorer can use the difference of the two numbers to decode the answer. The distinction between information available before and after measurement has a long history in [quantum state discrimination](https://arxiv.org/abs/quant-ph/0608014).

Give the first observer one half of a maximally entangled pair of $k$-level systems. Keep the other half outside. Their energies are opposite, so the joint state $\sum_{j=0}^{k-1}|j,j\rangle/\sqrt{k}$ has one total energy. Neither half by itself contains a readable phase. Choose the spacing so that each increment gives level $j$ the factor $\exp(2\pi\mathrm{i}j/k)$. The second observer can have a single level. A joint Fourier measurement within the fixed-energy space reads the first number modulo $k$ exactly. For each difference, decode that remainder as the first possible pair on its diagonal. That wins exactly the marked squares.

[Lean proves attainability](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Ladder.sharp) for a code with one distinct correct reply per question at each difference. On a diagonal, later questions beyond the first $k$ have extra answer codes which this device never uses. When a diagonal contains a single question the strict comparison is automatic. [The numerical check](DECISION.md) tests all ladder sizes from 1 to 10 on grids from 1 to 13. This example permits a joint readout. The local Bell experiment uses a different set of answers and probabilities.

## A second test of the assumption

Even without an energy law for the outside, suppose the controlled part alone is stationary. Replace the full state by the product of its own two marginals. Let $c$ bound the change this can make to any binary measurement probability. Let $\delta$ similarly bound the error in the implemented state at each setting. [The pass probability is at most](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.allowance)
$$
 (2m-1)/m^2+c+\delta.
$$
For $m=8$, a true 99% score requires $c+\delta\ge0.755625$. This measures correlation or a failure of control. It does not certify entanglement. The [two-setting example](PULSES.md) gives a more specific, sharp tradeoff for its own measurements.

These bounds sharpen the question we can actually test. How much unobserved structure would a stationary account need? The experiment still assumes private choices, calibrated operations, an additive law and an order of access.

[Back to the overall question](REVIEW.md) · [How the score works](DECISION.md)

## Lean proofs
* [A complete joint detector and its pass event](../../explainer/index.html#source/studies/formal/ClockInterveneOutcomes.lean)
* [Cost of outside correlations and control errors](../../explainer/index.html#source/studies/formal/ClockInterveneLeakage.lean)
* [A Gram proof of pinching](../../explainer/index.html#source/studies/formal/ClockInterveneDephase.lean)
* [Count the uncovered corner](../../explainer/index.html#source/studies/formal/ClockInterveneCount.lean)
* [The bound from the number of distinct phases](../../explainer/index.html#source/studies/formal/ClockInterveneUnseen.lean)
* [Rejecting any fixed finite number of outside phases](../../explainer/index.html#source/studies/formal/ClockInterveneFiniteOutside.lean)
* [Fourier modes of a finite ladder](../../explainer/index.html#source/studies/formal/ClockInterveneLadder.lean)
* [Phase encoding inside one total energy](../../explainer/index.html#source/studies/formal/ClockInterveneWheel.lean)
* [A conserving detector for that label](../../explainer/index.html#source/studies/formal/ClockInterveneLadderRead.lean)
* [Sharpness across guessing tests](../../explainer/index.html#source/studies/formal/ClockInterveneTight.lean)
