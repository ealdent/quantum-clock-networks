# Which two answers can rule out every separate stationary source?

**For a specified pair of preparations, we can pick the questions before the experiment.** In the [36-question example](QUESTIONS.md), look at the two outlined squares. The proposed preparation predicts agreement 75% of the time in each. Every stationary preparation with the clocks supplied independently of the meters predicts that the **average of those two rates is 50%**. A high rate in one square alone can be misleading.

The closest such alternative removes coherence between different clock energies and different meter energies separately. This works for arbitrary finite product inputs, mixed or pure, with degenerate levels allowed. From its prediction we can read off **how accurately the rates must be known**, and which one or two questions are sufficient. All rates refer to the same source law across settings. Letting the sources share a hidden starting phase can [erase the entire discrepancy](SHARED.md).

## A test you can check by hand

In each lab, A compares low-high with high-low, and B reverses that comparison. The two settings probe different components of a quantum phase. Both local alternatives have energy one. Pick A or B privately at each lab. Let $u$ be the agreement rate when Lina chooses A and Max chooses B, and $v$ the rate for B and A.

* The Bell preparations give [$u=v=3/4$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.Bell.readings).
* [Every stationary product](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.Bell.stationary) gives $u+v=1$. Changing other parts of its state cannot help. This includes the case where one rate moves up as the other moves down.
* A reading of **62.5%** for both could be off by 12.5 percentage points in either direction. Even if all 36 rates are available, the complete midpoint table can be ambiguous at [exactly this tolerance](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.Bell.threshold). Below it, the mean of the two rates separates the hypotheses.

The two numbers are rates for specified pairs of **independent** choices. An observer who sees only their own answer cannot compute them. The scorer must receive the settings too. A 25-point change conditional on a chosen setting pair is not the same as a 25-point change in the chance of one joint event when the settings are randomized. The settings frequencies still count.

## The nearest stationary prediction

Let $R=\rho\otimes\tau$ with clock-pair state $\rho$ and meter-pair state $\tau$. Regroup the systems by laboratory when reading them. Let $T=\Delta_C(\rho)\otimes\Delta_M(\tau)$, where each $\Delta$ deletes the entries between distinct energies of the indicated pair. This is [an allowed stationary input](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.admitted) on exactly the same registers. We assume all stationary product states on those registers are permitted. If further preparation rules forbid $T$, the bounds against alternatives still apply. Attainment requires a new check.

Keep the entries that conserve energy locally at *both* labs. Among them $T$ keeps every entry of $R$ whose **clock** energy is unchanged, and sets every other entry to zero. Indeed, local conservation fixes total energy, so unchanged clock energy also means unchanged meter energy. Call a state **quiet** here if it lacks all entries between different clock energies. The class includes stationary product inputs and their mixtures with stationary factors. A globally stationary state can fail this condition.

For any quiet state $S$, the [weighted error](QUESTIONS.md) satisfies

$$
 D^2(R,S)=D^2(R,T)+D^2(T,S).
$$

This is [Pythagoras on disjoint sets of matrix entries](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.orthogonal). It identifies the [unique nearest table](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.nearest) even if several input states realize it. Any tied state agrees with $T$ on every allowed adaptive experiment.

## The worst cell has a two-rate certificate

For each pair of buttons $p$, let $u$ be the predicted agreement there. Reverse the two ordered indices of each button simultaneously and call the agreement $v$. The four alternatives in the formulas below concern **clock-pair energy**. For local index pairs $(i,j)$ and $(k,l)$, check whether $(i,k)$ and $(j,l)$ have the same clock energy, then whether $(i,l)$ and $(j,k)$ do. In taking this energy, ignore the meter part of each index.

| First check | Second check | Score |
|---|---|---|
| Equal | Equal | $0$ |
| Equal | Different | $(u+v-1)/2$ |
| Different | Equal | $(u-v)/2$ |
| Different | Different | $u-1/2$ |

**Why these formulas work.** When both buttons compare phases, $u-1/2$ is the imaginary part of the first entry plus the real part of the second. Reversing both changes the sign of just the first term. The formulas retain exactly the contributions that separate energy deletion would remove. A button checking a single possibility has a repeated index, so the two energy checks agree. [The proof includes those cases](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.exactly).

For every quiet state the score is zero. For the proposed state it is [precisely the change in that cell from $T$ to $R$](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.contrast_value). Changing both input rates by at most $\epsilon$ changes the score by at most $\epsilon$. It follows that no quiet state can get both rates closer than the absolute value of that score.

Write $W$ for the largest absolute cell change between $R$ and $T$. Then $T$ [minimizes the largest error](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.minimax) too. Pick a cell attaining $W$ from the **predictions** and use just it and its reverse. [Above $W/2$ in absolute score](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.preselect), decide for the proposed source. If $W>0$ and both rate errors are strictly below $W/2$, this always gives the correct answer between the stated hypotheses. At $W/2$, take the midpoint between the complete tables of $R$ and $T$. This proves [the exact boundary](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.overlap). The boundary refers to deterministic errors in reported rates. A statistical test must justify its error allowance.

$W>0$ [exactly for a locally visible change of clock energy](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.width_pos). If $W=0$, no number of additional questions on the same systems will help. In the Bell case, $W=1/4$. Even the change in probability of [any event of a longer allowed conversation](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Menu.Bell.any_event) against $T$ is at most $1/4$ on one input.

## What may be new here

Projection of a matrix onto a subspace and measuring two complementary phases are familiar. The candidate result is the simultaneous optimum in the weighted and worst-cell errors under the product constraint, with a preselected pair of rates and a sharp tolerance. This uses this particular finite menu. It does not establish a minimum number of measurements across all detector designs, a priority claim or a cause for the passage of time.

[Reproduce the calculations](../../explainer/index.html#check/time/check_clock_nearest) · [Best fixed readout](FRONTIER.md) · [Full finite test](QUESTIONS.md) · [Finite evidence](EVIDENCE.md) · [How the settings are chosen](RENEW.md)

## Lean proofs
* [Project onto the allowed visible entries](../../explainer/index.html#source/studies/formal/ClockInterveneMenuProjection.lean)
* [Identify the nearest table and equality cases](../../explainer/index.html#source/studies/formal/ClockInterveneMenuNearest.lean)
* [Combine two reversed questions](../../explainer/index.html#source/studies/formal/ClockInterveneMenuContrast.lean)
* [Minimize the largest cell error](../../explainer/index.html#source/studies/formal/ClockInterveneMenuUniform.lean)
* [Find the sharp deterministic error threshold](../../explainer/index.html#source/studies/formal/ClockInterveneMenuRadius.lean)
* [Bound every adaptive event on two Bell pairs](../../explainer/index.html#source/studies/formal/ClockInterveneMenuBellBlock.lean)
* [Check the exact Bell predictions](../../explainer/index.html#source/studies/formal/ClockInterveneMenuBellRates.lean)
