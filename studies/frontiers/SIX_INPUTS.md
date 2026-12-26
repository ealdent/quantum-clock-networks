# Can every smaller check miss a false history?

**Yes, even if each person controls the entire link to their meter.** Compare two stationary preparations of exactly six things. Lina and Max each have one choice register, one clock and one link that becomes their meter. Leave out **any one** of the six and the other five are in precisely the same quantum state in both preparations. Yet in one preparation the choices are independent of the source. In the other they are correlated with it and can reproduce the whole proposed clock signal.

The result for [independent interventions](INSIDE.md) still holds. The difficulty is verifying that independence.

## Three levels, six settings each

Each person uses a register with labels 0 through 5 to turn their clock and its link. The links have opposite energies to the clocks. Each compares their clock and meter and says yes or no. As in the [one-clock test](PATTERN.md), numbers on the two controls are private. They have a perfectly uniform joint distribution in **both** stationary preparations.

| Shared number | Independent proposed clock and meter pairs | Stationary with correlated choices | Stationary with fresh choices and the same source marginal |
|---|---|---|---|
| 0 or 3 | 1/9 | 1/9 | 1/27 |
| 1, 2, 4 or 5 | 0 | 0 | 1/27 |

Entries are the chance of two yes answers given that pair of numbers. The probability of a specified pair of numbers is $1/36$. The imitation matches **all four** answers at **every pair of settings**. In particular it also works when the people choose different numbers. The last column describes the particular independent reference below. A general fresh stationary source can give a different constant.

## How can the controls be ineffective?

Fix $m\ge2$ clock levels and $2m$ labels per person. In the proposed experiment the clocks are one entangled pair and the meters another. For choices $a,b$ the proposed state just before comparison is

$$
 |\psi_{ab}\rangle=\frac1m\sum_{j,k=0}^{m-1}
 e^{\mathrm i\pi(a+b)j/m}|j,j,k,k\rangle .
$$

To imitate this experiment, choose a pair of labels uniformly. Store them as classical states in the registers. In the corresponding block of the source prepare $|\psi_{ab}\rangle$ with all entries between different total energies removed. The energy at each site is $j-k$. In a surviving entry $j-k=j'-k'$, so the total energy is unchanged **and each local energy is unchanged**. A stationary state can hold exactly these correlations.

The two prescribed controls can now act on each clock and its entire link. [No setting changes this prepared state](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Correlation.remains). The links are delivered unchanged as meters. Every energy-conserving comparison has the [same probabilities](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Correlation.imitation) as it would on the proposed state. No detector reads the choice registers. The earlier input already contained the correlation.

## What can someone find by opening the box?

The honest reference for this comparison uses the same two *classical* choice registers, independent of a uniform mixture of the $m^2$ strings $|j,j,k,k\rangle$. It has the same source marginal as the imitation. It is distinct from the proposed coherent pairs.

* **Lose a clock or a link.** For an off-diagonal entry to survive, the missing coordinate must agree on the two sides of that entry. Either $j=j'$ or $k=k'$ then forces both. All choice-dependent terms disappear.
* **Lose a choice register.** Sum its $2m$ equally spaced phases. Unless $j=j'$, the sum is zero. Again only the same diagonal state remains.

These are equalities of full reduced density matrices. They cover joint measurements in any basis on the five retained factors. The [combined theorem](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.Correlation.six) proves all six equalities and failure of global independence, with the same answer law as the proposed experiment. The [matrix calculation](../../explainer/index.html#check/time/check_clock_sealed) checks 116 pairs of settings across two, three and four clock levels. For three levels, the full states have trace distance $4/9$ in that numerical check.

## What would discriminate these explanations?

A check confined to five inputs before the turns cannot tell this specific pair apart. [Two local checks](FILTERS.md) can prepare a genuinely independent branch while keeping failures in the score. The imitation passes both checks only once in $4m^2$ trials on average. An intervention that really replaces the two controls with fresh choices can also separate them when the links are covered. After replacing them, the input of the imitation becomes the independent reference. A source with an uncontrolled link is a separate issue. [Its cost can be bounded](BUDGET.md) when choices are genuinely fresh.

[Hall](https://arxiv.org/abs/1007.5518) studies how correlations with measurement settings affect Bell tests. [Walck and Lyons](https://arxiv.org/abs/0707.4428) characterize pure qubit states undetermined by all their proper reductions. The six-component construction here uses mixed states, specific additive energies and fixed interventions. Its interest is the combination of those constraints with an exact imitation of the proposed clock experiment. This is a candidate contribution awaiting independent review.

[How the private controls work](INSIDE.md) · [Return to the central question](REVIEW.md)

## Lean proofs
* [Uniform labels and a conditional stationary source](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateSchedule.lean)
* [Reproduce all answers without changing the input](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateSource.lean)
* [Remove one clock or link](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateBody.lean)
* [Remove either command register](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateAverage.lean)
* [Compare the six partial traces](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateSix.lean)
