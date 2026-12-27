# Can the observers make the choices from inside?

**Yes.** Two registers inside the experiment can make the two choices. Reading those registers immediately and waiting to read them until all the clock comparisons are complete give **exactly the same joint probabilities**. This covers each individual answer, both choice labels and all their correlations.

The result narrows the claim about time. The observers can exclude a stationary source **with a specified arrangement of the devices**. They can get the same evidence without any early measurement of their choices. And if the clocks and meters can share an uncontrolled correlation from the beginning, a stationary state explains the entire record.

## Try this thought experiment

Lina and Max each have a three-level clock. Each has a private choice register with three labels. A fixed gate turns each clock according to its local label. Later each person compares their clock with a meter. Record every choice and both yes-or-no answers.

With the [independent pairs](PATTERN.md), the labels are uniform. Out of all trials, the probability that both labels are 0 **and** both people say yes is $1/81$. Both labels are 1 and both people say yes has probability zero. Among just the trials with both labels 0, the two-yes rate is $1/9$. Keeping the distinction avoids mistaking a conditional rate for the chance of the whole record.

| What can a stationary explanation use? | Can it reproduce all the predictions? |
|---|---|
| Independent meters with no uncontrolled connection | No. Both shared choices must give the same rate. |
| Any controlled memory and at most two hidden levels at the handoff | No. Even a joint detector could not give the pattern of three shared choices. |
| Three suitable hidden levels with a freely designed conserving meter delivery | Yes. The original local comparisons still work. |
| The same two meters as the proposed source, already correlated with the clocks and left outside the turns | Yes. A single stationary state fits every choice, even if we add more choices. |

These rows change a physical assumption. In particular, an unturned meter that carries a correlation from the source is itself part of the hidden system.

## What makes a choice independent?

There are two promises. First, the choices are independent of each other **and of the whole input** before the gate. Second, a choice can affect the answer only through its assigned turn. The detector and the later meter delivery cannot see a copy of either choice. The scorer can use the labels once both answers are fixed.

Give the registers a zero Hamiltonian. Each starts in a uniform superposition. The turn factors into [one reversible gate at each site](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.local_control) and preserves energy. The person can leave the label coherent or measure it in the label basis. In the second case, ignoring a copy of the reading removes the entries between different labels. The final readout uses only entries within a single label.

More generally let $s$ be the number of options per observer, $q=(a,b)$ the two labels, $R$ the state of the registers and the source, and $\rho$ a normalized state of the source. We need only the [diagonal blocks](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.fresh) $\langle q|R|q\rangle=\rho/s^2$. This condition permits coherence between labels. For the prescribed turn $U_q$ and fixed detector effects $T_y$, the [joint probability](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.law) is

$$
 p(q,y)=\frac{1}{s^2}\operatorname{tr}(U_q\rho U_q^\dagger T_y).
$$

The [decision score](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.as_score) and its [hidden-phase limit](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.outside_cap) therefore apply directly to the internal record. Lean checks the [equivalence of the two stationary fit problems](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.equivalence) including the isometric meter delivery, and the [exact hidden dimension](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.minimum_inside) for the larger clock test.

## Why one stationary state can fit

Suppose both meters already exist, sit outside the turns and may be correlated with the clocks. Start with the proposed state and remove only the entries between different **total** energies. The result is stationary. This operation, called pinching, commutes with every turn. Each allowed comparison is insensitive to the removed entries. The choice registers can be prepared independently exactly as before. [The very same replacement](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.simultaneous) works for all diagonal turns, both choices of when to read the labels and every fixed conserving detector on that system.

Even a [finite shared random number](SHARED.md) suffices to prepare that replacement for product sources. A finer scan gives the exact number of values for equally spaced clocks.

This changes something testable **if one can enforce new preparations**. For two or more levels [every such stationary fit must correlate clocks with meters](../../explainer/index.html#proof/ClockNetwork.Intervene.Visibility.Decision.Internal.cannot_be_independent) when they are the only systems and the meters are outside the turns. If their input were a product, stationarity would force the clocks alone to be stationary. Turning both by the same amount would leave the joint state unchanged. That contradicts the two different probabilities.

## Can independence be checked locally?

Uniform labels alone are insufficient. A [six-component counterexample](SIX_INPUTS.md) passes even every check of any five initial components while imitating the entire clock signal.

## What this says about passage

The familiar principle of [deferred measurement, formalized for circuits by Gurevich and Blass](https://arxiv.org/abs/2107.08324), accounts for the freedom to delay the label readout. The specific application here is the exact preservation of the stationary fit problem and its resource bounds under internal controls. It does not require that anyone experiences a choice while the registers are coherent. We still specify an input, a controlled interaction and a final readout in that order. Nothing here shows why one event should follow another.

[Try the controls](PATTERN.md) · [What if the source changes?](BUDGET.md) · [Return to the main question](REVIEW.md)

## Lean proofs
* [Make both private choices inside](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateCoins.lean)
* [Factor the two local controlled gates](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateGate.lean)
* [Read the entire joint record](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateRead.lean)
* [Score a record made internally](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateScore.lean)
* [Compare physical source classes](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateFit.lean)
* [One stationary source for all probes](../../explainer/index.html#source/studies/formal/ClockIntervenePrivatePinch.lean)
* [Compare the same experiment under three promises](../../explainer/index.html#source/studies/formal/ClockIntervenePrivateResult.lean)
